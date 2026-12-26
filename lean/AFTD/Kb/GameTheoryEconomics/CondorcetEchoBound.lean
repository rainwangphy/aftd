import AFTD.Prelude

/-!
# condorcet_echo_bound

Topic: social_choice   Node: 148dafc9058c

Provenance: helper lemma. Serves OP-4157 (IN-2737). New rule; see state/campaigns/condorcet_four_tools/uniform_echo.md.

Closure inequality for the calibrated echo rule with N marks, ranks 0..n and a cap of c marks per positive rank. On every finite acyclic diagram with at most four children per vertex, ranks are drawn by independent kernels applied to the largest child rank. Vertices of age zero may use any kernel. A vertex of positive age is a seed (each positive rank has c marks, children ignored) or is calibrated: from an estimate f, within delta at every value, of the law of its largest child rank it plans from the top rank down a number of constant marks and a pass threshold so that each positive rank is output with chance about c/N. The bound says that every set of at most four vertices of age at least l has payoff at least beta, where the payoff of a law F of the largest rank is the sum over y<n of F(y) min(t(y),t(y+1)), t(0)=1 and t(y)=min(1,c/(N F(y))).
-/

open Finset
set_option maxHeartbeats 1000000
namespace EchoRank

def level (n : ℕ) (Q : ℕ → ℕ) (z : ℕ) : ℕ := Nat.findGreatest (fun y => z < Q y) n

def act (n : ℕ) (Q T : ℕ → ℕ) (z m : ℕ) : ℕ :=
  if z < Q (m+1) then level n Q z else if z < T m then m else 0

def seedQ (n c y : ℕ) : ℕ := (n+1-y)*c

/-- constants of rank above `n-k` (as a number of marks) planned from the law `f` of the largest child rank -/
noncomputable def fill (N n c : ℕ) (f : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | k+1 => min (N-(n-k)) (fill N n c f k +
      max 1 ⌊((c:ℝ) - ((N:ℝ)-fill N n c f k)*f (n-k)) / ∑ i ∈ range (n-k), f i⌋₊)

noncomputable def fresh (N n c : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℕ := fill N n c f (n+1-y)

noncomputable def echo (N n c : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℕ :=
  if y = 0 then N else if ((N:ℝ)-fresh N n c f (y+1))*f y ≤ c then N
  else max (fresh N n c f y) (fresh N n c f (y+1) + ⌊(c:ℝ)/f y⌋₊)

/-- the rate with which a mark set reaches rank `y` -/
noncomputable def rate (N : ℕ) (g : ℕ → ℕ) (y : ℕ) : ℝ :=
  ((range N).filter fun z => g z = y).card / (N:ℝ)

noncomputable def seedRate (N n c : ℕ) (_ : ℕ) (y : ℕ) : ℝ := rate N (level n (seedQ n c)) y
noncomputable def echoRate (N n c : ℕ) (f : ℕ → ℝ) (m y : ℕ) : ℝ :=
  rate N (fun z => act n (fresh N n c f) (echo N n c f) z m) y

variable {V : Type} [Fintype V] [DecidableEq V]

def top {n : ℕ} (S : Finset V) (s : V → Fin (n+1)) : ℕ := S.sup fun i => (s i).val

noncomputable def mass {n : ℕ} (C : V → Finset V) (κ : V → ℕ → ℕ → ℝ) (s : V → Fin (n+1)) : ℝ :=
  ∏ v, κ v (top (C v) s) (s v).val

noncomputable def law (n : ℕ) (C : V → Finset V) (κ : V → ℕ → ℕ → ℝ) (S : Finset V) (y : ℕ) : ℝ :=
  ∑ s : V → Fin (n+1), if top S s = y then mass C κ s else 0

/-- the credited chance of winning against a largest rank with law `f` -/
noncomputable def payoff (N n c : ℕ) (f : ℕ → ℝ) : ℝ :=
  let t := fun y => if y = 0 ∨ N*f y ≤ c then (1:ℝ) else c/(N*f y)
  ∑ y ∈ range n, f y * min (t y) (t (y+1))

end EchoRank

def condorcet_echo_bound (N n c l : ℕ) (δ β : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (C : V → Finset V) (height age : V → ℕ)
    (κ : V → ℕ → ℕ → ℝ),
    (∀ v, ∀ i ∈ C v, height i < height v) → (∀ v, (C v).card ≤ 4) →
    (∀ v, ∀ m ≤ n, (∀ y, 0 ≤ κ v m y) ∧ ∑ y ∈ Finset.range (n+1), κ v m y = 1) →
    (∀ v, ∀ i ∈ C v, age v ≤ age i + 1) →
    (∀ v, 0 < age v → (∀ m ≤ n, ∀ y ≤ n, κ v m y = EchoRank.seedRate N n c m y) ∨
      ((C v).Nonempty ∧ ∃ f : ℕ → ℝ, (∀ y, |f y - EchoRank.law n C κ (C v) y| ≤ δ) ∧
        ∀ m ≤ n, ∀ y ≤ n, κ v m y = EchoRank.echoRate N n c f m y)) →
    ∀ S : Finset V, S.card ≤ 4 → (∀ i ∈ S, l ≤ age i) → β ≤ EchoRank.payoff N n c (EchoRank.law n C κ S)
