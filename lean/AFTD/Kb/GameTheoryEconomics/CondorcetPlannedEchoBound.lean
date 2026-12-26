import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetEchoBound

/-!
# condorcet_planned_echo_bound

Topic: social_choice   Node: 9f28de0d9155

Provenance: helper lemma. IN-2762, OP-4157. Generalises condorcet_echo_bound: the numbers of marks may be any function of the estimated law. See state/campaigns/condorcet_four_tools/damped_echo.md.

Win bound for a planned echo rule. The arguments are natural numbers N n c l, maps Q T : (ℕ → ℝ) → ℕ → ℕ and reals δ β. There are N marks, ranks 0..n and c constant marks per positive rank at a seed. On every finite acyclic diagram C : V → Finset V (heights strictly decrease from v to its members) with at most four children per vertex, with ages satisfying age v ≤ age i + 1 for each child i, ranks are drawn by independent kernels κ applied to the largest child rank; each κ v m is a probability law on 0..n. A vertex of age zero may use any kernel. A vertex of positive age is a seed (kernel EchoRank.seedRate N n c) or has children and uses the kernel of EchoRank.act n (Q f) (T f) on N uniform marks, for some f within δ at every value of the law of its largest child rank. The bound says that for every nonempty set S of at most four vertices of age at least l, and every f within δ of the law F of the largest rank on S, the sum over y<n of F(y)·min(T f y, T f (y+1))/N is at least β.
-/

def condorcet_planned_echo_bound (N n c l : ℕ) (Q T : (ℕ → ℝ) → ℕ → ℕ) (δ β : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (C : V → Finset V) (height age : V → ℕ)
    (κ : V → ℕ → ℕ → ℝ),
    (∀ v, ∀ i ∈ C v, height i < height v) → (∀ v, (C v).card ≤ 4) →
    (∀ v, ∀ m ≤ n, (∀ y, 0 ≤ κ v m y) ∧ ∑ y ∈ Finset.range (n+1), κ v m y = 1) →
    (∀ v, ∀ i ∈ C v, age v ≤ age i + 1) →
    (∀ v, 0 < age v → (∀ m ≤ n, ∀ y ≤ n, κ v m y = EchoRank.seedRate N n c m y) ∨
      ((C v).Nonempty ∧ ∃ f : ℕ → ℝ, (∀ y, |f y - EchoRank.law n C κ (C v) y| ≤ δ) ∧
        ∀ m ≤ n, ∀ y ≤ n, κ v m y = EchoRank.rate N (fun z => EchoRank.act n (Q f) (T f) z m) y)) →
    ∀ S : Finset V, S.Nonempty → S.card ≤ 4 → (∀ i ∈ S, l ≤ age i) →
      ∀ f : ℕ → ℝ, (∀ y, |f y - EchoRank.law n C κ S y| ≤ δ) →
        β ≤ ∑ y ∈ Finset.range n, EchoRank.law n C κ S y * ((min (T f y) (T f (y+1)) : ℕ) : ℝ) / N
