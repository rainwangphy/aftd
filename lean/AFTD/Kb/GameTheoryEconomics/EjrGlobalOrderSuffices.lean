import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPairWaveBridge
import AFTD.Kb.GameTheoryEconomics.EjrSharedSuffices

/-!
# ejr_global_order_suffices

Topic: social_choice   Node: e77bbbb5b155

Provenance: helper lemma. OP-22, IN-3737. Full-information pair case of arXiv:2007.01795, Section 7.1 Question 2. Compare ejr_pair_wave_bridge and the local restriction in ejr_live_pair_overrun. See experiments 97828, 97830, 97836 and 97837, tool ejr_global_order, and state/campaigns/ejr_committee_monotone_chain_exists/order.md.

For a profile with n voters and m candidates write w for the number of voters of each distinct ballot and C for the multiplicities of candidates approved by exactly a given pair of ballots. Use EJRDeadline.program w C n. It asks for shared count vectors X starting at zero at size zero, satisfying EJRWave.fits at every natural size k. Counts stay within capacities, every pair has at least one endpoint with enough shared hits for the lesser of its capacity and the floor of k times its mass divided by n, and total shared purchases plus singleton lower quota deficits without caps fit k. Go from size k−1 to k by zero or more steps. A step targets an unfilled mixed level already due at k with earliest exact deadline, level divided by pair mass. Buy one copy of any pair that raises this level. Admit only purchases after which the same count vector fits the cost and singleton test at every j≥k and can separately be increased at each j to some vector satisfying EJRWave.fits there. Among admitted purchases maximize the number of newly achieved levels at the first exact deadline where the counts differ, including pair levels up to capacity and all new singleton hits at their own deadlines. Exact ties are free. Assume EJRDeadline.succeeds, meaning the following universal hypothesis. For all natural n and m and every approval profile A with n positive and at most two distinct approving ballots per candidate, this EJRDeadline.program for EJRWave.counts A, EJRWave.caps A and n exists. Then for any such profile EJRShared.plan A holds.
-/

namespace EJRDeadline
open Finset EJRWave

variable {α : Type} [Fintype α] [DecidableEq α]

def level (x : Load α) (e : EJRWave.Edge α) : ℕ := e.sup (hits x)
def later (w : α → ℕ) (x : Load α) (e : EJRWave.Edge α) : ℚ :=
  ((level x e : ℚ) + 1) / (mass w e : ℚ)

def buy (x : Load α) (p : EJRWave.Edge α) : Load α :=
  fun g => if g = p then x g + 1 else x g

def gain (w : α → ℕ) (C x : Load α) (p : EJRWave.Edge α) (t : ℚ) : ℕ :=
  (univ.filter (fun e : EJRWave.Edge α =>
    level x e < C e ∧ level x e < level (buy x p) e ∧ later w x e = t)).card +
  (p.filter (fun v => ((hits x v : ℚ)+1) / (w v : ℚ) = t)).card

def better (w : α → ℕ) (C x : Load α) (p a : EJRWave.Edge α) : Prop :=
  ∃ t : ℚ, gain w C x a t < gain w C x p t ∧
    ∀ u : ℚ, u < t → gain w C x p u = gain w C x a u

def reserve (w : α → ℕ) (C : Load α) (N k : ℕ) (y : Load α) : Prop :=
  ∀ j ≥ k,
    (∑ v : α, (hits y v + 2 * (j * w v / N - hits y v))) ≤ 2*j + 1 ∧
    ∃ z : Load α, y ≤ z ∧ EJRWave.fits w C N j z

def allowed (w : α → ℕ) (C : Load α) (N k : ℕ) (x : Load α)
    (e p : EJRWave.Edge α) : Prop :=
  x p < C p ∧ level x e < level (buy x p) e ∧ reserve w C N k (buy x p)

def step (w : α → ℕ) (C : Load α) (N k : ℕ) (x y : Load α) : Prop :=
  ∃ e p : EJRWave.Edge α,
    level x e < C e ∧ (level x e + 1) * N ≤ k * mass w e ∧
    (∀ g, level x g < C g → later w x e ≤ later w x g) ∧
    allowed w C N k x e p ∧
    (∀ a, allowed w C N k x e a → ¬ better w C x a p) ∧
    y = buy x p

def program (w : α → ℕ) (C : Load α) (N : ℕ) : Prop :=
  ∃ X : ℕ → Load α, X 0 = 0 ∧
    (∀ k, Relation.ReflTransGen (step w C N (k+1)) (X k) (X (k+1))) ∧
    ∀ k, EJRWave.fits w C N k (X k)

def succeeds :=
  ∀ {n m : ℕ} (A : Fin n → Finset (Fin m)), 0 < n →
    (∀ c : Fin m, ((univ.filter fun i => c ∈ A i).image A).card ≤ 2) →
      program (counts A) (caps A) n
end EJRDeadline

theorem ejr_global_order_suffices (h : EJRDeadline.succeeds)
    {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (two : ∀ c : Fin m, ((Finset.univ.filter fun i => c ∈ A i).image A).card ≤ 2) :
    EJRShared.plan A := by
  obtain ⟨X, _, steps, fit⟩ := h A hn two
  apply (ejr_pair_wave_bridge A hn two).2.2
  refine ⟨X, monotone_nat_of_le_succ ?_, fit⟩
  intro k
  have inc {x y : EJRWave.Load (EJRWave.Atom A)}
      (hs : EJRDeadline.step (EJRWave.counts A) (EJRWave.caps A) n (k+1) x y) :
      x ≤ y := by
    obtain ⟨e,p,_,_,_,_,_,rfl⟩ := hs
    intro g
    unfold EJRDeadline.buy
    split
    · exact Nat.le_succ _
    · exact le_rfl
  have hpath := steps k
  generalize X (k+1) = b at hpath ⊢
  induction hpath with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (inc hs)
