import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrCycleOnlineTransition
import AFTD.Kb.GameTheoryEconomics.EjrCycleEarlyCommitments

/-!
# ejr_cycle_online_threshold

Topic: social_choice   Node: a33a265e773b

Provenance: original. Related work: Related work: IN-3719, OP-22, arXiv:2007.01795 §7.1 Question 2. The prefix-EJR impossibility in arXiv:2612.35194 adds weak Pareto optimality. Compare sequential decisions with current approvals observed in arXiv:2306.14858. Here the approval cycle is fixed, but the assignment of names to its positions is initially hidden. Experiment 97297. Random candidate labels. A quantitative transition for the probability of completing a partially revealed ranking. It concerns a restricted information model and leaves OP-22 open.

There are n voters and n candidates, n a positive multiple of four. In EJRCycle.ballot hn, voter i approves positions i and i+1 modulo n. R maps each hidden labeling π (a permutation from candidate names to positions) to a permutation from ranks to names. EJROnline.Blind R means that if two labelings give equal observed positions at every rank below i then R chooses the same name at rank i. EJRCycle.Can hn s ρ means there is an ordering σ agreeing with ρ through the first s ranks and satisfying EJR at all prefix sizes k ≤ n, with winners those c with σ.symm c below k. For every natural s ≤ n/2 and every blind R, let a=(3−√5)/2. Count the permutations π for which EJRCycle.Can hn s ((R π).trans π) differs in truth value from s<n a. That count times (s−n a)² is at most n! times (324n+72).
-/

namespace EJRCycle
open EJRCost
lemma root_gap (a p : ℝ) (_ha : 0 ≤ a) (ha' : a ≤ 1/2) (root : a^2-3*a+1=0)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    (p ≤ a → mu p + (a-p)/3 ≤ 1/2) ∧
    (a ≤ p → 1/2 + (p-a)/3 ≤ mu p) := by
  let D := 1 + (1-p) + (1-p)^2
  have pos : 0 < D := by unfold D; linarith [sq_nonneg (1-p)]
  have high : D ≤ 3 := by unfold D; nlinarith
  have k : 0 ≤ 3*(3-p-a)-2*D := by linarith
  have id : 2-D = (p-a)*(3-p-a) := by unfold D; linarith
  change (p ≤ a → 1/D + (a-p)/3 ≤ 1/2) ∧ (a ≤ p → 1/2 + (p-a)/3 ≤ 1/D)
  constructor
  · intro h
    rw [← le_sub_iff_add_le,div_le_iff₀ pos]
    linarith only [id,mul_nonneg (sub_nonneg.mpr h) k]
  · intro h
    rw [le_div_iff₀ pos]
    linarith only [id,mul_nonneg (sub_nonneg.mpr h) k]

lemma parameters {n s : ℕ} (hn : 0 < n) (hs : s ≤ n/2) (a : ℝ) (ha : 0 ≤ a)
    (ha' : a ≤ 1/2) (root : a^2-3*a+1=0) (ne : (s:ℝ) ≠ n*a) :
    ∃ p δ : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 0 < δ ∧ (s - n*a)^2 = 36 * δ^2 ∧
      (mu p < 1/2 ↔ s < n*a) ∧ ((s + δ ≤ n*p ∧ n * mu p + δ ≤ (n : ℝ)/2) ∨
      (n*p + δ ≤ s ∧ (n : ℝ)/2 + δ ≤ n * mu p)) := by
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have ss : (2:ℝ)*s ≤ n := by exact_mod_cast (show 2*s ≤ n by omega)
  let p := ((s:ℝ)/n+a)/2
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1/2 := by
    have r : (s:ℝ)/n ≤ 1/2 := (div_le_iff₀ nn).mpr (by linarith)
    unfold p
    linarith
  have mid : (n:ℝ)*p = (s+n*a)/2 := by
    unfold p
    field_simp
  obtain ⟨lo,hi⟩ := root_gap a p ha ha' root hp hp'
  rcases lt_or_gt_of_ne ne with sm|lg
  · have m : p < a := by
      by_contra! h
      linarith only [sm,mid,mul_le_mul_of_nonneg_left h nn.le]
    have u := lo m.le
    refine ⟨p,(n*a-s)/6,hp,by linarith,by linarith,by ring,iff_of_true (by linarith) sm, Or.inl ?_⟩
    constructor
    · linarith only [mid,sm]
    · linarith only [mul_le_mul_of_nonneg_left u nn.le,mid]
  · have m : a < p := by
      by_contra! h
      linarith only [lg,mid,mul_le_mul_of_nonneg_left h nn.le]
    have u := hi m.le
    refine ⟨p,(s-n*a)/6,hp,by linarith,by linarith,by ring,
      iff_of_false (by linarith) (not_lt.mpr lg.le), Or.inr ?_⟩
    constructor
    · linarith only [mid,lg]
    · linarith only [mul_le_mul_of_nonneg_left u nn.le,mid]

end EJRCycle

open EJRCycle EJROnline Finset
open scoped Classical

theorem ejr_cycle_online_threshold {n s : ℕ} (hn : 0 < n) (mult : 4 ∣ n)
    (hs : s ≤ n/2) (R : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (rule : Blind R) :
    let a := (3 - Real.sqrt 5)/2
    (↑(univ.filter fun π : Equiv.Perm (Fin n) =>
      ¬ (Can hn s ((R π).trans π) ↔ (s:ℝ) < n*a)).card : ℝ) * ((s:ℝ) - n*a)^2 ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (324*n + 72) := by
  intro a
  by_cases eq : (s:ℝ) = n*a
  · rw [sub_eq_zero.mpr eq,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have nn := Real.sqrt_nonneg 5
  have lo : 0 ≤ a := by unfold a; nlinarith
  have hi : a ≤ 1/2 := by unfold a; nlinarith
  have root : a^2-3*a+1=0 := by unfold a; nlinarith
  obtain ⟨p,δ,hp,hp',pos,d2,iff,gap⟩ := EJRCycle.parameters hn hs a lo hi root eq
  have b := ejr_cycle_online_transition hn mult hs R rule hp hp' pos gap
  simp only [iff] at b
  rw [d2]
  linarith only [b]
