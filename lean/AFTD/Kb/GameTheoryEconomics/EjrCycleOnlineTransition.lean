import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrCycleEarlyCommitments

/-!
# ejr_cycle_online_transition

Topic: social_choice   Node: 8db4a443d2cd

Provenance: helper lemma. Related work: IN-3719, OP-22, arXiv:2007.01795 §7.1 Question 2. The prefix-EJR impossibility in arXiv:2612.35194 adds weak Pareto optimality. Compare sequential decisions with current approvals observed in arXiv:2306.14858. Here the approval cycle is fixed, but the assignment of names to its positions is initially hidden. Experiment 97297. Moment estimate for ejr_cycle_online_threshold. Use the bijection under hidden permutations, adapting the permutation averaging method in ordinal_ef1_batch_symmetry.

There are n voters and n candidates, n a positive multiple of four. In EJRCycle.ballot hn, voter i approves positions i and i+1 modulo n. R maps each hidden labeling π (a permutation from candidate names to positions) to a permutation from ranks to names. EJROnline.Blind R means that if two labelings give equal observed positions at every rank below i then R chooses the same name at rank i. EJRCycle.Can hn s ρ means there is an ordering σ agreeing with ρ through the first s ranks and satisfying EJR at all prefix sizes k ≤ n, with winners those c with σ.symm c below k. Let s ≤ n/2 and R be blind. Write μ(p)=1/(1+(1−p)+(1−p)²). Take 0≤p≤1 and δ>0. Suppose either s+δ≤np and nμ(p)+δ≤n/2, or np+δ≤s and n/2+δ≤nμ(p). Among all permutations π the number for which Can hn s ((R π).trans π) differs in truth value from μ(p)<1/2, times δ², is at most n! times (9n+2).
-/

namespace EJRCost
open Finset
noncomputable def wt (p : ℝ) (n : ℕ) (S : Finset ℕ) : ℝ := p^S.card*(1-p)^(n-S.card)

lemma wt_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (S : Finset ℕ) :
    0 ≤ wt p n S := by
  exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)

lemma sum_step (p : ℝ) (n : ℕ) (f : Finset ℕ → ℝ) :
    (∑ S ∈ (range (n+1)).powerset, wt p (n+1) S * f S) =
      ∑ S ∈ (range n).powerset, wt p n S * ((1-p) * f S + p * f (insert n S)) := by
  have miss : ∀ S ∈ (range n).powerset, n ∉ S := by
    intro S hs h
    exact lt_irrefl n (mem_range.mp (mem_powerset.mp hs h))
  have dis : Disjoint (range n).powerset ((range n).powerset.image (insert n)) := by
    rw [disjoint_left]
    intro S hs he
    obtain ⟨T,_,rfl⟩ := mem_image.mp he
    exact miss _ hs (mem_insert_self _ _)
  have inj : Set.InjOn (fun S : Finset ℕ => insert n S) (↑((range n).powerset) : Set (Finset ℕ)) := by
    intro S hs T ht h
    simpa [miss S hs, miss T ht] using congrArg (fun V : Finset ℕ => V.erase n) h
  rw [range_add_one, powerset_insert, sum_union dis, sum_image inj, ← sum_add_distrib]
  apply sum_congr rfl
  intro S hs
  have card := card_le_card (mem_powerset.mp hs)
  rw [card_range] at card
  unfold wt
  rw [card_insert_of_notMem (miss S hs), show n+1-S.card = n-S.card+1 by omega,
    Nat.add_sub_add_right, pow_succ, pow_succ]
  ring

lemma sum_wt (p : ℝ) (n : ℕ) : (∑ S ∈ (range n).powerset, wt p n S) = 1 := by
  induction n with
  | zero => simp [wt]
  | succ k ih =>
    have a := sum_step p k (fun _ => (1:ℝ))
    simpa [ih] using a

end EJRCost

namespace EJRCost
open Finset

-- A hit resets the state. Otherwise the third consecutive miss resets it.
noncomputable def mu (p : ℝ) : ℝ := 1 / (1 + (1-p) + (1-p)^2)

private noncomputable def correction (p : ℝ) (a : ℕ) : ℝ :=
  if a = 0 then 0 else if a = 1 then (1-p)^2 * mu p else 1 - mu p

private noncomputable def jump (p : ℝ) (a : ℕ) (b : Bool) : ℝ :=
  (fee a b : ℝ) + correction p (step a b) - correction p a - mu p

private noncomputable def centered (p : ℝ) (k : ℕ) (S : Finset ℕ) : ℝ :=
  (run S k).2 + correction p (run S k).1 - k * mu p

private lemma mu_range {p : ℝ} (hp1 : p ≤ 1) : 0 ≤ mu p ∧ mu p ≤ 1 := by
  have h : 1 ≤ 1 + (1-p) + (1-p)^2 := by linarith [sq_nonneg (1-p)]
  have hpos : 0 < 1 + (1-p) + (1-p)^2 := by linarith
  unfold mu
  exact ⟨div_nonneg zero_le_one hpos.le, (div_le_iff₀ hpos).mpr (by simpa using h)⟩

private lemma correction_range {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (a : ℕ) :
    0 ≤ correction p a ∧ correction p a ≤ 1 := by
  obtain ⟨h0,h1⟩ := mu_range hp1
  have h : (1-p)^2 ≤ 1 := by nlinarith
  unfold correction
  split
  · exact ⟨le_rfl,zero_le_one⟩
  split
  · exact ⟨mul_nonneg (sq_nonneg _) h0,
      (mul_le_mul_of_nonneg_right h h0).trans (by simpa using h1)⟩
  exact ⟨sub_nonneg.mpr h1,sub_le_self _ h0⟩

private lemma jump_mean {p : ℝ} (hp1 : p ≤ 1) (a : ℕ) (ha : a ≤ 2) :
    (1-p) * jump p a false + p * jump p a true = 0 := by
  have hpos : 0 < 1 + (1-p) + (1-p)^2 := by linarith [sq_nonneg (1-p)]
  have h : mu p * (1 + (1-p) + (1-p)^2) = 1 := div_mul_cancel₀ _ hpos.ne'
  interval_cases a
  · norm_num [jump, step, fee, correction]; linear_combination -p * h
  · norm_num [jump, step, fee, correction]; linear_combination -h
  · norm_num [jump, step, fee, correction]

private lemma jump_sq {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (a : ℕ) (b : Bool) :
    (jump p a b)^2 ≤ 4 := by
  have h : (fee a b : ℝ) ≤ 1 := by unfold fee; split <;> norm_num
  have h0 : 0 ≤ (fee a b : ℝ) := Nat.cast_nonneg _
  obtain ⟨u,v⟩ := correction_range hp hp1 (step a b)
  obtain ⟨w,z⟩ := correction_range hp hp1 a
  obtain ⟨s,t⟩ := mu_range hp1
  have lo : -2 ≤ jump p a b := by unfold jump; linarith
  have hi : jump p a b ≤ 2 := by unfold jump; linarith
  nlinarith only [lo, hi]

private lemma centered_next (p : ℝ) (k : ℕ) (S : Finset ℕ) (hk : k ∉ S) :
    centered p (k+1) S = centered p k S + jump p (run S k).1 false ∧
    centered p (k+1) (insert k S) = centered p k S + jump p (run S k).1 true := by
  obtain ⟨a,c,e⟩ : ∃ a c, run S k = (a,c) :=
    ⟨(run S k).1,(run S k).2,rfl⟩
  constructor <;> simp [centered, run, run_insert, e, hk, jump] <;> ring

-- A conditional mean-zero increment contributes only its second moment.
private lemma square_update {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (z u v B : ℝ)
    (h : (1-p) * u + p * v = 0) (hu : u^2 ≤ B) (hv : v^2 ≤ B) :
    (1-p) * (z + u)^2 + p * (z + v)^2 ≤ z^2 + B := by
  have hu' := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hp1)
  have hv' := mul_le_mul_of_nonneg_left hv hp
  calc
    _ = z^2 + 2*z*((1-p)*u + p*v) + ((1-p)*u^2 + p*v^2) := by ring
    _ ≤ _ := by rw [h]; linarith only [hu',hv']

private lemma weighted_squares {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (M : ℕ → Finset ℕ → ℝ) (B : ℝ) (base : M 0 ∅ = 0)
    (next_sq : ∀ k S, k ∉ S →
      (1-p) * (M (k+1) S)^2 + p * (M (k+1) (insert k S))^2 ≤ (M k S)^2 + B)
    (n : ℕ) : (∑ S ∈ (range n).powerset, wt p n S * (M n S)^2) ≤ B*n := by
  induction n with
  | zero => simp [base]
  | succ k ih =>
    rw [sum_step p k (fun S => (M (k+1) S)^2)]
    calc
      _ ≤ ∑ S ∈ (range k).powerset, wt p k S * ((M k S)^2 + B) := by
        apply sum_le_sum
        intro S hS
        have hn : k ∉ S := fun h => (Nat.lt_irrefl k)
          (mem_range.mp ((mem_powerset.mp hS) h))
        exact mul_le_mul_of_nonneg_left (next_sq k S hn) (wt_nonneg hp hp1 k S)
      _ ≤ _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, sum_wt, Nat.cast_succ]
        linarith only [ih]

lemma cost_var {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (∑ S ∈ (range n).powerset, wt p n S * (((run S n).2 : ℝ) - n * mu p)^2) ≤
      8*n + 2 := by
  have second : (∑ S ∈ (range n).powerset, wt p n S * (centered p n S)^2) ≤ 4*n := by
    apply weighted_squares hp hp1 (centered p) 4 (by simp [centered, run, correction])
    intro k S hn
    obtain ⟨a,b⟩ := centered_next p k S hn
    rw [a,b]
    exact square_update hp hp1 _ _ _ _ (jump_mean hp1 _ (state_bound S k))
      (jump_sq hp hp1 _ _) (jump_sq hp hp1 _ _)
  have bound (S : Finset ℕ) :
      (((run S n).2 : ℝ) - n * mu p)^2 ≤ (centered p n S)^2 * 2 + 2 := by
    obtain ⟨h0,h1⟩ := correction_range hp hp1 (run S n).1
    have e : ((run S n).2 : ℝ) - n * mu p =
        centered p n S - correction p (run S n).1 := by unfold centered; ring
    rw [e]
    nlinarith only [h0,h1,sq_nonneg (centered p n S + correction p (run S n).1)]
  calc
    _ ≤ ∑ S ∈ (range n).powerset, wt p n S * ((centered p n S)^2 * 2 + 2) := by
      exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (bound S) (wt_nonneg hp hp1 n S)
    _ ≤ _ := by
      simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, sum_wt]
      linarith only [second]

lemma size_var {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (∑ S ∈ (range n).powerset, wt p n S * ((S.card : ℝ) - n * p)^2) ≤ n := by
  let M : ℕ → Finset ℕ → ℝ := fun k S => (S.card : ℝ) - k * p
  suffices (∑ S ∈ (range n).powerset, wt p n S * (M n S)^2) ≤ 1 * n by
    simpa [M] using this
  apply weighted_squares hp hp1 M 1 (by simp [M])
  intro k S hn
  have a : M (k+1) S = M k S + (-p) := by simp [M]; ring
  have b : M (k+1) (insert k S) = M k S + (1-p) := by
    simp [M, card_insert_of_notMem hn]; ring
  rw [a,b]
  exact square_update hp hp1 _ _ _ _ (by ring) (by nlinarith) (by nlinarith)

end EJRCost

namespace EJRCycle
open Finset EJRCost EJROnline
variable {n : ℕ}

def shuffle (hn : 0 < n) (π : Equiv.Perm (Fin n)) (S : Finset ℕ) :=
  flat hn 0 ((turn hn 0 S).image π)

lemma shuffle_sum (hn : 0 < n) (π : Equiv.Perm (Fin n)) (p : ℝ) (f : Finset ℕ → ℝ) :
    (∑ S ∈ (range n).powerset, EJRCost.wt p n S * f (shuffle hn π S)) =
      ∑ S ∈ (range n).powerset, EJRCost.wt p n S * f S := by
  have inv (σ : Equiv.Perm (Fin n)) (S : Finset ℕ) (h : S ∈ (range n).powerset) :
      shuffle hn σ.symm (shuffle hn σ S) = S := by
    unfold shuffle
    rw [turn_flat,image_image]
    simp only [Function.comp_def, Equiv.symm_apply_apply, image_id']
    exact flat_turn hn 0 (mem_powerset.mp h)
  refine sum_bij' (fun S _ => shuffle hn π S) (fun S _ => shuffle hn π.symm S)
    (fun S _ => mem_powerset.mpr (filter_subset _ _))
    (fun S _ => mem_powerset.mpr (filter_subset _ _))
    (inv π) (fun S h => by simpa only [Equiv.symm_symm] using inv π.symm S h) ?_
  intro S h
  have c : (shuffle hn π S).card = S.card := by
    rw [shuffle,flat_card,card_image_of_injective _ π.injective,turn_card hn 0 (mem_powerset.mp h)]
  unfold EJRCost.wt
  rw [c]

lemma permute_sum (hn : 0 < n) {S : Finset ℕ} (h : S ∈ (range n).powerset)
    (f : Finset ℕ → ℝ) :
    (∑ π : Equiv.Perm (Fin n), f (flat hn 0 ((start n S.card).image π))) =
      ∑ π : Equiv.Perm (Fin n), f (shuffle hn π S) := by
  have hs := mem_powerset.mp h
  have le : S.card ≤ n := (card_le_card hs).trans_eq (card_range _)
  obtain ⟨a,ha⟩ := subset_transport (turn hn 0 S) (start n S.card)
    ((start_count le).trans (turn_card hn 0 hs).symm)
  refine sum_bij' (fun π _ => a.trans π) (fun π _ => a.symm.trans π)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro π _
    ext i
    simp
  · intro π _
    ext i
    simp
  · intro π _
    unfold shuffle
    rw [← ha, image_image]
    rfl

lemma couple (hn : 0 < n) (p : ℝ) (f : Finset ℕ → ℝ) :
    (∑ π : Equiv.Perm (Fin n), ∑ S ∈ (range n).powerset, EJRCost.wt p n S *
      f (flat hn 0 ((start n S.card).image π))) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        ∑ S ∈ (range n).powerset, EJRCost.wt p n S * f S := by
  rw [sum_comm]
  calc
    _ = ∑ S ∈ (range n).powerset, ∑ π : Equiv.Perm (Fin n),
          EJRCost.wt p n S * f (shuffle hn π S) := by
        apply sum_congr rfl
        intro S h
        rw [← mul_sum, ← mul_sum, permute_sum hn h f]
    _ = _ := by
        rw [sum_comm]
        simp only [shuffle_sum hn, sum_const, card_univ, nsmul_eq_mul]

lemma down (hn : 0 < n) {s t : ℕ} (le : s ≤ t) (σ : Equiv.Perm (Fin n))
    (h : Fits hn ((start n t).image σ)) : Fits hn ((start n s).image σ) := by
  obtain ⟨W,sub,r⟩ := h
  refine ⟨W,(image_subset_image ?_).trans sub,r⟩
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 le⟩
end EJRCycle

namespace EJRCycle
open Finset EJRCost EJROnline
variable {n s : ℕ}

noncomputable def errorSq (n : ℕ) (p : ℝ) (S : Finset ℕ) : ℝ :=
  ((S.card : ℝ) - n*p)^2 + (((run S n).2 : ℝ) - n * mu p)^2

lemma budget {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (∑ S ∈ (range n).powerset, EJRCost.wt p n S * errorSq n p S) ≤ 9*n + 2 := by
  simp only [errorSq,mul_add, sum_add_distrib]
  linarith only [size_var hp hp1 n, cost_var hp hp1 n]

lemma separates (hn : 0 < n) (hn4 : 4 ≤ n) (even : 2*(n/2) = n)
    (hs : s ≤ n/2) (p δ : ℝ) (pos : 0 < δ)
    (gap : (s + δ ≤ n*p ∧ n * mu p + δ ≤ (n : ℝ)/2) ∨
      (n*p + δ ≤ s ∧ (n : ℝ)/2 + δ ≤ n * mu p))
    (σ : Equiv.Perm (Fin n)) (bad : ¬ (Can hn s σ ↔ mu p < 1/2))
    (S : Finset ℕ) (h : S ∈ (range n).powerset) :
    δ^2 ≤ errorSq n p (flat hn 0 ((start n S.card).image σ)) := by
  let T := (start n S.card).image σ
  let U := flat hn 0 T
  have sub : U ⊆ range n := filter_subset _ _
  have le : S.card ≤ n := (card_le_card (mem_powerset.mp h)).trans_eq (card_range _)
  have cnt : U.card = S.card :=
    (flat_card hn 0 T).trans ((card_image_of_injective _ σ.injective).trans (start_count le))
  have tr : turn hn 0 U = T := turn_flat _ _ _
  have e : ((n/2 : ℕ) : ℝ) = (n : ℝ)/2 := by
    have eq : 2*((n/2 : ℕ) : ℝ) = (n:ℝ) := by exact_mod_cast even
    linarith only [eq]
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  change δ^2 ≤ errorSq n p U
  rw [errorSq,cnt]
  suffices δ ≤ |(S.card:ℝ)-n*p| ∨ δ ≤ |((run U n).2:ℝ)-n*mu p| by
    rcases this with a|a
    · exact le_add_of_le_of_nonneg (by simpa using pow_le_pow_left₀ pos.le a 2) (sq_nonneg _)
    · exact le_add_of_nonneg_of_le (sq_nonneg _) (by simpa using pow_le_pow_left₀ pos.le a 2)
  rcases gap with ⟨g1,g2⟩|⟨g1,g2⟩
  · by_cases sm : S.card < s
    · left
      have a : (S.card : ℝ) < s := by exact_mod_cast sm
      exact le_trans (by linarith only [g1,a] : δ ≤ -((S.card:ℝ)-n*p)) (neg_le_abs _)
    right
    have large : n/2 ≤ (run U n).2 := by
      by_contra! lo
      have fits := enough hn 0 sub lo.le (.inr lo)
      rw [tr] at fits
      have can := (can_iff hn hn4 even hs σ).mpr (down hn (le_of_not_gt sm) σ fits)
      have mu_lt : mu p < 1/2 := by
        by_contra! b
        linarith only [pos,g2,mul_le_mul_of_nonneg_left b nn.le]
      exact bad (iff_of_true can mu_lt)
    have ar : ((n/2 : ℕ) : ℝ) ≤ (run U n).2 := by exact_mod_cast large
    exact le_trans (by linarith only [g2,ar,e] : δ ≤ ((run U n).2:ℝ)-n*mu p) (le_abs_self _)
  · by_cases sm : s < S.card
    · left
      have a : (s:ℝ) < S.card := by exact_mod_cast sm
      exact le_trans (by linarith only [g1,a] : δ ≤ (S.card:ℝ)-n*p) (le_abs_self _)
    right
    have mu_ge : ¬ mu p < 1/2 := by
      intro low
      have v := mul_lt_mul_of_pos_left low nn
      linarith only [pos,g2,v]
    have can : Can hn s σ := by
      by_contra bc
      exact bad (iff_of_false bc mu_ge)
    have f : Fits hn (turn hn 0 U) := by
      rw [tr]
      exact down hn (le_of_not_gt sm) σ ((can_iff hn hn4 even hs σ).mp can)
    have ar : ((run U n).2:ℝ) ≤ ((n/2 : ℕ):ℝ) := by exact_mod_cast needed hn sub f
    exact le_trans (by linarith only [g2,ar,e] : δ ≤ -(((run U n).2:ℝ)-n*mu p)) (neg_le_abs _)

open scoped Classical
lemma errors (hn : 0 < n) (hn4 : 4 ≤ n) (even : 2*(n/2) = n)
    (hs : s ≤ n/2) {p δ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (pos : 0 < δ)
    (gap : (s + δ ≤ n*p ∧ n * mu p + δ ≤ (n : ℝ)/2) ∨
      (n*p + δ ≤ s ∧ (n : ℝ)/2 + δ ≤ n * mu p)) :
    (↑(univ.filter fun σ : Equiv.Perm (Fin n) =>
      ¬ (Can hn s σ ↔ mu p < 1/2)).card : ℝ) * δ^2 ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (9*n + 2) := by
  have a (σ : Equiv.Perm (Fin n)) :
      (if ¬ (Can hn s σ ↔ mu p < 1/2) then (1:ℝ) else 0) * δ^2 ≤
        ∑ S ∈ (range n).powerset, EJRCost.wt p n S * errorSq n p (flat hn 0 ((start n S.card).image σ)) := by
    rw [← one_mul ((if ¬ (Can hn s σ ↔ mu p < 1/2) then (1:ℝ) else 0) * δ^2)]
    conv_lhs => lhs; rw [← sum_wt p n]
    rw [sum_mul]
    apply sum_le_sum
    intro S h
    apply mul_le_mul_of_nonneg_left _ (wt_nonneg hp hp1 _ _)
    by_cases bad : ¬ (Can hn s σ ↔ mu p < 1/2)
    · rw [if_pos bad,one_mul]
      exact separates hn hn4 even hs p δ pos gap σ bad S h
    · rw [if_neg bad, zero_mul]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have total := sum_le_sum (s := univ) (fun σ _ => a σ)
  rw [← sum_mul, sum_boole, couple hn p (errorSq n p)] at total
  exact total.trans (mul_le_mul_of_nonneg_left (budget hp hp1 n) (by positivity))

end EJRCycle

open EJRCycle EJRCost EJROnline Finset
open scoped Classical

theorem ejr_cycle_online_transition {n s : ℕ} (hn : 0 < n) (mult : 4 ∣ n)
    (hs : s ≤ n/2) (R : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) (rule : Blind R)
    {p δ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (pos : 0 < δ)
    (gap : (s + δ ≤ n*p ∧ n * mu p + δ ≤ (n : ℝ)/2) ∨
      (n*p + δ ≤ s ∧ (n : ℝ)/2 + δ ≤ n * mu p)) :
    (↑(univ.filter fun π : Equiv.Perm (Fin n) =>
      ¬ (Can hn s ((R π).trans π) ↔ mu p < 1/2)).card : ℝ) * δ^2 ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (9*n + 2) := by
  have cnt :
      (univ.filter fun π : Equiv.Perm (Fin n) => ¬ (Can hn s ((R π).trans π) ↔ mu p < 1/2)).card =
      (univ.filter fun σ : Equiv.Perm (Fin n) => ¬ (Can hn s σ ↔ mu p < 1/2)).card := by
    apply card_bijective _ (observed_bijective rule)
    intro π
    simp only [mem_filter, mem_univ, true_and]
  rw [cnt]
  exact EJRCycle.errors hn (Nat.le_of_dvd hn mult) (by obtain ⟨a,ha⟩ := mult; omega) hs hp hp1 pos gap
