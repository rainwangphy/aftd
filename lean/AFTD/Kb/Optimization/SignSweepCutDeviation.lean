import AFTD.Prelude
import AFTD.Kb.Optimization.SignSweepBalancedPrefixVariance
import AFTD.Kb.Optimization.SubmodularPermPrefix
import AFTD.Kb.Optimization.SubmodularPrefixMarginal
import AFTD.Kb.Optimization.SubmodularSignSweep
import AFTD.Kb.GameTheoryEconomics.IsSubmodular

/-!
# sign_sweep_cut_deviation

Topic: submodular   Node: 4338e7997123

Provenance: helper lemma. OP-4635, IN-3594. Threshold estimate for an asymmetric cut construction for Algorithm 2 of arXiv:2612.43047. Experiment 98370.

Partition n elements equally into A and B. For S write x=|S∩A|, y=|S∩B| and let f(S)=ax+by−xy. Suppose 1≤t≤a, a+t≤|A| and 4|A|²≤t³. In a uniform permutation, the expected absolute deviation of the number of elements of A selected by SignSweep from a is at most 4t, for every real b.
-/

namespace SS
open Finset
lemma single_error {x a t m k j u v : ℝ}
    (t1 : 1 ≤ t) (xlo : 0 ≤ x) (xhi : x ≤ m) (alo : t ≤ a) (ahi : a+t ≤ m)
    (kl : k ≤ 2*(a-t)) (ku : 2*(a-t) < k + 1)
    (jl : j ≤ 2*(a+t)) (ju : 2*(a+t) < j + 1)
    (lower : u < a → k-u ≤ x) (upper : a ≤ v → x ≤ j-v) :
    t^2 * |x-a| ≤ 3*t^3 + m*((2*u-k)^2 + (2*v-j)^2) := by
  have m0 : 0 ≤ m := by linarith
  have dist : |x-a| ≤ m := abs_le.mpr ⟨by linarith, by linarith⟩
  have t0 : 0 < t := by linarith
  by_cases good : (2*u-k)^2+(2*v-j)^2 ≤ t^2
  · have hu : 2*u-k ≤ t := by
      by_contra! h
      nlinarith [sq_nonneg (2*v-j)]
    have hv : -t ≤ 2*v-j := by
      by_contra! h
      nlinarith [sq_nonneg (2*u-k)]
    have lx := lower (by linarith)
    have ux := upper (by linarith)
    have d : |x-a| ≤ 3*t := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      t^2 * |x-a| ≤ t^2 * (3*t) := mul_le_mul_of_nonneg_left d (sq_nonneg _)
      _ = 3*t^3 := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h := mul_le_mul_of_nonneg_left (le_of_not_ge good) m0
    nlinarith only [mul_le_mul_of_nonneg_left dist (sq_nonneg t), h, show 0 ≤ t^3 by positivity]

lemma scorebound {a b m x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (eq : a+b = m)
    (hy : 0 ≤ y) (hym : y ≤ m) :
    a*x+b*y-x*y ≤ a^2+b^2-a*b + m*(|x-a|+|y-b|) := by
  have mm : 0 ≤ m := by linarith
  have prod (u v : ℝ) (p : 0 ≤ u) (q : u ≤ m) :
      (a-u)*v ≤ m*|v| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have s := prod y (x-a) hy hym
  have h : (b-a)*(y-b) ≤ m*|y-b| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  linarith only [s,h]
end SS
namespace SS
open Finset

noncomputable def score {n : ℕ} (A B : Finset (Fin n)) (a b : ℝ) (S : Finset (Fin n)) : ℝ :=
  a * (S ∩ A).card + b * (S ∩ B).card - ((S ∩ A).card : ℝ) * (S ∩ B).card

lemma swapScore {n : ℕ} (A B : Finset (Fin n)) (a b : ℝ) :
    score A B a b = score B A b a := by
  funext S
  unfold score
  ring

private lemma gain {n : ℕ} {A B S : Finset (Fin n)} (a b : ℝ) {x : Fin n}
    (ha : x ∈ A) (hb : x ∉ B) (hs : x ∉ S) :
    score A B a b (insert x S) - score A B a b S = a - (S ∩ B).card := by
  have hx : x ∉ S ∩ A := fun h => hs (mem_inter.mp h).1
  unfold score
  rw [insert_inter_of_mem ha, insert_inter_of_notMem hb, card_insert_of_notMem hx]
  push_cast
  ring

private lemma monoCard {n : ℕ} {S T : Finset (Fin n)} (st : S ⊆ T) (C : Finset (Fin n)) :
    ((S ∩ C).card : ℝ) ≤ ((T ∩ C).card : ℝ) := by
  have h : S ∩ C ⊆ T ∩ C := fun x hx =>
    mem_inter.mpr ⟨st (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
  exact_mod_cast card_le_card h

theorem sub {n : ℕ} (A B : Finset (Fin n)) (h : B = Aᶜ) (a b : ℝ) :
    is_submodular (score A B a b) := by
  intro S T x st ht
  have hs : x ∉ S := fun hx => ht (st hx)
  by_cases ha : x ∈ A
  · have hb : x ∉ B := by simp [h, ha]
    rw [gain a b ha hb ht, gain a b ha hb hs]
    exact sub_le_sub_left (monoCard st B) a
  have hb : x ∈ B := by simp [h, ha]
  rw [swapScore A B a b, gain b a hb ha ht, gain b a hb ha hs]
  exact sub_le_sub_left (monoCard st A) b

private lemma inPref {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) :
    x ∈ submodular_perm_prefix π k ↔ (π.symm x).val < k := by
  simp only [submodular_perm_prefix, mem_map_equiv, mem_filter, mem_univ, true_and]

private lemma nextPref {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    submodular_perm_prefix π (i.val + 1) = insert (π i) (submodular_perm_prefix π i.val) := by
  ext x
  rw [inPref, mem_insert, inPref]
  have eq : x = π i ↔ (π.symm x).val = i.val := by
    constructor
    · rintro rfl
      simp
    · intro he
      exact (π.apply_symm_apply x).symm.trans (congrArg π (Fin.ext he))
  rw [eq]
  omega

theorem count {n : ℕ} (A B : Finset (Fin n)) (h : B = Aᶜ) (a b : ℝ)
    (π : Equiv.Perm (Fin n)) (k : ℕ) (_hk : k ≤ n) :
    let P := submodular_perm_prefix π k
    let T := submodular_sign_sweep (score A B a b) π
    (((P ∩ B).card : ℝ) < a → (P ∩ A).card ≤ (T ∩ A).card) ∧
      (a ≤ ((P ∩ B).card : ℝ) → (T ∩ A).card ≤ (P ∩ A).card) := by
  intro P T
  have test (x : Fin n) (ha : x ∈ A) :
      x ∈ T ↔ ((submodular_perm_prefix π (π.symm x).val ∩ B).card : ℝ) < a := by
    have hb : x ∉ B := by simp [h, ha]
    have hs : x ∉ submodular_perm_prefix π (π.symm x).val := by
      rw [inPref]
      exact lt_irrefl _
    simp only [T, submodular_sign_sweep, mem_map_equiv, mem_filter, mem_univ, true_and]
    rw [submodular_prefix_marginal, nextPref, Equiv.apply_symm_apply, gain a b ha hb hs, sub_pos]
  have mono {u v : ℕ} (uv : u ≤ v) :
      ((submodular_perm_prefix π u ∩ B).card : ℝ) ≤
        ((submodular_perm_prefix π v ∩ B).card : ℝ) := by
    apply monoCard
    intro x hx
    exact (inPref π v x).mpr (((inPref π u x).mp hx).trans_le uv)
  constructor
  · intro lt
    apply card_le_card
    intro x hx
    obtain ⟨px, ax⟩ := mem_inter.mp hx
    have i := (inPref π k x).mp px
    exact mem_inter.mpr ⟨(test x ax).mpr ((mono i.le).trans_lt lt), ax⟩
  · intro le
    apply card_le_card
    intro x hx
    obtain ⟨tx, ax⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨(inPref π k x).mpr ?_, ax⟩
    by_contra! hi
    exact ((test x ax).mp tx).not_ge (le.trans (mono hi))

end SS
open Finset SS

theorem sign_sweep_cut_deviation {n : ℕ} (A B : Finset (Fin n)) (h : B = Aᶜ)
    (ha : n = 2*A.card) (a b t : ℝ) (t1 : 1 ≤ t) (lo : t ≤ a) (hi : a+t ≤ A.card)
    (size : 4*(A.card:ℝ)^2 ≤ t^3) :
    (∑ π : Equiv.Perm (Fin n),
      |(((submodular_sign_sweep (SS.score A B a b) π ∩ A).card : ℝ) - a)|) ≤
        (Nat.factorial n:ℝ)*(4*t) := by
  have hb : n = 2*B.card := by rw [h, card_compl, Fintype.card_fin]; omega
  let k := ⌊2*(a-t)⌋₊
  let j := ⌊2*(a+t)⌋₊
  have kl : (k:ℝ) ≤ 2*(a-t) := Nat.floor_le (by linarith)
  have ku : 2*(a-t) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have jl : (j:ℝ) ≤ 2*(a+t) := Nat.floor_le (by linarith)
  have ju : 2*(a+t) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have nr : (n:ℝ) = 2*(A.card:ℝ) := by exact_mod_cast ha
  have hk : k ≤ n := by exact_mod_cast (show (k:ℝ) ≤ n by linarith)
  have hj : j ≤ n := by exact_mod_cast (show (j:ℝ) ≤ n by linarith)
  let X (π : Equiv.Perm (Fin n)) := ((submodular_sign_sweep (SS.score A B a b) π ∩ A).card : ℝ)
  let U (i : ℕ) (π : Equiv.Perm (Fin n)) := ((submodular_perm_prefix π i ∩ B).card : ℝ)
  have splitC (i : ℕ) (il : i ≤ n) (π : Equiv.Perm (Fin n)) :
      (i:ℝ) - U i π = (submodular_perm_prefix π i ∩ A).card := by
    have pe : (submodular_perm_prefix π i).card = i := by
      rw [submodular_perm_prefix, card_map, Fin.card_filter_val_lt, min_eq_right il]
    have e : (submodular_perm_prefix π i ∩ Aᶜ) = submodular_perm_prefix π i \ A := by
      ext x
      simp
    unfold U
    rw [h, e, sub_eq_iff_eq_add]
    exact_mod_cast (pe.symm.trans (card_inter_add_card_sdiff _ A).symm)
  have point (π : Equiv.Perm (Fin n)) :
      t^2 * |X π - a| ≤ 3*t^3 + (A.card:ℝ)*((2*U k π-k)^2 + (2*U j π-j)^2) := by
    have xm : X π ≤ (A.card:ℝ) := by
      unfold X
      exact_mod_cast (card_le_card (show submodular_sign_sweep (SS.score A B a b) π ∩ A ⊆ A from inter_subset_right))
    refine single_error t1 (by unfold X; positivity) xm lo hi kl ku jl ju ?_ ?_
    · intro p
      rw [splitC k hk π]
      unfold X
      exact_mod_cast (SS.count A B h a b π k hk).1 p
    · intro p
      rw [splitC j hj π]
      unfold X
      exact_mod_cast (SS.count A B h a b π j hj).2 p
  have tp : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
  change t^2 * (∑ π, |X π - a|) ≤ _
  rw [mul_sum]
  refine (sum_le_sum (fun π _ => point π)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, sum_add_distrib]
  have v := add_le_add (sign_sweep_balanced_prefix_variance B hb k hk)
    (sign_sweep_balanced_prefix_variance B hb j hj)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg A.card))).trans ?_
  rw [nr]
  nlinarith only [mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (α := ℝ) (Nat.factorial n))]
