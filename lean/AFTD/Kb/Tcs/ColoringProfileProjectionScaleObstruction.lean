import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionLocal
import AFTD.Kb.Tcs.ColoringProfileProjectionProductCut
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences
import AFTD.Kb.Tcs.ColoringProfileProjectionMatching

/-!
# coloring_profile_projection_scale_obstruction

Topic: information   Node: 8cf5dc79b42a

Provenance: helper lemma. OP-4256, IN-3559. Toward coloring_profile_nested_shared_optimum and the nominal part of the pooled step. Uses the matching minors and transposition tests from IN-3473. See state/campaigns/color3559/Scale.md. Motivation from arXiv:2612.27023 IV.13 and arXiv:2612.29650 Theorem 11.

In dimension m at least two suppose the signed matching system q,V satisfies ColoringPivot.Test for two contacts y,u with nonnegative multipliers a,b and V on the full set zero. Suppose the upper product is at most twice the lower product and each coordinate increment is at most the difference of the two products. At every index require 1 minus the total weight through that index strictly above the lower factor minus the lower product, and either the nonsingleton incidence at most the lower product or the monomer strictly above the upper factor. Then the total weight of nonsingleton supports times the matching minor remaining after their deletion is strictly less than the sum over indices of their monomers times the corresponding single-deletion minors, minus m minus one copies of the weighted sum of the two products.
-/

namespace ColoringScale
noncomputable section
open Finset ColoringDiff ColoringKernel ColoringRatio ColoringPivot
variable {m : ℕ} {q V : SetFn m} {S A : Finset (Fin m)} {i j : Fin m}
  {a b z : ℝ} {y u : Fin m → ℝ}

def loss (q V : SetFn m) (S : Finset (Fin m)) (A : Finset (Fin m)) :=
  if A ⊆ S ∧ 2 ≤ A.card then q A * V (S \ A) else 0

def total (q V : SetFn m) (S : Finset (Fin m)) := ∑ A, loss q V S A

lemma loss_nn (r : Regular q V) (S A : Finset (Fin m)) : 0 ≤ loss q V S A := by
  unfold loss
  split
  next h =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
    have nd : A ≠ {i} := by rintro rfl; simp at h
    exact mul_nonneg (r.nonneg A i hi nd)
      (r.pos _ (missing fun m => (mem_sdiff.mp m).2 hi)).le
  exact le_rfl

lemma loss_sum (r : Regular q V) (hi : i ∈ S) :
    ∑ A : Finset (Fin m), (if i ∈ A then loss q V S A else 0) =
      V {i} * V (S.erase i) - V S := by
  have e : (∑ A ∈ S.powerset, if i ∈ A then q A * V (S \ A) else 0) =
      q {i} * V (S.erase i) + ∑ A : Finset (Fin m), (if i ∈ A then loss q V S A else 0) := by
    rw [← sum_subset (subset_univ S.powerset)
      (f := fun A => if i ∈ A then loss q V S A else 0) (by
        intro A _ ha
        simp [loss, show ¬ A ⊆ S from fun x => ha (mem_powerset.mpr x)])]
    rw [← sum_erase_add _ _ (mem_powerset.mpr (singleton_subset_iff.mpr hi)),
        ← sum_erase_add S.powerset (fun A => if i ∈ A then loss q V S A else 0)
          (mem_powerset.mpr (singleton_subset_iff.mpr hi))]
    simp only [mem_singleton, if_true, sdiff_singleton_eq_erase]
    rw [show loss q V S {i} = 0 by simp [loss],add_zero,add_comm]
    congr 1
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨hne,hsub⟩ := mem_erase.mp hA
    split
    next ha =>
      have c := card_lt_card (show ({i} : Finset (Fin m)) ⊂ A from
        ⟨singleton_subset_iff.mpr ha, fun sub => hne (Subset.antisymm sub (singleton_subset_iff.mpr ha))⟩)
      rw [card_singleton] at c
      unfold loss
      rw [if_pos (show A ⊆ S ∧ 2 ≤ A.card from ⟨mem_powerset.mp hsub, c⟩)]
    rfl
  have d := r.rule.2 S i hi
  rw [mono1 r i]
  linarith only [e,d]

lemma twice_count (r : Regular q V) (S : Finset (Fin m)) :
    2 * total q V S ≤ ∑ j ∈ S, (V {j} * V (S.erase j) - V S) := by
  calc
    _ ≤ ∑ A : Finset (Fin m), ∑ j ∈ S, if j ∈ A then loss q V S A else 0 := by
      rw [total,mul_sum]
      refine sum_le_sum fun A _ => ?_
      by_cases h : A ⊆ S ∧ 2 ≤ A.card
      · rw [← sum_filter,show S.filter (· ∈ A) = A by
              ext x; simp only [mem_filter]; exact and_iff_right_of_imp fun hx => h.1 hx,
            sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.2) (loss_nn r _ _)
      simp [loss,h]
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun j hj => loss_sum r hj

lemma outside (r : Regular q V) (i : Fin m) :
    total q V univ - (V {i} * V (univ.erase i) - V univ) ≤
      V {i} * total q V (univ.erase i) := by
  rw [← loss_sum r (mem_univ i), total, total, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun A _ => ?_
  by_cases hi : i ∈ A
  · rw [if_pos hi,sub_self]
    have p : ¬ A ⊆ univ.erase i := fun h => notMem_erase i univ (h hi)
    simp [loss,p]
  rw [if_neg hi,sub_zero]
  have ss : A ⊆ univ.erase i := fun x hx => mem_erase.mpr ⟨ne_of_mem_of_not_mem hx hi,mem_univ _⟩
  by_cases ha : 2 ≤ A.card
  · rw [loss,loss,if_pos ⟨subset_univ A,ha⟩,if_pos ⟨ss,ha⟩,mul_left_comm]
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < A.card by omega)
    have nj : A ≠ {j} := by rintro rfl; simp at ha
    apply mul_le_mul_of_nonneg_left _ (r.nonneg _ j hj nj)
    have h := first_ratio r (S := {i}) (T := univ \ A)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ i,hi⟩))
      (missing fun m => (mem_sdiff.mp m).2 hj) (mem_singleton_self i)
    have e : (univ \ A).erase i = univ.erase i \ A := by ext x; simp
    simpa only [e,erase_singleton,r.rule.1,mul_one] using h
  simp [loss,ha]

lemma factor_at (f : Fin m → ℝ) (hi : i ∈ S) :
    prodY f S = f i * prodY f (S.erase i) := by
  rw [← prod_ins (notMem_erase i S),insert_erase hi]

lemma spread (r : Test q V a b z y u) (h : prodY u univ ≤ 2 * prodY y univ)
    (hm : 2 ≤ m) :
    ((m:ℝ)-1) * mix a b y u univ < ∑ i, y i * V (univ.erase i) := by
  have grow (A : Finset (Fin m)) :
      (∑ i ∈ A, (u i-y i) * prodY y (A.erase i)) ≤ prodY u A - prodY y A := by
    induction A using Finset.induction_on with
    | empty => simp [prodY]
    | @insert i A hi ih =>
      rw [sum_insert hi,erase_insert hi,prod_ins hi,prod_ins hi]
      have id : (∑ j ∈ A, (u j-y j) * prodY y ((insert i A).erase j)) =
          y i * ∑ j ∈ A, (u j-y j) * prodY y (A.erase j) := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,
          prod_ins (notMem_mono (erase_subset ..) hi)]
        ring
      rw [id]
      have le : prodY y A ≤ prodY u A := prod_le_prod (fun j _ => (r.lo.pos.trans_le (r.lo.low j)).le)
        (fun j _ => r.asc j)
      linarith only [mul_nonneg (sub_nonneg.mpr (r.asc i)) (sub_nonneg.mpr le),
        mul_le_mul_of_nonneg_left ih (r.lo.pos.trans_le (r.lo.low i)).le]
  have h1 : (∑ i, (u i-y i) * prodY y (univ.erase i)) ≤ prodY y univ := by
    linarith only [h,grow univ]
  have ss : (∑ i, (u i-y i) * prodY u (univ.erase i)) < prodY u univ := by
    by_cases eq : u = y
    · subst u
      simpa using prod_pos r.lo univ
    have ex : ∃ i, y i < u i := by
      by_contra! hh
      exact eq (funext fun i => le_antisymm (hh i) (r.asc i))
    obtain ⟨i,hi⟩ := ex
    have le (l : Fin m) : (u l-y l)*prodY u (univ.erase l)*prodY y univ ≤
        (u l-y l)*prodY y (univ.erase l)*prodY u univ := by
      rw [factor_at y (mem_univ l),factor_at u (mem_univ l)]
      linarith only [mul_nonneg (sq_nonneg (u l-y l))
        (mul_nonneg (prod_nn r.hi (univ.erase l)) (prod_nn r.lo (univ.erase l)))]
    apply lt_of_mul_lt_mul_right _ (prod_nn r.lo univ)
    rw [sum_mul]
    refine lt_of_lt_of_le (sum_lt_sum (g := fun l => (u l-y l)*prodY y (univ.erase l)*prodY u univ)
        (fun l _ => le l) ?_) ?_
    · exact ⟨i,mem_univ _,by
        rw [factor_at y (mem_univ i),factor_at u (mem_univ i)]
        linarith only [mul_pos (sq_pos_of_pos (sub_pos.mpr hi))
          (mul_pos (prod_pos r.hi (univ.erase i)) (prod_pos r.lo (univ.erase i)))]⟩
    rw [← sum_mul,mul_comm (prodY u univ)]
    exact mul_le_mul_of_nonneg_right h1 (prod_nn r.hi _)
  have id (i : Fin m) : y i * V (univ.erase i) = mix a b y u univ -
      b * ((u i-y i) * prodY u (univ.erase i)) := by
    rw [r.grad,mix,mix,factor_at y (mem_univ i),factor_at u (mem_univ i)]
    ring
  simp_rw [id]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  by_cases hb : b = 0
  · let i : Fin m := ⟨0,by omega⟩
    have pa : 0 < a := by
      have v := r.reg.pos _ (missing (notMem_erase i univ))
      rw [r.grad,mix,hb,zero_mul,add_zero] at v
      exact pos_of_mul_pos_left v (prod_nn r.lo _)
    unfold mix
    rw [hb,zero_mul,zero_mul]
    linarith only [mul_pos pa (prod_pos r.lo univ)]
  unfold mix
  linarith only [mul_lt_mul_of_pos_left ss (lt_of_le_of_ne r.pb (Ne.symm hb)),
    mul_nonneg r.pa (prod_nn r.lo univ)]

lemma pair_gain (r : Test q V a b z y u) (dj : u j < V {j}) (ji : j ≠ i) :
    y i * (V {j} * V ((univ.erase i).erase j) - V (univ.erase i)) ≤
      V {j} * V (univ.erase j) - mix a b y u univ := by
  have yp := r.lo.pos.trans_le (r.lo.low i)
  have p := (r.hi.pos.trans_le (r.hi.low j)).trans dj
  have d := mul_le_mul_of_nonneg_left (r.second i j ji) (mul_pos yp p).le
  have g := mul_nonneg (mul_nonneg r.pb (prod_nn r.hi ((univ.erase i).erase j)))
    (mul_nonneg (sub_nonneg.mpr (r.asc i)) (sub_nonneg.mpr dj.le))
  rw [r.grad i,r.grad j]
  have hj : j ∈ (univ : Finset (Fin m)).erase i := mem_erase.mpr ⟨ji,mem_univ _⟩
  have hi : i ∈ (univ : Finset (Fin m)).erase j := mem_erase.mpr ⟨ji.symm,mem_univ _⟩
  unfold mix at d ⊢
  rw [factor_at y (mem_univ i),factor_at u (mem_univ i),
    factor_at y hj,factor_at u hj,factor_at y hi,factor_at u hi, show (univ.erase j).erase i = (univ.erase i).erase j from erase_right_comm]
  linarith only [d,g]

lemma gain_pos (r : Test q V a b z y u) (dj : u j < V {j}) :
    0 < V {j} * V (univ.erase j) - mix a b y u univ := by
  have e : mix a b y u univ ≤ u j * V (univ.erase j) := by
    rw [r.grad,mix,mix,factor_at y (mem_univ j),factor_at u (mem_univ j)]
    linarith only [mul_nonneg (sub_nonneg.mpr (r.asc j))
      (mul_nonneg r.pa (prod_nn r.lo (univ.erase j)))]
  exact sub_pos.mpr (e.trans_lt (mul_lt_mul_of_pos_right dj
    (r.reg.pos _ (missing (notMem_erase j univ)))))

lemma large (r : Test q V a b z y u) (hm : 2 ≤ m)
    (high : ∀ j, u j < V {j}) (zero : V univ = 0)
    (euler : (∑ j, V {j} * V (univ.erase j)) - ((m:ℝ)-1) * mix a b y u univ ≤
        total q V univ) (i : Fin m) : 2 * y i ≤ V {i} := by
  let f := fun j => V {j} * V (univ.erase j) - mix a b y u univ
  let S : Finset (Fin m) := univ.erase i
  have p : 0 < ∑ j ∈ S, f j := by
    apply sum_pos (fun j _ => gain_pos r (high j))
    apply card_pos.mp
    simp [S,card_erase_of_mem]
    omega
  have h : 2 * y i * total q V S ≤ ∑ j ∈ S, f j := by
    rw [mul_comm (2:ℝ),mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (twice_count r.reg S)
      (r.lo.pos.trans_le (r.lo.low i)).le) ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj => pair_gain r (high j) (mem_erase.mp hj).1
  have g : (∑ j ∈ S, f j) ≤ V {i} * total q V S := by
    have l := outside r.reg i
    have eq := sum_erase_add univ f (mem_univ i)
    change (∑ j ∈ S, f j) + f i = ∑ j, f j at eq
    have g : (∑ j, f j) = (∑ j, V {j} * V (univ.erase j)) - (m:ℝ)*mix a b y u univ := by
      simp only [f,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [g] at eq
    rw [zero,sub_zero] at l
    apply le_trans _ l
    unfold f at *
    linarith only [euler,eq]
  exact le_of_mul_le_mul_right (h.trans g) (pos_of_mul_pos_right (p.trans_le g)
    ((r.hi.pos.trans_le (r.hi.low i)).trans (high i)).le)


lemma enough (r : Test q V a b z y u) (zero : V univ = 0) (i : Fin m)
    (slack : y i - prodY y univ < 1 - through q i)
    (grid : through q i - q {i} ≤ prodY y univ ∨ u i < V {i})
    (gap : u i - y i ≤ prodY u univ - prodY y univ) : u i < V {i} := by
  rcases grid with low | ok
  · exfalso
    let k := a+b
    have bd (T : Finset (Fin m)) (pt : T ⊂ univ) : V T ≤ k := by
      refine (below_mix r pt).trans ?_
      exact add_le_add (mul_le_of_le_one_right r.pa (ColoringPivot.prod_le r.lo _))
        (mul_le_of_le_one_right r.pb (ColoringPivot.prod_le r.hi _))
    have e : (∑ U, if i ∈ U then loss q V univ U else 0) ≤ (through q i - q {i}) * k := by
      have single : (∑ U : Finset (Fin m), if U = {i} then q U else 0) = q {i} := by simp
      rw [through,← single,← sum_sub_distrib,sum_mul]
      refine sum_le_sum fun U _ => ?_
      by_cases ui : i ∈ U
      · by_cases ne : U = {i}
        · subst U; simp [loss]
        have card := card_lt_card (show ({i} : Finset (Fin m)) ⊂ U from
          ⟨singleton_subset_iff.mpr ui,fun h => ne (Subset.antisymm h (singleton_subset_iff.mpr ui))⟩)
        rw [card_singleton] at card
        rw [if_pos ui,if_pos ui,if_neg ne,sub_zero,loss,if_pos ⟨subset_univ _,card⟩]
        exact mul_le_mul_of_nonneg_left (bd _ (missing fun g => (mem_sdiff.mp g).2 ui))
          (r.reg.nonneg _ _ ui ne)
      have ne : U ≠ {i} := by rintro rfl; simp at ui
      simp [ui,ne]
    rw [loss_sum r.reg (mem_univ i),zero,sub_zero] at e
    have le := bd _ (missing (notMem_erase i univ))
    have ps := r.reg.pos _ (missing (notMem_erase i univ))
    have mon : k * prodY y univ ≤ y i * V (univ.erase i) := by
      have lg := mul_le_of_le_one_right (sub_nonneg.mpr (r.asc i))
        (ColoringPivot.prod_le r.hi (univ.erase i))
      have h : prodY y univ ≤ y i * prodY u (univ.erase i) := by
        rw [factor_at u (mem_univ i)] at gap
        linarith only [lg,gap]
      rw [r.grad,mix]
      unfold k
      linarith only [mul_le_mul_of_nonneg_left h r.pb,
        congrArg (fun t => a * t) (factor_at y (mem_univ i))]
    have gt := mul_lt_mul_of_pos_right slack ps
    rw [mono1 r.reg i] at e
    linarith only [e,mon,gt,mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr le)]
  exact ok

end
end ColoringScale

open Finset ColoringDiff ColoringKernel ColoringRatio ColoringPivot in
theorem coloring_profile_projection_scale_obstruction {m : ℕ} {q V : SetFn m}
    {a b z : ℝ} {y u : Fin m → ℝ} (hm : 2 ≤ m)
    (r : Test q V a b z y u) (zero : V univ = 0)
    (small : prodY u univ ≤ 2 * prodY y univ)
    (gap : ∀ i, u i - y i ≤ prodY u univ - prodY y univ)
    (slack : ∀ i, y i - prodY y univ < 1 - through q i)
    (grid : ∀ i, through q i - q {i} ≤ prodY y univ ∨ u i < V {i}) :
    (∑ A : Finset (Fin m), if 2 ≤ A.card then q A * V (univ \ A) else 0) < (∑ i, V {i} * V (univ.erase i)) - ((m:ℝ)-1) * mix a b y u univ := by
  have hu : ColoringScale.total q V univ = (∑ A : Finset (Fin m), if 2 ≤ A.card then q A * V (univ \ A) else 0) := by simp [ColoringScale.total, ColoringScale.loss]
  rw [← hu]
  by_contra! e
  have high (i : Fin m) := ColoringScale.enough r zero i (slack i) (grid i) (gap i)
  have g : 2 * (∑ i, y i * V (univ.erase i)) ≤ ∑ i, V {i} * V (univ.erase i) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ColoringScale.large r hm high zero e i)
        (r.reg.pos _ (missing (notMem_erase i univ))).le
  have h := ColoringScale.twice_count r.reg univ
  simp only [zero,sub_zero] at h
  linarith only [ColoringScale.spread r small hm,h,g,e]
