import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_real_weight_interval_cover

Topic: fair_division   Node: d946beb66449

Provenance: helper lemma. step towards cake_common_query_curve

Let 1 ≤ m, let who, lo, hi describe t interval queries, let v : Fin m → ℝ be a nonnegative weight vector, and let d : Fin m → ℤ with |d l| ≤ 1. If some real z and real a satisfy d l ≤ z + ∑_{g: g < r, who g = i, lo g ≤ l < hi g} a g for every cell l and the v-weighted sum of that function is at most u, then there are integers z and a g with |z| ≤ m and |a g| ≤ m, the same pointwise domination, and v-weighted sum at most u.
-/

open Finset
noncomputable section
namespace CakeCount

variable {J : Type} {m : ℕ}

lemma direction (A : J → Fin m → ℝ) (c : J → ℝ) (hc : ∀ j, 0 ≤ c j)
    (s : Finset J) (hs : ¬ LinearIndepOn ℝ A (s : Set J)) :
    ∃ y : J → ℝ, (∑ j ∈ s, y j • A j) = 0 ∧
      0 ≤ ∑ j ∈ s, c j * y j ∧ ∃ j ∈ s, 0 < y j := by
  classical
  rw [linearIndepOn_finset_iff] at hs
  push Not at hs
  obtain ⟨y,hy,j,hj,hne⟩ := hs
  by_cases good : 0 ≤ ∑ j ∈ s, c j * y j
  · by_cases hp : ∃ j ∈ s, 0 < y j
    · exact ⟨y,hy,good,hp⟩
    push Not at hp
    refine ⟨fun k => -y k,by simp [neg_smul,sum_neg_distrib,hy],?_,j,hj,by
      exact neg_pos.mpr (lt_of_le_of_ne (hp j hj) hne)⟩
    exact sum_nonneg fun k hk => mul_nonneg (hc k) (neg_nonneg.mpr (hp k hk))
  have hp : ∃ k ∈ s, y k < 0 := by
    by_contra! hn
    exact good (sum_nonneg fun k hk => mul_nonneg (hc k) (hn k hk))
  obtain ⟨k,hk,hneg⟩ := hp
  refine ⟨fun l => -y l,by simp [neg_smul,sum_neg_distrib,hy],?_,k,hk,neg_pos.mpr hneg⟩
  simpa only [mul_neg,sum_neg_distrib,neg_nonneg] using (le_of_not_ge good)

-- A step along a dependence removes at least one column.
lemma sparse (A : J → Fin m → ℝ) (c : J → ℝ) (hc : ∀ j, 0 ≤ c j)
    (s : Finset J) (x : J → ℝ) (hx : ∀ j ∈ s, 0 ≤ x j) :
    ∃ (t : Finset J) (z : J → ℝ), LinearIndepOn ℝ A (t : Set J) ∧
      (∀ j ∈ t, 0 ≤ z j) ∧
      (∑ j ∈ t, z j • A j) = (∑ j ∈ s, x j • A j) ∧
      (∑ j ∈ t, c j * z j) ≤ ∑ j ∈ s, c j * x j := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases h : LinearIndepOn ℝ A (s : Set J)
    · exact ⟨s,x,h,hx,rfl,le_rfl⟩
    obtain ⟨y,hy,hcy,j,hj,hp⟩ := direction A c hc s h
    obtain ⟨k,hk,hmin⟩ := (s.filter fun i => 0 < y i).exists_min_image
      (fun i => x i / y i) ⟨j,mem_filter.mpr ⟨hj,hp⟩⟩
    obtain ⟨hks,hkpos⟩ := mem_filter.mp hk
    let a := x k / y k
    have ha : 0 ≤ a := div_nonneg (hx k hks) hkpos.le
    let w (i : J) := x i - a * y i
    have hw (i) (hi : i ∈ s) : 0 ≤ w i := by
      refine sub_nonneg.mpr ?_
      by_cases hp' : 0 < y i
      · exact (le_div_iff₀ hp').mp (hmin i (mem_filter.mpr ⟨hi,hp'⟩))
      exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hp')).trans (hx i hi)
    have hwk : w k = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (x k) hkpos.ne').symm
    have eq : (∑ i ∈ s.erase k, w i • A i) = ∑ i ∈ s, x i • A i := by
      rw [sum_erase_eq_sub hks,hwk,zero_smul,sub_zero]
      simp only [w,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hy,smul_zero,sub_zero]
    have le : (∑ i ∈ s.erase k, c i * w i) ≤ ∑ i ∈ s, c i * x i := by
      rw [sum_erase_eq_sub hks,hwk,mul_zero,sub_zero]
      calc
        _ = (∑ i ∈ s, c i * x i) - a * (∑ i ∈ s, c i * y i) := by
          rw [mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by unfold w; ring
        _ ≤ _ := sub_le_self _ (mul_nonneg ha hcy)
    obtain ⟨t,z,ht,hz,he,hl⟩ := ih (s.erase k) (erase_ssubset hks) w
      (fun i hi => hw i (mem_erase.mp hi).2)
    exact ⟨t,z,ht,hz,he.trans eq,hl.trans le⟩

def pref (m k : ℕ) (l : Fin m) : ℝ := if l.val < k then 1 else 0

def delta (P : (Fin m → ℝ) → ℤ) (l : Fin m) : ℤ :=
  P (pref m (l.val+1)) - P (pref m l.val)

def test (P : (Fin m → ℝ) → ℤ) (X : Fin m → ℝ) : ℝ :=
  ∑ l, (delta P l : ℝ) * X l

lemma test_sub (P : (Fin m → ℝ) → ℤ) (X Y : Fin m → ℝ) :
    test P (X-Y) = test P X - test P Y := by
  simp [test,mul_sub,sum_sub_distrib]

lemma test_pref (P : (Fin m → ℝ) → ℤ) (k : ℕ) :
    test P (pref m k) = (P (pref m k) : ℝ) - P (pref m 0) := by
  induction k with
  | zero => simp [test,pref]
  | succ k ih =>
    by_cases h : k < m
    · let i : Fin m := ⟨k,h⟩
      have step (l : Fin m) :
          pref m (k+1) l = pref m k l + (if l = i then 1 else 0) := by
        unfold pref
        have hi : i.val = k := rfl
        split_ifs <;> (norm_num <;> omega)
      have hi : test P (pref m (k+1)) = test P (pref m k) + delta P i := by
        unfold test
        simp_rw [step,mul_add]
        rw [sum_add_distrib]
        simp
      rw [hi,ih]
      simp only [delta,i,Int.cast_sub]
      ring
    have he : pref m (k+1) = pref m k := by
      funext l
      simp [pref,show l.val < k+1 by omega,show l.val < k by omega]
    rw [he]
    exact ih

lemma test_combo (P : (Fin m → ℝ) → ℤ) (A : J → Fin m → ℝ) (t : Finset J)
    (z : J → ℝ) : test P (∑ j ∈ t, z j • A j) = ∑ j ∈ t, z j * test P (A j) := by
  unfold test
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => mul_left_comm _ _ _

lemma test_bound (P : (Fin m → ℝ) → ℤ) (hp : ∀ X, P X = 0 ∨ P X = 1)
    (d : Fin m → ℤ) (hd : ∀ l, |d l| ≤ 1) :
    ∃ b : ℤ, |b| ≤ (m : ℤ) ∧ test P (fun l => (d l : ℝ)) = (b : ℝ) := by
  refine ⟨∑ l, delta P l * d l,?_,by simp [test]⟩
  calc
    _ ≤ ∑ l, |delta P l * d l| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin m, (1 : ℤ) := by
      refine sum_le_sum fun l _ => ?_
      have h : |delta P l| ≤ 1 := by
        unfold delta
        rw [abs_le]
        have h1 := hp (pref m (l.val+1))
        have h2 := hp (pref m l.val)
        omega
      rw [abs_mul]
      exact (mul_le_mul h (hd l) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

-- Test an interval by a binary function of the two endpoint prefixes modulo
-- the span of the other columns. This isolates a single coefficient.
lemma isolate (A : J → Fin m → ℝ) (ha : ∀ j, ∃ a b, A j = pref m a - pref m b)
    (t : Finset J) (ht : LinearIndepOn ℝ A (t : Set J))
    (d : Fin m → ℤ) (hd : ∀ l, |d l| ≤ 1)
    (z : J → ℝ) (hz : (∑ j ∈ t, z j • A j) = fun l => (d l : ℝ))
    (j) (hj : j ∈ t) : ∃ b : ℤ, |b| ≤ (m : ℤ) ∧ z j = (b : ℝ) := by
  classical
  obtain ⟨a,b,hjcol⟩ := ha j
  let U := Submodule.span ℝ (A '' ((t : Set J) \ {j}))
  let P (X : Fin m → ℝ) : ℤ := if X - pref m b ∈ U then 0 else 1
  have he : test P (A j) = 1 := by
    have h : pref m a - pref m b ∉ U := hjcol ▸ ht.notMem_span hj
    rw [hjcol,test_sub,test_pref,test_pref]
    simp [P,h]
  have ho (i) (hi : i ∈ t) (hne : i ≠ j) : test P (A i) = 0 := by
    obtain ⟨r,s,hcol⟩ := ha i
    have hr : pref m r - pref m s ∈ U := by
      rw [← hcol]
      exact Submodule.subset_span ⟨i,⟨hi,hne⟩,rfl⟩
    have eq : pref m r - pref m b ∈ U ↔ pref m s - pref m b ∈ U := by
      constructor
      · intro h
        have h' := U.sub_mem h hr
        convert h' using 1
        abel
      intro h
      simpa using U.add_mem hr h
    have hP : P (pref m r) = P (pref m s) := by simp [P,eq]
    rw [hcol,test_sub,test_pref,test_pref,hP,sub_self]
  have hz' := congrArg (test P) hz
  rw [test_combo,sum_eq_single_of_mem j hj (fun i hi hne => by rw [ho i hi hne,mul_zero]),
    he,mul_one] at hz'
  obtain ⟨w,hw,hcast⟩ := test_bound P (by intro X; unfold P; split <;> simp) d hd
  exact ⟨w,hw,hz'.trans hcast⟩

lemma integer_combination [Fintype J] (A : J → Fin m → ℝ)
    (ha : ∀ j, ∃ a b, A j = pref m a - pref m b)
    (c : J → ℝ) (hc : ∀ j, 0 ≤ c j)
    (d : Fin m → ℤ) (hd : ∀ l, |d l| ≤ 1)
    (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (he : (∑ j, x j • A j) = fun l => (d l : ℝ)) :
    ∃ Z : J → ℤ, (∀ j, 0 ≤ Z j ∧ Z j ≤ (m : ℤ)) ∧
      (∑ j, (Z j : ℝ) • A j) = (fun l => (d l : ℝ)) ∧
      (∑ j, c j * (Z j : ℝ)) ≤ ∑ j, c j * x j := by
  classical
  obtain ⟨t,z,ht,hz,heq,hle⟩ := sparse A c hc univ x (fun j _ => hx j)
  have h (j : J) : ∃ b : ℤ, (0 ≤ b ∧ b ≤ (m : ℤ)) ∧
      (b : ℝ) = if j ∈ t then z j else 0 := by
    by_cases hj : j ∈ t
    · obtain ⟨b,hb,hcast⟩ := isolate A ha t ht d hd z (heq.trans he) j hj
      have hn : 0 ≤ (b : ℝ) := hcast ▸ hz j hj
      refine ⟨b,⟨by exact_mod_cast hn,(abs_le.mp hb).2⟩,?_⟩
      rw [if_pos hj,hcast]
    exact ⟨0,⟨le_rfl,by simp⟩,by simp [hj]⟩
  choose Z hZ hz' using h
  refine ⟨Z,hZ,?_,?_⟩
  · simp only [hz',ite_smul,zero_smul,← sum_filter,filter_mem_eq_inter,univ_inter]
    exact heq.trans he
  simp only [hz',mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  exact hle

abbrev Ix (t m : ℕ) := (Option (Fin t) ⊕ Option (Fin t)) ⊕ Fin m
variable {t : ℕ}

def matrix (B : Option (Fin t) → Fin m → ℝ) : Ix t m → Fin m → ℝ :=
  Sum.elim (Sum.elim B (fun j => -B j)) (fun l => pref m l.val - pref m (l.val+1))

lemma matrix_pref (B : Option (Fin t) → Fin m → ℝ)
    (hB : ∀ j, ∃ a b, B j = pref m a - pref m b) :
    ∀ j, ∃ a b, matrix B j = pref m a - pref m b := by
  rintro ((j|j)|l)
  · exact hB j
  · obtain ⟨a,b,h⟩ := hB j
    refine ⟨b,a,?_⟩
    change -B j = _
    rw [h,neg_sub]
  exact ⟨l.val,l.val+1,rfl⟩

def coeff (y : Ix t m → ℝ) (j : Option (Fin t)) : ℝ :=
  y (.inl (.inl j)) - y (.inl (.inr j))

lemma matrix_apply (B : Option (Fin t) → Fin m → ℝ) (y : Ix t m → ℝ) (l : Fin m) :
    (∑ j, y j • matrix B j) l =
      (∑ j, coeff y j * B j l) - y (.inr l) := by
  have neg (k : Fin m) : (pref m k.val - pref m (k.val+1)) l =
      if k = l then (-1:ℝ) else 0 := by
    simp only [Pi.sub_apply,pref]
    split_ifs <;> (norm_num <;> omega)
  rw [Finset.sum_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [matrix,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,neg,
    coeff,sub_mul,sum_sub_distrib,mul_neg,sum_neg_distrib]
  simp [mul_ite,sub_eq_add_neg]

def costs (v : Fin m → ℝ) : Ix t m → ℝ := Sum.elim (fun _ => 0) v

lemma costs_eq (v : Fin m → ℝ) (y : Ix t m → ℝ) :
    (∑ j, costs v j * y j) = ∑ l, v l * y (.inr l) := by
  simp [Fintype.sum_sum_type,costs]

end CakeCount
end

open CakeCount
set_option maxHeartbeats 900000 in

/-- Total-unimodularity integralization of an interval cover against real nonnegative weights. -/
theorem cake_real_weight_interval_cover {n m t : ℕ} (hm : 1 ≤ m)
    (who : Fin t → Fin n) (lo hi : Fin t → ℕ) (v : Fin m → ℝ) (hv : ∀ l, 0 ≤ v l)
    (i : Fin n) (r : ℕ) (d : Fin m → ℤ) (u : ℝ)
    (hd : ∀ l : Fin m, |d l| ≤ (1 : ℤ))
    (h : ∃ z : ℝ, ∃ a : Fin t → ℝ,
      (∀ l : Fin m, (d l : ℝ) ≤ z + ∑ g : Fin t,
        if (g : ℕ) < r ∧ who g = i ∧ lo g ≤ l.val ∧ l.val < hi g then a g else 0) ∧
      (∑ l : Fin m, v l * (z + ∑ g : Fin t,
        if (g : ℕ) < r ∧ who g = i ∧ lo g ≤ l.val ∧ l.val < hi g then a g else 0)) ≤ u) :
    ∃ (z : ℤ) (a : Fin t → ℤ), |z| ≤ (m : ℤ) ∧ (∀ g, |a g| ≤ (m : ℤ)) ∧
      (∀ l : Fin m, d l ≤ z + ∑ g : Fin t,
        if (g : ℕ) < r ∧ who g = i ∧ lo g ≤ l.val ∧ l.val < hi g then a g else 0) ∧
      (∑ l : Fin m, v l * ((z : ℝ) + ∑ g : Fin t,
        if (g : ℕ) < r ∧ who g = i ∧ lo g ≤ l.val ∧ l.val < hi g then (a g : ℝ) else 0)) ≤ u := by
  classical
  obtain ⟨z,a,hdom,hcost⟩ := h
  let B : Option (Fin t) → Fin m → ℝ := fun j => match j with
    | none => fun _ => 1
    | some g => fun l =>
      if g.val < r ∧ who g = i ∧ lo g ≤ l.val ∧ l.val < hi g then 1 else 0
  have hB (j : Option (Fin t)) : ∃ x y, B j = pref m x - pref m y := by
    cases j with
    | none =>
      refine ⟨m,0,?_⟩
      funext l
      simp [B,pref,l.isLt]
    | some g =>
      by_cases h : g.val < r ∧ who g = i
      · refine ⟨max (lo g) (hi g),lo g,?_⟩
        funext l
        simp only [B,h.1,h.2,true_and,Pi.sub_apply,pref]
        split_ifs <;> (norm_num <;> omega)
      refine ⟨0,0,?_⟩
      funext l
      have hz : ¬(g.val < r ∧ who g = i ∧ lo g ≤ l.val ∧ l.val < hi g) :=
        fun k => h ⟨k.1,k.2.1⟩
      simp [B,hz]
  have row (u : Option (Fin t) → ℝ) (l : Fin m) :
      (∑ j, u j * B j l) = u none + ∑ g : Fin t,
        if g.val < r ∧ who g = i ∧ lo g ≤ l.val ∧ l.val < hi g then u (some g) else 0 := by
    simp [Fintype.sum_option,B,mul_ite]
  let U : Option (Fin t) → ℝ := fun j => j.elim z a
  let slack (l : Fin m) := (∑ j, U j * B j l) - (d l : ℝ)
  let X : Ix t m → ℝ :=
    Sum.elim (Sum.elim (fun j => max (U j) 0) (fun j => max (-(U j)) 0)) slack
  have hx : ∀ j, 0 ≤ X j := by
    rintro ((j|j)|l)
    · exact le_max_right _ _
    · exact le_max_right _ _
    change 0 ≤ slack l
    unfold slack
    rw [row]
    exact sub_nonneg.mpr (hdom l)
  have hu : coeff X = U := by
    funext j
    change max (U j) 0 - max (-(U j)) 0 = U j
    rcases le_total 0 (U j) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  have eq : (∑ j, X j • matrix B j) = fun l => (d l : ℝ) := by
    funext l
    rw [matrix_apply,hu]
    exact sub_sub_cancel _ _
  have cost (j : Ix t m) : 0 ≤ costs v j := by
    cases j with
    | inl => exact le_rfl
    | inr l => exact hv l
  obtain ⟨Z,hZ,he,hc⟩ := integer_combination (matrix B) (matrix_pref B hB)
    (costs v) cost d hd X hx eq
  let R (j : Option (Fin t)) : ℤ := Z (.inl (.inl j)) - Z (.inl (.inr j))
  have bound (j) : |R j| ≤ (m : ℤ) := by
    have h1 := hZ (.inl (.inl j))
    have h2 := hZ (.inl (.inr j))
    unfold R
    rw [abs_le]
    omega
  have cast : coeff (fun k => (Z k : ℝ)) = (fun j => (R j : ℝ)) := by
    funext j
    simp [R,coeff]
  have val (l : Fin m) :
      (∑ j, (R j : ℝ) * B j l) = (d l : ℝ) + (Z (.inr l) : ℝ) := by
    have hz := congrFun he l
    rw [matrix_apply,cast] at hz
    exact sub_eq_iff_eq_add.mp hz
  refine ⟨R none,fun g => R (some g),bound _,fun g => bound _,?_,?_⟩
  · intro l
    have hn : (0:ℝ) ≤ (Z (.inr l) : ℝ) := by exact_mod_cast (hZ (.inr l)).1
    have hle := le_trans (le_add_of_nonneg_right hn) (val l).ge
    rw [row] at hle
    exact_mod_cast hle
  rw [costs_eq,costs_eq] at hc
  have hc' : (∑ l, v l * ((d l : ℝ) + (Z (.inr l) : ℝ))) ≤
      ∑ l, v l * ((d l : ℝ) + slack l) := by
    simp only [mul_add,sum_add_distrib]
    exact add_le_add le_rfl hc
  refine le_trans (le_trans (le_of_eq ?_) hc') ?_
  · refine sum_congr rfl fun l _ => ?_
    rw [← val,row]
  refine le_trans (le_of_eq ?_) hcost
  refine sum_congr rfl fun l _ => ?_
  unfold slack
  rw [row]
  simp only [U,Option.elim_none,Option.elim_some]
  ring
