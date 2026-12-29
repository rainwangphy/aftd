import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionProjectedGradient
import AFTD.Kb.Tcs.MatchingRetentionLogCubic
import AFTD.Kb.Tcs.BooleanAnalysisChiS
import AFTD.Kb.Tcs.BooleanAnalysisInnerProduct
import AFTD.Kb.Tcs.BooleanAnalysisFlipBit
import AFTD.Kb.Tcs.BooleanAnalysisUniformWeight
import AFTD.Kb.Tcs.KKLLowDegreePart
import AFTD.Kb.Tcs.BooleanAnalysisBoolCube
import AFTD.Kb.Tcs.BooleanAnalysisExpect
import AFTD.Kb.Tcs.BooleanAnalysisBooleanFunc
import AFTD.Kb.Tcs.BooleanAnalysisFourierCoeff
import AFTD.Kb.Tcs.BooleanAnalysisParseval
import AFTD.Kb.Tcs.KKLFourierCoeffLowDegreePart

/-!
# matching_retention_filtered_variance

Topic: combinatorics   Node: 10920201ee7b

Provenance: helper lemma. IN-3377, OP-4566. Multi-site variance argument toward arXiv:1801.05471 Conjecture 3. Compare arXiv:2603.18948 Theorem 1.2.

Let f take values in [0,q] on the n-dimensional cube. Suppose subtracting the indicator of i in B(x) from f(x) gives a function independent of bit i. If k=1 or each i lies in B(x) with probability at most 1/(k²9ᵏ), then k times the variance of f is at most twice the expected minimum of |B(x)| and kq√n.
-/

namespace Retain.Reserve.Multi
open BooleanAnalysis Finset
variable {n : ℕ}

noncomputable def portion (A : Finset (Fin n)) (i : Fin n) (w : ℝ) :=
  if i ∈ A then w / A.card else 0

lemma portion_step {A U : Finset (Fin n)} (h : A ⊆ U) (i : Fin n) (w : ℝ) :
    (U.card : ℝ) * portion A i w =
      (∑ j ∈ U, portion (A.erase j) i w) +
        if A = {i} then w else 0 := by
  by_cases hi : i ∈ A
  · have gone : (∑ j ∈ U \ A, portion (A.erase j) i w) =
        ((U.card : ℝ) - A.card) * portion A i w := by
      have a : ∀ j ∈ U \ A, portion (A.erase j) i w = portion A i w :=
        fun j hj => by rw [erase_eq_of_notMem (mem_sdiff.mp hj).2]
      rw [sum_congr rfl a, sum_const,nsmul_eq_mul,card_sdiff_of_subset h,
        Nat.cast_sub (card_le_card h)]
    rw [← sum_sdiff h,gone]
    suffices he : (A.card : ℝ) * portion A i w =
        (∑ j ∈ A, portion (A.erase j) i w) + if A = {i} then w else 0 by
      linarith
    have ha : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
    rw [show (A.card : ℝ) * portion A i w = w from by
      unfold portion; rw [if_pos hi,mul_div_cancel₀ _ ha.ne']]
    by_cases eq : A = {i}
    · subst A
      simp [portion]
    · rw [if_neg eq, add_zero, ← add_sum_erase _ _ hi,
        show portion (A.erase i) i w = 0 from by simp [portion],zero_add]
      have hn : (A.erase i).Nonempty := by
        by_contra hh
        have hx : A.erase i = ∅ := not_nonempty_iff_eq_empty.mp hh
        apply eq
        simpa only [hx,insert_empty_eq] using (insert_erase hi).symm
      have a : ∀ j ∈ A.erase i, portion (A.erase j) i w = w / (A.erase i).card := by
        intro j hj
        obtain ⟨ne, mem⟩ := mem_erase.mp hj
        rw [portion,if_pos (mem_erase.mpr ⟨Ne.symm ne,hi⟩),card_erase_of_mem mem,card_erase_of_mem hi]
      rw [sum_congr rfl a,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_pos.mpr (card_pos.mpr hn) : (0:ℝ) < _).ne']
  · have a (j : Fin n) : i ∉ A.erase j := fun t => hi (mem_of_mem_erase t)
    have ne : A ≠ {i} := fun e => hi (e.symm ▸ mem_singleton_self i)
    simp [portion,hi,a,ne]

noncomputable def pool (w : Fin n → Finset (Fin n) → ℝ) (U : Finset (Fin n)) :=
  ∑ i, ∑ S : Finset (Fin n), portion (S ∩ U) i (w i S)

lemma pool_step (w : Fin n → Finset (Fin n) → ℝ) (U : Finset (Fin n)) :
    (U.card : ℝ) * pool w U = (∑ j ∈ U, pool w (U.erase j)) +
      ∑ i ∈ U, ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ∩ U = {i}), w i S := by
  have eq : (∑ j ∈ U, pool w (U.erase j)) =
      ∑ i, ∑ S : Finset (Fin n), ∑ j ∈ U, portion ((S ∩ U).erase j) i (w i S) := by
    unfold pool
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    refine sum_congr rfl fun S _ => sum_congr rfl fun j _ => ?_
    have e : S ∩ U.erase j = (S ∩ U).erase j := by ext; simp; tauto
    rw [e]
  have eq' : (∑ i ∈ U, ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ∩ U = {i}), w i S) =
      ∑ i, ∑ S : Finset (Fin n), if S ∩ U = {i} then w i S else 0 := by
    simp_rw [sum_filter]
    apply sum_subset (subset_univ U)
    intro i _ hi
    apply sum_eq_zero
    intro S _
    exact if_neg (fun e => hi ((mem_inter.mp (show i ∈ S ∩ U by rw [e]; simp)).2))
  rw [eq,eq',pool,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun S _ => portion_step inter_subset_right i (w i S)

lemma pool_estimate (w : Fin n → Finset (Fin n) → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hs : ∀ U : Finset (Fin n),
      (∑ i ∈ U, ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ∩ U = {i}), w i S)
        ≤ Real.sqrt U.card * a)
    (U : Finset (Fin n)) : pool w U ≤ 2 * Real.sqrt U.card * a := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : U = ∅
    · simp [hu,pool,portion]
    have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr hu)
    have hp : 0 < (U.card : ℝ) := Nat.cast_pos.mpr hn
    have calcroot : 2 * (U.card : ℝ) * Real.sqrt (U.card - 1 : ℕ) + Real.sqrt U.card ≤
        2 * U.card * Real.sqrt U.card := by
      let x := Real.sqrt U.card
      let y := Real.sqrt (U.card - 1 : ℕ)
      have e : x ^ 2 = U.card := Real.sq_sqrt hp.le
      have d : y ^ 2 = U.card - (1:ℝ) := by
        unfold y
        rw [Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_sub hn, Nat.cast_one]
      have pos : 0 ≤ x := Real.sqrt_nonneg _
      have z := mul_nonneg pos (sq_nonneg (x-y))
      change 2 * (U.card : ℝ) * y + x ≤ 2 * U.card * x
      linear_combination z + (x - 2*y) * e + x * d
    have step : (∑ i ∈ U, pool w (U.erase i)) ≤
        (U.card : ℝ) * (2 * Real.sqrt (U.card - 1 : ℕ) * a) := by
      have h (i : Fin n) (hi : i ∈ U) :
          pool w (U.erase i) ≤ 2 * Real.sqrt (U.card - 1 : ℕ) * a := by
        simpa only [card_erase_of_mem hi] using ih _ (erase_ssubset hi)
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h
    apply le_of_mul_le_mul_left _ hp
    rw [pool_step]
    linarith only [step,hs U, mul_le_mul_of_nonneg_right calcroot ha]

noncomputable def weightDiff (f : BooleanFunc n) (g : Fin n → BooleanFunc n)
    (i : Fin n) (S : Finset (Fin n)) :=
  fourierCoeff f S ^ 2 - (2 * fourierCoeff (g i) S) ^ 2

noncomputable def smallMass (g : BooleanFunc n) (i : Fin n) :=
  ∑ S : Finset (Fin n), portion S i ((2 * fourierCoeff g S) ^ 2)

lemma pool_all (f : BooleanFunc n) (g : Fin n → BooleanFunc n) :
    pool (weightDiff f g) univ =
      expect (fun x => (f x - expect f)^2) - ∑ i, smallMass (g i) i := by
  have e (S : Finset (Fin n)) : (∑ i, portion S i (fourierCoeff f S ^ 2)) =
      if S = ∅ then 0 else fourierCoeff f S ^ 2 := by
    by_cases hs : S = ∅
    · simp [hs,portion]
    have hp : 0 < (S.card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hs))
    unfold portion
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne',if_neg hs]
  have d (S : Finset (Fin n)) (i : Fin n) (a b : ℝ) :
      portion S i (a-b) = portion S i a - portion S i b := by
    by_cases h : i ∈ S <;> simp [portion,h,sub_div]
  unfold pool weightDiff smallMass
  simp_rw [inter_univ, d, sum_sub_distrib]
  rw [sum_comm,centered_parseval]
  simp_rw [e]

end Retain.Reserve.Multi
namespace Retain.Reserve.Multi
open BooleanAnalysis Finset
variable {n : ℕ}

lemma small_budget (g : BooleanFunc n) (i : Fin n) (k : ℕ)
    (hg : ∀ x, g x ^ 2 = 0 ∨ g x ^ 2 = 1 / 4)
    (h : k = 1 ∨ (k : ℝ) ^ 2 * (9 : ℝ) ^ k * (4 * expect (fun x => g x ^ 2)) ≤ 1) :
    (k : ℝ) * smallMass g i ≤ 8 * expect (fun x => g x ^ 2) := by
  have par : (∑ S, fourierCoeff g S ^ 2) = expect (fun x => g x ^ 2) := by
    simpa only [sq,BooleanAnalysis.innerProduct] using (parseval g).symm
  let φ := KKL.lowDegreePart g k
  have low : (∑ S : Finset (Fin n), if S.card ≤ k then fourierCoeff g S ^ 2 else 0) =
      expect (fun x => φ x ^ 2) := by
    have a := parseval φ
    change expect (fun x => φ x * φ x) = _ at a
    simp only [sq]
    rw [a]
    refine sum_congr rfl fun S _ => ?_
    dsimp only [φ]
    by_cases e : S.card ≤ k <;> simp [e,KKL.fourierCoeff_lowDegreePart,sq]
  have lb : (k : ℝ) * expect (fun x => φ x ^ 2) ≤ expect (fun x => g x ^ 2) := by
    rcases h with rfl|hs
    · rw [Nat.cast_one, one_mul,← low,← par]
      exact sum_le_sum fun S _ => by split <;> first | exact le_rfl | exact sq_nonneg _
    · exact low_sparse g k hg hs
  have pt (S : Finset (Fin n)) :
      (k : ℝ) * portion S i ((2 * fourierCoeff g S)^2) ≤
        4 * fourierCoeff g S ^ 2 +
        4 * k * (if S.card ≤ k then fourierCoeff g S ^ 2 else 0) := by
    by_cases e : i ∈ S
    · have hp : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨i,e⟩)
      rw [portion,if_pos e, ← mul_div_assoc]
      apply (div_le_iff₀ hp).mpr
      by_cases l : S.card ≤ k
      · rw [if_pos l]
        have h1 : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨i,e⟩)
        have h2 : 0 ≤ (k : ℝ) * fourierCoeff g S ^ 2 := by positivity
        linarith only [mul_nonneg h2 (sub_nonneg.mpr h1),mul_nonneg hp.le (sq_nonneg (fourierCoeff g S))]
      · rw [if_neg l]
        have h1 : (k : ℝ) ≤ S.card := Nat.cast_le.mpr (by omega)
        linarith only [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (fourierCoeff g S))]
    · rw [portion,if_neg e,mul_zero]
      split <;> positivity
  have a := sum_le_sum (s := univ) fun S _ => pt S
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,par,low] at a
  unfold smallMass
  linarith only [a,lb]

lemma up_coeff (f u : BooleanFunc n) (i : Fin n)
    (h : ∀ x, f x - u x = f (flipBit x i) - u (flipBit x i))
    {S : Finset (Fin n)} (hi : i ∈ S) : fourierCoeff u S = fourierCoeff f S := by
  let d : BooleanFunc n := fun x => f x - u x
  have hd : halfDiff d i = fun _ => 0 := by
    funext x
    simp only [halfDiff,d]
    rw [h x,sub_self,zero_div]
  have a := half_coeff d i S
  rw [hd,if_pos hi] at a
  have b : fourierCoeff d S = fourierCoeff f S - fourierCoeff u S := by
    unfold BooleanAnalysis.fourierCoeff BooleanAnalysis.innerProduct BooleanAnalysis.expect d
    simp_rw [sub_mul,sum_sub_distrib,mul_sub]
  rw [b, show fourierCoeff (fun _ => 0 : BooleanFunc n) S = 0 from by
    simp [BooleanAnalysis.fourierCoeff,BooleanAnalysis.innerProduct,BooleanAnalysis.expect]] at a
  exact (sub_eq_zero.mp a.symm).symm

end Retain.Reserve.Multi
namespace Retain.Reserve.Multi
open BooleanAnalysis Finset
variable {n : ℕ}

noncomputable def pulse (B : BoolCube n → Finset (Fin n)) (i : Fin n) (x : BoolCube n) : ℝ :=
  if i ∈ B x then 1 else 0

noncomputable def quiet (B : BoolCube n → Finset (Fin n)) (m : BooleanFunc n) (i : Fin n) :
    BooleanFunc n := fun x => (pulse B i x - pulse B i x * m x) / 2

lemma charge_one (f : BooleanFunc n) (B : BoolCube n → Finset (Fin n)) (m : BooleanFunc n)
    (hd : ∀ i x, f x - pulse B i x = f (flipBit x i) - pulse B i (flipBit x i))
    (U : Finset (Fin n)) (i : Fin n) :
    (∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ∩ U = {i}),
      weightDiff f (quiet B m) i S) ≤
    expect (fun x => 2 * pulse B i x * m x * sliceEval f U {i} x) := by
  let v : BooleanFunc n := fun x => pulse B i x * m x
  have d (S : Finset (Fin n)) :
      fourierCoeff (pulse B i) S - 2 * fourierCoeff (quiet B m i) S = fourierCoeff v S := by
    unfold BooleanAnalysis.fourierCoeff BooleanAnalysis.innerProduct BooleanAnalysis.expect
    simp only [quiet,v,Finset.mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  let A := univ.filter (fun S : Finset (Fin n) => S ∩ U = {i})
  have eq : expect (fun x => 2 * pulse B i x * m x * sliceEval f U {i} x) =
      ∑ S ∈ A, 2 * fourierCoeff f S * fourierCoeff v S := by
    unfold BooleanAnalysis.expect sliceEval
    simp only [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    change _ = 2 * fourierCoeff f S * (uniformWeight n * ∑ x, v x * chiS S x)
    simp only [Finset.mul_sum,v]
    exact sum_congr rfl fun x _ => by ring
  rw [eq]
  refine sum_le_sum fun S hS => ?_
  have hi : i ∈ S := (mem_inter.mp (show i ∈ S ∩ U by rw [(mem_filter.mp hS).2]; simp)).1
  rw [← d,up_coeff f (pulse B i) i (hd i) hi]
  unfold weightDiff
  linarith only [sq_nonneg (fourierCoeff f S - 2 * fourierCoeff (quiet B m i) S)]


lemma charge_at (f : BooleanFunc n) (B : BoolCube n → Finset (Fin n)) (m : BooleanFunc n)
    {q : ℝ} (hq : 0 ≤ q) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ q) (hm : ∀ x, 0 ≤ m x)
    (U : Finset (Fin n)) (x : BoolCube n) :
    (∑ i ∈ U, 2 * pulse B i x * m x * sliceEval f U {i} x) ≤
      Real.sqrt U.card * q * m x := by
  let z := fun i => sliceEval f U {i} x
  let a := fun i => pulse B i x
  have s : (∑ i ∈ U, a i ^ 2) ≤ U.card := by
    calc
      _ ≤ ∑ _i ∈ U, (1:ℝ) := sum_le_sum (fun i _ => by unfold a pulse; split <;> norm_num)
      _ = _ := by simp
  have b : (∑ i ∈ U, z i ^ 2) ≤ q^2/4 :=
    matching_retention_projected_gradient f hf U x
  have c : (∑ i ∈ U, a i * z i)^2 ≤ (U.card : ℝ) * (q^2/4) :=
    (sum_mul_sq_le_sq_mul_sq U a z).trans
      (mul_le_mul s b (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  have r : 2 * (∑ i ∈ U, a i * z i) ≤ Real.sqrt U.card * q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [c]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right r (hm x))
  rw [Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl (fun i _ => by unfold z a; ring)

lemma charge (f : BooleanFunc n) (B : BoolCube n → Finset (Fin n)) (m : BooleanFunc n)
    {q : ℝ} (hq : 0 ≤ q) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ q) (hm : ∀ x, 0 ≤ m x)
    (hd : ∀ i x, f x - pulse B i x = f (flipBit x i) - pulse B i (flipBit x i))
    (U : Finset (Fin n)) :
    (∑ i ∈ U, ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ∩ U = {i}),
      weightDiff f (quiet B m) i S) ≤ Real.sqrt U.card * (q * expect m) := by
  have a := sum_le_sum (s := U) fun i _ => charge_one f B m hd U i
  refine a.trans ?_
  unfold BooleanAnalysis.expect
  rw [← Finset.mul_sum,sum_comm]
  have b := sum_le_sum (s := univ) fun x _ => charge_at f B m hq hf hm U x
  rw [← Finset.mul_sum] at b
  have h : 0 ≤ uniformWeight n := by unfold uniformWeight; positivity
  exact (mul_le_mul_of_nonneg_left b h).trans_eq (by ring)

end Retain.Reserve.Multi

open Finset BooleanAnalysis Retain.Reserve Retain.Reserve.Multi in
/-- Let f take values in [0,q] on the n-dimensional cube. Suppose subtracting the indicator of i in B(x) from f(x) gives a function independent of bit i. If k=1 or each i lies in B(x) with probability at most 1/(k²9ᵏ), then k times the variance of f is at most twice the expected minimum of |B(x)| and kq√n. -/
theorem matching_retention_filtered_variance {n : ℕ} (f : BooleanFunc n)
    (B : BoolCube n → Finset (Fin n)) (k : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ q)
    (hd : ∀ i x, f x - pulse B i x = f (flipBit x i) - pulse B i (flipBit x i))
    (hs : ∀ i, k = 1 ∨ (k : ℝ)^2 * (9 : ℝ)^k * expect (pulse B i) ≤ 1) :
    (k : ℝ) * expect (fun x => (f x - expect f)^2) ≤
      2 * expect (fun x => min ((B x).card : ℝ) ((k : ℝ) * q * Real.sqrt n)) := by
  let L := (k : ℝ) * q * Real.sqrt n
  let m : BooleanFunc n := fun x => if (B x).card ≤ L then 0 else 1
  let g := quiet B m
  have hm (x) : 0 ≤ m x := by unfold m; split <;> norm_num
  have hw : 0 ≤ uniformWeight n := by unfold uniformWeight; positivity
  have hp : 0 ≤ expect m := mul_nonneg hw (sum_nonneg (fun x _ => hm x))
  have c := pool_estimate (weightDiff f g) (q * expect m) (mul_nonneg hq hp)
    (charge f B m hq hf hm hd) univ
  rw [pool_all,card_univ,Fintype.card_fin] at c
  have d (i : Fin n) : (k : ℝ) * smallMass (g i) i ≤ 8 * expect (fun x => g i x ^ 2) := by
    have h (x : BoolCube n) : g i x ^ 2 = 0 ∨ g i x ^ 2 = 1/4 := by
      unfold g quiet pulse m
      split_ifs <;> norm_num
    apply small_budget (g i) i k h
    rcases hs i with e|e
    · exact Or.inl e
    right
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) e
    unfold BooleanAnalysis.expect
    rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hw
    unfold g quiet pulse m
    split_ifs <;> norm_num
  have a := sum_le_sum (s := univ) fun i _ => d i
  rw [← Finset.mul_sum, ← Finset.mul_sum] at a
  have e : 8 * (∑ i, expect (fun x => g i x ^ 2)) + 2 * L * expect m =
      2 * expect (fun x => min ((B x).card : ℝ) L) := by
    unfold BooleanAnalysis.expect
    rw [← Finset.mul_sum, sum_comm]
    simp only [Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : ((B x).card : ℝ) ≤ L
    · have eq (i : Fin n) : g i x ^ 2 = if i ∈ B x then (1:ℝ)/4 else 0 := by
        unfold g quiet m pulse
        rw [if_pos hx]
        split <;> norm_num
      have hz : m x = 0 := if_pos hx
      have he : (∑ i, g i x ^ 2) = ((B x).card : ℝ) * (1/4) := by
        simp_rw [eq]
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      rw [← Finset.mul_sum,← Finset.mul_sum,he,hz,min_eq_left hx]
      ring
    · have hz : m x = 1 := if_neg hx
      simp only [g,quiet,hz,mul_one,sub_self,zero_div,zero_pow (by decide : 2 ≠ 0),
        mul_zero,sum_const_zero,min_eq_right (le_of_not_ge hx)]
      ring
  change (k : ℝ) * expect (fun x => (f x - expect f)^2) ≤
    2 * expect (fun x => min ((B x).card : ℝ) L)
  unfold L at e ⊢
  linarith only [a, e, mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) k)]
