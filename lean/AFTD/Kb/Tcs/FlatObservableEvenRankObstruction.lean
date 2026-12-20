import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSphericalDimensionObstruction
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.V

/-!
# flat_observable_even_rank_obstruction

Topic: quantum   Node: 952233c07ea2

Provenance: original. Related work: OP-4066, motivated by arXiv:2610.36076, Theorem 2. The first gap case in the cubic bound suggested applying the dimension argument of OP-3544 to the real span of the matrices.

Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose c is a positive real number and for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². For natural numbers r and m with r at least 2 and both r and m even, r(r+1) ≤ (r−2)m.
-/

open scoped Matrix ComplexConjugate
open Matrix Finset Complex
namespace FlatKernel
open QUniform
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

lemma parity (hr : Even r) (b : Fin r → ℝ) (S : ℝ)
    (hs : 0 < S) (hc : 0 < c) (hb : ∀ i, b i ^ 2 ≤ c * S)
    (hz : ∃ i, b i = 0) (h₁ : ∑ i, b i = 0) (h₂ : ∑ i, b i ^ 2 = S) :
    1 ≤ ((r:ℝ)-2)*c := by
  let n := fun a : Fin r → ℝ => (univ.filter fun i => 0 < a i).card
  have lo (a : Fin r → ℝ) (hu : ∑ i, a i = 0) (hv : ∑ i, a i ^ 2 = S)
      (hw : ∀ i, a i ^ 2 ≤ c * S) :
      1 ≤ (2*(n a:ℝ))*c := by
    let L := Real.sqrt (c*S)
    have hL : L ^ 2 = c*S := Real.sq_sqrt (by positivity)
    have hp : 0 ≤ L := Real.sqrt_nonneg _
    have step (i : Fin r) : a i ^ 2 + L * a i ≤ if 0 < a i then 2 * (c*S) else 0 := by
      split_ifs with h
      · nlinarith [hw i,sq_nonneg (L-a i)]
      · have hh : 0 ≤ L + a i := by nlinarith [hw i]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hh]
    have e := sum_le_sum (s:=univ) (fun i _ => step i)
    rw [sum_add_distrib,hv,← mul_sum,hu,mul_zero,add_zero,← sum_filter,sum_const,
      nsmul_eq_mul] at e
    change S ≤ (n a:ℝ) * _ at e
    apply le_of_mul_le_mul_right _ hs
    linarith
  have q := lo b h₁ h₂ hb
  have p := lo (-b) (by simp [h₁]) (by simpa using h₂) (by simpa using hb)
  obtain ⟨i,hi⟩ := hz
  have card : n b + n (-b) ≤ r-1 := by
    unfold n
    rw [← card_union_of_disjoint]
    · have u : (univ.filter fun j => 0 < b j) ∪ (univ.filter fun j => 0 < (-b) j) ⊆
          univ.erase i := by
        intro j hj
        simp only [mem_union,mem_filter,mem_univ,true_and,Pi.neg_apply] at hj
        exact mem_erase.mpr ⟨by intro e; subst j; simp [hi] at hj,mem_univ _⟩
      simpa using card_le_card u
    · simp only [disjoint_left,mem_filter,Pi.neg_apply]
      rintro j ⟨_,hj⟩ ⟨_,hj'⟩
      linarith
  obtain ⟨u,e⟩ := hr
  have hrp : 0 < r := Nat.zero_lt_of_lt i.isLt
  rcases show 2*n b + 2 ≤ r ∨ 2*n (-b) + 2 ≤ r by omega with h|h
  · have h' : 2*(n b:ℝ) + 2 ≤ r := by exact_mod_cast h
    nlinarith
  · have h' : 2*(n (-b):ℝ) + 2 ≤ r := by exact_mod_cast h
    nlinarith
end
end FlatKernel
open scoped Matrix ComplexConjugate
open Matrix Finset Complex
namespace FlatKernel
open QUniform
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def comb (A : Fam r m) (u : Fin m → ℝ) : Mat r := ∑ a, (u a:ℂ) • A a
lemma kernel (hm : Even m) (p : 0 < c) (h : flat A c)
    (ha : ∀ i, (A i).IsHermitian) (x : Fin r) (hd : ∀ j k, j≠k → dot A x x j k = 0) :
    ∃ u : Fin m → ℝ, (∃ a, u a ≠ 0) ∧ ∀ j, comb A u x j = 0 := by
  classical
  let K := Option (Extra A x ⊕ Extra A x)
  let V : Fin m → K → ℝ := fun i j => match j with
    | none => D A x i
    | some (.inl y) => (A i x y).re
    | some (.inr y) => (A i x y).im
  have dep : ¬LinearIndependent ℝ V := by
    intro li
    have u := li.fintype_card_le_finrank
    simp only [K,Fintype.card_fin,Module.finrank_pi,Fintype.card_option,Fintype.card_sum] at u
    have v := (dims h ha p x hd).2
    obtain ⟨t,ht⟩ := hm
    omega
  obtain ⟨u,eq,hu⟩ := Fintype.not_linearIndependent_iff.mp dep
  have ev (k : K) : ∑ i, u i * V i k = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun eq k
  refine ⟨u,hu,fun j => ?_⟩
  simp only [comb,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases hj : D A j = D A x
  · by_cases hjx : x = j
    · subst j
      have e : ∑ i, u i * D A x i = 0 := ev none
      simpa only [ofReal_sum,ofReal_mul,ofReal_zero,de ha] using congrArg Complex.ofReal e
    · simp [off_zero h ha hjx hj.symm]
  · apply Complex.ext
    · simpa only [re_sum,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,zero_re] using
        (show ∑ i, u i * (A i x j).re = 0 from ev (some (.inl ⟨j,hj⟩)))
    · simpa only [im_sum,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,zero_im] using
        (show ∑ i, u i * (A i x j).im = 0 from ev (some (.inr ⟨j,hj⟩)))

lemma normal (u : Fin m → ℝ) (hg : ∀ i j,(A i * A j).trace = if i=j then 1 else 0) :
    (comb A u * comb A u).trace = ((∑ a, u a ^ 2 : ℝ):ℂ) := by
  simp [comb,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,
    trace_smul,hg,mul_ite,sq]

lemma gram_move (hg : ∀ i j,(A i * A j).trace = if i=j then 1 else 0)
    (U : Mat r) (hu : Uᴴ * U = 1) (i j : Fin m) :
    (move A U i * move A U j).trace = if i=j then 1 else 0 := by
  have uh := mul_eq_one_comm.mp hu
  have eq : move A U i * move A U j = Uᴴ * (A i * A j) * U := by
    rw [move,move,Matrix.mul_assoc,Matrix.mul_assoc Uᴴ (A j),← Matrix.mul_assoc U Uᴴ,
      uh,Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [eq,Matrix.trace_mul_cycle,uh,Matrix.one_mul,hg]
end
end FlatKernel
open scoped Matrix ComplexConjugate
open Matrix Finset Complex
namespace FlatKernel
open QUniform
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

lemma herm_move (ha : ∀ i, (A i).IsHermitian) (U : Mat r) (i : Fin m) :
    (move A U i).IsHermitian := by
  change (move A U i)ᴴ = move A U i
  simp [move,(ha i).eq,Matrix.mul_assoc]

lemma tr_move (ht : ∀ i, (A i).trace = 0) (U : Mat r) (hu : Uᴴ * U = 1) (i : Fin m) :
    (move A U i).trace = 0 := by
  rw [move,Matrix.trace_mul_cycle,mul_eq_one_comm.mp hu,Matrix.one_mul,ht]

lemma spectral (hr : Even r) (p : 0 < c) (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace = 0) (hg : ∀ i j,(A i * A j).trace = if i=j then 1 else 0)
    (u : Fin m → ℝ) (u0 : ∃ a, u a ≠ 0) (x : Fin r) (hx : ∀ j, comb A u x j = 0) :
    1 ≤ ((r:ℝ)-2)*c := by
  have hB : (comb A u).IsHermitian := by
    change (comb A u)ᴴ = comb A u
    simp [comb,conjTranspose_sum,fun i => (ha i).eq]
  let b := hB.eigenvalues
  let U : Mat r := hB.eigenvectorUnitary
  have hu : Uᴴ*U=1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have ev : comb A u = U * diagonal (fun i => (b i:ℂ)) * Uᴴ := by
    simpa [U,b,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using hB.spectral_theorem
  have rot : comb (move A U) u = diagonal (fun i => (b i:ℂ)) := by
    calc
      _ = Uᴴ * comb A u * U := by
        simp only [comb,move,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
      _ = _ := by
        rw [ev,Matrix.mul_assoc Uᴴ,Matrix.mul_assoc (U * _) Uᴴ U,hu,Matrix.mul_one,
          ← Matrix.mul_assoc,hu,Matrix.one_mul]
  apply parity hr b (∑ a, u a ^ 2) _ p
  · intro i
    have e : ∑ a, D (move A U) i a * u a = b i := by
      apply Complex.ofReal_injective
      have e := congrFun (congrFun rot i) i
      simpa only [comb,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,diagonal_apply_eq,
        ofReal_sum,ofReal_mul,de (herm_move ha U),mul_comm] using e
    rw [← e,← diagD (moving h U hu) (herm_move ha U) i]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · have dz := det_eq_zero_of_row_eq_zero x hx
    rw [hB.det_eq_prod_eigenvalues,prod_eq_zero_iff] at dz
    obtain ⟨i,_,hi⟩ := dz
    exact ⟨i,ofReal_eq_zero.mp hi⟩
  · apply Complex.ofReal_injective
    unfold b
    have v := hB.trace_eq_sum_eigenvalues
    have ht0 : (comb A u).trace = 0 := by simp [comb,Matrix.trace_sum,Matrix.trace_smul,ht]
    rw [ht0] at v
    rw [ofReal_sum,ofReal_zero]
    exact v.symm
  · have e := normal u (gram_move hg U hu)
    rw [rot,diagonal_mul_diagonal,trace_diagonal] at e
    apply Complex.ofReal_injective
    simpa only [ofReal_sum,ofReal_pow,sq,ofReal_mul] using e
  · obtain ⟨i,hi⟩ := u0
    exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
end
end FlatKernel
open QUniform

theorem flat_observable_even_rank_obstruction {r m : ℕ} (hr : 2 ≤ r) (er : Even r) (em : Even m)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (p : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2) :
    r*(r+1) ≤ (r-2)*m := by
  have h : flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  obtain ⟨U,x,hu,hd⟩ := adapt h ha ⟨0,by omega⟩
  have hz := moving h U hu
  have hh := FlatKernel.herm_move ha U
  obtain ⟨u,hu0,hx⟩ := FlatKernel.kernel em p hz hh x hd
  have e := FlatKernel.spectral er p hz hh (FlatKernel.tr_move ht U hu)
    (FlatKernel.gram_move hg U hu) u hu0 x hx
  have q : (r:ℝ)*(r+1) ≤ ((r:ℝ)-2)*m := by
    rw [scale h ht hg]
    have f := mul_le_mul_of_nonneg_right e (show 0 ≤ (r:ℝ)*(r+1) by positivity)
    linarith only [f]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hr]
  push_cast
  exact q
