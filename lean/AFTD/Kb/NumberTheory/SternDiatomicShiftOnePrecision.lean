import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicBinaryInverse
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# stern_diatomic_shift_one_precision

Topic: elementary_number_theory   Node: dec82e035e82

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjecture 5.1 (OP-3911). Higher lifts of the shift-one determinants at orders congruent to one modulo four.

For k positive set n=4k, t(j) equal to half the sum of the three consecutive diatomic values starting at j, and e the last standard column of length n. Form the integral order-n matrix A indexed from zero with entries t(i+j+1)+t(i+j+2)+t(i+j+3) minus twice the sum of t(i+1)t(j+1) and (t(i+1)−t(i+2))(t(j+1)−t(j+2)). The rational diatomic Hankel determinant at shift one and order n+1 vanishes iff for every natural a there is an integral vector w of length n with Aw−e divisible entrywise by 2^a and 2eᵀw−wᵀAw divisible by 2^(2a).
-/

namespace DiatomicPrecision
open Matrix LUMoment
noncomputable section

abbrev t (j : ℕ) : ℤ := DiatomicBinary.half j
abbrev s (j : ℕ) : ℤ := sternDiatomic j
def A (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  t (i.val+j.val+1) + t (i.val+j.val+2) + t (i.val+j.val+3) -
  2 * (t (i.val+1)*t (j.val+1) +
    (t (i.val+1)-t (i.val+2))*(t (j.val+1)-t (j.val+2)))

lemma cofactor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : IsCoprime M.det 2)
    (e : Fin n → ℤ) :
    dotProduct e (M.adjugate.mulVec e) = 0 ↔
    ∀ a : ℕ, ∃ w : Fin n → ℤ, (∀ i, (2:ℤ)^a ∣ (M.mulVec w) i - e i) ∧
       (2:ℤ)^(2*a) ∣ 2 * dotProduct e w - dotProduct w (M.mulVec w) := by
  constructor
  · intro hz a
    obtain ⟨u,v,hv⟩ := h.pow_right (n:=a)
    let w := u • M.adjugate.mulVec e
    have hw : M.mulVec w = (u*M.det) • e := by
      rw [show w = u • M.adjugate.mulVec e from rfl, mulVec_smul,mulVec_mulVec,mul_adjugate,smul_mulVec,
        one_mulVec,smul_smul]
    have hw' : dotProduct e w = 0 := by
      rw [show w = u • M.adjugate.mulVec e from rfl,dotProduct_smul,hz,smul_zero]
    refine ⟨w,?_,?_⟩
    · intro i
      rw [hw,Pi.smul_apply,smul_eq_mul]
      use -v*e i
      linear_combination e i * hv
    · rw [hw,hw',dotProduct_smul,dotProduct_comm w e,hw']
      simp
  · intro H
    let z := dotProduct e (M.adjugate.mulVec e)
    let a := z.natAbs
    obtain ⟨w,hw,hq⟩ := H a
    choose r hr using hw
    have he : M.mulVec w = e + (2:ℤ)^a • r := by
      ext i
      rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,←hr]
      ring
    rw [he,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm w e] at hq
    have hd : (2:ℤ)^a ∣ dotProduct e w := by
      have hp := (pow_dvd_pow (2:ℤ) (by omega : a ≤ 2*a)).trans hq
      have hpp := dvd_add hp (dvd_mul_right ((2:ℤ)^a) (dotProduct w r))
      rwa [show 2 * dotProduct e w - (dotProduct e w + 2^a * dotProduct w r)
          + 2^a * dotProduct w r = dotProduct e w by ring] at hpp
    have hp := congrArg (fun v => dotProduct e (M.adjugate.mulVec v)) he
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,dotProduct_smul,
      mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hp
    have hz : (2:ℤ)^a ∣ z := by
      change (2:ℤ)^a ∣ dotProduct e (M.adjugate.mulVec e)
      rw [show dotProduct e (M.adjugate.mulVec e) = M.det * dotProduct e w -
          2^a * dotProduct e (M.adjugate.mulVec r) by linarith only [hp]]
      exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_right _ _)
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hz (by
      rw [Int.natAbs_pow]
      exact Nat.lt_two_pow_self)

lemma coprime (k : ℕ) (hk : 1 ≤ k) : IsCoprime (A (4*k)).det 2 := by
  have h := DiatomicBinary.regular 0 k hk 1 (4*k) (by decide) (.inr (by simp))
  have he : (Int.castRingHom (ZMod 2)).mapMatrix (A (4*k)) =
      hankel DiatomicBinary.filt 1 (4*k) := by
    ext i j
    simp [A, t, hankel, DiatomicBinary.filt,DiatomicBinary.b,Nat.add_assoc,
          show (2 : ZMod 2)=0 by decide]
  have hh : ¬ (2:ℤ) ∣ (A (4*k)).det := by
    intro hd
    apply h
    rw [← he,← RingHom.map_det]
    obtain ⟨d,hd⟩ := hd
    rw [hd,map_mul]
    simp [show (2 : ZMod 2)=0 by decide]
  refine ⟨1,-((A (4*k)).det/2),?_⟩
  rw [one_mul]
  omega

lemma three (i : ℕ) : s i + s (i+1) + s (i+2) = 2*t i := by
  exact_mod_cast DiatomicBinary.twice i

lemma steps {n : ℕ} (g : ℕ → ℤ) (h : g 0 = 0) (h' : g 1 = 0)
    (hs : ∀ i, i < n → g i + g (i+1) + g (i+2) = 0) :
    ∀ i, i < n+2 → g i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    match i with
    | 0 => exact h
    | 1 => exact h'
    | j+2 =>
      have he := hs j (by omega)
      rw [ih j (by omega) (by omega),ih (j+1) (by omega) (by omega)] at he
      simpa using he

lemma reverse {n : ℕ} (hz : (DiatomicBinary.filtered 1 n).det = 0) :
    (hankel (fun j => (sternDiatomic j : ℚ)) 1 (n+2)).det = 0 := by
  obtain ⟨v,hv,he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  let w := fun i : Fin (n+2) => v (finSumFinEquiv.symm i)
  let f := fun i : ℕ => ∑ j : Fin (n+2), w j * s (j.val+i+1)
  have low (i : Fin 2) : f i.val = 0 := by
    have h := congrFun he (.inr i)
    dsimp only [f]
    rw [← (finSumFinEquiv (m:=n) (n:=2)).sum_comp]
    simpa only [w,Equiv.symm_apply_apply] using
      (show (∑ j, v j * s ((finSumFinEquiv j).val+i.val+1)) = 0 from h)
  have hf : ∀ i, i < n+2 → f i = 0 := by
    apply steps f (low 0) (low 1)
    intro i hi
    have h : (∑ j, v j * t ((finSumFinEquiv j).val+i+1)) = 0 := congrFun he (.inl ⟨i,hi⟩)
    dsimp only [f]
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,← (finSumFinEquiv (m:=n) (n:=2)).sum_comp]
    rw [← mul_zero (2:ℤ), ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w,Equiv.symm_apply_apply,←mul_add]
    rw [show (finSumFinEquiv j).val+(i+1)+1=(finSumFinEquiv j).val+i+1+1 by omega,
        show (finSumFinEquiv j).val+(i+2)+1=(finSumFinEquiv j).val+i+1+2 by omega,three]
    ring
  have hh : (hankel s 1 (n+2)).det = 0 := by
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨w,?_,funext fun i => hf i.val i.isLt⟩
    intro he'
    apply hv
    ext i
    simpa [w] using congrFun he' (finSumFinEquiv i)
  have H := congrArg (Int.castRingHom ℚ) hh
  rw [RingHom.map_det,map_zero] at H
  have E : (Int.castRingHom ℚ).mapMatrix (hankel s 1 (n+2)) =
      hankel (fun j => (sternDiatomic j : ℚ)) 1 (n+2) := by
    ext i j
    simp [s,hankel]
  rwa [←E]



def L {n : ℕ} (w : Fin n → ℤ) (i : ℕ) := ∑ j, t (i+j.val+1)*w j
def row {n : ℕ} (w : Fin n → ℤ) (x y : ℤ) (i : ℕ) :=
  L w i + (s (i+1)*x + s (i+2)*y)

lemma rowEq {n : ℕ} (v : Fin n ⊕ Fin 2 → ℤ) :
    DiatomicBinary.filtered 1 n *ᵥ v = 0 ↔
    ∀ i, i < n+2 → row (fun j => v (.inl j)) (v (.inr 0)) (v (.inr 1)) i = 0 := by
  have h (i : Fin n ⊕ Fin 2) :
      (DiatomicBinary.filtered 1 n *ᵥ v) i =
      row (fun j => v (.inl j)) (v (.inr 0)) (v (.inr 1)) (finSumFinEquiv i).val := by
    simp [row,L,mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,
          DiatomicBinary.filtered,s,t,Nat.add_assoc]
  constructor
  · intro he i hi
    obtain ⟨j,hj⟩ := (finSumFinEquiv (m:=n) (n:=2)).surjective ⟨i,hi⟩
    simpa only [hj,he,Pi.zero_apply] using (h j).symm
  · intro he
    exact funext fun i => (h i).trans (he _ (finSumFinEquiv i).isLt)

lemma schur {n : ℕ} (w : Fin n → ℤ) (x y : ℤ) :
    (∀ i, i < n+2 → row w x y i = 0) ↔
    x = L w 1 - 2*L w 0 ∧ y = L w 0 - L w 1 ∧ A n *ᵥ w = 0 := by
  have hs : s (0+1) = 1 := by norm_num [s,sternDiatomic]
  have h₂ : s (0+2) = 1 := Eq.trans (congrArg (Nat.cast : ℕ → ℤ)
    (stern_diatomic_double_pair 1).1) hs
  have h₃ : s (1+2) = 2 := by
    have he : s (1+2) = s (0+1) + s (0+2) := by
      unfold s
      rw [show 1+2=2*1+1 by decide,(stern_diatomic_double_pair 1).2,Nat.cast_add]
    rw [he,hs,h₂]
    decide
  have h0 : row w x y 0 = L w 0 + (x+y) := by
    unfold row
    rw [hs,h₂]
    ring
  have h1 : row w x y 1 = L w 1 + (x+2*y) := by
    unfold row
    rw [show s (1+1) = 1 from h₂,h₃]
    ring
  have comb (hx : x=L w 1 - 2*L w 0) (hy : y=L w 0 - L w 1) (i : Fin n) :
      row w x y i.val + row w x y (i.val+1) + row w x y (i.val+2) = (A n *ᵥ w) i := by
    have hp := three (i.val+1)
    have hq := three (i.val+2)
    have he : (A n *ᵥ w) i = L w i.val + L w (i.val+1) + L w (i.val+2) -
        2*(t (i.val+1)*L w 0+(t (i.val+1)-t (i.val+2))*(L w 0-L w 1)) := by
      simp only [A,mulVec,dotProduct,L,←Finset.sum_add_distrib,← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show i.val+1+j.val+1=i.val+j.val+2 by omega,
        show i.val+2+j.val+1=i.val+j.val+3 by omega,Nat.zero_add,
        show 1+j.val+1=j.val+2 by omega]
      ring
    rw [he]
    simp only [row,Nat.add_assoc,Nat.reduceAdd] at hp hq ⊢
    rw [hx,hy]
    linear_combination (L w 1-2*L w 0)*hp + (L w 0-L w 1)*hq
  constructor
  · intro hr
    have h0' := hr 0 (by omega)
    have h1' := hr 1 (by omega)
    rw [h0] at h0'
    rw [h1] at h1'
    have hx : x=L w 1-2*L w 0 := by omega
    have hy : y=L w 0-L w 1 := by omega
    refine ⟨hx,hy,funext fun i => ?_⟩
    rw [←comb hx hy,hr _ (by omega),hr _ (by omega),hr _ (by omega)]
    simp
  · rintro ⟨hx,hy,hw⟩
    apply steps _ (by omega) (by omega)
    intro i hi
    exact (comb hx hy ⟨i,hi⟩).trans (congrFun hw _)

lemma singular (n : ℕ) :
    (hankel (fun j => (sternDiatomic j : ℚ)) 1 (n+2)).det = 0 ↔
    (A n).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff (M:=A n)]
  constructor
  · intro hz
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (DiatomicBinary.singular hz)
    rw [rowEq,schur] at he
    refine ⟨_,?_,he.2.2⟩
    intro hw
    rw [hw] at he
    simp only [L,Pi.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero] at he
    apply hv
    ext i
    cases i with
    | inl j => exact congrFun hw j
    | inr j =>
      fin_cases j
      · exact he.1
      · exact he.2.1
  · rintro ⟨w,hw,he⟩
    apply reverse
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    let v := Sum.elim w (fun i : Fin 2 => if i=0 then L w 1 - 2*L w 0 else L w 0 - L w 1)
    refine ⟨v,?_,?_⟩
    · intro hv
      exact hw (funext fun i => congrFun hv (.inl i))
    rw [rowEq,schur]
    exact ⟨rfl,rfl,he⟩

lemma diag (n : ℕ) :
    let e : Fin (n+1) → ℤ := fun i => if i.val+1=n+1 then 1 else 0
    (hankel (fun j => (sternDiatomic j : ℚ)) 1 (n+2)).det = 0 ↔
    dotProduct e ((A (n+1)).adjugate.mulVec e) = 0 := by
  intro e
  have he : e = fun i => if i=Fin.last n then 1 else 0 := by
    ext i
    simp [e,Fin.ext_iff]
  have hd : dotProduct e ((A (n+1)).adjugate.mulVec e) =
      (A (n+1)).adjugate (Fin.last n) (Fin.last n) := by
    rw [he]
    simp [dotProduct,mulVec]
  rw [singular,hd, Matrix.adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_last]
  have hp : (-1:ℤ) ^ ((Fin.last n).val+(Fin.last n).val) = 1 := by
    rw [← two_mul,pow_mul]
    simp
  rw [hp,one_mul]
  rfl

end
end DiatomicPrecision

theorem stern_diatomic_shift_one_precision (k : ℕ) (hk : 1 ≤ k) :
    let n := 4*k
    let t := fun j : ℕ => (DiatomicBinary.half j : ℤ)
    let A : Matrix (Fin n) (Fin n) ℤ := fun i j =>
      t (i.val+j.val+1) + t (i.val+j.val+2) + t (i.val+j.val+3) -
      2 * (t (i.val+1)*t (j.val+1) +
        (t (i.val+1)-t (i.val+2))*(t (j.val+1)-t (j.val+2)))
    let e : Fin n → ℤ := fun i => if i.val+1=n then 1 else 0
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 1 (n+1)).det = 0 ↔
      ∀ a : ℕ, ∃ w : Fin n → ℤ,
        (∀ i, (2:ℤ)^a ∣ (A.mulVec w) i - e i) ∧
        (2:ℤ)^(2*a) ∣ 2 * dotProduct e w - dotProduct w (A.mulVec w) := by
  let e : Fin (4*k) → ℤ := fun i => if i.val+1=4*k then 1 else 0
  refine Iff.trans ?_ (DiatomicPrecision.cofactor _ (DiatomicPrecision.coprime k hk) e)
  have gen (m : ℕ) (hm : 0 < m) :
      (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 1 (m+1)).det = 0 ↔
      let e : Fin m → ℤ := fun i => if i.val+1=m then 1 else 0
      dotProduct e ((DiatomicPrecision.A m).adjugate.mulVec e) = 0 := by
    cases m with
    | zero => omega
    | succ n => exact DiatomicPrecision.diag n
  exact gen _ (by omega)
