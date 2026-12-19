import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedNonzero
import AFTD.Kb.NumberTheory.SternDiatomicEvenNorm
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# stern_diatomic_exponent_pencil

Topic: elementary_number_theory   Node: 3a33a8a9acfa

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. The paper proves the unshifted theorem and reports bounded checks at dyadic shifts. Here a fixed order reduces to one polynomial in the exponent after a finite prefix.

Let b and n be natural numbers, with n at least two and 2n ≤ 2^b+2. There is a monic complex polynomial p of degree n if n is odd and n/2 if n is even, such that for every natural r the rational Hankel determinant of order n of the diatomic sequence at shift 2^(b+r) vanishes exactly when p(r)=0. The matrix entries at shift h are s(i+j+h) with indices starting at zero.
-/

namespace DiatomicWhole
open Matrix LUMoment DiatomicNorm
set_option maxHeartbeats 1200000
set_option maxRecDepth 2200

lemma step (b j : ℕ) (hj : j ≤ 2^b) :
    sternDiatomic (j+2^(b+1)) = sternDiatomic (j+2^b) + sternDiatomic j := by
  induction b generalizing j with
  | zero =>
    obtain ⟨e0,e1,e2,e3,_⟩ := DiatomicBlocks.small
    norm_num at hj
    interval_cases j <;> norm_num [e0,e1,e2,e3]
  | succ b ih =>
    rw [pow_succ] at hj
    rw [pow_succ, pow_succ]
    rcases (show j=2*(j/2) ∨ j=2*(j/2)+1 by omega) with h|h
    · have e (u : ℕ) : sternDiatomic (j+u*2) = sternDiatomic (j/2+u) := by
        rw [show j+u*2=2*(j/2+u) by omega,(stern_diatomic_double_pair _).1]
      have e' : sternDiatomic j = sternDiatomic (j/2) := by simpa using e 0
      rw [e,e,e']
      simpa only [pow_succ] using ih (j/2) (by omega)
    · have e (u : ℕ) : sternDiatomic (j+u*2) =
          sternDiatomic (j/2+u) + sternDiatomic (j/2+1+u) := by
        rw [show j+u*2=2*(j/2+u)+1 by omega,(stern_diatomic_double_pair _).2,
          show j/2+u+1=j/2+1+u by omega]
      have e' : sternDiatomic j = sternDiatomic (j/2)+sternDiatomic (j/2+1) := by simpa using e 0
      rw [e,e,e']
      have h1:= ih (j/2) (by omega)
      have h2:= ih (j/2+1) (by omega)
      rw [pow_succ] at h1 h2
      omega

lemma affine (b j r : ℕ) (hj : j ≤ 2^b) :
    S (j+2^(b+r)) = S (j+2^b) + (r:ℂ) * S j := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs := step (b+r) j (hj.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    unfold S at *
    rw [← Nat.add_assoc,hs,Nat.cast_add,ih,Nat.cast_succ]
    ring

lemma base_iff (h n : ℕ) :
    (hankel DiatomicBlocks.s h n).det = 0 ↔ (hankel S h n).det = 0 := by
  have he : (Rat.castHom ℂ).mapMatrix (hankel DiatomicBlocks.s h n) = hankel S h n := by
    ext i j
    simp [hankel,S,DiatomicBlocks.s]
  rw [← he,← RingHom.map_det,map_eq_zero_iff _ (Rat.castHom ℂ).injective]

lemma base (n : ℕ) (hn : 2 ≤ n) : (hankel S 0 n).det ≠ 0 :=
  mt (base_iff _ _).mpr (stern_diatomic_unshifted_nonzero _ hn)

lemma family (b n d r : ℕ) (h : 2*n+d ≤ 2^b+2) :
    hankel S (2^(b+r)+d) n = hankel S (2^b+d) n + (r:ℂ) • hankel S d n := by
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hankel]
  rw [show i.val+j.val+(2^(b+r)+d)=i.val+j.val+d+2^(b+r) by omega,
    show i.val+j.val+(2^b+d)=i.val+j.val+d+2^b by omega,affine _ _ _ (by omega)]

lemma charpoly_test {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (ha : A.det ≠ 0) :
    ∃ p : Polynomial ℂ, p.Monic ∧ p.natDegree = n ∧
      ∀ r : ℕ, (B + (r:ℂ) • A).det = 0 ↔ p.eval (r:ℂ) = 0 := by
  let C := -(A⁻¹ * B)
  refine ⟨C.charpoly, C.charpoly_monic, ?_, ?_⟩
  · simp [Matrix.charpoly_natDegree_eq_dim]
  intro r
  rw [Matrix.eval_charpoly]
  have he : Matrix.scalar (Fin n) (r:ℂ) = (r:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    generalize (r:ℂ) = x
    ext i j
    by_cases h : i=j <;> simp [Matrix.scalar_apply,h]
  have e : B + (r:ℂ) • A = A * (Matrix.scalar _ (r:ℂ) - C) := by
    rw [he,show C= -(A⁻¹ * B) by rfl,sub_neg_eq_add,Matrix.mul_add,Matrix.mul_smul,
      Matrix.mul_one,Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr ha),add_comm]
  rw [e,det_mul,mul_eq_zero,or_iff_right ha]

lemma root_pair : ∃ z : ℂ, z^2+z+1=0 ∧ starRingEnd ℂ z=z^2 := by
  let z : ℂ := (-1 + (Real.sqrt 3:ℂ) * Complex.I) / 2
  have hs : (Real.sqrt 3:ℂ)^2=3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hz : z^2+z+1=0 := by
    dsimp only [z]
    linear_combination (Complex.I^2 * hs + 3 * Complex.I_sq) / 4
  refine ⟨z,hz,?_⟩
  have hx : starRingEnd ℂ z + z + 1 = 0 := by
    simp only [z,map_div₀,map_add,map_mul,map_neg,map_one,map_ofNat,Complex.conj_ofReal,
      Complex.conj_I]
    ring
  linear_combination hx - hz

def pencil (z : ℂ) (h m : ℕ) := hankel S h m - z • hankel S (h+1) m

lemma half (h m : ℕ) {z : ℂ} (hz : z^2+z+1=0) (hc : starRingEnd ℂ z=z^2) :
    (hankel S (2*h) (2*m)).det=0 ↔ (pencil z h m).det=0 := by
  have hd : (starRingEnd ℂ).mapMatrix (pencil z h m) = pencil (z^2) h m := by
    ext i j
    simp [pencil,hankel,S,hc]
  have hd' := congrArg Matrix.det hd
  rw [← RingHom.map_det] at hd'
  have e := stern_diatomic_even_norm h m z hz
  change (hankel S (2*h) (2*m)).det =
    (-1:ℂ)^m * (pencil (z^2) h m).det * (pencil z h m).det at e
  rw [e,← hd']
  simp [mul_eq_zero, map_eq_zero_iff _ (starRingEnd ℂ).injective]

lemma test_even (b m : ℕ) (hm : 1 ≤ m) (hb : 2*m ≤ 2^b+1) :
    ∃ p : Polynomial ℂ, p.Monic ∧ p.natDegree=m ∧ ∀ r : ℕ,
      (hankel S (2*2^(b+r)) (2*m)).det=0 ↔ p.eval (r:ℂ)=0 := by
  obtain ⟨z,hz,hc⟩ := root_pair
  have ha : (pencil z 0 m).det ≠ 0 := by
    have he := half 0 m hz hc
    rw [Nat.mul_zero] at he
    exact mt he.mpr (base _ (by omega))
  obtain ⟨p,hp,hdeg,hp'⟩ := charpoly_test _ (pencil z (2^b) m) ha
  refine ⟨p,hp,hdeg,fun r => ?_⟩
  have he : pencil z (2^(b+r)) m = pencil z (2^b) m + (r:ℂ) • pencil z 0 m := by
    have e := family b m 0 r (by omega)
    simp only [Nat.add_zero] at e
    unfold pencil
    rw [e,family b m 1 r (by omega),smul_sub,smul_add,smul_comm z (r:ℂ)]
    abel
  rw [half _ _ hz hc,he,hp']

end DiatomicWhole

theorem stern_diatomic_exponent_pencil (b n : ℕ) (hn : 2 ≤ n) (hb : 2*n ≤ 2^b+2) :
    ∃ p : Polynomial ℂ, p.Monic ∧ p.natDegree = (if n%2=0 then n/2 else n) ∧
      ∀ r : ℕ, (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^(b+r)) n).det = 0 ↔
        p.eval (r:ℂ) = 0 := by
  open DiatomicWhole DiatomicNorm LUMoment in
   by_cases he : n%2=0
   · rw [if_pos he]
     cases b with
     | zero => norm_num at hb; omega
     | succ b =>
       rw [pow_succ] at hb
       obtain ⟨p,hp,hdeg,hp'⟩ := test_even b (n/2) (by omega) (by omega)
       refine ⟨p,hp,hdeg,fun r => ?_⟩
       rw [base_iff,Nat.succ_add,pow_succ',← hp',show 2*(n/2)=n by omega]
   · rw [if_neg he]
     obtain ⟨p,hp,hdeg,hp'⟩ := charpoly_test _ (hankel S (2^b) n) (base n hn)
     refine ⟨p,hp,hdeg,fun r => ?_⟩
     have e := family b n 0 r (by omega)
     simp only [Nat.add_zero] at e
     rw [base_iff,e,hp']
