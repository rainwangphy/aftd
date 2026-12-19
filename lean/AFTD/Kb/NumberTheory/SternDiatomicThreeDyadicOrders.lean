import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSixDilation
import AFTD.Kb.NumberTheory.SternDiatomicExponentPencil
import AFTD.Kb.NumberTheory.SternDiatomicPowerSuccessorAllShifts
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.NumberTheory.SternDiatomicFilteredDilationValuation
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows

/-!
# stern_diatomic_three_dyadic_orders

Topic: elementary_number_theory   Node: b7bc93a3007e

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. The paper proves unshifted nonvanishing and checks bounded dyadic shifts. Proves nonvanishing at the orders 3·2^a+1 for all shifts 2^(a+4+4k) by controlling an auxiliary determinant whose 2-adic valuation grows without bound.

Use the fixed diatomic sequence s from the knowledge base, with s(0)=0, s(1)=1, s(2j)=s(j), s(2j+1)=s(j)+s(j+1). Write H(f,h,n) for LUMoment.hankel f h n, the square matrix of size n with entry f(h+i+j) at zero-based row i and column j. For all natural a,k the determinant det H(s,2^(a+4+4k),2^a·3+1) is nonzero, with s viewed in the rationals.
-/

namespace DiatomicRay
open Matrix LUMoment DiatomicSeed DiatomicLift DiatomicScale
noncomputable section
set_option maxHeartbeats 1400000

lemma shift (k i : ℕ) (hi : i≤4) :
    t (i+2^(4+4*k)) = t (i+32) + (4*(k:ℤ)-1)*t i := by
  have step (j : ℕ) (hj : j≤6) : s (j+2^(4+4*k))=s (j+32)+(4*(k:ℤ)-1)*s j := by
    have e : s (j+2^(5+4*k))=s (j+2^(4+4*k))+s j := by
      rw [show 5+4*k=4+4*k+1 by omega]
      unfold s
      rw [DiatomicWhole.step _ _ ((show j≤2^4 by omega).trans
        (Nat.pow_le_pow_right (by decide) (by omega))),Nat.cast_add]
    rw [move k j (by omega)] at e
    linear_combination -e
  let h:=2^(4+4*k)
  have e:=DiatomicLift.two (i+h)
  rw [show i+h+1=i+1+h by omega,show i+h+2=i+2+h by omega] at e
  unfold h at e
  rw [step i (by omega),step (i+1) (by omega),step (i+2) (by omega),
    show i+1+32=i+32+1 by omega,show i+2+32=i+32+2 by omega] at e
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination -e + DiatomicLift.two (i+32) + (4*(k:ℤ)-1)*DiatomicLift.two i

def base (v : Fin 13 → ℤ) (j : Fin 5) : ℤ :=
  (v ⟨j.val,by omega⟩+v ⟨j.val+1,by omega⟩+v ⟨j.val+2,by omega⟩)/2

lemma short (k : ℕ) : (B (2^(4+4*k)) 3).det≠0 := by
  have tbl (j : Fin 5) (h : ℕ) (v : Fin 13 → ℤ) (hv : ∀ i : Fin 13, s (i.val+h)=v i) :
      t (j.val+h)=base v j := by
    unfold base
    rw [←hv,←hv,←hv]
    dsimp
    have e:=DiatomicLift.two (j.val+h)
    rw [show j.val+1+h=j.val+h+1 by omega,show j.val+2+h=j.val+h+2 by omega]
    omega
  have row (j : Fin 5) : t (j.val+2^(4+4*k))=base row1 j+(4*(k:ℤ)-1)*base row0 j := by
    rw [shift k j.val (by omega),tbl j 32 row1 data.2]
    rw [show t j.val=base row0 j from tbl j 0 row0 data.1]
  have s0 : ∀ i, base row0 i=(![1,2,2,3,3] : Fin 5 → ℤ) i := by decide
  have s1 : ∀ i, base row1 i=(![6,10,9,12,11] : Fin 5 → ℤ) i := by decide
  simp only [s0,s1] at row
  have e : (B (2^(4+4*k)) 3).det=4*(16*(k:ℤ)^3+32*(k:ℤ)^2+24*(k:ℤ)+7) := by
    rw [Matrix.det_fin_three]
    have a0:=row 0
    have a1:=row 1
    have a2:=row 2
    have a3:=row 3
    have a4:=row 4
    norm_num [B,hankel] at a0 a1 a2 a3 a4 ⊢
    change t (2+2^(4+4*k))=9+(4*(k:ℤ)-1)*2 at a2
    change t (3+2^(4+4*k))=12+(4*(k:ℤ)-1)*3 at a3
    change t (4+2^(4+4*k))=11+(4*(k:ℤ)-1)*3 at a4
    rw [a0,a1,a2,a3,a4]
    ring
  rw [e]
  positivity

lemma regular (a k : ℕ) : (hankel DiatomicBlocks.t (2^(a+4+4*k)) (2^a*3)).det≠0 := by
  have e : hankel DiatomicBlocks.t (2^(a+4+4*k)) (2^a*3) =
      (2:ℚ) • (Int.castRingHom ℚ).mapMatrix (B (2^(a+4+4*k)) (2^a*3)) := by
    ext i j
    simp [hankel,DiatomicBlocks.t,DiatomicBlocks.s,t,B]
    exact_mod_cast DiatomicBinary.twice _
  rw [e,Matrix.det_smul,←RingHom.map_det]
  apply mul_ne_zero (pow_ne_zero _ (by decide : (2:ℚ)≠0))
  apply (map_ne_zero_iff _ (show Function.Injective (Int.castRingHom ℚ) from fun x y e => Int.cast_injective e)).mpr
  cases a with
  | zero => simpa using short k
  | succ a =>
    rw [show a+1+4=a+5 by omega,pow_succ _ a,mul_assoc]
    obtain ⟨z,hz,eq⟩:=stern_diatomic_filtered_six_dilation a k
    exact eq.trans_ne (mul_ne_zero (pow_ne_zero _ (by decide)) (fun ez => hz (ez ▸ dvd_zero _)))

end
end DiatomicRay

theorem stern_diatomic_three_dyadic_orders (a k : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^(a+4+4*k)) (2^a*3+1)).det ≠ 0 := by
  induction a with
  | zero =>
    intro hz
    have h := stern_diatomic_power_successor_all_shifts (0+4+4*k) 2
    rw [show 0+4+4*k=(3+4*k)+1 by omega,pow_succ' _ (3+4*k)] at hz h
    exact h (stern_diatomic_even_neighbors _ 2 hz).2
  | succ a ih =>
    rw [show a+1+4+4*k=(a+4+4*k)+1 by omega,pow_succ' _ (a+4+4*k),pow_succ' _ a,
      mul_assoc]
    intro he
    exact ((DiatomicBlocks.odd_iff _ _).mp he).elim ih (DiatomicRay.regular a k)
