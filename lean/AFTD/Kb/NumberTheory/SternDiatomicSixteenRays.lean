import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSixteenMultiplier
import AFTD.Kb.NumberTheory.SternDiatomicHalfGridEquivalence
import AFTD.Kb.NumberTheory.SternDiatomicFourthShiftVanishingIff
import AFTD.Kb.NumberTheory.SternDiatomicRedoublingRays
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicFilteredStepTwoCurvature
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.NumberTheory.SternDiatomicFilteredHalfGrid
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling

/-!
# stern_diatomic_sixteen_rays

Topic: elementary_number_theory   Node: fe5755821655

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Multiplier for the normalized shift-four half-filter determinant.

For any natural m let n=64(m+1). Form the integer sequence b by casting the natural floor of half the sum of three consecutive diatomic values starting at each index. Suppose that 512 does not divide the order n−2 determinant of b at shift four. Then for every natural k and r the ordinary rational diatomic Hankel matrix at shift 2^(r+3) and order 2^(r+2) times (32*(m+1)*16^k−1), plus one in the order, has nonzero determinant.
-/

theorem stern_diatomic_sixteen_rays (m : ℕ)
    (h : ¬ (512:ℤ) ∣ (LUMoment.hankel (fun j =>
      (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ):ℤ))
      4 (64*(m+1)-2)).det) (k r : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j:ℚ)) (2^(r+3))
      (2^(r+2)*(32*(m+1)*16^k-1)+1)).det ≠ 0 := by
  -- Set K so that the new shift-four order is 8K+6 = 16^k(64(m+1)) - 2.
  let K : ℕ := 8*(m+1)*16^k - 1
  let n0 : ℕ := 64*(m+1)
  have e_gap_order : 8*K+6 = 16^k*n0 -2 := by
    dsimp [K, n0]
    have hq : 0 < 8*(m+1)*16^k := by positivity
    have hK : (8*(m+1)*16^k -1)+1 = 8*(m+1)*16^k := by omega
    have h1 : 8*(8*(m+1)*16^k -1)+6+2 = 16^k*(64*(m+1)) := by
      calc 8*(8*(m+1)*16^k -1)+6+2 = 8*((8*(m+1)*16^k -1)+1) := by ring
        _ = 8*(8*(m+1)*16^k) := by rw [hK]
        _ = 16^k*(64*(m+1)) := by ring
    omega
  have e_order : 4*K+3 = 32*(m+1)*16^k -1 := by
    dsimp [K]
    have hq : 0 < 8*(m+1)*16^k := by positivity
    have hK : (8*(m+1)*16^k -1)+1 = 8*(m+1)*16^k := by omega
    have h1 : 4*(8*(m+1)*16^k -1)+3+1 = 32*(m+1)*16^k := by
      calc 4*(8*(m+1)*16^k -1)+3+1 = 4*((8*(m+1)*16^k -1)+1) := by ring
        _ = 4*(8*(m+1)*16^k) := by rw [hK]
        _ = 32*(m+1)*16^k := by ring
    omega
  let b : ℕ → ZMod 512 := fun j =>
    (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ) : ZMod 512)
  let H : ℕ → ℕ → ZMod 512 := fun hh tt =>
    (Matrix.of (fun i j : Fin tt => b (i.val+j.val+hh))).det
  let R : ℕ → ZMod 512 := fun tt => H 4 (tt-2) * Ring.inverse (H 0 tt)
  have Hcast : ∀ hh tt : ℕ, H hh tt = ((LUMoment.hankel DiatomicRep.b hh tt).det : ZMod 512) := by
    intro hh tt
    have hm := RingHom.map_det (Int.castRingHom (ZMod 512)) (LUMoment.hankel DiatomicRep.b hh tt)
    have e : Matrix.of (fun i j : Fin tt => b (i.val+j.val+hh)) =
        (Int.castRingHom (ZMod 512)).mapMatrix (LUMoment.hankel DiatomicRep.b hh tt) := by
      ext i j
      simp only [b, LUMoment.hankel, DiatomicRep.b, DiatomicLift.t, RingHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.of_apply]
      rfl
    change (Matrix.of (fun i j : Fin tt => b (i.val+j.val+hh))).det = _
    rw [e]
    exact hm.symm
  have mult : R (16^k*n0) = (9 : ZMod 512)^k * R n0 := by
    dsimp [R, H, b, n0]
    simpa using stern_diatomic_filtered_sixteen_multiplier m k
  have hgapK : DiatomicRay.gap (8*K+6) ≠ 0 := by
    intro hzero
    have hgap_new : DiatomicRay.gap (16^k*n0 -2) = 0 := by
      rw [← e_gap_order]
      exact hzero
    have hHnew : H 4 (16^k*n0 -2) = 0 := by
      rw [Hcast]
      change ((DiatomicRay.gap (16^k*n0 -2) : ℤ) : ZMod 512) = 0
      rw [hgap_new]
      simp
    have hRnew : R (16^k*n0) = 0 := by
      dsimp [R]
      rw [hHnew]
      simp
    have hprod : (9 : ZMod 512)^k * R n0 = 0 := by
      rw [← mult]
      exact hRnew
    have hu9 : IsUnit ((9 : ZMod 512)^k) :=
      (DiatomicCube.Scheme.unit9 (D := (9:ℤ)) (by norm_num)).pow k
    have hR0 : R n0 = 0 := by
      have h' : (9 : ZMod 512)^k * R n0 = (9 : ZMod 512)^k * 0 := by
        simpa using hprod
      exact hu9.mul_left_cancel h'
    have hdunit : IsUnit (H 0 n0) := by
      rw [Hcast]
      apply DiatomicCube.Scheme.unit9
      apply DiatomicRay.oddD
      have e4 : n0 = 4 * (16*(m+1)) := by dsimp [n0]; ring
      rw [e4]; omega
    have hH4init : H 4 (n0-2) = 0 := by
      have hinv := Ring.inverse_mul_cancel (H 0 n0) hdunit
      change H 4 (n0-2) * Ring.inverse (H 0 n0) = 0 at hR0
      calc H 4 (n0-2)
          = H 4 (n0-2) * 1 := by rw [mul_one]
        _ = H 4 (n0-2) * (Ring.inverse (H 0 n0) * H 0 n0) := by rw [hinv]
        _ = (H 4 (n0-2) * Ring.inverse (H 0 n0)) * H 0 n0 := by ring
        _ = 0 * H 0 n0 := by rw [hR0]
        _ = 0 := by ring
    have hcast_init : ((DiatomicRay.gap (n0-2) : ℤ) : ZMod 512) = 0 := by
      change ((LUMoment.hankel DiatomicRep.b 4 (n0-2)).det : ZMod 512) = 0
      rw [← Hcast]
      exact hH4init
    have hdvd : (512:ℤ) ∣ (LUMoment.hankel DiatomicRep.b 4 (n0-2)).det :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 512).mp hcast_init
    apply h
    dsimp [n0] at hdvd
    exact hdvd
  have hmain : (LUMoment.hankel (fun j => (sternDiatomic j:ℚ)) (2^(r+3))
      (2^(r+2)*(4*K+3)+1)).det ≠ 0 := by
    have t : (LUMoment.hankel DiatomicBlocks.t 4 (8*K+6)).det ≠ 0 := by
      apply DiatomicHalf.transfer 4 (8*K+6)
      have hg' : (LUMoment.hankel (fun j => (DiatomicBinary.half j : ℤ)) 4 (8*K+6)).det ≠ 0 := by
        simpa [DiatomicRay.gap, DiatomicRep.b, DiatomicLift.t] using hgapK
      exact hg'
    intro hz
    have d := (stern_diatomic_half_grid_equivalence r (4*K+3)).mp hz
    have harg : 4*(4*K+3)+1 = 2*(8*K+6)+1 := by omega
    have d' : (LUMoment.hankel (fun j => (sternDiatomic j:ℚ)) 8 (2*(8*K+6)+1)).det = 0 := by
      rw [← harg]
      exact d
    have o := (DiatomicBlocks.odd_iff 4 (8*K+6)).mp d'
    have h4 : (LUMoment.hankel (fun j => (sternDiatomic j:ℚ)) 4 (8*K+6+1)).det = 0 :=
      o.resolve_right t
    have v := (stern_diatomic_fourth_shift_vanishing_iff (8*K+7)).mp h4
    rcases v with ⟨i, hi, -⟩
    omega
  have harg2 : 2^(r+2)*(4*K+3)+1 = 2^(r+2)*(32*(m+1)*16^k -1)+1 := by rw [e_order]
  rw [← harg2]
  exact hmain
