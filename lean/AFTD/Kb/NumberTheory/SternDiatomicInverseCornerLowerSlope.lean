import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicFilteredStepTwoCurvature
import AFTD.Kb.NumberTheory.SternDiatomicMomentDoubling
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerPeriodicCoefficients
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerResponseSum
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses

/-!
# stern_diatomic_inverse_corner_lower_slope

Topic: elementary_number_theory   Node: 848332ffcb9b

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Multiplier for the normalized shift-four half-filter determinant.

At exponent u and natural m take the unshifted Hankel matrix of order 8(m+1) times 2^u on the floor of half the sum of three consecutive diatomic values, modulo 256. Let C(u) be the zero-based (1,1) entry of its inverse, as given by DiatomicBatch.corner 7 m u 1 1. For any natural exponent a at least six, C(a+2)−C(a) is 128.
-/

theorem stern_diatomic_inverse_corner_lower_slope (m a : ℕ) (ha : 6≤a) :
    DiatomicBatch.corner 7 m (a+2) 1 1 - DiatomicBatch.corner 7 m a 1 1 = (128:ZMod 256) := by
  obtain ⟨p,rfl⟩:=Nat.exists_eq_add_of_le' (show 3≤a by omega)
  have h : 3≤p := by omega
  obtain ⟨d,hd⟩ : ∃ d : DiatomicRay.Frame (DiatomicBatch.order m p), DiatomicCube.Aligned d := by
    obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le' (show 1≤p by omega)
    let k:=2^s*(m+1)-1
    have hk : k+1=2^s*(m+1):=Nat.sub_add_cancel (show 0<2^s*(m+1) by positivity)
    rw [show DiatomicBatch.order m (s+1)=8*k+8 by
      unfold DiatomicBatch.order
      rw [pow_succ,show 8*k+8=8*(k+1) by ring,hk];ring]
    exact DiatomicCube.alignedFrame k
  obtain ⟨t⟩:=DiatomicCube.fill d hd
  obtain ⟨Ml,Mh,Mg,Mt⟩:=t.allMute h
  have f:=stern_diatomic_inverse_corner_response_sum t Ml Mh Mg Mt
  have g:=(CharP.intCast_eq_zero_iff (ZMod 256) 256 _).mpr f
  push_cast at g
  have hL : IsUnit (d.L:ZMod 256) := by
    simpa using (DiatomicCube.Scheme.unit9 d.odd).map
      (ZMod.castHom (by decide : 256 ∣ 512) (ZMod 256))
  have w : (d.L:ZMod 256)^2*128=128 := by
    have ho:=d.odd
    obtain ⟨y,hy⟩:=(show (2:ℤ) ∣ d.L-1 by omega)
    rw [sub_eq_iff_eq_add] at hy
    rw [hy]
    push_cast
    have c : (256:ZMod 256)=0:=by decide
    linear_combination (2*(y:ZMod 256)^2+2*y)*c
  apply (hL.pow 2).mul_right_inj.mp
  change (d.L:ZMod 256)^2*(DiatomicBatch.corner 7 m (p+5) 1 1 -
      DiatomicBatch.corner 7 m (p+3) 1 1) = _
  rw [←t.reading h,w]
  exact sub_eq_zero.mp g
