import AFTD.Prelude
import AFTD.Kb.Tcs.LuRunFromCode
import AFTD.Kb.Tcs.LuRootBinaryPacking
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuPrescribedRootWindow
import AFTD.Kb.Tcs.LuTwoSplitPrimeCodes
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow
import AFTD.Kb.Tcs.LuRootInverseResidues
import AFTD.Kb.Tcs.LuManyIrreducibles

/-!
# lu_shift_growing_prefix

Topic: graphs   Node: a84397c629eb

Provenance: helper lemma. Campaign bottleneck for OP-3475, arXiv:2612.15984, Conjecture 1. Obtain unbounded initial runs at fixed field size via simultaneous coefficient prescription. Experiment 61088.

Over any finite field with 2 nonzero of order q, let j,t,s,n be natural with j≥2, 0<2s≤jt, 32tj+2<floor(n/2), q^floor(j/2)≥100n and 8nq^(2s)<2^(2t). A compressed monic of degree floor((n−1)/2) has a root at K=−1 passing the first 2s splits. This asks for both parities of n.
-/

open Polynomial LUMark LUCount in
theorem lu_shift_growing_prefix {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    {n j t s : ℕ} (hj : 2 ≤ j) (hs : 0 < s)
    (len : 2*s ≤ j*t) (cap : 32*t*j+2 < n/2) (field : 100*n ≤ Nat.card F^(j/2))
    (room : 8*n*Nat.card F^(2*s) < 2^(2*t)) :
    ∃ D : F[X], D.Monic ∧ D.natDegree+LUCount.c n=n/2 ∧
      (cutRoots n (-1:F) (2*s) D).Nonempty := by
  classical
  obtain ⟨W,hw,dist⟩ := lu_root_binary_packing t
  have hc : LUCount.c n ≤ 1 := by unfold LUCount.c;omega
  have hn : 0 < n/2 := by omega
  have hX : ∃ Z : F[X], X^(LUCount.c n) ∣ H n (-1:F) Z := by
    refine ⟨1,?_⟩
    rcases (show n%2=0 ∨ n%2=1 by omega) with e|e
    · simp [LUCount.c,e,H,show 1 < n by omega]
    · simp [LUCount.c,e]
  apply lu_run_from_code h2 (neg_ne_zero.mpr one_ne_zero) hX hj hs len cap field room W hw dist
  intro P p0 d
  apply lu_root_inverse_residues p0
  rw [Nat.mul_assoc] at cap d
  omega
