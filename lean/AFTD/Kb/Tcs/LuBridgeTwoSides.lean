import AFTD.Prelude
import AFTD.Kb.Tcs.LuTwoRawWindows
import AFTD.Kb.Tcs.LuBridgeHeadTarget
import AFTD.Kb.Tcs.LuBridgeHeadTransport
import AFTD.Kb.Tcs.LuBridgePrescribedFirst
import AFTD.Kb.Tcs.LuBridgeCompletionTest
import AFTD.Kb.Tcs.LuGirthCentralBridgeIff
import AFTD.Kb.Tcs.LuPivotNormCofactorTest
import AFTD.Kb.Tcs.LuPivotNormResidue
import AFTD.Kb.Tcs.LuPivotNormRecords
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuPooledPrefixBalance

/-!
# lu_bridge_two_sides

Topic: graphs   Node: a151d7164ffc

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Simultaneously imposing local data on both fractions of lu_bridge_completion_test.

Let q≥5 be odd, K nonzero and assume a split linear place for n=2m+1. Use the parameters for lu_two_raw_windows with 2(k+1)+b≤r. Write m=k+1+e. At any monic W=X(X^k+p), p below k, prescribe a numerator A below k+1 passing history 2k+1. Also prescribe the first b+1 coefficients of degree-e f, beginning with a nonzero coefficient, via Z and the first b negative powers of B/f by V/X^b. There is a monic degree-m Q giving all four bridge identities with these data. The initial 2k+2 tests of the first fraction at Q pass. The b tests of B/f are equivalent to those at V/X^b. The full condition is exactly the history at B/f through 2(e−1).
-/

set_option maxHeartbeats 2200000

open Polynomial LUCurve LUGlue LUPivotNorm LUPoly LUCount LUCover in
theorem lu_bridge_two_sides {F : Type} [Field F] [Fintype F] {K : F}
    {a t N j D m r : ℕ}
    (h2 : (2:F) ≠ 0) (hq : 5 ≤ Nat.card F) (hk : K ≠ 0)
    (base : (splitPrimes (2*m+1) K 1).Nonempty)
    (ha : 2 ≤ a) (ht : 0 < t) (hr : r ≤ t*a) (sp : 2*(t*a) ≤ j)
    (hl : 100*(a+1+r) ≤ N) (hj : N ≤ j) (hn : j ≤ 2*m+1)
    (hd : 2050*N ≤ D) (len : t*a+D+j=m)
    (field : 100*(2*m+1) ≤ Nat.card F^(a/2))
    (room : 18432*Nat.card F^(3*r) ≤ 2^t)
    {k e b : ℕ} (sum : k+1+e=m) (space : 2*(k+1)+b ≤ r)
    {p A Z V : F[X]} (hp : Low p k) (low : Low A (k+1))
    (pass : history (2*k+1) (X*(X^k+p)) A) (hz : Z.degree=↑e) (hv : Low V b) :
    ∃ Q f B E T R S : F[X], Q.Monic ∧ Q.natDegree=m ∧
      f.degree=↑e ∧ Low (f-Z) (e-b) ∧ Low (X^b*(B-f)-V*f) e ∧
      system X 1 f (X^k+p) (C K) (X^m) Q A B E T R S ∧
      history (2*k+2) Q (f*R+A*T) ∧
      (history b f B ↔ history b (X^b) V) ∧
      (prior m (m-1) Q (f*R+A*T) ↔ history (2*(e-1)) f B) := by
  classical
  let W := X*(X^k+p)
  have wm : W.Monic := monic_X.mul (mon hp).1
  have wd : W.natDegree=k+1 := by
    rw [show W=X*(X^k+p) from rfl,natDegree_mul X_ne_zero (mon hp).1.ne_zero,
      natDegree_X,(mon hp).2,Nat.add_comm]
  obtain ⟨M,mm,md,aim⟩ := lu_bridge_head_target (by omega : 0<k+1) sum
    (by omega : b ≤ m) wm wd low hv hz
  obtain ⟨Q,q,hq',roots⟩ := lu_two_raw_windows h2 hq hk base ha ht hr sp hl hj hn hd len field room
    M (mem_mons.mpr ⟨mm,md⟩)
  obtain ⟨qm,qd⟩ := mem_mons.mp q
  have qdeg : Q.degree=↑m := (degree_eq_natDegree qm.ne_zero).trans (by rw [qd])
  have hits (L : F[X]) : ∃ U : F[X], Q ∣ H (2*m+1) K U ∧ Low (U-L) (m-r) := by
    have lt : (L%Q).degree<↑m := by rw [←qdeg]; exact degree_mod_lt _ qm.ne_zero
    obtain ⟨Y,hy,y⟩ := roots _ (mem_small.mpr lt)
    obtain ⟨J,eq⟩ := LUPoly.rem L Q
    refine ⟨Y+Q*J,H_dvd ((mem_sol qm.ne_zero).mp hy).2 ⟨J,by ring⟩,?_⟩
    rw [show Y+Q*J-L=Y-L%Q by linear_combination -eq]
    exact (degree_lt_iff_coeff_zero ..).mp y
  obtain ⟨L,h⟩ := LUPoly.rem (Q*A+Z) W
  have lo : Low ((Q*A+Z)%W) (k+1) := by
    apply (degree_lt_iff_coeff_zero ..).mp
    rw [←wd,←degree_eq_natDegree wm.ne_zero]
    exact degree_mod_lt _ wm.ne_zero
  obtain ⟨U,u,hu⟩ := hits L
  rw [H,show (2*m+1)%2=1 by omega,show (2*m+1)/2=m by omega,pow_one] at u
  let f := W*U-Q*A
  have hf : Low (f-Z) (e-b) := by
    rw [show f-Z=W*(U-L)-(Q*A+Z)%W by unfold f;linear_combination -h]
    exact LUHeads.sub_low ((mul_low wd.le hu).mono (by omega)) (lo.mono (by omega))
  have fd : f.degree=↑e := by
    have h0 : (f-Z).degree<Z.degree := by
      rw [hz]
      exact (degree_lt_iff_coeff_zero ..).mpr (hf.mono (by omega))
    simpa only [sub_add_cancel,hz] using degree_add_eq_right_of_degree_lt h0
  have co : IsCoprime W A :=
    numerator_unit wm.ne_zero wd (by rw [show k+1=(2*k+1+1)/2 by omega];exact pass.1)
  have eq : W*U-f=Q*A := sub_sub_cancel _ _
  obtain ⟨B,E,T,R,S,sys,u',_⟩ := extract (x:=X) (y:=1) (by rw [one_mul];exact co)
    (mon hp).1.ne_zero eq (K:=C K) (L:=X^m) (by rw [mul_one];exact u)
  have other := (rebuild sys).2.1
  rw [one_mul,←u'] at other
  have near := lu_bridge_head_transport (by omega : 0<k+1) sum (by omega : b ≤ e)
    wd (by rw [(mon hp).2]) low hv qd (natDegree_eq_of_degree_eq_some fd) aim
    (Low.mono (a:=m-r) ((degree_lt_iff_coeff_zero ..).mp hq') (by omega)) hf eq other
  have lo' : Low f (e+1) := (degree_lt_iff_coeff_zero ..).mp (by rw [fd];exact_mod_cast Nat.lt_succ_self e)
  have top : f.coeff e ≠ 0 := by
    rw [←natDegree_eq_of_degree_eq_some fd]
    exact leadingCoeff_ne_zero.mpr (by intro h;rw [h,degree_zero] at fd;simpa using fd)
  refine ⟨Q,f,B,E,T,R,S,qm,qd,fd,hf,near,sys,?_,?_,
    (lu_bridge_completion_test hk sum (by omega) hp fd qdeg sys pass).2⟩
  · rw [←u']
    exact middle qdeg sum hp lo' top eq pass
  have mod : history b f B ↔ history b f (B-f) := by
    simpa [sub_eq_add_neg] using (same_mod (r:=b) f B (-1))
  rw [mod]
  apply same_history fd (degree_X_pow _) (by omega) (by omega)
  rwa [Nat.add_sub_cancel]
