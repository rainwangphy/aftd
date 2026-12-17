import AFTD.Prelude
import AFTD.Kb.Tcs.LuBridgeTwoSides
import AFTD.Kb.Tcs.LuBridgeCompletionTest
import AFTD.Kb.Tcs.LuGirthCentralBridgeIff
import AFTD.Kb.Tcs.LuPivotNormCofactorTest
import AFTD.Kb.Tcs.LuPivotNormResidue
import AFTD.Kb.Tcs.LuPivotNormRecords
import AFTD.Kb.Tcs.LuPowerSplitPair
import AFTD.Kb.Tcs.LuSplitReversal
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuPooledPrefixBalance

/-!
# lu_bridge_mirror_windows

Topic: graphs   Node: aef2b79f62b8

Provenance: helper lemma. OP-3475, arXiv:2612.15984 Conjecture 1. Independent control of both orientations of the complementary fraction in the polynomial bridge.

Under the same size, field and splitting hypotheses as lu_bridge_two_sides, prescribe an initial history of length 2k+1 on A/W at W=X(X^k+p) and take E below k+1 with AE congruent to −1 modulo W. Independently prescribe V and Y below b. One can realize both B/f=1+V/X^b and T/f=1+Y/X^b through b slots at infinity in the same bridge. The initial 2k+2 tests at Q pass and the b tests at each end of f agree with the models having denominator X^b. If Y passes then it suffices and is necessary to test B/f through 2(e−1)−b for full survival of the original root.
-/

set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
namespace LUMirrorHead
open Polynomial LUCover LUCurve LUGlue LUHeads LUPivotNorm LUGap
variable {F : Type} [Field F] {W g A B E V Y Q f T R S Z : F[X]} {K : F}
  {m d e b : ℕ}
noncomputable section

def form (b : ℕ) (W A V : F[X]) := W*(X^b+V)+X^b*A

lemma order {P H : F[X]} {a : ℕ} (mp : P.Monic) (dp : P.natDegree = a)
    (lo : Low H a) : (P+H).Monic ∧ (P+H).natDegree=a := by
  have eq : P.degree=↑a := (degree_eq_natDegree mp.ne_zero).trans (by rw [dp])
  have h : H.degree<P.degree := by rw [eq];exact (degree_lt_iff_coeff_zero ..).mpr lo
  exact ⟨mp.add_of_left h, natDegree_eq_of_degree_eq_some ((degree_add_eq_left_of_degree_lt h).trans eq)⟩

lemma dim (mw : W.Monic) (dw : W.natDegree=d) (la : Low A d) (lv : Low V b) :
    (form b W A V).Monic ∧ (form b W A V).natDegree=d+b := by
  apply order (mw.mul (mon lv).1)
  · rw [natDegree_mul mw.ne_zero (mon lv).1.ne_zero,dw,(mon lv).2]
  rw [Nat.add_comm]
  exact mul_low (natDegree_X_pow b).le la

lemma denom (hd : 0<d) (mw : W.Monic) (dw : W.natDegree=d) (la : Low A d) (lv : Low V b)
    (le' : Low E d) (ly : Low Y b) :
    (form b W A V * form b W E Y + X^(2*b)).Monic ∧
    (form b W A V * form b W E Y + X^(2*b)).natDegree = 2*(d+b) := by
  obtain ⟨mh,dh⟩ := dim mw dw la lv
  obtain ⟨mg,dg⟩ := dim mw dw le' ly
  apply order (mh.mul mg)
  · rw [natDegree_mul mh.ne_zero mg.ne_zero,dh,dg,two_mul]
  apply low_of_deg
  rw [natDegree_X_pow];omega

def aimed (m d b : ℕ) (W A V E Y Z : F[X]) :=
  Low (X^(m+2*b)*W-(form b W A V * form b W E Y + X^(2*b))*Z) (m+d+b)

lemma target (hd : 0<d) (sum : d+e=m) (space : d+b ≤ e)
    (mw : W.Monic) (dw : W.natDegree=d) (la : Low A d) (lv : Low V b)
    (le' : Low E d) (ly : Low Y b) :
    ∃ Z : F[X], Z.degree=↑e ∧ aimed m d b W A V E Y Z := by
  let N := form b W A V * form b W E Y + X^(2*b)
  let P := X^(m+2*b)*W
  have dp : P.natDegree=m+2*b+d := by
    rw [show P=X^(m+2*b)*W from rfl,natDegree_mul (pow_ne_zero _ X_ne_zero) mw.ne_zero,
      natDegree_X_pow,dw]
  have mp : P.Monic := (monic_X_pow _).mul mw
  have mn : N.Monic := (denom hd mw dw la lv le' ly).1
  have dn : N.natDegree=2*(d+b) := (denom hd mw dw la lv le' ly).2
  refine ⟨P /ₘ N,?_,?_⟩
  · have nz : P /ₘ N ≠ 0 := by
      intro z
      have i := (divByMonic_eq_zero_iff mn).mp z
      rw [degree_eq_natDegree mp.ne_zero,degree_eq_natDegree mn.ne_zero,dp,dn] at i
      have j : m+2*b+d<2*(d+b) := by exact_mod_cast i
      omega
    rw [degree_eq_natDegree nz,natDegree_divByMonic P mn,dn,dp,show m+2*b+d-2*(d+b)=e by omega]
  change Low (P-N*(P /ₘ N)) (m+d+b)
  rw [← modByMonic_eq_sub_mul_div P N]
  have v := degree_modByMonic_lt P mn
  rw [degree_eq_natDegree mn.ne_zero,dn] at v
  exact (show Low (P %ₘ N) (2*(d+b)) from (degree_lt_iff_coeff_zero ..).mp v).mono (by omega)

lemma adjust {E' R' : F[X]} (s : system X 1 f g (C K) (X^m) Q A B E' T R' S)
    (eq : X*g*R=1+A*E) :
    ∃ T' S', system X 1 f g (C K) (X^m) Q A B E T' R S' ∧ f*R+A*T'=f*R'+A*T := by
  obtain ⟨u,v,w,z⟩ := s
  simp only [one_mul] at u v w
  let J := E'*R-E*R'
  have a : E'-E=X*g*J := by unfold J;linear_combination E*u - E'*eq
  have c : R'-R=A*J := by unfold J;linear_combination R*u - R'*eq
  refine ⟨T+f*J,S+X*B*J,⟨by rwa [one_mul],?_,?_,?_⟩,?_⟩
  · rw [one_mul];linear_combination v
  · rw [one_mul];linear_combination w+f*a
  · linear_combination z+f*c+B*a
  linear_combination -f*c

lemma cancel {P H : F[X]} {a c : ℕ} (hp : P≠0) (dp : P.natDegree=a)
    (low : Low (P*H) (a+c)) : Low H c := by
  by_cases z : H=0
  · intro i _;simp [z]
  have q := low.deg (mul_ne_zero hp z)
  rw [natDegree_mul hp z,dp] at q
  exact low_of_deg (by omega)

lemma carry (hd : 0<d) (sum : d+e=m) (space : d+b ≤ e)
    (mw : (X*g).Monic) (dw : (X*g).natDegree=d) (dg : g.natDegree+1=d)
    (la : Low A d) (lv : Low V b) (le' : Low E d) (ly : Low Y b)
    (fd : f.degree=↑e) (sys : system X 1 f g (C K) (X^m) Q A B E T R S)
    (aim : aimed m d b (X*g) A V E Y Z) (front : Low (f-Z) (e-b))
    (side : Low (X^b*(B-f)-V*f) e) :
    Low (X^b*(T-f)-Y*f) e := by
  let W := X*g
  let H := form b W A V
  let G := form b W E Y
  let D := A*f+B*W
  have fn : f ≠ 0 := by intro z;rw [z,degree_zero] at fd;simpa using fd
  have df := natDegree_eq_of_degree_eq_some fd
  have mx : ((X:F[X])^b).Monic := monic_X_pow _
  have dx : ((X:F[X])^b).natDegree=b := natDegree_X_pow _
  have dh : H.natDegree=d+b := (dim mw dw la lv).2
  have dg' : G.natDegree=d+b := (dim mw dw le' ly).2
  have nh : H≠0 := (dim mw dw la lv).1.ne_zero
  have dn : (H*G+X^(2*b)).natDegree=2*(d+b) := (denom hd mw dw la lv le' ly).2
  have subD : Low (X^b*D-H*f) m := by
    rw [show X^b*D-H*f=W*(X^b*(B-f)-V*f) by unfold D H form;ring,←sum]
    exact mul_low dw.le side
  have deg : (X^b*D).degree=↑(m+b) := by
    have eq : (H*f).degree=↑(m+b) := by
      rw [degree_eq_natDegree (mul_ne_zero nh fn),natDegree_mul nh fn,dh,df,show d+b+e=m+b by omega]
    have lt : (X^b*D-H*f).degree<(H*f).degree := by
      rw [eq]
      exact (degree_lt_iff_coeff_zero ..).mpr (subD.mono (by omega))
    simpa only [sub_add_cancel,eq] using degree_add_eq_right_of_degree_lt lt
  have nd : D≠0 := by intro v;rw [v,mul_zero,degree_zero] at deg;exact (WithBot.bot_lt_coe (m+b)).ne deg
  have dd := natDegree_eq_of_degree_eq_some deg
  rw [natDegree_mul mx.ne_zero nd,dx] at dd
  let L := X^(m+b)*W-X^b*f-G*D
  have hl : Low L (m+d) := by
    apply cancel mx.ne_zero dx
    rw [show X^b*L = (X^(m+2*b)*W-(H*G+X^(2*b))*Z)
        -(H*G+X^(2*b))*(f-Z)-G*(X^b*D-H*f) by
      unfold L;rw [show m+2*b=(m+b)+b by omega,pow_add X (m+b) b,two_mul,pow_add];ring]
    exact sub_low (sub_low ((show Low _ (m+d+b) from aim).mono (by omega))
      ((mul_low dn.le front).mono (by omega))) ((mul_low dg'.le subD).mono (by omega))
  have op := (rebuild sys).2.2.2
  simp only [one_mul] at op
  have sq := sys.2.2.1
  rw [one_mul] at sq
  have eq : D*W*(X^b*(T-f)-Y*f)=f*L-X^b*C K*W*g := by
    unfold L D G form W
    rw [pow_add]
    linear_combination X^b*op - X^b*(A*f+B*(X*g))*sq
  apply cancel (mul_ne_zero nd mw.ne_zero) (show (D*W).natDegree=m+d by
    rw [natDegree_mul nd mw.ne_zero,dw];omega)
  rw [eq]
  apply sub_low ((mul_low df.le hl).mono (by omega))
  apply low_of_deg
  refine lt_of_le_of_lt natDegree_mul_le ?_
  refine lt_of_le_of_lt (Nat.add_le_add_right natDegree_mul_le g.natDegree) ?_
  have v : (X^b*C K).natDegree ≤ b := by
    simpa only [natDegree_X_pow,natDegree_C,Nat.add_zero] using
      (natDegree_mul_le (p:=(X:F[X])^b) (q:=C K))
  change (X^b*C K).natDegree+W.natDegree+g.natDegree < m+d+e
  change W.natDegree=d at dw
  omega
end
end LUMirrorHead

namespace LUMirrorHead
open Polynomial LUPivotNorm LUGap
lemma trim {F : Type} [Field F] {K : F} {f B T S : F[X]} {e b : ℕ}
    (hk : K≠0) (he : 0<e) (small : b ≤ e-1) (fd : f.natDegree=e)
    (eq : 1*f*S=C K+X*B*T) (pass : history b f T) :
    history (2*(e-1)) f B ↔ history (2*(e-1)-b) f B := by
  have v : f ∣ B*(X*T)-C (-K) := ⟨S,by rw [map_neg];linear_combination -eq⟩
  have w : f ∣ X*B*T-C (-K) := ⟨S,by rw [map_neg];linear_combination -eq⟩
  have u (P R : F[X]) (h : f ∣ P*R-C (-K)) {s : ℕ} (sz : s ≤ e-1) :
      splitTest f P f.natDegree ↔ splitTest f P s ∧ splitTest f R (e-1-s) :=
    lu_split_reversal (neg_ne_zero.mpr hk) h (by omega) (by omega) (by
      by_cases ez : e=0 <;> omega)
  have v0 := u _ _ v (s:=e-1) le_rfl
  have w0 := u _ _ w (s:=e-1) le_rfl
  have v1 := u _ _ v (s:=(2*(e-1)-b+1)/2) (by omega)
  have w1 := u _ _ w (s:=(2*(e-1)-b)/2) (by omega)
  rw [show e-1-(2*(e-1)-b+1)/2=b/2 by omega] at v1
  rw [show e-1-(2*(e-1)-b)/2=(b+1)/2 by omega] at w1
  have zero (Y : F[X]) : splitTest f Y (e-1-(e-1)) := by
    rw [Nat.sub_self]
    exact LUNil.zero_split _ _ (by intro z;rw [z,natDegree_zero] at fd;omega)
  rw [and_iff_left (zero _)] at v0 w0
  rw [and_iff_left pass.2] at v1
  rw [and_iff_left pass.1] at w1
  unfold history
  rw [show (2*(e-1)+1)/2=e-1 by omega,show 2*(e-1)/2=e-1 by omega,← v0,← w0,v1,w1]

end LUMirrorHead

open Polynomial LUCurve LUGlue LUPivotNorm LUPoly LUCount LUCover in
theorem lu_bridge_mirror_windows {F : Type} [Field F] [Fintype F] {K : F}
    {a t N j D m r : ℕ}
    (h2 : (2:F) ≠ 0) (hq : 5 ≤ Nat.card F) (hk : K ≠ 0)
    (base : (splitPrimes (2*m+1) K 1).Nonempty)
    (ha : 2 ≤ a) (ht : 0 < t) (hr : r ≤ t*a) (sp : 2*(t*a) ≤ j)
    (hl : 100*(a+1+r) ≤ N) (hj : N ≤ j) (hn : j ≤ 2*m+1)
    (hd : 2050*N ≤ D) (len : t*a+D+j=m)
    (field : 100*(2*m+1) ≤ Nat.card F^(a/2))
    (room : 18432*Nat.card F^(3*r) ≤ 2^t)
    {k e b : ℕ} (sum : k+1+e=m) (space : 2*(k+1)+b ≤ r)
    {p A E V Y : F[X]} (hp : Low p k) (la : Low A (k+1))
    (pass : history (2*k+1) (X*(X^k+p)) A) (le' : Low E (k+1))
    (inv : X*(X^k+p) ∣ 1+A*E) (lv : Low V b) (ly : Low Y b) :
    ∃ Q f B T R S : F[X], Q.Monic ∧ Q.natDegree=m ∧ f.degree=↑e ∧
      Low (X^b*(B-f)-V*f) e ∧ Low (X^b*(T-f)-Y*f) e ∧
      system X 1 f (X^k+p) (C K) (X^m) Q A B E T R S ∧
      history (2*k+2) Q (f*R+A*T) ∧
      (history b f B ↔ history b (X^b) V) ∧
      (history b f T ↔ history b (X^b) Y) ∧
      (history b (X^b) Y →
        (prior m (m-1) Q (f*R+A*T) ↔ history (2*(e-1)-b) f B)) := by
  classical
  have lim : k+1+b ≤ e := by omega
  have mw := monic_X.mul (mon hp).1
  have dw : (X*(X^k+p)).natDegree=k+1 := by
    rw [natDegree_mul X_ne_zero (mon hp).1.ne_zero,natDegree_X,(mon hp).2,Nat.add_comm]
  obtain ⟨Z,hz,z⟩ := LUMirrorHead.target (by omega : 0<k+1) sum lim mw dw la lv le' ly
  obtain ⟨Q,f,B,E',T',R',S',qm,qd,fd,front,side,sys,hp0,hp1,hp2⟩ :=
    lu_bridge_two_sides h2 hq hk base ha ht hr sp hl hj hn hd len field room
      sum space hp la pass hz lv
  obtain ⟨R,eq⟩ := inv
  obtain ⟨T,S,s,a⟩ := LUMirrorHead.adjust sys eq.symm
  have y := LUMirrorHead.carry (by omega : 0<k+1) sum lim mw dw (by rw [(mon hp).2])
    la lv le' ly fd s z front side
  have histories : history b f T ↔ history b (X^b) Y := by
    have mod : history b f T ↔ history b f (T-f) := by
      simpa [sub_eq_add_neg] using (same_mod (r:=b) f T (-1))
    rw [mod]
    apply same_history fd (degree_X_pow _) (by omega) (by omega)
    rwa [Nat.add_sub_cancel]
  refine ⟨Q,f,B,T,R,S,qm,qd,fd,side,y,s,by rwa [a],hp1,histories,?_⟩
  intro h
  rw [a,hp2]
  exact LUMirrorHead.trim hk (by omega) (by omega) (natDegree_eq_of_degree_eq_some fd)
    s.2.1 (histories.mpr h)
