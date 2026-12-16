import AFTD.Prelude
import AFTD.Kb.Tcs.LuPivotNormCofactorTest
import AFTD.Kb.Tcs.LuPivotNormRecords
import AFTD.Kb.Tcs.LuPivotNormResidue
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuParitySplitIff
import AFTD.Kb.Tcs.LuGirthTerminalOverlapIff
import AFTD.Kb.Tcs.LuPooledTerminalOverlap
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LuSplitReversal
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuEdgeCycleExactSurvivors
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuPooledSurvivorCount
import AFTD.Kb.Tcs.C

/-!
# lu_girth_central_bridge_iff

Topic: graphs   Node: 5d7f3185f2fb

Provenance: original. Related work: OP-3475. Conjecture 1 of arXiv:2612.15984. Compare the half-word criterion in arXiv:2611.16470, lu_girth_factor_criterion, lu_edge_cycle_exact_survivors and lu_pivot_norm_cofactor_test. Experiments 63698, 63708 and 63716.

Let F be a finite field with (2 : F) nonzero. Take an integer m ≥ 2 and write n = 2m+1. The girth of the Lambda graph lazebnik_ustimenko_lambda_graph F (2n−4) is 2n if and only if there exist a nonzero K in F and a monic polynomial Q over F of natural degree m satisfying LUGlue.bridge m K Q. Existence of such K and Q also implies girth 2n for lazebnik_ustimenko_lambda_graph F (2n−5).
Here is the polynomial condition in LUGlue.bridge. Set r=m−2, k=⌊r/2⌋, x=X^(r mod 2), y=X^(1−r mod 2). Take polynomials p,f,A,B,E,T,R,S over F, with p below k, g=X^k+p and f below m−k with nonzero coefficient at m−k−1. Below j means every coefficient of index at least j vanishes. Require the four equations of LUGlue.system x y f g (C K) (X^m) Q A B E T R S. They say xgR=1+yAE, yfS=K+xBT, Q=yfE+xgT and X^m=fR+gS+AT+BE. Also require LUGlue.passes r (x*g) A and LUGlue.passes (r+1) (y*f) B. No coprimality between xg and yf is assumed.
For a length l, passes at denominator D and numerator H means clean at D,H through ⌈l/2⌉ and clean at D,XH through ⌊l/2⌋. Clean through j means j ≤ D.natDegree and for every pair of natural numbers a,b with sum D.natDegree and b ≤ j, the only u below a and v below b with D dividing u−Hv are u=v=0.
-/

set_option maxHeartbeats 3000000
namespace LUGlue
open Polynomial

variable {F : Type} [Field F] {x y f g Q A B E T R S U Z L K : F[X]}

def system (x y f g K L Q A B E T R S : F[X]) : Prop :=
  x*g*R = 1 + y*A*E ∧ y*f*S = K+x*B*T ∧ Q = y*f*E + x*g*T ∧
  L = f*R+g*S+A*T+B*E

lemma reverse (a : system x y f g K L Q A B E T R S) :
    system x y f g K L (y*f*A + x*g*B) E T A B R S := by
  obtain ⟨u,v,_,l⟩ := a
  exact ⟨by rw [u];ring,by rw [v];ring,rfl,by rw [l];ring⟩

lemma rebuild (a : system x y f g K L Q A B E T R S) :
    let U := f*R+A*T
    x*g*U-f=Q*A ∧ y*f*(L-U)-K*g=Q*B ∧
      x*y*U*(L-U)-K = Q*(x*R*B+y*S*A) ∧
      Q*(A*(y*f)+B*(x*g))=L*(y*f)*(x*g)-y*f^2-K*x*g^2 := by
  obtain ⟨u,v,q,l⟩ := a
  dsimp only
  have b : L-(f*R+A*T)=g*S+B*E := by rw [l];ring
  rw [b,q]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination f*u
  · linear_combination g*v
  · linear_combination (y*f*S-x*B*T)*u + v
  · linear_combination -y*f^2*u - x*g^2*v - y*f*x*g*l

lemma extract (co : IsCoprime (x*g) (y*A)) (gn : g≠0)
    (rel : x*g*U-f=Q*A) (root : Q ∣ x*y*U*(L-U)-K) :
    ∃ B E T R S, system x y f g K L Q A B E T R S ∧ U=f*R+A*T ∧ L-U=g*S+B*E := by
  obtain ⟨H,h⟩ := root
  obtain ⟨R,J,eq⟩ := co
  let E := -J
  have u : x*g*R = 1+y*A*E := by unfold E;linear_combination eq
  let T := R*Q-y*E*U
  let B := g*H-y*A*(L-U)
  let S := (L-U)*x*R-H*E
  have uq : Q=y*f*E+x*g*T := by unfold T;linear_combination -Q*u + y*E*rel
  have ul : U=f*R+A*T := by unfold T;linear_combination -U*u+R*rel
  have ur : L-U=g*S+B*E := by unfold S B;linear_combination -(L-U)*u
  have op : y*f*(L-U)-K*g=Q*B := by unfold B;linear_combination g*h-y*(L-U)*rel
  have v : y*f*S=K+x*B*T := by
    apply mul_left_cancel₀ gn
    linear_combination op - y*f*ur + B*uq
  exact ⟨B,E,T,R,S,⟨u,v,uq,by linear_combination ul + ur⟩,ul,ur⟩

end LUGlue

namespace LUGlue
open Polynomial LUPivotNorm LUCurve LUGap LUCount LUPoly LUHeads

variable {F : Type} [Field F] {Q U f p : F[X]} {K : F} {m r : ℕ}

def below (p : F[X]) (j : ℕ) : Prop := ∀ l, j ≤ l → p.coeff l = 0

def clean (D A : F[X]) (j : ℕ) : Prop :=
  j ≤ D.natDegree ∧ ∀ a b : ℕ, a+b=D.natDegree → b ≤ j → ∀ u v : F[X],
      below u a → below v b → D ∣ u-A*v → u=0 ∧ v=0

def passes (r : ℕ) (D A : F[X]) : Prop :=
  clean D A ((r+1)/2) ∧ clean D (X*A) (r/2)

def bridge (m : ℕ) (K : F) (Q : F[X]) : Prop :=
  let r := m-2
  let k := r/2
  let x := (X : F[X])^(r%2)
  let y := (X : F[X])^(1-r%2)
  ∃ p f A B E T R S : F[X],
    let g := X^k+p
    below p k ∧ below f (m-k) ∧ f.coeff (m-k-1) ≠ 0 ∧
    system x y f g (C K) (X^m) Q A B E T R S ∧
    passes r (x*g) A ∧ passes (r+1) (y*f) B

lemma lower {W A : F[X]} (h : history (r+1) W A) : history r W A := by
  have sub {u v : ℕ} {P : F[X]} (d : u ≤ v) (a : splitTest W P v) : splitTest W P u :=
    ⟨d.trans a.1,fun i j e l => a.2 i j e (l.trans d)⟩
  exact ⟨sub (by omega) h.1,sub (by omega) h.2⟩

lemma step {W A : F[X]} (h : history r W A) :
    history (r+1) W A ↔ splitTest W (X^(r%2)*A) (r/2+1) := by
  rcases (show r%2=0 ∨ r%2=1 by omega) with e|e
  · rw [history,e,pow_zero,one_mul,show (r+1+1)/2=r/2+1 by omega,
      show (r+1)/2=r/2 by omega]
    exact and_iff_left h.2
  rw [history,e,pow_one,show (r+1+1)/2=(r+1)/2 by omega,
    show (r+1)/2=r/2+1 by omega]
  exact and_iff_right (by rw [←show (r+1)/2=r/2+1 by omega];exact h.1)

lemma mon {k : ℕ} (h : Low p k) : (X^k+p).Monic ∧ (X^k+p).natDegree=k := by
  have hd := (degree_lt_iff_coeff_zero ..).mpr h
  exact ⟨monic_X_pow_add hd, natDegree_eq_of_degree_eq_some (by
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]),degree_X_pow])⟩

lemma transport (l : Q.degree=↑m) (hr : r+2=m)
    (hp : Low p (r/2)) (hf : Low f (m-r/2))
    {A : F[X]} (a : (X^(r%2)*(X^(r/2)+p))*U-f=Q*A) :
    history r Q U ↔ history r (X^(r%2)*(X^(r/2)+p)) A := by
  have h : (X^(r/2)+p).Monic ∧ (X^(r/2)+p).natDegree=r/2 := by
    exact mon hp
  have u : (X^(r%2)*(X^(r/2)+p)).degree=↑((r+1)/2) := by
    rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) h.1.ne_zero),
      natDegree_mul (pow_ne_zero _ X_ne_zero) h.1.ne_zero,natDegree_X_pow,h.2,
      show r%2 + r/2=(r+1)/2 by omega]
  apply same_history l u (by omega) le_rfl
  rw [show X^(r%2)*(X^(r/2)+p)*U-A*Q=f by linear_combination a,
    show m+(r+1)/2-r=m-r/2 by omega]
  exact hf

lemma opposed (l : Q.degree=↑m) (hr : r+2=m)
    (hp : Low p (r/2)) (hf : Low f (m-r/2)) (top : f.coeff (m-r/2-1)≠0)
    {B : F[X]} (b : (X^(1-r%2)*f)*(X^m-U)-C K*(X^(r/2)+p)=Q*B) :
    history (r+1) Q (X^m-U) ↔ history (r+1) (X^(1-r%2)*f) B := by
  have nf : f≠0 := by intro h;rw [h,coeff_zero] at top;contradiction
  have df := le_natDegree_of_ne_zero top
  have df' := hf.deg nf
  have v : (X^(1-r%2)*f).degree=↑(r/2+2) := by
    rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) nf),
      natDegree_mul (pow_ne_zero _ X_ne_zero) nf,natDegree_X_pow,
      show 1-r%2+f.natDegree=r/2+2 by omega]
  apply same_history l v (by omega) (by omega)
  rw [show X^(1-r%2)*f*(X^m-U)-B*Q=C K*(X^(r/2)+p) by linear_combination b]
  apply low_of_deg
  apply natDegree_mul_le.trans_lt
  rw [natDegree_C,(mon hp).2]
  omega

lemma extend_iff [Fintype F] (l : Q.degree=↑m) (hr : r+2=m)
    (hp : Low p (r/2)) (hf : Low f (m-r/2))
    (h : history r Q U) (dv : Q ∣ f-X^(r%2)*U*(X^(r/2)+p)) :
    history (r+1) Q U ↔ f.coeff (m-r/2-1)≠0 := by
  rw [step h]
  exact LUHeads.extension (LUPivotNorm.shift h)
    (show m-r/2-1+1+r/2=Q.natDegree by rw [natDegree_eq_of_degree_eq_some l];omega)
    (hf.mono (by omega)) hp dv

end LUGlue

open Polynomial LUGlue LUPivotNorm LUCurve LUGap LUCount LUPoly LUHeads in
theorem lu_central_bridge_iff {F : Type} [Field F] [Fintype F] {m : ℕ} (hm : 2 ≤ m)
    {K : F} {Q : F[X]} (l : Q.degree = ↑m) :
    (∃ U : F[X], Q ∣ X*U*(X^m-U)-C K ∧ prior m (m-1) Q U) ↔ bridge m K Q := by
  let r := m-2
  let k := r/2
  let x := (X:F[X])^(r%2)
  let y := (X:F[X])^(1-r%2)
  have hr : r+2=m := by unfold r;omega
  have xy : x*y=X := by
    unfold x y
    rw [←pow_add,show r%2+(1-r%2)=1 by omega,pow_one]
  rw [show m-1=r+1 by omega]
  constructor
  · rintro ⟨U,root,h,h'⟩
    have u := lower h
    obtain ⟨f,p,hf,hp,dv⟩ := LUHeads.solve l (LUPivotNorm.shift u)
      (show m-r/2+r/2=m by omega)
    have top := (extend_iff l hr hp hf u dv).mp h
    let g := X^k+p
    obtain ⟨A,hA⟩ := dvd_neg.mpr dv
    have eq : x*g*U-f=Q*A := by
      change -(f-x*U*g)=Q*A at hA
      rw [←hA];ring
    have first := (transport l hr hp hf eq).mp u
    have gn : g ≠ 0 := (mon hp).1.ne_zero
    have xn : x ≠ 0 := pow_ne_zero _ X_ne_zero
    have wd : (x*g).natDegree=(r+1)/2 := by
      rw [natDegree_mul xn gn, show x=X^(r%2) from rfl,natDegree_X_pow,
        show g.natDegree=r/2 from (mon hp).2]
      omega
    have co : IsCoprime (x*g) (y*A) :=
      numerator_unit (mul_ne_zero xn gn) wd (parity_other first)
    have prod : Q ∣ x*y*U*(X^m-U)-C K := by rw [xy];exact root
    obtain ⟨B,E,T,R,S,hs,eU,_⟩ := extract co gn eq prod
    have eq' : y*f*(X^m-U)-C K*g=Q*B := by rw [eU];exact (rebuild hs).2.1
    exact ⟨p,f,A,B,E,T,R,S,hp,hf,top,hs,first,(opposed l hr hp hf top eq').mp h'⟩
  · rintro ⟨p,f,A,B,E,T,R,S,hp,hf,top,hs,lo,hi⟩
    let g := X^k+p
    let U := f*R+A*T
    change system x y f g (C K) (X^m) Q A B E T R S at hs
    obtain ⟨eq,eq',root,_⟩ := rebuild hs
    have u : history r Q U := (transport l hr hp hf eq).mpr lo
    have dv : Q ∣ f-x*U*g := ⟨-A,by
      change x*g*U-f=Q*A at eq
      linear_combination -eq⟩
    exact ⟨U,⟨_,by rw [xy] at root;exact root⟩,(extend_iff l hr hp hf u dv).mpr top,
      (opposed l hr hp hf top eq').mpr hi⟩

namespace LUGlue
open Polynomial Finset LUPivotNorm LUCurve LUGap LUEdge LUCount LUPoly LUHeads LUMark
variable {F : Type} [Field F] [Fintype F] {Q U : F[X]} {m n : ℕ} {K : F}

lemma cut_test (hm : 2 ≤ m) (hk : K≠0) (qd : Q.natDegree=m) (qn : Q≠0)
    (h : Q ∣ X*U*(X^m-U)-C K) :
    splitTest (pack (2*m+1) (Q,U)).1 (pack (2*m+1) (Q,U)).2 (2*m+1-1) ↔
    prior m (m-1) Q U := by
  have v : Q ∣ U*(X*(X^m-U))-C K := by convert h using 1;ring
  have a := lu_split_reversal hk v (r:=m/2) (s:=(m-1)/2) (by omega) (by omega) (by omega)
  have b := lu_split_reversal hk h (r:=(m-1)/2) (s:=m/2) (by omega) (by omega) (by omega)
  have c : LUCount.c (2*m+1)=0 := by unfold LUCount.c;omega
  have e : (2*m+1)%2=1 := by omega
  unfold pack
  simp only [c,e,lu_parity_split_iff (show 1+0=1 from rfl) qn,pow_zero,one_mul,pow_one,
    show (2*m+1-1+1)/2=m by omega,show (2*m+1-1)/2=m by omega]
  rw [qd] at a b
  unfold prior history
  rw [a,b,show m-1+1=m by omega]
  tauto

lemma has_cut (hm : 2 ≤ m) (hk : K≠0) (q : Q.Monic) (qd : Q.natDegree=m) :
    (cutRoots (2*m+1) K (2*m+1-1) Q).Nonempty ↔ bridge m K Q := by
  classical
  have l : Q.degree=↑m := (degree_eq_natDegree q.ne_zero).trans (by rw [qd])
  rw [←lu_central_bridge_iff hm l]
  have root (Y : F[X]) : Y ∈ solutions (2*m+1) K (X^LUCount.c (2*m+1)*Q) ↔
      Y.degree<Q.degree ∧ Q ∣ X*Y*(X^m-Y)-C K := by
    rw [show LUCount.c (2*m+1)=0 by unfold LUCount.c;omega,pow_zero,one_mul,
      mem_sol q.ne_zero,LUCount.H,show (2*m+1)%2=1 by omega,
      show (2*m+1)/2=m by omega,pow_one]
  constructor
  · rintro ⟨U,hU⟩
    obtain ⟨d,a⟩ := mem_filter.mp hU
    have h := ((root U).mp d).2
    exact ⟨U,h,(cut_test hm hk qd q.ne_zero h).mp a⟩
  rintro ⟨U,h,a,b⟩
  obtain ⟨J,ej⟩ := LUPoly.rem U Q
  have h' : Q ∣ X*(U%Q)*(X^m-U%Q)-C K := by
    convert dvd_sub h (dvd_mul_of_dvd_left (show Q ∣ U-U%Q from ⟨J,ej⟩) (X*(X^m-U-U%Q))) using 1
    ring
  refine ⟨U%Q,mem_filter.mpr ⟨(root _).mpr ⟨degree_mod_lt U q.ne_zero,h'⟩,
    (cut_test hm hk qd q.ne_zero h').mpr ⟨?_,?_⟩⟩⟩
  · rw [same_mod Q (U%Q) J,show U%Q+Q*J=U by linear_combination -ej]
    exact a
  rw [same_mod Q (X^m-U%Q) (-J),show X^m-U%Q+Q*(-J)=X^m-U by linear_combination ej]
  exact b

open scoped Classical in
lemma mass (h2 : (2:F) ≠ 0) (hn : 3 ≤ n) :
    lu_pooled_survivor_count F n (n-3) =
      ∑ K ∈ univ.erase (0:F), ∑ D ∈ mons F (compressedWidth n),
        (cutRoots n K (n-1) D).card := by
  classical
  rw [LUGap.pooled_eq h2 hn]
  apply sum_congr rfl
  intro z hz
  rw [cut_card h2 hn]
  congr 1
  unfold LUEdge.safe
  apply filter_congr
  rintro ⟨B,P⟩ _
  change B.natDegree=n-1 ∧ LUShift.Free B P (n-1) ↔ splitTest B P (n-1) ∧ B.natDegree=n-1
  constructor
  · rintro ⟨d,h⟩
    exact ⟨⟨d.ge,fun a b e _ => h a b (e.trans d)⟩,d⟩
  rintro ⟨h,d⟩
  exact ⟨d,fun a b e => h.2 a b (e.trans d.symm) (by omega)⟩

lemma pos {α : Type*} {S : Finset α} {f : α → ℕ} :
    0 < ∑ i ∈ S, f i ↔ ∃ i ∈ S, 0 < f i := by
  constructor
  · intro h
    by_contra! h'
    exact h.ne' (sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (h' i hi))
  rintro ⟨i,hi,hh⟩
  exact hh.trans_le (single_le_sum (f:=f) (fun j _ => Nat.zero_le _) hi)

end LUGlue

open Polynomial LUGlue LUCount LUMark LUPoly Finset in
theorem lu_girth_central_bridge_iff {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (m : ℕ) (hm : 2 ≤ m) :
    let n := 2*m+1
    ((lazebnik_ustimenko_lambda_graph F (2*n-4)).girth = 2*n ↔
      ∃ (K : F) (Q : F[X]), K≠0 ∧ Q.Monic ∧ Q.natDegree=m ∧ bridge m K Q) ∧
    ((∃ (K : F) (Q : F[X]), K≠0 ∧ Q.Monic ∧ Q.natDegree=m ∧ bridge m K Q) →
      (lazebnik_ustimenko_lambda_graph F (2*n-5)).girth = 2*n) := by
  let n := 2*m+1
  have hn : 5≤n := by unfold n;omega
  obtain ⟨a,b⟩ := lu_girth_terminal_overlap_iff h2 n hn
  have t := lu_pooled_terminal_overlap h2 n hn
  have iff : 0 < lu_pooled_survivor_count F n (n-3) ↔
      ∃ (K : F) (Q : F[X]), K≠0 ∧ Q.Monic ∧ Q.natDegree=m ∧ bridge m K Q := by
    rw [LUGlue.mass h2 (by omega),show compressedWidth n=m by unfold compressedWidth n LUCount.c;omega]
    simp only [LUGlue.pos,card_pos,mem_erase,mem_univ,and_true,mem_mons]
    constructor
    · rintro ⟨z,hz,Q,⟨q,d⟩,h⟩
      exact ⟨z,Q,hz,q,d,(has_cut hm hz q d).mp h⟩
    rintro ⟨z,Q,hz,q,d,h⟩
    exact ⟨z,hz,Q,⟨q,d⟩,(has_cut hm hz q d).mpr h⟩
  have rel : lu_pooled_survivor_count F n (n-5) < 2*lu_pooled_survivor_count F n (n-4) ↔
      0 < lu_pooled_survivor_count F n (n-3) := by omega
  exact ⟨(a.trans rel).trans iff,fun h => b (rel.mpr (iff.mpr h))⟩
