import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableDualEnergy
import AFTD.Kb.Tcs.FlatObservableResidualStability
import AFTD.Kb.Tcs.FlatObservableSingleCodeKernelEscape
import AFTD.Kb.Tcs.FlatObservableSingleCodeProductObstruction
import AFTD.Kb.Tcs.FlatObservableSingleCodeProductRank
import AFTD.Kb.Tcs.FlatObservableSpectralRounding
import AFTD.Kb.Tcs.FlatObservableSingleCodeTangentSigns
import AFTD.Kb.Tcs.FlatObservableSingleCodeAdditiveGap
import AFTD.Kb.Tcs.FlatObservableSingleCodeSpectralFloor
import AFTD.Kb.Tcs.FlatObservableKernelVariance
import AFTD.Kb.Tcs.FlatObservableFamilyPurity
import AFTD.Kb.Tcs.FlatObservableSingleCodeSquareRootGap
import AFTD.Kb.Tcs.FlatObservableCompressionColumns
import AFTD.Kb.Tcs.FlatObservableFamilyCovariance
import AFTD.Kb.Tcs.FlatObservableTwoCodes
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.FlatObservableProductInterval
import AFTD.Kb.Tcs.FlatObservableProductTestArithmetic
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FlatObservableCubicEqualitySquare
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# flat_observable_single_code_product_margin

Topic: quantum   Node: 1bc11efc9167

Provenance: original. Related work: Original, OP-4066. Quantitative strengthening of https://rainwangphy.github.io/aftd-platform/blog/2026-12-28-op-4066/ using the dual energy inequality. The original obstruction only uses the identity shift 1/r, with the smaller threshold k≥1024.

Let k,r,m be natural numbers with k≥10⁹ and r=k². Let A consist of m traceless Hermitian complex r by r matrices with tr(A_i A_l) equal to the Kronecker delta, and c a positive real number. Suppose for every complex column x that ∑_i(xᴴ A_i x)²=c(xᴴ x)². Let P be a Hermitian idempotent of trace k such that every P A_i P is a scalar multiple of P. Let T be the block matrix with blocks T_il=∑_h tr(A_h A_i A_l) A_h. If g=k(r+1)−(m+r+1) is positive, then for every positive real j with j³=kg, T+((1+j²/(1024k))/r)I is not positive semidefinite.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatCbrt
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign FlatSpill
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {c t e : ℝ} {P B M : Mat r} {K L U W : Mat m}

lemma floor16 (z : Mark A k t P B) (hk : 1024 ≤ (k:ℝ)) (dk : ((k:ℝ)-1-t)*k ≤ 1)
    (em : M=1+B-(k:ℂ) • P)
    (fl : (B + (((1+16/(k:ℝ)):ℝ):ℂ) • (1:Mat r)).PosSemidef) :
    (M + ((16/(k:ℝ):ℝ):ℂ) • (1:Mat r)).PosSemidef := by
  have kp : 0 < (k:ℝ) := by linarith
  have a : 0 ≤ 16/(k:ℝ)-16/(k:ℝ) := by simp
  have b : 0 ≤ 16/(k:ℝ)-((k:ℝ)-1-t) := by
    rw [sub_nonneg,le_div_iff₀ kp]
    linarith only [dk]
  have pp : P.PosSemidef := by
    simpa only [z.ph.eq,z.pp] using Matrix.posSemidef_conjTranspose_mul_self P
  have pq : ((1:Mat r)-P).PosSemidef := by
    have pp' := Matrix.posSemidef_conjTranspose_mul_self ((1:Mat r)-P)
    rw [conjTranspose_sub,conjTranspose_one,z.ph.eq,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,z.pp,sub_self,sub_zero] at pp'
    exact pp'
  have nn {x:ℝ} (hx:0≤x) : (0:ℂ)≤(x:ℂ) := ⟨hx,rfl⟩
  have pb : P*B=(t:ℂ) • P := by
    simpa [z.bh.eq,z.ph.eq] using congrArg Matrix.conjTranspose z.be
  have w := ((fl.conjTranspose_mul_mul_same (1-P)).add (pq.smul (nn a))).add
    (pp.smul (nn b))
  have f : (M+((16/(k:ℝ):ℝ):ℂ) • (1:Mat r)).PosSemidef := by
    convert w using 1
    rw [em]
    simp only [conjTranspose_sub,conjTranspose_one,z.ph.eq,Matrix.sub_mul,Matrix.add_mul,
      Matrix.mul_sub,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.one_mul,z.be,pb,z.pp]
    push_cast
    module
  exact f


lemma polynomial {p f : ℝ} (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (z : Mark A k t P B)
    (kp : K.PosSemidef) (kt : K.trace=n) (jk : J A P 1 * K=0)
    (lt : L.trace=K.trace) (ls : FlatSpill.spread A K=(e:ℂ) • L)
    (em : M=1+B-(k:ℂ) • P) (mp : part A M=0) (mt : M.trace=0)
    (ip : part A 1=0) (mh : (M+(f:ℂ) • (1:Mat r)).PosSemidef)
    (poly : ((((c-p:ℝ):ℂ) • FlatRound.T A + ((p*c:ℝ):ℂ) • 1) -
      FlatRound.T A * FlatRound.T A).PosSemidef) :
    let w := (J A M 1 * K).trace.re
    let x := ((k:ℂ) • J A P 1 * L).trace.re
    let y := (J A M 1 * L).trace.re
    e*x ≤ (c-p)*(w-n)+p*c*n*(k:ℝ)^2 ∧
    e*y+f*(e*n) ≤ p*c*n*(f*r) := by
  have pp : P.PosSemidef := projps z.ph z.pp
  have b := FlatSpill.contract kp pp poly
  have a := FlatSpill.contract kp mh poly
  have ji : J A (M+(f:ℂ) • 1) 1 = J A M 1+(f:ℂ) • (1:Mat m) := by
    rw [← J_left_I hg]
    ext i j
    simp only [FlatFloor.J,of_apply,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      trace_add,trace_smul,Matrix.add_apply,Matrix.smul_apply]
  have pi : part A (M+(f:ℂ) • 1)=0 := by
    rw [part_add,mp,part_scale,ip,smul_zero,add_zero]
  have jm : J A M 1=1+(k:ℂ) • J A (part A P) 1-(k:ℂ) • J A P 1 := by
    rw [em,z.link,← J_left_I hg]
    ext i j
    simp only [FlatFloor.J,of_apply,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_sub,Matrix.sub_mul,trace_sub,trace_add,trace_smul,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply]
  have jz : J A 0 1=0 := by ext; simp [FlatFloor.J]
  have q := mul_le_mul_of_nonneg_left b (show 0 ≤ (k:ℝ) by positivity)
  dsimp only
  constructor
  · rw [ls,Matrix.mul_smul,trace_smul,kt,z.pk] at q
    simp only [jm,Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,jk,
      smul_zero,sub_zero,trace_add,kt,trace_smul]
    simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero,Complex.add_re] at q ⊢
    linarith only [q]
  · rw [pi,jz,Matrix.zero_mul,trace_zero,Complex.zero_re,ji,ls,Matrix.add_mul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,trace_smul,lt,kt,
      trace_add,mt,zero_add,trace_smul,trace_one,Fintype.card_fin] at a
    simp only [smul_eq_mul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero,Complex.add_re] at a
    linarith only [a]
lemma drift_pair {b f : ℝ} (bp : 0 < b) (kh : K.IsHermitian) (kk : K*K=K)
    (lp : L.PosSemidef) (lc : (1-L).PosSemidef) (lt : L.trace=K.trace)
    (uh : U.IsHermitian) (u0 : (U+(f:ℂ) • (1 : Mat m)).PosSemidef) :
    (U*K).trace.re ≤ (U*L).trace.re+f*(L.trace.re-(K*L).trace.re) +
      2*b*energy (U*K)+(L.trace.re-(K*L).trace.re)/(2*b) := by
  let H := 1-K
  have h : Hᴴ=H := by rw [show H=1-K from rfl,conjTranspose_sub,kh.eq,conjTranspose_one]
  have v : H*K=0 := by unfold H; rw [Matrix.sub_mul,Matrix.one_mul,kk,sub_self]
  have q : H*H=H := by change H*(1-K)=H; rw [Matrix.mul_sub,Matrix.mul_one,v,sub_zero]
  have l := prod_nonneg (u0.conjTranspose_mul_mul_same H) lp
  rw [h,Matrix.mul_add H U,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,q,
    Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,
    Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at l
  have hh : (H*L).trace.re=L.trace.re-(K*L).trace.re := by
    unfold H; rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re]
  rw [hh] at l
  have d := pair (K*U+H*U*K) (K-L) b bp
  have p : K*U+H*U*K=U-H*U*H := by unfold H; noncomm_ring
  have ff := small_part kh kk uh
  change energy (K*U+H*U*K) ≤ _ at ff
  rw [p] at ff d
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_assoc (H*U) H K,
    v,Matrix.mul_zero,trace_sub,trace_sub,trace_sub,trace_zero,Complex.sub_re,Complex.sub_re,
    Complex.sub_re,Complex.zero_re] at d
  have d' : energy (K-L)/(4*b) ≤ (L.trace.re-(K*L).trace.re)/(2*b) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right (drift kh kk lp lc lt) bp.le]
  linarith only [mul_le_mul_of_nonneg_left ff bp.le,l,d,d']



lemma roots {x g j : ℝ} (big : 1000000000 ≤ x) (gp : 1 ≤ g)
    (top : g < Real.sqrt x + 6) (jp : 0 < j) (root : j^3=x*g) :
    1000 ≤ j ∧ j^2 ≤ 2*x ∧ 500*j ≤ x := by
  have xp : 0<x := by linarith
  have g2 : g^2 ≤ 2*x := by
    nlinarith only [mul_self_le_mul_self (show 0≤g by linarith) top.le,
      Real.sq_sqrt xp.le,big,sq_nonneg (Real.sqrt x-12)]
  have j0 : 1000 ≤ j := by
    by_contra! h
    have f := mul_lt_mul_of_pos_right h (show 0 < j^2+1000*j+1000000 by positivity)
    linarith only [root,f,big,mul_le_mul_of_nonneg_left gp xp.le]
  have j2 : j^2 ≤ 2*x := by
    by_contra! h
    have f := mul_lt_mul_of_pos_right h (show 0 < j^4+2*x*j^2+4*x^2 by positivity)
    linarith only [f,congrArg (fun y : ℝ => y^2) root,
      mul_le_mul_of_nonneg_left g2 (sq_nonneg x),show 0 < x^3 by positivity]
  exact ⟨j0,j2,by linarith only [j2,mul_le_mul_of_nonneg_right j0 jp.le]⟩

lemma upper {x n p c e w a b j : ℝ}
    (big : 1000000000 ≤ x) (_n0 : 0 ≤ n) (nx : n ≤ x)
    (p0 : 0 < p) (px : p*x^2=1+j^2/x/1024) (cx : c*x ≤ 1) (cp : 0<c)
    (ce : e ≤ c) (ec : (c-e)*x^2 ≤ 3) (ee : 99/100 ≤ e*x)
    (wp : 0 ≤ w) (j2 : j^2 ≤ 2*x)
    (ca : e*a ≤ (c-p)*(w-n)+p*c*n*x^2)
    (cb : e*b+16/x*(e*n) ≤ p*c*n*(16/x*x^2)) :
    99/100*a ≤ w+2+j^2/1024 ∧ b ≤ 1/20 := by
  have xp : 0 < x := by linarith
  have jp := sq_nonneg j
  have lo : j^2/x ≤ 2 := (div_le_iff₀ xp).mpr j2
  have dn : c*n ≤ 1 := (mul_le_mul_of_nonneg_left nx cp.le).trans cx
  have pcn : p*c*n*x^2=c*n+(c*n)*(j^2/x)/1024 := by
    linarith only [congrArg (fun z => c*n*z) px]
  constructor
  · by_cases h : 0 ≤ a
    · have u : e*a ≤ c*w+p*n+(j^2/x)/1024 := by
        linarith only [ca,pcn,mul_nonneg p0.le wp,
          mul_le_mul_of_nonneg_right dn (show 0≤j^2/x by positivity)]
      have v : p*n*x ≤ 2 := by
        linarith only [px,lo,mul_le_mul_of_nonneg_right nx (show 0 ≤ p*x by positivity)]
      linarith only [mul_le_mul_of_nonneg_right u xp.le,mul_le_mul_of_nonneg_right ee h,
        mul_le_mul_of_nonneg_right cx wp,v,div_mul_cancel₀ (j^2) xp.ne']
    · linarith
  · by_cases h : 0 ≤ b
    · have small : (c-e)*n ≤ 1/1024 := by
        apply le_of_mul_le_mul_right _ xp
        linarith only [mul_le_mul_of_nonneg_right nx
          (mul_nonneg (sub_nonneg.mpr ce) xp.le),ec,big]
      have y : e*b*x+16*(e*n) ≤ 16*(p*c*n*x^2) := by
        linarith only [mul_le_mul_of_nonneg_right cb xp.le,
          congrArg (fun u : ℝ => u*(e*n)) (div_mul_cancel₀ 16 xp.ne'),
          congrArg (fun u : ℝ => u*(p*c*n*x^2)) (div_mul_cancel₀ 16 xp.ne')]
      have z := mul_le_mul_of_nonneg_right dn (show 0≤j^2/x by positivity)
      linarith only [small,lo,z,y,pcn,mul_le_mul_of_nonneg_right ee h]
    · linarith

lemma rescale {x n c e g a G v p q u : ℝ}
    (xp : 0<x) (_n0 : 0≤n) (nx : n≤x) (gp : 1≤g) (ap : 0<a) (ag : a≤g)
    (pp : 0≤p) (pa : p≤a) (cp : 0<c) (sm : c≤1/16)
    (cx : c*x ≤ 1) (ce : e≤c) (ec : (c-e)*x^2 ≤ 3) (_ep : 0<e)
    (gn : 0≤G) (gg : G≤g) (vg : v≤G^2) (qn : 0≤q)
    (bound : 2*a*u+a^2*e*(n-q) ≤ c*(a^2*n+G^2+3*v+2*(1+c)*p*G)) :
    2*x*a*u ≤ a^2*q+11*g^2 := by
  have a2 := pow_le_pow_left₀ ap.le ag 2
  have g2 := pow_le_pow_left₀ gn gg 2
  have pg : 2*(1+c)*p*G ≤ 4*g^2 := by
    have fp := mul_le_mul (pa.trans ag) gg gn (by linarith)
    linarith only [fp,mul_le_mul_of_nonneg_right sm (mul_nonneg pp gn),
      mul_nonneg pp gn]
  have b : 2*a*u ≤ e*(a^2*q)+(c-e)*a^2*n+c*(8*g^2) := by
    linarith only [bound,mul_le_mul_of_nonneg_left
      (show G^2+3*v+2*(1+c)*p*G ≤ 8*g^2 by linarith only [pg,g2,vg]) cp.le]
  have f : (c-e)*n*x ≤ 3 := by
    linarith only [ec,mul_le_mul_of_nonneg_right nx
      (mul_nonneg (sub_nonneg.mpr ce) xp.le)]
  have ex : e*x ≤ 1 := (mul_le_mul_of_nonneg_right ce xp.le).trans cx
  linarith only [mul_le_mul_of_nonneg_right b xp.le,
    mul_le_mul_of_nonneg_right ex (mul_nonneg (sq_nonneg a) qn),
    mul_le_mul_of_nonneg_right f (sq_nonneg a),a2,
    mul_le_mul_of_nonneg_right cx (sq_nonneg g)]

lemma finish {x g j w y u s q : ℝ}
    (big : 1000000000 ≤ x) (gp : 1≤g) (jp : 0<j) (root : j^3=x*g)
    (j0 : 1000≤j) (jx : 500*j≤x)
    (bias : 96/100*g≤w) (qu : 0≤q)
    (tx : 99/100*s≤w+2+j^2/1024) (ty : y≤1/20)
    (leak : q ≤ s+q/20+5*g/512)
    (bound : 2*x*(j^2/x)*u ≤ (j^2/x)^2*q+11*g^2)
    (lo : w≤y+16/x*q+2*(x/(64*j))*u+q/(2*(x/(64*j)))) :
    False := by
  have xp : 0 < x := by linarith
  have gg : 500*g≤j^2 := by
    apply le_of_mul_le_mul_left _ xp
    linarith only [root,mul_le_mul_of_nonneg_right jx (sq_nonneg j)]
  have qt : q≤2*w+j^2/256 := by
    linarith only [bias,tx,leak,gp,gg]
  have ub : 2*(x/(64*j))*u ≤ (j/x)*q/64+11*g/64 := by
    have b := bound
    field_simp at b
    have r : 2*x^2*u ≤ j^2*q+11*g*x*j := by
      apply le_of_mul_le_mul_left _ (show 0<j^2 by positivity)
      linarith only [b,congrArg (fun v : ℝ => v*(x*g)) root]
    field_simp
    linarith only [r]
  have uq : 16/x*q+q/(2*(x/(64*j)))+(j/x)*q/64 ≤ 50*(j/x)*q := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right j0 qu,qu]
  have z : 50*(j/x)*q≤w/5+50*g/256 := by
    have pw : 0 ≤ w := by linarith
    field_simp
    linarith only [root,mul_le_mul_of_nonneg_left qt jp.le,mul_le_mul_of_nonneg_right jx pw]
  linarith only [lo,ub,uq,z,ty,bias,gp]


lemma testK {a : ℝ}
    (h : flat A c) (ha : ∀ i,(A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0<c) (sm : c ≤ 1/16) (co : 2*c+c^2*(r+1) ≤ 1)
    (rp : 0 < (r:ℝ))
    (kh : K.IsHermitian) (kk : K*K=K) (kt : K.trace=n)
    (ls : FlatSpill.spread A K=(e:ℂ) • L)
    (mh : M.IsHermitian) (mp : part A M=0) (mt : M.trace=0)
    (ue : U=J A M 1) (uh : U.IsHermitian) :
    2*a*energy (U*K)+a^2*e*(K*L).trace.re ≤
      c*(a^2*n+energy M^2+3*energy (M*M)+2*(1+c)*(a*n/r)*energy M) := by
  have hh : ((a:ℂ) • K).IsHermitian := by
    change ((a:ℂ) • K)ᴴ=_
    simp [kh.eq]
  have th : ((a:ℂ) • K).trace = ((r*(a*n/r):ℝ):ℂ) := by
    rw [trace_smul,kt,smul_eq_mul,mul_div_cancel₀ _ rp.ne']
    rw [Complex.ofReal_mul,Complex.ofReal_natCast]
  have ls' : FlatSpill.spread A ((a:ℂ) • K) = (a:ℂ) • FlatSpill.spread A K := by
    simp only [FlatSpill.spread,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  have en : energy (U*K)=(K*(U*U)).trace.re := by
    rw [energy,conjTranspose_mul,kh.eq,uh.eq,← Matrix.mul_assoc,trace_mul_comm _ K,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,kk,Matrix.mul_assoc]
  have ek : energy K=n := by rw [energy,kh.eq,kk,kt,Complex.natCast_re]
  have f := FlatDual.aux h ha ht hg hh th mh mp mt hc sm co
  rw [← ue,ls',ls,esc,ek,Complex.normSq_ofReal] at f
  simp only [Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at f
  rw [en]
  linarith only [f]

lemma data {x j g : ℝ} (xp : 0<x) (hr : (r:ℝ)=x^2) (big : 1000000000 ≤ x)
    (hc : 0<c) (cx : c*x≤1) (et : t=c*r) (up : t+1≤x) (jp : 1000≤j)
    (root : j^3=x*g) :
    c ≤ 1/16 ∧ 2*c+c^2*(r+1)≤1 ∧ j^2/x≤g := by
  refine ⟨by linarith only [cx,mul_le_mul_of_nonneg_left big hc.le],?_,?_⟩
  · have rp : 0 < (r:ℝ) := by rw [hr]; positivity
    apply le_of_mul_le_mul_left _ rp
    have sq := pow_le_pow_left₀ (show 0≤t+1 by rw [et]; positivity) up 2
    rw [et] at sq
    have q : c^2*r≤1 := by
      rw [hr,← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) cx 2).trans_eq (one_pow _)
    linarith only [sq,q,hr]
  · rw [div_le_iff₀ xp]
    linarith only [root,mul_le_mul_of_nonneg_right jp (sq_nonneg j),sq_nonneg j]

lemma conclude {g j : ℝ} (big : 1000000000 ≤ (k:ℝ))
    (jp : 0<j) (root : j^3=(k:ℝ)*g) (top : g < Real.sqrt k+6)
    (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (hr : (r:ℝ)=(k:ℝ)^2) (hk : 1024 ≤ (k:ℝ))
    (z : Mark A k t P B) {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P)
    (et : t=c*r) (up : t+1 ≤ (k:ℝ)) (dk : ((k:ℝ)-1-t)*k ≤ 1)
    (fl : (B + (((1+16/(k:ℝ)):ℝ):ℂ) • (1:Mat r)).PosSemidef)
    (dims : (m:ℝ)+k*k=k*(r:ℝ)+1+n) (nx : (n:ℝ) ≤ k)
    (eg : g=(r+1)*((k:ℝ)-1-t)) (gp : 1 ≤ g)
    (kh : K.IsHermitian) (kk : K*K=K) (kt : K.trace=n) (jk : J A P 1 * K=0)
    (kw : 96/100*g ≤ (J A (1+B-(k:ℂ) • P) 1 * K).trace.re)
    (lo : (FlatRound.T A + (((1+j^2/(k:ℝ)/1024)/(r:ℝ):ℝ):ℂ) • (1:FlatIntegral.Big r m)).PosSemidef) :
    False := by
  let M := 1+B-(k:ℂ) • P
  let U := J A M 1
  let e := c*((r:ℝ)*c+3)-1
  have kp : 0 < (k:ℝ) := by linarith
  have rp : 0 < (r:ℝ) := by rw [hr]; positivity
  obtain ⟨t1,sl,ck,ce,ec,ee⟩ := parameters (e:=e) hk hr et up dk rfl
  have ep : 0 < e := pos_of_mul_pos_left (show 0 < e*k by linarith) kp.le
  obtain ⟨hi,sq⟩ := interval_data h ha ht hg hc rfl ce
  have poly := flat_observable_product_interval _ _ _ lo hi
  obtain ⟨L,lp,lc,lt,ls⟩ := transported ha ep sq kh kk
  have mt : M.trace=0 := by
    rw [show M=1+B-(k:ℂ) • P from rfl,trace_sub,trace_add,z.bt,trace_smul,z.pk,
      trace_one,Fintype.card_fin,show (r:ℂ)=(k:ℂ)^2 from by exact_mod_cast hr,smul_eq_mul]
    ring
  have ip : part A 1=0 := by simp [part,ht]
  have mp : part A M=0 := by
    unfold M
    rw [part_sub,part_add,z.bp,part_scale,← z.link,ip,zero_add,sub_self]
  have mh : M.IsHermitian := by
    change Mᴴ=M
    simp [M,z.ph.eq,z.bh.eq]
  have uh : U.IsHermitian := J_herm ha mh Matrix.isHermitian_one
  have mw := floor16 (M:=M) z hk dk rfl fl
  obtain ⟨ta,tb⟩ := polynomial hg z (projps kh kk) kt jk lt ls rfl mp mt ip mw poly
  nth_rw 2 [hr] at tb
  obtain ⟨j0,j2,jx⟩ := roots big gp top jp root
  have px : (1+j^2/(k:ℝ)/1024)/(r:ℝ)*(k:ℝ)^2=1+j^2/k/1024 := by
    rw [← hr,div_mul_cancel₀ _ rp.ne']
  change 96/100*g ≤ (U*K).trace.re at kw
  obtain ⟨xa,yb⟩ := upper big (Nat.cast_nonneg n) nx (by positivity) px ck hc ce ec ee
    (show 0 ≤ (U*K).trace.re by linarith) j2 ta tb
  obtain ⟨W,_,wk,wp,we⟩ := FlatSpill.gap h ha ht hg hc hr hk z ac et up t1 kh kk kt jk dims
  have le : (r:ℝ)*((k:ℝ)-1-t) ≤ g := by linarith
  have small : energy (1-K-W) ≤ g/512 := by
    apply we.trans
    have p := mul_le_mul_of_nonneg_right sl (show 0 ≤ (r:ℝ)*((k:ℝ)-1-t) from
      mul_nonneg rp.le (by linarith))
    linarith only [p,le]
  have el : energy M ≤ g := by
    unfold M
    rw [FlatDeficit.residual_energy z hr]
    exact le
  have ub : (U+((16/(k:ℝ):ℝ):ℂ) • (1:Mat m)).PosSemidef := by
    have v := J_left_pos ha mw
    have id : J A (M+((16/(k:ℝ):ℝ):ℂ) • 1) 1 = U+((16/(k:ℝ):ℝ):ℂ) • (1:Mat m) := by
      rw [← J_left_I hg]
      ext i j
      simp only [U,FlatFloor.J,of_apply,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
        Matrix.smul_mul,trace_add,trace_smul,Matrix.add_apply,Matrix.smul_apply]
    rwa [id] at v
  let a := j^2/(k:ℝ)
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨sm,co,ag⟩ := data kp hr big hc ck et up j0 root
  have ty := testK (a:=a) h ha ht hg hc sm co rp kh kk kt ls mh mp mt (rfl : U=J A M 1) uh
  have pn : 0 ≤ a*n/(r:ℝ) := by positivity
  have pa : a*n/(r:ℝ) ≤ a := by
    rw [div_le_iff₀ rp]
    apply mul_le_mul_of_nonneg_left _ ap.le
    rw [hr]
    nlinarith only [nx,hk]
  have fourth : energy (M*M) ≤ energy M ^ 2 := by
    simpa only [mh.eq,pow_two] using FlatRec.mul_energy M M
  have lt' : L.trace.re=(n:ℝ) := by rw [lt,kt,Complex.natCast_re]
  let q := L.trace.re-(K*L).trace.re
  have qn : 0 ≤ q := by
    have v := drift kh kk lp lc lt
    unfold q
    linarith only [v,FlatAction.ep (K-L)]
  have b := rescale kp (Nat.cast_nonneg n) nx gp ap ag pn pa hc sm ck ce ec ep
    (FlatAction.ep M) el fourth qn (u:=energy (U*K)) (by unfold q; rw [lt',sub_sub_cancel]; exact ty)
  have ql := leak kh kk lp lc wk wp small
  have l := drift_pair (b:=(k:ℝ)/(64*j)) (by positivity) kh kk lp lc lt uh ub
  exact finish big gp jp root j0 jx kw qn xa yb ql b l

end
end FlatCbrt

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

theorem flat_observable_single_code_product_margin {r m k : ℕ} (hr : r=k^2) (big : 1000000000 ≤ k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P) :
    m+r+1 < k*(r+1) →
    ∀ j : ℝ, 0<j → j^3=(k:ℝ)*((k:ℝ)*(r+1)-(m+r+1)) →
      ¬ (FlatRound.T A + (((1+j^2/(k:ℝ)/1024)/(r:ℝ):ℝ):ℂ) •
        (1 : FlatIntegral.Big r m)).PosSemidef := by
  have hk : 1024 ≤ k := by omega
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  have hr' : 2 ≤ r := by rw [hr]; nlinarith
  have kp : 0 < k := by omega
  have lower := flat_observable_compression_columns hr' kp A c hc ha ht hg hf P ph pp pk hp
  have upper := (flat_observable_scalar_compression_bound hr' kp A c hc ha ht hg hf P ph pp pk hp).2
  have up : m+r+1 ≤ k*(r+1) := by
    apply Nat.le_of_mul_le_mul_left _ kp
    rwa [← Nat.mul_assoc,← sq,← hr]
  let g := k*(r+1)-(m+r+1)
  have gs : m+r+1+g=k*(r+1) := Nat.add_sub_of_le up
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le lower
  have kr : k ≤ r := by rw [hr]; nlinarith
  have sn : m+k*k=k*r+1+n := by
    rw [Nat.mul_sub] at hn
    have l := Nat.mul_le_mul_left k kr
    omega
  have ng : n+g+2=k := by
    rw [pow_two] at hr
    rw [Nat.mul_add,Nat.mul_one] at gs
    omega
  let t := c*(r:ℝ)
  have st : (m:ℝ) = t*(r+1) := by rw [QUniform.scale h ht hg]; unfold t; ring
  have er : (r:ℝ)=(k:ℝ)^2 := by exact_mod_cast hr
  have eg : (g:ℝ) = (r+1)*((k:ℝ)-1-t) := by
    have gr : (m:ℝ)+r+1+g=k*((r:ℝ)+1) := by exact_mod_cast gs
    linarith only [st,gr]
  have hk' : 1024 ≤ (k:ℝ) := by exact_mod_cast hk
  have kp' : 0 < (k:ℝ) := by exact_mod_cast kp
  have q : t+1 ≤ (k:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)+1 by positivity)
    linarith only [eg, show 0 ≤ (g:ℝ) by positivity]
  have dk : ((k:ℝ)-1-t)*k ≤ 1 := by
    apply le_of_mul_le_mul_right _ kp'
    rw [er] at eg
    have gg : (g:ℝ) ≤ k := by exact_mod_cast (by omega : g ≤ k)
    linarith only [eg,q,gg]
  obtain ⟨B,z⟩ := FlatPair.build hr (by omega) hc h ha ht hg (t:=t) rfl ph pp pk hp
  choose a ac using hp
  intro hm j jp root bad
  obtain ⟨K,kh,kk,kt,jk,kw⟩ := FlatSpill.kernel h ha ht hg hc z ac hr hk rfl sn hm
  have dim : (m:ℝ)+k*k=k*(r:ℝ)+1+n := by exact_mod_cast sn
  have nx : (n:ℝ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
  have gp : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have gr : (g:ℝ)=k*((r:ℝ)+1)-(m+r+1) := by
    have gh : (m:ℝ)+r+1+g=k*((r:ℝ)+1) := by exact_mod_cast gs
    linarith only [gh]
  rw [← gr] at kw
  have fl := flat_observable_single_code_spectral_floor hr (by omega) A c hc ha ht hg hf P ph pp pk (fun i => ⟨a i, ac i⟩)
  change ((k:ℂ) • QUniform.part A P + (((1+16/(k:ℝ)):ℝ):ℂ) • (1:QUniform.Mat r)).PosSemidef at fl
  rw [← z.link] at fl
  have top := flat_observable_single_code_additive_gap hr (by omega) A c hc ha ht hg hf P ph pp pk (fun i => ⟨a i, ac i⟩)
  rw [← gr] at root top
  exact FlatCbrt.conclude (by exact_mod_cast big) jp root top h ha ht hg hc er hk' z ac rfl q dk fl dim nx eg gp kh kk kt jk kw bad
