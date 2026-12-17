import AFTD.Prelude
import AFTD.Kb.Physics.CradleTightWavePhase
import AFTD.Kb.Physics.SpringChainQuadraticPhaseQuantization
import AFTD.Kb.Physics.SpringChainQuadraticOffGridResponse
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.Physics.CradleQuadraticWavePhase
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_tight_phase_quantization

Topic: classical_mechanics   Node: 03e035eb7ed8

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

Under the central quadratic and free-chain spectral hypotheses with n≥10²¹ and 1.00005≤B≤1.00015, for a mode j with uⱼ≤n/10²¹ the sum of 2 arcsin(uⱼ/(2b₂ᵢ₊₁)) over i<n differs from πj by at most 10¹⁸(1/n+uⱼ/n).
-/

namespace CradleTightCount
open CradleCount
open Finset Polynomial Real CradleScale CradleSegment
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 1800000
variable {n : ℕ} {b d : Seq} {B : ℝ} {u x m : Vec n} {k : Fin n → ℝ}
    {p : Fin (n+1) → ℝ[X]}

def err (n : ℕ) (U : ℝ) := 10^16*(1/(n:ℝ)+U/(n:ℝ))

structure Model (n : ℕ) (B : ℝ) (b d : Seq) (p : Fin (n+1) → ℝ[X]) : Prop where
  pn : 10^21 ≤ n
  pb : 20001/20000 ≤ B
  sb : B ≤ 20003/20000
  chain : Chain (2*n) b
  flat : Flat n B b
  pro : Profile n b d
  init : ∀ t, (p 0).eval t = 1
  flux : ∀ i : Fin n, ∀ t, t*CradleOff.total (fun l => d l.val^2) p i t =
    (edge b d i.val)^2*((p i.castSucc).eval t-(p i.succ).eval t)

variable (h : Model n B b d p) {i : Fin n}
include h

theorem facts (i : Fin n) :
    0<b (2*i.val+1) ∧ 0<b (2*i.val+2) ∧ 0<edge b d i.val ∧
    0<Real.sqrt (b (2*i.val+1)/b 1)*(1/d 0)*d (i.val+1)*b (2*i.val+2)/b (2*i.val+1) ∧
    0<Real.sqrt (b (2*i.val+1)/b 1)*(1/d 0)/edge b d i.val := by
  have t := h.chain.p 1 (by decide) (by have := i.isLt;omega)
  have x := h.chain.p (2*i.val+1) (by omega) (by omega)
  have y := h.chain.p (2*i.val+2) (by omega) (by omega)
  have w := h.pro.pos 0 (by omega)
  have z := h.pro.pos (i.val+1) i.isLt
  have g : 0<edge b d i.val := mul_pos (h.pro.pos _ i.isLt.le) x
  exact ⟨x,y,g,by positivity,by positivity⟩

theorem rel (last : i.val+1=n) (U : ℝ) :
    Z b d p i U=R b d p i U-U/b (2*i.val+1)*T b d p i U ∧
    S b d p i U=T b d p i U+U*b (2*i.val+1)/b (2*i.val+2)^2*Z b d p i U := by
  have prod : edge b d i.val=d (i.val+1)*b (2*i.val+2) := h.pro.adj _ i.isLt
  have prod' : edge b d i.val=d i.val*b (2*i.val+1) := rfl
  obtain ⟨a,c,e,_,_⟩ := facts h i
  have w := h.pro.pos 0 (by omega)
  have k := h.pro.pos (i.val+1) i.isLt
  have ep := h.pro.pos _ i.isLt.le
  have full : (H (fun l => d l.val^2) p).eval (U^2) =
      CradleOff.total (fun l => d l.val^2) p i (U^2) + d (i.val+1)^2*(p i.succ).eval (U^2) := by
    have a : pre i.castSucc=univ.erase i.succ := by
      ext j
      simp only [CradleScale.mem,mem_erase,mem_univ,and_true,Fin.le_def,Fin.val_castSucc,
        ne_eq,Fin.ext_iff,Fin.val_succ]
      omega
    simp only [H,eval_finsetSum,eval_mul,eval_C,CradleOff.total,a]
    rw [←sum_erase_add _ _ (mem_univ i.succ)]
    rfl
  constructor
  · have eq := h.flux i (U^2)
    have ev : d (i.val+1)*b (2*i.val+2)*(p i.succ).eval (U^2) =
        d i.val*b (2*i.val+1)*(p i.castSucc).eval (U^2)-
        U^2*CradleOff.total (fun l => d l.val^2) p i (U^2)/edge b d i.val := by
      rw [←prod,←prod',eq]
      field_simp;ring
    unfold CradleCount.Z CradleCount.R CradleCount.T CradleOff.R CradleOff.T
    linear_combination (norm:=(field_simp <;> ring))
      Real.sqrt (b (2*i.val+1)/b 1)*(1/d 0)/b (2*i.val+1)*ev
  unfold CradleCount.S CradleCount.T CradleCount.Z CradleOff.T
  rw [full,prod]
  field_simp <;> ring

theorem small {U : ℝ} (pu : 0≤U) (su : U≤(n:ℝ)/10^21) :
    0≤CradleTightCount.err n U ∧ CradleTightCount.err n U ≤ 1/20 ∧
      1000000*(U/((n:ℝ)/100))≤CradleTightCount.err n U ∧ U≤(n:ℝ)/10^21 := by
  have np : (10:ℝ)^21 ≤ n := by exact_mod_cast h.pn
  have np' : 0 < (n:ℝ) := by linarith
  have bp : 0 < B := by linarith only [h.pb]
  have l : 0 < (n:ℝ)/100 := by positivity
  have a : U/(n:ℝ)≤1/10^21 := by rw [div_le_iff₀ np'];linarith
  have y : 1/(n:ℝ) ≤ 1/10^21 := one_div_le_one_div_of_le (by norm_num) np
  unfold CradleTightCount.err
  have eq : U/((n:ℝ)/100) = 100*(U/(n:ℝ)) := by field_simp
  have s1 : 0 ≤ U/(n:ℝ) := by positivity
  have s2 : 0 ≤ 1/(n:ℝ) := by positivity
  exact ⟨by positivity,by linarith only [a,y],by linarith only [s1,s2,eq],su⟩

theorem wave (last : i.val+1=n) (U : ℝ) (pu : 0≤U) (su : U≤(n:ℝ)/10^21) :
    |Z b d p i U-cos (P b i.val U)| ≤ 2*CradleTightCount.err n U ∧
    |S b d p i U-sin (P b i.val U)| ≤ 2*CradleTightCount.err n U := by
  have pn : 1≤n := by omega
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have bp : 0<B := by linarith only [h.pb]
  have w := h.pro.pos 0 (by omega)
  have fl (i : Fin n) (t : ℝ) : t*CradleOff.total (fun l => d l.val^2) p i t =
      (1*edge b d i.val)^2*((p i.castSucc).eval t-(p i.succ).eval t) := by
    rw [one_mul,h.flux]
  obtain ⟨a,st,bd,up⟩ := small h pu su
  let r := CradleOff.R d p (1/d 0) U
  let t := CradleOff.T 1 b d p (1/d 0) U
  have i0 : r ⟨0,pn⟩=1 := by
    have y : (⟨0,pn⟩ : Fin n).castSucc=0 := rfl
    simp only [r,CradleOff.R,y,h.init,mul_one]
    change 1/d 0*d 0=1
    field_simp
  obtain ⟨t0,e,f⟩ := CradleOff.solve pn zero_lt_one h.chain h.pro fl (1/d 0) U
  have z : b 1*t ⟨0,pn⟩=U := by
    change b 1*t ⟨0,pn⟩=U/1*r ⟨0,pn⟩ at t0
    rwa [div_one,i0,mul_one] at t0
  simp only [div_one] at e f
  have wave := cradle_tight_wave_phase h.pn h.pb h.sb h.chain h.flat r t pu up i0 z e f i
  have ab := CradleTight.range_a h.pn h.pb h.sb h.chain h.flat (2*i.val+1) (by omega) (by omega)
  have c := (CradleTight.range_a h.pn h.pb h.sb h.chain h.flat (2*i.val+2) (by omega) (by omega)).1
  have az := ab.2 (Or.inr (by omega))
  have ax := ab.1
  unfold CradlePhase.a at az ax c
  have l : 0 < (n:ℝ)/100 := by positivity
  rw [le_div_iff₀ l] at ax
  rw [div_le_iff₀ l] at az
  rw [le_div_iff₀ l] at c
  obtain ⟨pa,sa,pc,sc⟩ := edges (a:=b (2*i.val+1)) (c:=b (2*i.val+2)) l pu
    (by linarith) az (by linarith)
  have v := rel h last U
  exact CradleCount.compare a st wave pa (by linarith only [pa,sa,bd])
    pc (by linarith only [pc,sc,bd]) v.1 v.2

theorem extra (last : i.val+1=n) (U : ℝ) (pu : 0≤U) (su : U≤(n:ℝ)/10^21) :
    |P b n U-P b i.val U| ≤ 8*CradleTightCount.err n U := by
  have pn : 1≤n := by omega
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have bp : 0<B := by linarith only [h.pb]
  have l : 0 < (n:ℝ)/100 := by positivity
  have ab := (CradleTight.range_a h.pn h.pb h.sb h.chain h.flat (2*i.val+1) (by omega) (by omega)).1
  have t := h.chain.p (2*i.val+1) (by omega) (by omega)
  obtain ⟨a,_,bd,up⟩ := small h pu su
  unfold CradlePhase.a at ab
  rw [le_div_iff₀ l] at ab
  let x := U/(2*b (2*i.val+1))
  have z : 0 ≤ x := by unfold x;positivity
  have s : x≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have r : x ≤ U/((n:ℝ)/100) := div_le_div_of_nonneg_left pu l (by linarith)
  have w := Real.mul_abs_le_abs_sin (abs_le.mpr (Real.arcsin_mem_Icc x))
  rw [Real.sin_arcsin (by linarith) s,abs_of_nonneg z] at w
  have v : 1/2 ≤ 2/π := by rw [le_div_iff₀ Real.pi_pos];linarith [Real.pi_lt_four]
  have m := mul_le_mul_of_nonneg_right v (abs_nonneg (Real.arcsin x))
  have d : P b n U = P b i.val U+2*arcsin x := by
    rw [show P b n U=P b (i.val+1) U from congrArg (fun k => P b k U) last.symm]
    unfold P
    rw [sum_range_succ]
  rw [d,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [a,z,bd,r,m,w]

end
end CradleTightCount
open CradleSegment CradleCount Finset Real Polynomial
set_option maxHeartbeats 2400000

theorem spring_chain_tight_phase_quantization {n : ℕ} {B : ℝ}
    {b d : ℕ → ℝ} (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (j : Fin (n+1)) (low : u j ≤ (n:ℝ)/10^21) :
    |(∑ i ∈ Finset.range n, 2*Real.arcsin (u j/(2*b (2*i+1)))) -
      Real.pi*(j.val:ℝ)| ≤ 10^18*(1/(n:ℝ)+u j/(n:ℝ)) := by
  have up (k) : 0≤u k := by simpa only [u0] using mono.monotone (Fin.zero_le k)
  have hx : StrictMono (fun i => u i^2) :=
    fun i j h => (sq_lt_sq₀ (up _) (up _)).mpr (mono h)
  obtain ⟨p,dp,vp⟩ := CradleScale.rows V
  obtain ⟨init,fl⟩ := CradleOff.exact_row V hx.injective dp vp
  have h : CradleTightCount.Model n B b d p := ⟨pn,pb,sb,c,g,f,init,fl⟩
  let m := fun i : Fin (n+1) => d i.val^2
  let L : Fin n := ⟨n-1,by omega⟩
  have last : L.val+1=n := by change n-1+1=n;omega
  have endp : L.succ=Fin.last n := Fin.ext last
  let A := P b L.val
  let C := (n:ℝ)/10^21
  have cont : Continuous A := by
    unfold A P
    exact continuous_finsetSum _ (fun k _ =>
      continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const _)))
  have order : Monotone A := by
    intro a w h
    unfold A P
    refine sum_le_sum fun k hk => ?_
    have := mem_range.mp hk
    have q := c.p (2*k+1) (by omega) (by omega)
    exact mul_le_mul_of_nonneg_left (Real.monotone_arcsin
      (div_le_div_of_nonneg_right h (by positivity))) (by norm_num)
  have z : A 0=0 := by simp [A,P]
  have j0 : 0 < (H m p).eval (u 0^2) := by
    have v := mass_id V vp 0
    rw [if_pos rfl] at v
    exact pos_of_mul_pos_left (by rw [v];norm_num) (V.pp _).le
  have all (a) (na : a≠0) : (H m p).eval (u a^2)=0 := by
    have w := mass_id V vp a
    rw [if_neg (Ne.symm na)] at w
    exact (mul_eq_zero.mp w).resolve_right (V.pp a).ne'
  have dg : (H m p).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans ((dp _).trans (Nat.le_of_lt_succ i.isLt))
  have end0 (a) : CradleCount.S b d p L (u a)=0 := by
    by_cases y : a=0
    · simp [CradleCount.S,y,u0]
    unfold CradleCount.S
    rw [show (H (fun l => d l.val^2) p).eval (u a^2)=0 from all a y,mul_zero]
  have sinb (a) (ua : u a≤C) :
      |sin (A (u a))|≤2*CradleTightCount.err n (u a) := by
    have le := (CradleTightCount.wave h last _ (up a) ua).2
    rwa [end0,zero_sub,abs_neg] at le
  have se (a) (ua : u a≤C) : 2*CradleTightCount.err n (u a)≤1/10 := by
    linarith only [(CradleTightCount.small h (up a) ua).2.1]
  have cosb (a : Fin (n+1)) (ua : u a≤C) : 0 < (-1:ℝ)^a.val*cos (A (u a)) := by
    have w := (CradleTightCount.wave h last _ (up a) ua).1
    refine CradleCount.sign a.val ?_ w (sinb a ua) (se a ua)
    have y : V.v (Fin.last n) a = (-1:ℝ)^a.val := CradleWave.parity V hx a
    rw [Z,endp,vp,y,mul_left_comm,←sq]
    have id : ((-1:ℝ)^a.val)^2=1 := by rw [←pow_mul,mul_comm,pow_mul];norm_num
    rw [id,mul_one]
    exact (CradleTightCount.facts h L).2.2.2.1
  have cross (i : Fin n) (t) (lo : u i.castSucc<t) (hi : t<u i.succ) (si : u i.succ≤C) :
      -1/2 ≤ (-1:ℝ)^i.val*sin (A t) := by
    have pt := (up i.castSucc).trans_lt lo
    have mt : t ≤ C := hi.le.trans si
    have z := CradleCount.lagrange hx dg j0 all i (t^2)
      ((sq_lt_sq₀ (up _) pt.le).mpr lo) ((sq_lt_sq₀ pt.le (up _)).mpr hi)
    have y : 0 < (-1:ℝ)^i.val*CradleCount.S b d p L t := by
      unfold CradleCount.S
      exact (mul_pos (mul_pos (CradleTightCount.facts h L).2.2.2.2 pt) z).trans_eq (by unfold m;ring)
    have sb := (CradleTightCount.wave h last _ pt.le mt).2
    have c : |(-1:ℝ)^i.val*(CradleCount.S b d p L t-sin (A t))| ≤ 2*CradleTightCount.err n t := by
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];exact sb
    linarith only [y,abs_le.mp c,(CradleTightCount.small h pt.le mt).2.1]
  have a := CradleCount.count (D:=fun t => 2*CradleTightCount.err n t) C mono u0 cont order z
    sinb se cosb cross j low
  have z := CradleTightCount.extra h last _ (up j) low
  change |P b n (u j)-π*j.val| ≤ _
  refine (abs_sub_le _ (A (u j)) _).trans ?_
  unfold CradleTightCount.err at a z
  have s := (CradleTightCount.small h (up j) low).1
  unfold CradleTightCount.err at s
  unfold A at a ⊢
  linarith only [a,z,s]
