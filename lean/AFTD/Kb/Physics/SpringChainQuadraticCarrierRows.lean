import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticOffGridResponse
import AFTD.Kb.Physics.CradleQuadraticWavePhase
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Tcs.F
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_quadratic_carrier_rows

Topic: classical_mechanics   Node: e9ad3711ba28

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use the off-grid displacement and cumulative flux at signed frequency nBx, normalized by the end mass amplitude and the square root of the bond ratio. At zero the wave bound controls the displacement normalization. On the spectrum use the two adjacent flux inner products to compute the exact squared norm of the flux.

For a flat quadratic chain with n≥1, B≥16, mass amplitudes d, bonds b and spectral data at distinct squares uⱼ² with u₀=0, take L=nB. There are displacement polynomials pᵢ of degrees ≤i representing the eigenvectors and pairs Rᵢ,Tᵢ of degrees ≤2i+1 for i<n. Write w=√(b₂ᵢ₊₁/b₁), h=wdᵢ/d₀. Then Rᵢ(x)=hpᵢ((Lx)²), Tᵢ is odd and |h−1|≤10⁶/n. The combined absolute error from cos and sin of ∑_{k<i}2 arcsin(Lx/(2b₂ₖ₊₁)) is at most 10⁶(1/n+|x|) on [−1,1]. The spectral sum of Rᵢ²+Tᵢ² at uⱼ/L with weights d₀²V.pⱼ equals 2w².
-/

open Finset
set_option maxHeartbeats 4400000
set_option maxRecDepth 4000
namespace CradleBank
open Polynomial CradleOff CradleSegment CradleScale
variable {n : ℕ} {b d : ℕ → ℝ} {B : ℝ} {u : Fin (n+1) → ℝ}
    {p : Fin (n+1) → Polynomial ℝ}

lemma polys (b d : ℕ → ℝ) (L : ℝ) (dp : ∀ j, (p j).natDegree ≤ j.val)
    (i : Fin n) (w : ℝ) :
    ∃ r t : Polynomial ℝ, r.natDegree ≤ 2*i.val+1 ∧ t.natDegree ≤ 2*i.val+1 ∧
      ∀ x : ℝ, r.eval x = w*CradleOff.R d p (1/d 0) (L*x) i ∧
        t.eval x = w*CradleOff.T 1 b d p (1/d 0) (L*x) i := by
  let z : ℝ[X] := C (L^2)*X^2
  let f := ∑ j ∈ CradleScale.pre i.castSucc, C (d j.val^2)*p j
  have df : f.natDegree ≤ i.val := natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (natDegree_C_mul_le _ _).trans ((dp _).trans ((CradleScale.mem _ _).mp hj))
  have dz : z.natDegree ≤ 2 := (natDegree_C_mul_le _ _).trans (by simp)
  have comp (g : ℝ[X]) (h : g.natDegree ≤ i.val) : (g.comp z).natDegree ≤ i.val*2 :=
    natDegree_comp_le.trans (Nat.mul_le_mul h dz)
  refine ⟨C (w*(1/d 0)*d i.val)*((p i.castSucc).comp z),
    C (w*(1/d 0)*L/CradleSegment.edge b d i.val)*(X*(f.comp z)),?_,?_,?_⟩
  · exact (natDegree_C_mul_le _ _).trans ((comp _ (dp i.castSucc)).trans (by omega))
  · apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    have := comp f df
    omega
  intro x
  have ez : z.eval x = (L*x)^2 := by simp [z,mul_pow]
  have ef : f.eval ((L*x)^2) = CradleOff.total (fun j => d j.val^2) p i ((L*x)^2) := by
    simp [f,CradleOff.total,eval_finsetSum]
  simp only [eval_mul,eval_X,eval_C,eval_comp,ez,ef,CradleOff.R,CradleOff.T,one_mul]
  constructor <;> ring

lemma energy (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
    (fun i => (CradleSegment.edge b d i.val)^2)) (vp : ∀ i j, (p i).eval (u j^2) = V.v i j)
    (pd : 0 < d 0) (i : Fin n) (w : ℝ) :
    (∑ j, d 0^2*V.p j*((w*CradleOff.R d p (1/d 0) (u j) i)^2+
      (w*CradleOff.T 1 b d p (1/d 0) (u j) i)^2)) = 2*w^2 := by
  have pe : 0 < (CradleSegment.edge b d i.val)^2 := V.hk i
  have he : CradleSegment.edge b d i.val ≠ 0 := by intro h;rw [h] at pe;norm_num at pe
  have eq (j) : CradleOff.total (fun j => d j.val^2) p i (u j^2) = CradleScale.F V i j := by
    unfold CradleOff.total CradleScale.F
    simp only [vp]
  have ort := V.orth i.castSucc i.castSucc
  rw [if_pos rfl] at ort
  have m : d i.val ≠ 0 := by
    have h : 0 < d i.val^2 := V.hm i.castSucc
    intro e;rw [e] at h;norm_num at h
  calc
    _ = w^2*(d i.val^2*(∑ j, V.p j*V.v i.castSucc j*V.v i.castSucc j) +
        ((∑ j, V.p j*V.v i.castSucc j*CradleScale.F V i j) - ∑ j, V.p j*V.v i.succ j*CradleScale.F V i j)) := by
      rw [←sum_sub_distrib,mul_sum _ _ (d i.val^2),←sum_add_distrib,mul_sum _ _ (w^2)]
      refine sum_congr rfl fun j _ => ?_
      have f : u j^2*CradleScale.F V i j = (CradleSegment.edge b d i.val)^2*(V.v i.castSucc j-V.v i.succ j) := CradleScale.flux V i j
      rw [CradleOff.R,CradleOff.T,vp,eq,one_mul]
      have ef : (u j*CradleScale.F V i j/CradleSegment.edge b d i.val)^2 =
          (V.v i.castSucc j - V.v i.succ j)*CradleScale.F V i j := by
        rw [div_pow,mul_pow,div_eq_iff pe.ne']
        linear_combination CradleScale.F V i j*f
      rw [show 1/d 0*u j*CradleScale.F V i j/(CradleSegment.edge b d i.val) =
        (1/d 0)*(u j*CradleScale.F V i j/CradleSegment.edge b d i.val) by ring, mul_pow w (_*_),mul_pow w (_*_),mul_pow (1/d 0),ef]
      field_simp
    _ = 2*w^2 := by
      rw [ort,CradleScale.Fdot,CradleScale.Fdot,if_pos le_rfl,if_neg Fin.castSucc_lt_succ.not_ge]
      change w^2*(d i.val^2*(1/d i.val^2)+(1-0))=_
      rw [mul_one_div_cancel (by positivity : d i.val^2 ≠ 0)]
      ring

lemma positive (pn : 1 ≤ n) (pb : 16 ≤ B) (c : Chain (2*n) b) (g : Flat n B b)
    (f : Profile n b d) (p0 : ∀ z, (p 0).eval z=1)
    (fl : ∀ i : Fin n, ∀ z, z*CradleOff.total (fun l => d l.val^2) p i z =
      (CradleSegment.edge b d i.val)^2*((p i.castSucc).eval z-(p i.succ).eval z))
    (i : Fin n) (x : ℝ) (px : 0 ≤ x) (sx : x ≤ 1) :
    let w := Real.sqrt (b (2*i.val+1)/b 1)
    let L := (n:ℝ)*B
    let θ := ∑ j ∈ range i.val, 2*Real.arcsin ((L/(2*b (2*j+1)))*x)
    |w*CradleOff.R d p (1/d 0) (L*x) i-Real.cos θ|+
      |w*CradleOff.T 1 b d p (1/d 0) (L*x) i-Real.sin θ| ≤ 1000000*(1/(n:ℝ)+x) := by
  intro w L θ
  have pd := f.pos 0 (by omega)
  have lp : 0 < L := by unfold L; positivity
  let r := CradleOff.R d p (1/d 0) (L*x)
  let t := CradleOff.T 1 b d p (1/d 0) (L*x)
  have r0 : r ⟨0,pn⟩=1 := by
    unfold r CradleOff.R
    rw [show (⟨0,pn⟩ : Fin n).castSucc=0 by rfl,p0]
    simp [pd.ne']
  have h := CradleOff.solve pn (by norm_num : (0:ℝ) < 1) c f (p:=p)
    (fun j z => by rw [one_mul];exact fl j z) (1/d 0) (L*x)
  change b 1*t ⟨0,pn⟩=L*x/1*r ⟨0,pn⟩ ∧
    (∀ j k : Fin n, j.val+1=k.val → b (2*j.val+2)*r k=b (2*j.val+1)*r j-L*x/1*t j) ∧
    (∀ j k : Fin n, j.val+1=k.val → b (2*k.val+1)*t k=b (2*j.val+2)*t j+L*x/1*r k) at h
  simp only [div_one,r0,mul_one] at h
  have u := cradle_quadratic_wave_phase pn pb c g r t (u:=L*x)
    (by positivity) (mul_le_of_le_one_right lp.le sx) r0 h.1 h.2.1 h.2.2 i
  dsimp only at u
  have eq : θ=∑ j ∈ range i.val, 2*Real.arcsin (L*x/(2*b (2*j+1))) := by
    apply sum_congr rfl
    intro j _
    rw [div_mul_eq_mul_div]
  rw [eq]
  rw [show L*x/((n:ℝ)*B) = x by change L*x/L=x;field_simp] at u
  exact u
end CradleBank

theorem spring_chain_quadratic_carrier_rows {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 1 ≤ n) (pb : 16 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (inj : Function.Injective (fun j => u j^2)) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2)) :
    let L := (n:ℝ)*B
    let P := fun (i : ℕ) (x : ℝ) => ∑ j ∈ Finset.range i, 2*Real.arcsin (L/(2*b (2*j+1))*x)
    ∃ (p : Fin (n+1) → Polynomial ℝ) (R T : ℕ → Polynomial ℝ),
      (∀ i, (p i).natDegree ≤ i.val) ∧ (∀ i j, (p i).eval (u j^2)=V.v i j) ∧
      ∀ i : Fin n,
        let w := Real.sqrt (b (2*i.val+1)/b 1)
        let h := w*(1/d 0)*d i.val
        (R i.val).natDegree ≤ 2*i.val+1 ∧ (T i.val).natDegree ≤ 2*i.val+1 ∧
        (∀ x : ℝ, (R i.val).eval x = h*(p i.castSucc).eval ((L*x)^2) ∧
          (T i.val).eval (-x) = -(T i.val).eval x) ∧
        |h-1| ≤ 1000000*(1/(n:ℝ)) ∧
        (∀ x : ℝ, |x| ≤ 1 →
          |(R i.val).eval x-Real.cos (P i.val x)|+|(T i.val).eval x-Real.sin (P i.val x)| ≤
            1000000*(1/(n:ℝ)+|x|)) ∧
        (∑ j, d 0^2*V.p j*(((R i.val).eval (u j/L))^2+
          ((T i.val).eval (u j/L))^2)) = 2*w^2 := by
  intro L P
  have lp : 0 < L := by unfold L;positivity
  have pd := f.pos 0 (by omega)
  obtain ⟨p,dp,vp⟩ := CradleScale.rows V
  obtain ⟨p0,fl⟩ := CradleOff.exact_row V inj dp vp
  let W := fun i : Fin n => Real.sqrt (b (2*i.val+1)/b 1)
  choose r t pol using (fun i : Fin n => CradleBank.polys b d L dp i (W i))
  let R := fun j : ℕ => if h : j < n then r ⟨j,h⟩ else 0
  let T := fun j : ℕ => if h : j < n then t ⟨j,h⟩ else 0
  refine ⟨p,R,T,dp,vp,?_⟩
  intro i w h
  have er : R i.val=r i := dif_pos i.isLt
  have et : T i.val=t i := dif_pos i.isLt
  rw [er,et]
  obtain ⟨dr,dt,ev⟩ := pol i
  have exacts (x : ℝ) : (r i).eval x = h*(p i.castSucc).eval ((L*x)^2) ∧
      (t i).eval (-x) = -(t i).eval x := by
    rw [(ev x).1,(ev (-x)).2,(ev x).2]
    unfold CradleOff.R CradleOff.T h w W
    rw [mul_neg,neg_sq]
    constructor <;> ring
  have approx (x : ℝ) (px : 0 ≤ x) (sx : x ≤ 1) :
      |(r i).eval x-Real.cos (P i.val x)|+|(t i).eval x-Real.sin (P i.val x)| ≤
        1000000*(1/(n:ℝ)+x) := by
    rw [(ev x).1,(ev x).2]
    exact CradleBank.positive pn pb c g f p0 fl i x px sx
  refine ⟨dr,dt,exacts,?_,?_,?_⟩
  · have hz := vp i.castSucc 0
    rw [u0,zero_pow (by decide : 2 ≠ 0),V.dc] at hz
    have k := approx 0 le_rfl zero_le_one
    rw [(exacts 0).1,mul_zero,zero_pow (by decide : 2 ≠ 0),hz,mul_one,
      show P i.val 0=0 by simp [P],Real.cos_zero,add_zero] at k
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans k
  · intro x sx
    rcases le_total 0 x with px|nx
    · rw [abs_of_nonneg px] at sx ⊢
      exact approx x px sx
    have a : P i.val (-x) = -P i.val x := by
      simp only [P,mul_neg,Real.arcsin_neg,Finset.sum_neg_distrib]
    have e : (r i).eval (-x) = (r i).eval x := by rw [(exacts (-x)).1,(exacts x).1,mul_neg,neg_sq]
    rw [abs_of_nonpos nx] at sx ⊢
    have h' := approx (-x) (by linarith) sx
    rwa [e,(exacts x).2,a,Real.cos_neg,Real.sin_neg,show -(t i).eval x - -Real.sin (P i.val x) = -((t i).eval x-Real.sin (P i.val x)) by ring,abs_neg] at h'
  · apply Eq.trans _ (CradleBank.energy V vp pd i w)
    refine sum_congr rfl fun j _ => ?_
    rw [(ev _).1,(ev _).2,show L*(u j/L)=u j by field_simp]
