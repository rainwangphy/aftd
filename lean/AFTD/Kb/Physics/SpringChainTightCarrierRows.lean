import AFTD.Prelude
import AFTD.Kb.Physics.CradleTightWavePhase
import AFTD.Kb.Physics.SpringChainQuadraticCarrierRows
import AFTD.Kb.Physics.SpringChainNormalizedCarrierRows
import AFTD.Kb.Physics.SpringChainQuadraticOffGridResponse
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_tight_carrier_rows

Topic: classical_mechanics   Node: cfd013a012ff

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

With n≥10²¹ and 1.00005≤B≤1.00015, use frequencies normalized by n/100 and weights d₀²V.p. Their sum is one. There are polynomial mode rows of degree at most their index, and even and odd polynomials Rᵢ,Tᵢ of degree at most 2i+1 for i<n. On |x|≤10⁻¹⁹ the two wave errors sum to at most E=10¹⁶(1/n+|x|) and the displacement at x² differs from the cosine by at most 4E, with the stated uniform size bounds. On all spectral samples the total weighted energy of each pair is at most 400 and of the associated displacement at most 1600.
-/

open Finset
set_option maxHeartbeats 4400000
set_option maxRecDepth 4000
namespace CradleTightBank
open Polynomial CradleOff CradleSegment CradleScale
variable {n : ℕ} {b d : ℕ → ℝ} {B : ℝ} {u : Fin (n+1) → ℝ}
    {p : Fin (n+1) → Polynomial ℝ}

lemma positive (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000) (c : Chain (2*n) b) (g : Flat n B b)
    (f : Profile n b d) (p0 : ∀ z, (p 0).eval z=1)
    (fl : ∀ i : Fin n, ∀ z, z*CradleOff.total (fun l => d l.val^2) p i z =
      (CradleSegment.edge b d i.val)^2*((p i.castSucc).eval z-(p i.succ).eval z))
    (i : Fin n) (x : ℝ) (px : 0 ≤ x) (sx : x ≤ 1/10^19) :
    let w := Real.sqrt (b (2*i.val+1)/b 1)
    let L := (n:ℝ)/100
    let θ := ∑ j ∈ range i.val, 2*Real.arcsin ((L/(2*b (2*j+1)))*x)
    |w*CradleOff.R d p (1/d 0) (L*x) i-Real.cos θ|+
      |w*CradleOff.T 1 b d p (1/d 0) (L*x) i-Real.sin θ| ≤ 10^16*(1/(n:ℝ)+x) := by
  intro w L θ
  have pd := f.pos 0 (by omega)
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have lp : 0 < L := by unfold L; positivity
  let r := CradleOff.R d p (1/d 0) (L*x)
  let t := CradleOff.T 1 b d p (1/d 0) (L*x)
  have r0 : r ⟨0,by omega⟩=1 := by
    unfold r CradleOff.R
    rw [show (⟨0,by omega⟩ : Fin n).castSucc=0 by rfl,p0]
    simp [pd.ne']
  have h := CradleOff.solve (by omega) (by norm_num : (0:ℝ) < 1) c f (p:=p)
    (fun j z => by rw [one_mul];exact fl j z) (1/d 0) (L*x)
  change b 1*t ⟨0,by omega⟩=L*x/1*r ⟨0,by omega⟩ ∧
    (∀ j k : Fin n, j.val+1=k.val → b (2*j.val+2)*r k=b (2*j.val+1)*r j-L*x/1*t j) ∧
    (∀ j k : Fin n, j.val+1=k.val → b (2*k.val+1)*t k=b (2*j.val+2)*t j+L*x/1*r k) at h
  simp only [div_one,r0,mul_one] at h
  have u := cradle_tight_wave_phase pn pb sb c g r t (u:=L*x)
    (by positivity) (by unfold L;linarith only [mul_le_mul_of_nonneg_left sx (Nat.cast_nonneg (α:=ℝ) n)]) r0 h.1 h.2.1 h.2.2 i
  dsimp only at u
  have eq : θ=∑ j ∈ range i.val, 2*Real.arcsin (L*x/(2*b (2*j+1))) := by
    apply sum_congr rfl
    intro j _
    rw [div_mul_eq_mul_div]
  rw [eq]
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [show L*x/(n:ℝ)=x/100 by unfold L;field_simp] at u
  linarith only [u,px]
end CradleTightBank

theorem CradleTightBank.raw {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (inj : Function.Injective (fun j => u j^2)) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2)) :
    let L := (n:ℝ)/100
    let P := fun (i : ℕ) (x : ℝ) => ∑ j ∈ Finset.range i, 2*Real.arcsin (L/(2*b (2*j+1))*x)
    ∃ (p : Fin (n+1) → Polynomial ℝ) (R T : ℕ → Polynomial ℝ),
      (∀ i, (p i).natDegree ≤ i.val) ∧ (∀ i j, (p i).eval (u j^2)=V.v i j) ∧
      ∀ i : Fin n,
        let w := Real.sqrt (b (2*i.val+1)/b 1)
        let h := w*(1/d 0)*d i.val
        (R i.val).natDegree ≤ 2*i.val+1 ∧ (T i.val).natDegree ≤ 2*i.val+1 ∧
        (∀ x : ℝ, (R i.val).eval x = h*(p i.castSucc).eval ((L*x)^2) ∧
          (T i.val).eval (-x) = -(T i.val).eval x) ∧
        |h-1| ≤ 10^16*(1/(n:ℝ)) ∧
        (∀ x : ℝ, |x| ≤ 1/10^19 →
          |(R i.val).eval x-Real.cos (P i.val x)|+|(T i.val).eval x-Real.sin (P i.val x)| ≤
            10^16*(1/(n:ℝ)+|x|)) ∧
        (∑ j, d 0^2*V.p j*(((R i.val).eval (u j/L))^2+
          ((T i.val).eval (u j/L))^2)) = 2*w^2 := by
  intro L P
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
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
  have approx (x : ℝ) (px : 0 ≤ x) (sx : x ≤ 1/10^19) :
      |(r i).eval x-Real.cos (P i.val x)|+|(t i).eval x-Real.sin (P i.val x)| ≤
        10^16*(1/(n:ℝ)+x) := by
    rw [(ev x).1,(ev x).2]
    exact CradleTightBank.positive pn pb sb c g f p0 fl i x px sx
  refine ⟨dr,dt,exacts,?_,?_,?_⟩
  · have hz := vp i.castSucc 0
    rw [u0,zero_pow (by decide : 2 ≠ 0),V.dc] at hz
    have k := approx 0 le_rfl (by positivity)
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

theorem spring_chain_tight_carrier_rows {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (inj : Function.Injective (fun j => u j^2)) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2)) :
    let L := (n:ℝ)/100
    let P := fun (i : ℕ) (x : ℝ) => ∑ j ∈ Finset.range i, 2*Real.arcsin (L/(2*b (2*j+1))*x)
    let E := fun x : ℝ => 10^16*(1/(n:ℝ)+|x|)
    let w := fun j => d 0^2*V.p j
    let y := fun j => u j/L
    (∑ j, w j)=1 ∧
    ∃ (p : Fin (n+1) → Polynomial ℝ) (R T : ℕ → Polynomial ℝ),
      (∀ i, (p i).natDegree ≤ i.val) ∧ (∀ i j, (p i).eval (y j^2)=V.v i j) ∧
      ∀ i : Fin n,
        (R i.val).natDegree ≤ 2*i.val+1 ∧ (T i.val).natDegree ≤ 2*i.val+1 ∧
        (∀ x : ℝ, (R i.val).eval (-x)=(R i.val).eval x ∧ (T i.val).eval (-x) = -(T i.val).eval x) ∧
        (∀ x : ℝ, |x| ≤ 1/10^19 →
          |(R i.val).eval x-Real.cos (P i.val x)|+|(T i.val).eval x-Real.sin (P i.val x)| ≤ E x ∧
          |(p i.castSucc).eval (x^2)-Real.cos (P i.val x)| ≤ 4*E x ∧
          |(R i.val).eval x|+|(T i.val).eval x| ≤ 3000000 ∧ |(p i.castSucc).eval (x^2)| ≤ 10^7) ∧
        (∑ j, w j*(((R i.val).eval (y j))^2+((T i.val).eval (y j))^2)) ≤ 400 ∧
        (∑ j, w j*((p i.castSucc).eval (y j^2))^2) ≤ 1600 := by
  intro L P E w y
  have n1 : 1 ≤ n := by omega
  have np : 10^21 ≤ (n:ℝ) := by exact_mod_cast pn
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have lp : 0 < L := by unfold L;positivity
  have pd := f.pos 0 (by omega)
  have pw (j) : 0 ≤ w j := mul_nonneg (sq_nonneg _) (V.pp j).le
  have le : 10^16*(1/(n:ℝ)) ≤ 1/2 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨p,R,T,dp,vp,row⟩ := CradleTightBank.raw pn pb sb c g f inj u0 V
  let q := fun j => (p j).comp (Polynomial.C (L^2)*Polynomial.X)
  have qx (i) (x : ℝ) : (q i).eval (x^2)=(p i).eval ((L*x)^2) := by
    unfold q
    rw [CradlePrepared.rescale,mul_pow L x]
  have val (i j) : (q i).eval (y j^2)=V.v i j := by
    rw [qx,show L*y j=u j by unfold y;field_simp,vp]
  constructor
  · have h := V.orth 0 0
    simp only [V.init,mul_one,if_true,Fin.val_zero] at h
    unfold w
    rw [←mul_sum,h,mul_one_div_cancel (by positivity : d 0^2 ≠ 0)]
  refine ⟨q,R,T,?_,val,?_⟩
  · intro i
    unfold q
    have z : (Polynomial.C (L^2)*Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul (dp i) z).trans (by simp))
  intro i
  let h := Real.sqrt (b (2*i.val+1)/b 1)*(1/d 0)*d i.val
  obtain ⟨dr,dt,ev,small,approx,mass⟩ := row i
  change |h-1| ≤ 10^16*(1/(n:ℝ)) at small
  have bound := small.trans le
  have norm (x : ℝ) : (R i.val).eval x=h*(q i.castSucc).eval (x^2) := by
    rw [qx]
    exact (ev x).1
  have e : (∑ j, w j*(((R i.val).eval (y j))^2+((T i.val).eval (y j))^2)) ≤ 400 := by
    apply mass.le.trans
    have a := c.p (2*i.val+1) (by omega) (by omega)
    have a0 := c.p 1 (by omega) (by omega)
    rw [Real.sq_sqrt (by positivity),←mul_div_assoc,div_le_iff₀ a0]
    have l := (CradleTight.bonds pn pb sb c g 1 (by omega) (by omega)).1
    have t := (CradleTight.bonds pn pb sb c g (2*i.val+1) (by omega) (by omega)).2.1
    linarith
  refine ⟨dr,dt,?_,?_,e,?_⟩
  · intro x
    exact ⟨by rw [norm,norm,neg_sq],(ev x).2⟩
  · intro x sx
    have err : |(R i.val).eval x-Real.cos (P i.val x)|+|(T i.val).eval x-Real.sin (P i.val x)| ≤ E x :=
      approx x sx
    have dm : |h-1| ≤ E x := small.trans (by unfold E;linarith [abs_nonneg x])
    have pq : |(q i.castSucc).eval (x^2)-Real.cos (P i.val x)| ≤ 4*E x :=
      CradlePrepared.normalize ((abs_nonneg _).trans dm) (Real.abs_cos_le_one _) bound dm
        (by rw [←norm];exact (le_add_of_nonneg_right (abs_nonneg _)).trans err)
    refine ⟨err,pq,?_,?_⟩
    · unfold E at err
      linarith only [err,Real.abs_cos_le_one (P i.val x),Real.abs_sin_le_one (P i.val x),sx,le,
        abs_sub_abs_le_abs_sub ((R i.val).eval x) (Real.cos (P i.val x)),
        abs_sub_abs_le_abs_sub ((T i.val).eval x) (Real.sin (P i.val x))]
    · unfold E at pq
      linarith only [pq,Real.abs_cos_le_one (P i.val x),le,sx,
        abs_sub_abs_le_abs_sub ((q i.castSucc).eval (x^2)) (Real.cos (P i.val x))]
  · apply le_trans _ (show 4*(∑ j, w j*(((R i.val).eval (y j))^2+((T i.val).eval (y j))^2)) ≤ 1600 by linarith)
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [norm,mul_pow,←mul_assoc 4,mul_comm 4 (w j),mul_assoc (w j) 4]
    apply mul_le_mul_of_nonneg_left _ (pw j)
    have hh : 1 ≤ 4*h^2 := by nlinarith [(abs_le.mp bound).1]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ((q i.castSucc).eval (y j^2))),
      sq_nonneg ((T i.val).eval (y j))]
