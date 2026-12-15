import AFTD.Prelude
import AFTD.Kb.Physics.CradleLowWaveLipschitz
import AFTD.Kb.Physics.SpringChainQuadraticLowModeDelocalization
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_quadratic_off_grid_response

Topic: classical_mechanics   Node: f11c57da21fb

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Take n≥1, B≥16, s>0 and quadratic segment data b,d satisfying CradleSegment.Chain (2n) b, Flat n B b and Profile n b d. Let V be spectral data on injective grid x for mᵢ=dᵢ² and kᵢ=(s edge(b,d,i))². For real polynomials pᵢ of degree at most i with pᵢ(xⱼ)=vᵢⱼ write Fᵢ(z)=∑_{a≤i} mₐ pₐ(z). For 0<xⱼ≤(nsB)² and real y with y²≤(nsB)², at every spring i one has n V.pⱼ(sB)² (mᵢ(pᵢ(y²)−vᵢⱼ)²+(yFᵢ(y²)−√xⱼ Fᵢ(xⱼ))²/kᵢ) ≤ 524288(y−√xⱼ)².
-/

namespace CradleOff
open CradleSegment CradleScale Polynomial Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {b d : Seq} {B s : ℝ} {x m : Vec n} {k : Fin n → ℝ}
    {p : Fin (n+1) → ℝ[X]}

def total (m : Vec n) (p : Fin (n+1) → ℝ[X]) (i : Fin n) (y : ℝ) :=
  ∑ a ∈ pre i.castSucc, m a*(p a).eval y

theorem exact_row (V : Spectral x m k)
    (hx : Function.Injective x)
    (dp : ∀ i, (p i).natDegree ≤ i.val)
    (vp : ∀ i j, (p i).eval (x j) = V.v i j) :
    (∀ z, (p 0).eval z = 1) ∧
    (∀ i : Fin n, ∀ z, z*total m p i z = k i*((p i.castSucc).eval z-(p i.succ).eval z)) := by
  have eq (f g : ℝ[X]) (df : f.natDegree ≤ n) (dg : g.natDegree ≤ n)
      (he : ∀ j, f.eval (x j) = g.eval (x j)) : f=g := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hx.injOn _ _ (fun i _ => he i)
    · rw [card_univ,Fintype.card_fin]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le df)
    rw [card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le dg)
  refine ⟨fun z => ?_,fun i z => ?_⟩
  · have t : p 0=1 := eq _ _ ((dp _).trans (by simp)) (by simp) (by simp [vp,V.init])
    simp [t]
  let A := ∑ a ∈ pre i.castSucc, C (m a)*p a
  have da : A.natDegree ≤ i.val := by
    exact natDegree_sum_le_of_forall_le _ _ fun a h =>
      (natDegree_C_mul_le _ _).trans ((dp _).trans ((CradleScale.mem _ _).mp h))
  have de : (X*A).natDegree ≤ n := natDegree_mul_le.trans (by rw [natDegree_X];omega)
  have df : (C (k i)*(p i.castSucc-p i.succ)).natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le
      ((dp _).trans i.isLt.le) ((dp _).trans i.isLt)))
  have ef : X*A=C (k i)*(p i.castSucc-p i.succ) := by
    apply eq _ _ de df
    intro j
    simp only [A,eval_mul,eval_X,eval_finsetSum,eval_C,vp,eval_sub]
    exact flux V i j
  simpa only [A,eval_mul,eval_X,eval_finsetSum,eval_C,eval_sub,total] using
    congrArg (fun q : ℝ[X] => q.eval z) ef

theorem more (m : Vec n) (p : Fin (n+1) → ℝ[X]) (i l : Fin n)
    (h : i.val+1=l.val) (y : ℝ) :
    total m p l y=total m p i y+m l.castSucc*(p l.castSucc).eval y := by
  have e : l.castSucc = i.succ := Fin.ext h.symm
  have eq : pre i.succ = insert i.succ (pre i.castSucc) := by
    ext a
    rw [CradleScale.mem,mem_insert,CradleScale.mem]
    change a.val ≤ i.val+1 ↔ a=i.succ ∨ a.val ≤ i.val
    constructor
    · intro p
      by_cases w : a.val=i.val+1
      · left;exact Fin.ext w
      right;omega
    rintro (rfl|h')
    · exact le_rfl
    omega
  unfold total
  rw [e,eq,sum_insert (by rw [CradleScale.mem];exact Fin.castSucc_lt_succ.not_ge),add_comm]

def R (d : Seq) (p : Fin (n+1) → ℝ[X]) (a y : ℝ) (i : Fin n) :=
    a*d i.val*(p i.castSucc).eval (y^2)
def T (s : ℝ) (b d : Seq) (p : Fin (n+1) → ℝ[X]) (a y : ℝ) (i : Fin n) :=
    a*y*total (fun l => d l.val^2) p i (y^2)/(s*edge b d i.val)

theorem solve (pn : 1 ≤ n) (ps : 0 < s)
    (c : Chain (2*n) b) (f : Profile n b d)
    (fl : ∀ i : Fin n, ∀ z, z*total (fun l => d l.val^2) p i z =
      (s*edge b d i.val)^2*((p i.castSucc).eval z-(p i.succ).eval z)) (a y : ℝ) :
    let r := R d p a y
    let t := T s b d p a y
    b 1*t ⟨0,pn⟩=y/s*r ⟨0,pn⟩ ∧
    (∀ i l : Fin n, i.val+1=l.val → b (2*i.val+2)*r l=b (2*i.val+1)*r i-y/s*t i) ∧
    (∀ i l : Fin n, i.val+1=l.val → b (2*l.val+1)*t l=b (2*i.val+2)*t i+y/s*r l) := by
  dsimp only
  have pe (i : Fin n) : 0 < edge b d i.val :=
    mul_pos (f.pos _ i.isLt.le) (c.p _ (by omega) (by omega))
  refine ⟨?_,fun i l h => ?_,fun i l h => ?_⟩
  · have e : pre (0 : Fin (n+1))={0} := by ext j;simp [pre]
    have d0 := f.pos 0 (by omega)
    have b1 := c.p 1 (by decide) (by omega)
    have cl : (⟨0,pn⟩ : Fin n).castSucc=0 := rfl
    simp only [T,R,total,edge,cl,e,sum_singleton,Fin.val_zero,Nat.mul_zero,zero_add]
    field_simp
  · have d1 : d l.val*b (2*i.val+2)=edge b d i.val := by rw [←h,←f.adj _ i.isLt];rfl
    have d2 : d i.val*b (2*i.val+1)=edge b d i.val := rfl
    have a1 : l.castSucc = i.succ := Fin.ext h.symm
    have b1 : b (2*i.val+2)*R d p a y l = a*edge b d i.val*(p i.succ).eval (y^2) := by
      unfold R;rw [a1];linear_combination a*(p i.succ).eval (y^2)*d1
    have b2 : b (2*i.val+1)*R d p a y i = a*edge b d i.val*(p i.castSucc).eval (y^2) := by
      unfold R;linear_combination a*(p i.castSucc).eval (y^2)*d2
    rw [b1,b2]
    unfold T
    have := pe i
    field_simp
    linear_combination a*fl i (y^2)
  have d1 : edge b d i.val = d l.val*b (2*i.val+2) := by
    unfold edge;rw [←h, f.adj _ i.isLt]
  have b1 := c.p (2*l.val+1) (by omega) (by omega)
  have b2 := c.p (2*i.val+2) (by omega) (by omega)
  have d2 := f.pos _ l.isLt.le
  unfold T R
  rw [more _ _ i l h,d1,edge,Fin.val_castSucc]
  field_simp
end
end CradleOff

open CradleSegment CradleScale CradleOff Polynomial
set_option maxHeartbeats 2200000

theorem spring_chain_quadratic_off_grid_response {n : ℕ}
    {B s : ℝ} {b d : ℕ → ℝ} (pn : 1 ≤ n) (pb : 16 ≤ B) (ps : 0 < s)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (f : CradleSegment.Profile n b d)
    {x : Fin (n+1) → ℝ} (hx : Function.Injective x)
    (V : CradleCuts.Spectral x (fun i => d i.val^2)
      (fun i => (s*CradleSegment.edge b d i.val)^2))
    {p : Fin (n+1) → Polynomial ℝ} (dp : ∀ i, (p i).natDegree ≤ i.val)
    (vp : ∀ i j, (p i).eval (x j) = V.v i j)
    (j : Fin (n+1)) (pj : 0 < x j) (low : x j ≤ ((n:ℝ)*s*B)^2)
    (y : ℝ) (uy : y^2 ≤ ((n:ℝ)*s*B)^2) (i : Fin n) :
    ((n:ℝ)*V.p j)*(s*B)^2*
      (d i.val^2*((p i.castSucc).eval (y^2)-V.v i.castSucc j)^2 +
      (y*CradleOff.total (fun l => d l.val^2) p i (y^2) -
        Real.sqrt (x j)*CradleScale.F V i j)^2/(s*CradleSegment.edge b d i.val)^2)
      ≤ 524288*(y-Real.sqrt (x j))^2 := by
  let z := Real.sqrt (x j)
  let a := Real.sqrt ((n:ℝ)*V.p j)
  have za : z^2=x j := Real.sq_sqrt pj.le
  have aa : a^2=(n:ℝ)*V.p j := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (V.pp j).le)
  have q : (y/s)^2 ≤ ((n:ℝ)*B)^2 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith only [uy]
  have pe (l : Fin n) : 0 < edge b d l.val :=
    mul_pos (f.pos _ l.isLt.le) (c.p _ (by omega) (by omega))
  have t (l : Fin n) : total (fun r => d r.val^2) p l (z^2)=F V l j := by
    simp only [za,total,vp,CradleScale.F]
  have h (l : Fin n) : |R d p a z l| ≤ 8 ∧ |T s b d p a z l| ≤ 8 := by
    obtain ⟨h₁,h₂⟩ := spring_chain_quadratic_low_mode_delocalization pn pb ps c g f V j pj low
    constructor
    · apply le_of_sq_le_sq _ (by norm_num)
      rw [sq_abs,R,mul_pow,mul_pow,aa,za,vp]
      simpa only [Fin.val_castSucc,show (8:ℝ)^2=64 by norm_num] using h₁ l.castSucc
    have := pe l
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs,CradleOff.T,t,div_pow,mul_pow,mul_pow,aa,za,div_le_iff₀ (by positivity)]
    simpa only [show (8:ℝ)^2=64 by norm_num] using h₂ l
  obtain ⟨init,fl⟩ := exact_row V hx dp vp
  obtain ⟨b₁,g₁,w₁⟩ := solve pn ps c f fl a y
  obtain ⟨b₂,g₂,w₂⟩ := solve pn ps c f fl a z
  have r0 : R d p a y ⟨0,pn⟩=R d p a z ⟨0,pn⟩ := by
    have cl : (⟨0,pn⟩ : Fin n).castSucc=0 := rfl
    simp only [R,cl,init]
  have lip := cradle_low_wave_lipschitz pn pb g _ _ _ _ q h r0 b₁ b₂ g₁ w₁ g₂ w₂ i
  have dr : R d p a y i-R d p a z i =
      a*d i.val*((p i.castSucc).eval (y^2)-V.v i.castSucc j) := by rw [R,R,za,vp,mul_sub]
  have dt : T s b d p a y i-T s b d p a z i =
      a*(y*total (fun r => d r.val^2) p i (y^2) - z*F V i j)/(s*edge b d i.val) := by
    rw [CradleOff.T,CradleOff.T,t,←sub_div];ring
  rw [dr,dt,←sub_div,div_pow (y-z) s,←mul_div_assoc,le_div_iff₀ (by positivity)] at lip
  simp only [mul_pow,div_pow,aa] at lip
  change _ ≤ 524288*(y-z)^2
  unfold z at lip ⊢
  simp only [mul_pow]
  rw [mul_div_assoc] at lip
  linarith only [lip]
