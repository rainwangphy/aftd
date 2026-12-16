import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainOddQuadratureComparison
import AFTD.Kb.Physics.SpringChainQuadraticOffGridResponse
import AFTD.Kb.Physics.SpringChainReflectedDisplacement
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainTwoGridQuadraticStability
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_shifted_weight_bounds

Topic: classical_mechanics   Node: b229098d118f

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use all displacement polynomials through floor(n/2), counting the center once. Reflection bounds the weighted diagonal of this kernel between one half and one on both parities. Compare the kernels by domination of polynomial norms and transfer the old rows to the shifted point using the off-grid estimate.

Let V be the spectral system of a quadratic reference with n≥1, B≥16 and multiplier s>0, W that of any symmetric chain of the same length, on strictly increasing squared grids x,y. Suppose the squared norms of all polynomials with twice degree ≤n for V.p and zW.p are within a factor two for z>0. At each unchanged node and at each node with 0<xⱼ≤(nsB)², 0≤yⱼ≤(nsB)², |√yⱼ−√xⱼ|≤sB/10000, one has V.pⱼ/16≤zW.pⱼ≤16V.pⱼ.
-/

open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 3500
namespace CradleBoth
open CradleScale Polynomial CradleTest CradleHalf
open CradleCuts hiding P
variable {n : ℕ} {x y m M : Vec n} {k K : Fin n → ℝ}
  {V : Spectral x m k} {W : Spectral y M K} {p q : Fin (n+1) → ℝ[X]}
  {c : ℝ} {i : Fin (n+1)}

lemma column (A : CradleTest.Basis V p) (hx : StrictMono x) (mm : ∀ a, m a.rev=m a)
    (km : ∀ a, k a.rev=k a) (hi : i.val=n/2+1) (j : Fin (n+1)) :
    1/2 ≤ V.p j*CradleHalf.size m p i (x j) ∧ V.p j*CradleHalf.size m p i (x j) ≤ 1 := by
  let u := fun l => V.v l j*m l*V.v l j
  let v := fun l => if l < i then u l else 0
  have nn (l) : 0 ≤ u l := by
    unfold u
    rw [mul_right_comm,←sq]
    exact mul_nonneg (sq_nonneg _) (V.hm _).le
  have nv (l) : 0 ≤ v l := by unfold v;split;exact nn _;exact le_rfl
  have point (l : Fin (n+1)) : u l ≤ v l+v l.rev := by
    have t : u l.rev=u l := by
      unfold u
      rw [spring_chain_reflected_displacement V hx mm km,mm]
      have h : ((-1:ℝ)^j.val)^2=1 := by rw [←pow_mul,mul_comm,pow_mul];norm_num
      linear_combination V.v l j*m l*V.v l j*h
    by_cases a : l < i
    · rw [show v l=u l from if_pos a]
      exact le_add_of_nonneg_right (nv _)
    have b : l.rev < i := by simp only [Fin.lt_def,Fin.val_rev] at a ⊢;omega
    rw [show v l.rev=u l.rev from if_pos b,t]
    exact le_add_of_nonneg_left (nv _)
  have rep : (∑ l, v l) = CradleHalf.size m p i (x j) := by
    simp only [v,CradleHalf.size,lower,sum_filter,A.eval]
    exact sum_congr rfl fun l _ => by unfold u;split <;> ring
  have z : (∑ l, u l)*V.p j = 1 := by simpa only [u,if_true] using V.complete j j
  have a : ∑ l, u l ≤ 2*CradleHalf.size m p i (x j) := by
    apply (sum_le_sum (s:=univ) (fun l _ => point l)).trans
    rw [sum_add_distrib,show (∑ l : Fin (n+1), v l.rev) = ∑ l, v l from
      Equiv.sum_comp (Fin.revPerm (n:=n+1)) v,rep,two_mul]
  have b : CradleHalf.size m p i (x j) ≤ ∑ l, u l := by
    rw [←rep]
    refine sum_le_sum fun l _ => ?_
    unfold v
    split
    · exact le_rfl
    exact nn _
  constructor <;> linarith only [z,mul_le_mul_of_nonneg_right a (V.pp j).le,
    mul_le_mul_of_nonneg_right b (V.pp j).le]

lemma compare (A : CradleTest.Basis V p) (B : CradleTest.Basis W q)
    (pc : 0 < c) (hi : i.val=n/2+1)
    (h : ∀ f : ℝ[X], 2*f.natDegree ≤ n →
      E V.p (ev x f) ≤ 2*c*E W.p (ev y f) ∧ c*E W.p (ev y f) ≤ 2*E V.p (ev x f))
    (j : Fin (n+1))
    (ox : 1/2 ≤ V.p j*CradleHalf.size m p i (x j) ∧ V.p j*CradleHalf.size m p i (x j) ≤ 1)
    (ny : 1/2 ≤ W.p j*CradleHalf.size M q i (y j) ∧ W.p j*CradleHalf.size M q i (y j) ≤ 1)
    (err : V.p j*(∑ l ∈ lower i, m l*((p l).eval (y j)-(p l).eval (x j))^2) ≤ 1/16) :
    V.p j/16 ≤ c*W.p j ∧ c*W.p j ≤ 16*V.p j := by
  have deg (f : ℝ[X]) (df : f=0 ∨ f.natDegree < i.val) : 2*f.natDegree ≤ n := by
    rcases df with rfl|h'
    · simp
    omega
  have lo := CradleHalf.domination B A (i:=i) (c:=2*c) (by positivity)
    (fun f df => (h f (deg f df)).1) (y j)
  have up := CradleHalf.domination A B (i:=i) (c:=2/c) (by positivity)
    (fun f df => by
      rw [div_mul_eq_mul_div,le_div_iff₀ pc]
      linarith only [(h f (deg f df)).2]) (y j)
  rw [div_mul_eq_mul_div,le_div_iff₀ pc] at up
  let T := fun l => m l*((p l).eval (y j)-(p l).eval (x j))^2
  have both : CradleHalf.size m p i (x j) ≤ 2*CradleHalf.size m p i (y j)+2*∑ l ∈ lower i, T l ∧
      CradleHalf.size m p i (y j) ≤ 2*CradleHalf.size m p i (x j)+2*∑ l ∈ lower i, T l := by
    unfold CradleHalf.size
    constructor <;> rw [mul_sum,mul_sum,←sum_add_distrib] <;> refine sum_le_sum fun l _ => ?_
    · unfold T
      linarith only [mul_nonneg (V.hm l).le (sq_nonneg ((p l).eval (x j)-2*(p l).eval (y j)))]
    unfold T
    linarith only [mul_nonneg (V.hm l).le (sq_nonneg ((p l).eval (y j)-2*(p l).eval (x j)))]
  let a := CradleHalf.size m p i (y j)
  have b1 : 1/8 ≤ V.p j*a := by
    linarith only [ox.1,err,mul_le_mul_of_nonneg_left both.1 (V.pp j).le]
  have b2 : V.p j*a ≤ 4 := by
    linarith only [ox.2,err,mul_le_mul_of_nonneg_left both.2 (V.pp j).le]
  have ap : 0 < a := pos_of_mul_pos_right (by linarith : 0 < V.p j*a) (V.pp j).le
  constructor
  · apply le_of_mul_le_mul_right _ ap
    linarith only [b2,ny.1,mul_le_mul_of_nonneg_left lo (W.pp j).le]
  apply le_of_mul_le_mul_right _ ap
  linarith only [b1,ny.2,mul_le_mul_of_nonneg_left up (W.pp j).le]

end CradleBoth
open CradleScale CradleSegment

theorem spring_chain_shifted_weight_bounds {n : ℕ} {B s : ℝ} {b d : ℕ → ℝ}
    (pn : 1 ≤ n) (pb : 16 ≤ B) (ps : 0 < s) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {x y M : Fin (n+1) → ℝ} {k : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (V : CradleCuts.Spectral x (fun i => d i.val^2)
      (fun i => (s*CradleSegment.edge b d i.val)^2))
    (W : CradleCuts.Spectral y M k) (hm : ∀ a, M a.rev=M a) (hk : ∀ a, k a.rev=k a)
    {z : ℝ} (pz : 0 < z)
    (mom : ∀ p : Polynomial ℝ, 2*p.natDegree ≤ n →
      (∑ j, V.p j*(p.eval (x j))^2) ≤ 2*z*(∑ j, W.p j*(p.eval (y j))^2) ∧
      z*(∑ j, W.p j*(p.eval (y j))^2) ≤ 2*(∑ j, V.p j*(p.eval (x j))^2))
    (j : Fin (n+1)) (move : y j=x j ∨
      (0 < x j ∧ x j ≤ ((n:ℝ)*s*B)^2 ∧ 0 ≤ y j ∧ y j ≤ ((n:ℝ)*s*B)^2 ∧
       |Real.sqrt (y j)-Real.sqrt (x j)| ≤ s*B/10000)) :
    V.p j/16 ≤ z*W.p j ∧ z*W.p j ≤ 16*V.p j := by
  obtain ⟨p,dp,vp⟩ := CradleScale.rows V
  obtain ⟨q,dq,vq⟩ := CradleScale.rows W
  have A : CradleTest.Basis V p := ⟨hx.injective,dp,vp⟩
  have D : CradleTest.Basis W q := ⟨hy.injective,dq,vq⟩
  let i : Fin (n+1) := ⟨n/2+1,by omega⟩
  have mm (a : Fin (n+1)) : d a.rev.val^2=d a.val^2 := by
    rw [Fin.val_rev,show n+1-(a.val+1)=n-a.val by omega,f.rev _ (by omega)]
  have km (a : Fin n) : (s*edge b d a.rev.val)^2=(s*edge b d a.val)^2 := by
    rw [Fin.val_rev,show n-(a.val+1)=n-1-a.val by omega,CradleSegment.rev_edge c g f _ a.isLt]
  apply CradleBoth.compare A D pz (i:=i) rfl mom (j:=j)
    (CradleBoth.column A hx mm km rfl j) (CradleBoth.column D hy hm hk rfl j)
  rcases move with eq|⟨x0,tx,y0,ty,mv⟩
  · simp [eq]
  have lo : (Real.sqrt (y j))^2 ≤ ((n:ℝ)*s*B)^2 := (Real.sq_sqrt y0).le.trans ty
  have ns : 0 < (n:ℝ) := by exact_mod_cast pn
  have sp : 0 < s*B := by positivity
  have each (l : Fin (n+1)) (hl : l ∈ CradleTest.lower i) :
      V.p j*(d l.val^2*((p l).eval (y j)-(p l).eval (x j))^2) ≤ 1/(16*(n:ℝ)) := by
    have li := (mem_filter.mp hl).2
    change l.val < n/2+1 at li
    let a : Fin n := ⟨l.val,by omega⟩
    have resp := spring_chain_quadratic_off_grid_response pn pb ps c g f hx.injective V dp vp
      j x0 tx _ lo a
    have first := (le_add_of_nonneg_right (a:=d a.val^2*((p a.castSucc).eval
      (Real.sqrt (y j)^2)-V.v a.castSucc j)^2)
      (show 0 ≤ (Real.sqrt (y j)*CradleOff.total (fun l => d l.val^2) p a (Real.sqrt (y j)^2) -
        Real.sqrt (x j)*CradleScale.F V a j)^2/(s*edge b d a.val)^2 by positivity))
    have safe := (mul_le_mul_of_nonneg_left first (show 0 ≤ (n:ℝ)*V.p j*(s*B)^2 from
      mul_nonneg (mul_nonneg ns.le (V.pp _).le) (sq_nonneg _))).trans resp
    rw [Real.sq_sqrt y0,show a.castSucc=l by rfl,←vp] at safe
    have bnd := pow_le_pow_left₀ (abs_nonneg _) mv 2
    rw [sq_abs] at bnd
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (pow_pos sp 2)
    change (n:ℝ)*V.p j*(s*B)^2*(d l.val^2*((p l).eval (y j)-(p l).eval (x j))^2) ≤ _ at safe
    linarith only [safe,bnd,sq_nonneg (s*B)]
  rw [mul_sum]
  apply (sum_le_sum each).trans
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,div_le_iff₀ (by positivity)]
  have card : (CradleTest.lower i).card ≤ n := by
    have ss : CradleTest.lower i ⊂ (univ : Finset (Fin (n+1))) :=
      ssubset_iff_of_subset (subset_univ _)|>.mpr ⟨i,mem_univ _,by simp [CradleTest.lower]⟩
    have h := card_lt_card ss
    rw [card_univ,Fintype.card_fin] at h
    omega
  linarith only [show ((CradleTest.lower i).card:ℝ) ≤ n by exact_mod_cast card]
