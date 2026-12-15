import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticLowModeDelocalization
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainQuadraticGapLower

/-!
# cradle_quadratic_wave_phase

Topic: classical_mechanics   Node: 405e6fc3f1eb

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For n≥1, B≥16 and b satisfying CradleSegment.Chain (2n) b and Flat n B b, take the real two-site wave on the n spring positions at 0≤u≤nB. Start with r₀=1 and b₁t₀=u, with b₂ᵢ₊₂ rᵢ₊₁=b₂ᵢ₊₁ rᵢ−u tᵢ and b₂ᵢ₊₃ tᵢ₊₁=b₂ᵢ₊₂ tᵢ+u rᵢ₊₁ at each step. At position i write a=√(b₂ᵢ₊₁/b₁) and θ=∑_{j<i}2 arcsin(u/(2 b₂ⱼ₊₁)). Then |a rᵢ−cos θ|+|a tᵢ−sin θ|≤1000000(1/n+u/(nB)).
-/

namespace CradlePhase
open CradleSegment CradlePoint Finset Real
noncomputable section
set_option maxHeartbeats 2500000
variable {n : ℕ} {b : Seq} {B u : ℝ}

theorem rough {n : ℕ} {b : ℕ → ℝ} {B u : ℝ}
    (pn : 1 ≤ n) (pb : 16 ≤ B)
    (g : CradleSegment.Flat n B b)
    (r t : Fin n → ℝ) (pu : 0 ≤ u) (su : u ≤ (n:ℝ)*B)
    (r0 : r ⟨0,pn⟩=1) (t0 : b 1*t ⟨0,pn⟩=u)
    (e : ∀ i j : Fin n, i.val+1=j.val →
      b (2*i.val+2)*r j=b (2*i.val+1)*r i-u*t i)
    (f : ∀ i j : Fin n, i.val+1=j.val →
      b (2*j.val+1)*t j=b (2*i.val+2)*t i+u*r j)
    (l : Fin n) : |r l| ≤ 16 ∧ |t l| ≤ 16 := by
  have q := pow_le_pow_left₀ pu su 2
  let Q := ((n:ℝ)*B)^2
  let W := fun i => r i^2+t i^2
  let P := fun i : Fin n => E (b (2*i.val+1)) u (r i) (t i)
  obtain ⟨k,_,mx⟩ := exists_max_image univ W ⟨l,mem_univ _⟩
  have np : (1:ℝ) ≤ n := by exact_mod_cast pn
  have wp : 0 ≤ W k := by unfold W;positivity
  have qp : 0 < Q := by unfold Q;positivity
  have adj (i j : Fin n) (ij : i.val+1=j.val) : |P j-P i| ≤ 4*(n:ℝ)*W k := by
    unfold P
    rw [jump (e i j ij) (f i j ij)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (t i)),abs_of_nonneg (sq_nonneg (r j))]
    have a : |b (2*i.val+2)^2-b (2*i.val+1)^2| ≤ 2*(n:ℝ) :=
      diff g (2*i.val+1) (by omega) (by omega)
    have c : |b (2*j.val+1)^2-b (2*i.val+2)^2| ≤ 2*(n:ℝ) := by
      rw [show 2*j.val+1=2*i.val+2+1 by omega]
      exact diff g _ (by omega) (by omega)
    have ti : t i^2 ≤ W k := (le_add_of_nonneg_left (sq_nonneg (r i))).trans (mx i (mem_univ _))
    have rj : r j^2 ≤ W k := (le_add_of_nonneg_right (sq_nonneg (t j))).trans (mx j (mem_univ _))
    linarith only [mul_le_mul a ti (sq_nonneg _) (by positivity),mul_le_mul c rj (sq_nonneg _) (by positivity)]
  have comp (i : Fin n) : Q/4*W i ≤ P i ∧ P i ≤ 4*Q*W i := by
    obtain ⟨a,c⟩ := flat_bounds pn pb g (2*i.val+1) (by omega) (by omega)
    exact CradlePoint.compare a c q _ _
  have low (i : Fin n) : Q/8 * W k ≤ 4*Q*W i := by
    have big : 64*(n:ℝ)^2 ≤ Q := by
      unfold Q
      nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 16*(n:ℝ)) (show 16*(n:ℝ) ≤ n*B by nlinarith) 2]
    have eq := across pn P (by positivity) adj k i
    linarith only [eq,(comp k).1,(comp i).2,mul_le_mul_of_nonneg_right big wp]
  let z : Fin n := ⟨0,pn⟩
  have a := (flat_bounds pn pb g 1 (by decide) (by omega)).1
  have init : W z ≤ 3 := by
    have bnd : (t z)^2 ≤ 2 := by
      apply le_of_mul_le_mul_left _ (show 0 < (b 1)^2 by unfold Q at qp;linarith)
      have v : b 1*t z=u := t0
      rw [←mul_pow,v]
      unfold Q at qp;linarith
    unfold W z
    rw [r0,one_pow]
    change 1+(t z)^2 ≤ 3
    linarith
  have hi : W k ≤ 96 := by
    apply le_of_mul_le_mul_left _ qp
    linarith only [low z,mul_le_mul_of_nonneg_left init qp.le]
  have endw := (mx l (mem_univ _)).trans hi
  unfold W at endw
  constructor <;> apply le_of_sq_le_sq _ (by norm_num) <;> rw [sq_abs] <;>
    linarith only [endw,sq_nonneg (r l),sq_nonneg (t l)]

def a (b : Seq) (s : ℝ) (i : ℕ) := b i/s

theorem range_a (pn : 1 ≤ n) (pb : 16 ≤ B) (c : Chain (2*n) b) (g : Flat n B b)
    (i : ℕ) (pi : 0 < i) (si : i ≤ 2*n) :
    3/4 ≤ a b (n*B) i ∧ a b (n*B) i ≤ 2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have ip := c.p i pi si
  obtain ⟨l,h⟩ := flat_bounds pn pb g i pi si
  unfold a
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
    linarith only [l,h,sq_nonneg ((n:ℝ)*B)]

theorem vary (pn : 1 ≤ n) (pb : 16 ≤ B) (c : Chain (2*n) b) (g : Flat n B b)
    (i : ℕ) (pi : 0 < i) (si : i+2 ≤ 2*n) :
    let x := a b (n*B) i
    let y := a b (n*B) (i+1)
    let z := a b (n*B) (i+2)
    |z-x| ≤ 4/(n:ℝ) ∧ |Real.sqrt x*Real.sqrt z-y| ≤ 12/(n:ℝ)^2 := by
  let x := a b (n*B) i
  let y := a b (n*B) (i+1)
  let z := a b (n*B) (i+2)
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have bp : (1:ℝ) ≤ B^2 := by nlinarith
  have sx : 3/4 ≤ x := (range_a pn pb c g i pi (by omega)).1
  have sy : 3/4 ≤ y := (range_a pn pb c g (i+1) (by omega) (by omega)).1
  have sz : 3/4 ≤ z := (range_a pn pb c g (i+2) (by omega) si).1
  have dd : |z^2-x^2| ≤ 4/(n:ℝ) := by
    unfold x z a
    rw [div_pow,div_pow,←sub_div,abs_div,abs_of_nonneg (sq_nonneg ((n:ℝ)*B)),
      div_le_div_iff₀ (by positivity) np]
    have h : |b (i+2)^2-b i^2| ≤ 4*(n:ℝ) := by
      linarith only [CradlePoint.diff g i pi (by omega),
        CradlePoint.diff g (i+1) (by omega) (by omega),
        abs_sub_le (b (i+2)^2) (b (i+1)^2) (b i^2)]
    linarith only [mul_le_mul_of_nonneg_right h np.le,
      mul_le_mul_of_nonneg_left bp (sq_nonneg (n:ℝ))]
  have d : |z-x| ≤ 4/(n:ℝ) := by
    rw [←mul_one |z-x|]
    refine (mul_le_mul_of_nonneg_left (by linarith : 1 ≤ z+x) (abs_nonneg _)).trans ?_
    rw [←abs_of_nonneg (by linarith : 0 ≤ z+x),←abs_mul,mul_comm (_-_) (_+_),←sq_sub_sq]
    exact dd
  have d2 : |x^2-2*y^2+z^2| ≤ 2/(n:ℝ)^2 := by
    unfold x y z a
    rw [div_pow,div_pow,div_pow,←mul_div_assoc,←sub_div,←add_div,
      g _ pi (by omega),g _ (by omega) (by omega),g _ (by omega) si]
    push_cast
    rw [abs_div,abs_of_nonneg (sq_nonneg ((n:ℝ)*B)),div_le_div_iff₀ (by positivity) (by positivity)]
    have e := mul_le_mul_of_nonneg_left bp (sq_nonneg (n:ℝ))
    ring_nf
    norm_num
    linarith only [e]
  have ds := pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [sq_abs,div_pow] at ds
  have dx : |x*z-y^2| ≤ 9/(n:ℝ)^2 := by
    simp only [div_eq_mul_inv] at d2 ds ⊢
    rw [abs_le];constructor <;>
      linarith only [abs_le.mp d2,ds,sq_nonneg (z-x),show 0 ≤ ((n:ℝ)^2)⁻¹ by positivity]
  refine ⟨d,?_⟩
  have eq : (Real.sqrt x*Real.sqrt z)^2=x*z := by
    rw [mul_pow,sq_sqrt (by linarith : 0 ≤ x),sq_sqrt (by linarith : 0 ≤ z)]
  have po : 3/4 ≤ Real.sqrt x*Real.sqrt z+y := by
    linarith only [sy,show 0 ≤ Real.sqrt x*Real.sqrt z by positivity]
  change |Real.sqrt x*Real.sqrt z-y| ≤ _
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ)<3/4)
  refine (mul_le_mul_of_nonneg_left po (abs_nonneg _)).trans ?_
  rw [←abs_of_nonneg (by linarith : 0 ≤ Real.sqrt x*Real.sqrt z+y),←abs_mul,mul_comm (_-_) (_+_),←sq_sub_sq,eq]
  simp only [div_eq_mul_inv] at dx ⊢
  linarith only [dx]

theorem trig (η x : ℝ) (pe : 0≤η) (se : η≤1) (sx : 3/4≤x) :
    let β := Real.arcsin (η/(2*x))
    2*x*Real.sin β=η ∧ 1/2 ≤ Real.cos β ∧ |Real.sin β| ≤ η := by
  let h := η/(2*x)
  have hp : 0 ≤ h := div_nonneg pe (by linarith)
  have hl : h ≤ 2/3 := by unfold h;rw [div_le_iff₀ (by linarith)];linarith
  have hs : h ≤ η := by
    unfold h;rw [div_le_iff₀ (by linarith)];nlinarith
  dsimp only
  rw [Real.sin_arcsin (by change -1≤h;linarith) (by change h≤1;linarith),
    mul_div_cancel₀ _ (by linarith : 2*x≠0),Real.cos_arcsin,abs_of_nonneg hp]
  exact ⟨rfl,le_of_sq_le_sq (by
    have : h^2≤4/9 := by nlinarith
    rw [Real.sq_sqrt (by change 0≤1-h^2;linarith)]
    change (1/2:ℝ)^2 ≤ 1-h^2;linarith) (by positivity),hs⟩

theorem scale_trig {η x z β γ q : ℝ}
    (sx : 3/4≤x) (d : |z-x|≤4*q) (pq : 0≤q)
    (b : 2*x*sin β=η) (g : 2*z*sin γ=η)
    (cb : 1/2≤cos β) (cg : 1/2≤cos γ)
    (ss : |sin γ|≤η) (ψ : ℝ) :
    |sin γ-sin β| ≤ 8*q*η ∧ |sin (ψ-γ)-sin (ψ-β)| ≤ 24*q*η := by
  have pe := (abs_nonneg _).trans ss
  have diff : |sin γ-sin β| ≤ 8*q*η := by
    calc
      _ ≤ |2*x*(sin γ-sin β)| := by
        rw [abs_mul,abs_of_nonneg (by linarith : 0≤2*x)]
        exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
      _ = |2*(z-x)*sin γ| := by
        rw [show 2*x*(sin γ-sin β)= -(2*(z-x)*sin γ) by linarith,abs_neg]
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith only [mul_le_mul d ss (abs_nonneg _) (by positivity)]
  have co : |cos γ-cos β| ≤ 16*q*η := by
    calc
      _ ≤ |(cos γ-cos β)*(cos γ+cos β)| := by
        rw [abs_mul,abs_of_nonneg (by linarith : 0≤cos γ+cos β)]
        exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      _ = |(sin γ-sin β)*(sin γ+sin β)| := by
        rw [show (cos γ-cos β)*(cos γ+cos β)= -((sin γ-sin β)*(sin γ+sin β)) by
          linarith only [sin_sq_add_cos_sq γ,sin_sq_add_cos_sq β],abs_neg]
      _ ≤ _ := by
        rw [abs_mul]
        have h : |sin γ+sin β| ≤ 2 := (abs_add_le _ _).trans
          (by linarith only [abs_sin_le_one γ,abs_sin_le_one β])
        linarith only [mul_le_mul diff h (abs_nonneg _) (by positivity)]
  refine ⟨diff,?_⟩
  rw [sin_sub,sin_sub,show sin ψ*cos γ-cos ψ*sin γ-(sin ψ*cos β-cos ψ*sin β)=
      sin ψ*(cos γ-cos β)-cos ψ*(sin γ-sin β) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul (abs_sin_le_one ψ) co (abs_nonneg _) zero_le_one,
    mul_le_mul (abs_cos_le_one ψ) diff (abs_nonneg _) zero_le_one]

theorem identity {R T S U β γ φ : ℝ} :
    S*cos (φ+2*β)+U*sin (φ+2*β-γ)-(R*cos φ+T*sin (φ-β)) =
      (S-R+2*sin β*T)*cos φ+(U-T-2*sin β*S)*sin (φ+β) +
      U*(sin (φ+2*β-γ)-sin (φ+2*β-β)) := by
  have x : cos (φ+2*β)=cos φ-2*sin β*sin (φ+β) := by
    rw [cos_add,cos_two_mul',sin_two_mul,sin_add]
    linear_combination cos φ * sin_sq_add_cos_sq β
  have y : sin (φ-β)=sin (φ+β)-2*sin β*cos φ := by rw [sin_sub,sin_add];ring
  rw [x,y,show φ+2*β-β=φ+β by ring];ring

theorem coeff {x y z r t l m η β γ q : ℝ}
    (sx : 3/4≤x) (sy : 3/4≤y) (sz : 3/4≤z)
    (d : |Real.sqrt x*Real.sqrt z-y| ≤ 12*q^2)
    (b : 2*x*sin β=η) (g : 2*z*sin γ=η)
    (f : y*l=x*r-η*t) (h : z*m=y*t+η*l)
    (r1 : |Real.sqrt x*r| ≤ 32) (t1 : |Real.sqrt x*t| ≤ 32) :
    |Real.sqrt z*l-Real.sqrt x*r+2*sin β*(Real.sqrt x*t)| ≤ 2400*q^2 ∧
    |Real.sqrt z*m-Real.sqrt x*t-2*sin γ*(Real.sqrt z*l)| ≤ 1000*q^2 := by
  let a := Real.sqrt x
  let c := Real.sqrt z
  have aa : a^2=x := sq_sqrt (by linarith)
  have cc : c^2=z := sq_sqrt (by linarith)
  have p : 1/2 ≤ a*c := by
    have ap : 0 ≤ a*c := by unfold a c;positivity
    apply le_of_sq_le_sq _ ap
    rw [mul_pow,aa,cc]
    nlinarith
  change |a*c-y| ≤ _ at d
  constructor
  · have e : y*(c*l-a*r+2*sin β*(a*t))=(a*c-y)*(a*r-2*sin β*(a*t)) := by
      linear_combination c*f + c*t*b + (-c*r+2*c*sin β*t)*aa
    have s : |a*r-2*sin β*(a*t)| ≤ 96 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul (2*sin β),abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
      change |a*t| ≤ 32 at t1
      change |a*r| ≤ 32 at r1
      linarith only [r1,mul_le_mul (abs_sin_le_one β) t1 (abs_nonneg _) zero_le_one]
    change |c*l-a*r+2*sin β*(a*t)| ≤ _
    apply le_of_mul_le_mul_left _ (by linarith : 0<y)
    rw [←abs_of_nonneg (by linarith : 0 ≤ y),←abs_mul,e,abs_mul,abs_of_nonneg (by linarith : 0 ≤ y)]
    linarith only [mul_le_mul d s (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right sy (sq_nonneg q),sq_nonneg q]
  have e : a*c*(c*m-a*t-2*sin γ*(c*l))= -(a*c-y)*(a*t) := by
    linear_combination a*h - a*l*g + (a*m-2*a*l*sin γ)*cc
  change |c*m-a*t-2*sin γ*(c*l)| ≤ _
  apply le_of_mul_le_mul_left _ (by linarith : 0<a*c)
  have v : |a*c|=a*c := abs_of_nonneg (by linarith)
  rw [←v,←abs_mul,e,abs_mul,abs_neg,v]
  linarith only [mul_le_mul d t1 (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right p (sq_nonneg q),sq_nonneg q]

theorem point {x r : ℝ} (sx : x ≤ 2) (u : |r| ≤ 16) :
    |Real.sqrt x*r| ≤ 32 := by
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have b : Real.sqrt x ≤ 2 := by rw [Real.sqrt_le_iff];constructor <;> linarith
  linarith only [mul_le_mul b u (abs_nonneg _) (by norm_num)]

theorem inc {x y z r t l m η q : ℝ}
    (sx : 3/4≤x ∧ x≤2) (sy : 3/4≤y) (sz : 3/4≤z ∧ z≤2)
    (d : |z-x| ≤ 4*q ∧ |Real.sqrt x*Real.sqrt z-y| ≤ 12*q^2)
    (pe : 0≤η) (se : η≤1) (pq : 0≤q)
    (f : y*l=x*r-η*t) (h : z*m=y*t+η*l)
    (r1 : |r| ≤ 16 ∧ |t| ≤ 16) (r2 : |l| ≤ 16 ∧ |m| ≤ 16) (φ : ℝ) :
    let β := Real.arcsin (η/(2*x))
    let γ := Real.arcsin (η/(2*z))
    |Real.sqrt z*l*cos (φ+2*β)+Real.sqrt z*m*sin (φ+2*β-γ)-
      (Real.sqrt x*r*cos φ+Real.sqrt x*t*sin (φ-β))| ≤ 4000*q*(q+η) := by
  let β := Real.arcsin (η/(2*x))
  let γ := Real.arcsin (η/(2*z))
  have r3 := point sx.2 r1.1
  have r4 := point sx.2 r1.2
  have r5 := point sz.2 r2.1
  have r6 := point sz.2 r2.2
  obtain ⟨a,b,e⟩ := trig η x pe se sx.1
  obtain ⟨c,p,g⟩ := trig η z pe se sz.1
  obtain ⟨u,v⟩ := coeff sx.1 sy sz.1 d.2 a c f h r3 r4
  obtain ⟨ss,sc⟩ := scale_trig sx.1 d.1 pq a c b p g (φ+2*β)
  have w : |Real.sqrt z*m-Real.sqrt x*t-2*sin β*(Real.sqrt z*l)| ≤
      1000*q^2+512*q*η := by
    rw [show Real.sqrt z*m-Real.sqrt x*t-2*sin β*(Real.sqrt z*l) =
      Real.sqrt z*m-Real.sqrt x*t-2*sin γ*(Real.sqrt z*l) +
      2*(sin γ-sin β)*(Real.sqrt z*l) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [v,mul_le_mul ss r5 (abs_nonneg _) (by positivity)]
  dsimp only
  rw [identity]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  linarith only [mul_le_mul u (abs_cos_le_one φ) (abs_nonneg _) (by positivity),
    mul_le_mul w (abs_sin_le_one (φ+β)) (abs_nonneg _) (by positivity),
    mul_le_mul r6 sc (abs_nonneg _) (by norm_num),sq_nonneg q,mul_nonneg pq pe]

end
end CradlePhase
open CradlePhase CradleSegment Finset Real
set_option maxHeartbeats 3200000

theorem cradle_quadratic_wave_phase {n : ℕ} {b : ℕ → ℝ} {B u : ℝ}
    (pn : 1 ≤ n) (pb : 16 ≤ B)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (r t : Fin n → ℝ) (pu : 0 ≤ u) (su : u ≤ (n:ℝ)*B)
    (r0 : r ⟨0,pn⟩=1) (t0 : b 1*t ⟨0,pn⟩=u)
    (e : ∀ i j : Fin n, i.val+1=j.val →
      b (2*i.val+2)*r j=b (2*i.val+1)*r i-u*t i)
    (f : ∀ i j : Fin n, i.val+1=j.val →
      b (2*j.val+1)*t j=b (2*i.val+2)*t i+u*r j)
    (i : Fin n) :
    let a := Real.sqrt (b (2*i.val+1)/b 1)
    let θ := ∑ j ∈ Finset.range i.val, 2*Real.arcsin (u/(2*b (2*j+1)))
    |a*r i-Real.cos θ|+|a*t i-Real.sin θ| ≤
      1000000*(1/(n:ℝ)+u/((n:ℝ)*B)) := by
  let L := (n:ℝ)*B
  let A := CradlePhase.a b L
  let d := fun j : Fin n => Real.sqrt (A (2*j.val+1))
  let ν := u/L
  let q := 1/(n:ℝ)
  let β := fun j : ℕ => Real.arcsin (ν/(2*A (2*j+1)))
  let P := fun j : ℕ => ∑ l ∈ range j, 2*β l
  let z : Fin n := ⟨0,pn⟩
  have np : (0:ℝ) < n := by exact_mod_cast pn
  have lp : 0<L := by unfold L;positivity
  have pv : 0≤ν := div_nonneg pu lp.le
  have sv : ν≤1 := (div_le_one lp).mpr su
  have pq : 0≤q := by unfold q;positivity
  have ra (j) (hj : j<n) : 3/4≤A (2*j+1) ∧ A (2*j+1) ≤ 2 :=
    range_a pn pb c g _ (by omega) (by omega)
  have good (j : Fin n) := rough pn pb g r t pu su r0 t0 e f j
  have small (j : Fin n) : |sin (β j.val)| ≤ ν := (trig ν _ pv sv (ra _ j.isLt).1).2.2
  have init : |d z*t z| ≤ 4*ν := by
    have qq : 3/4≤A 1 := (ra 0 pn).1
    have dp : d z ≤ 2 := by
      change Real.sqrt (A 1) ≤ _
      rw [Real.sqrt_le_iff]
      constructor <;> linarith only [(ra 0 pn).2]
    have t1 : A 1*t z=ν := by unfold A CradlePhase.a ν;rw [div_mul_eq_mul_div,t0]
    have y : |t z| ≤ 2*ν := by
      apply le_of_mul_le_mul_left _ (by linarith : 0<A 1)
      rw [←abs_of_nonneg (by linarith : 0≤A 1),←abs_mul,t1,abs_of_nonneg pv,abs_of_nonneg (by linarith : 0≤A 1)]
      linarith only [mul_le_mul_of_nonneg_right qq pv,pv]
    rw [abs_mul,abs_of_nonneg (by unfold d;positivity : 0 ≤ d z)]
    linarith only [mul_le_mul dp y (abs_nonneg _) (by norm_num)]
  let Z := fun (j : Fin n) (φ : ℝ) =>
    d j*r j*cos φ+d j*t j*sin (φ-β j.val)
  let E := 4000*q*(q+ν)
  have step (i j : Fin n) (h : i.val+1=j.val) (φ : ℝ) :
      |Z j (φ+2*β i.val)-Z i φ| ≤ E := by
    have y := (range_a pn pb c g (2*i.val+2) (by omega) (by omega)).1
    have v := vary pn pb c g (2*i.val+1) (by omega) (by omega)
    rw [show 2*i.val+1+2=2*j.val+1 by omega] at v
    have ve : |A (2*j.val+1)-A (2*i.val+1)| ≤ 4*q ∧
        |Real.sqrt (A (2*i.val+1))*Real.sqrt (A (2*j.val+1))-A (2*i.val+2)| ≤ 12*q^2 := by
      simpa only [q,div_eq_mul_inv,one_mul,inv_pow] using v
    have a : A (2*i.val+2)*r j=A (2*i.val+1)*r i-ν*t i := by
      unfold A CradlePhase.a ν
      simp only [div_mul_eq_mul_div,←sub_div,e i j h]
    have b : A (2*j.val+1)*t j=A (2*i.val+2)*t i+ν*r j := by
      unfold A CradlePhase.a ν
      simp only [div_mul_eq_mul_div,←add_div,f i j h]
    exact inc (ra _ i.isLt) y (ra _ j.isLt) ve pv sv pq a b (good i) (good j) φ
  have tel (ψ : ℝ) (k : ℕ) (hk : k<n) :
      |Z ⟨k,hk⟩ (ψ+P k)-d z*cos ψ| ≤ 4*ν+(k:ℝ)*E := by
    induction k with
    | zero =>
      have t : P 0=0 := by simp [P]
      rw [t,add_zero,Nat.cast_zero,zero_mul,add_zero]
      change |Z z ψ-d z*cos ψ| ≤ 4*ν
      unfold Z
      rw [show r z=1 from r0,mul_one,add_sub_cancel_left,abs_mul]
      simpa only [mul_one] using mul_le_mul init (abs_sin_le_one (ψ-β z.val)) (abs_nonneg _) (by positivity)
    | succ k ih =>
      have sk : k<n := by omega
      have eq : ψ+P (k+1)=ψ+P k+2*β k := by unfold P;rw [sum_range_succ,add_assoc]
      rw [eq]
      push_cast
      refine (abs_sub_le _ (Z ⟨k,sk⟩ (ψ+P k)) _).trans ?_
      have st : |Z ⟨k+1,hk⟩ (ψ+P k+2*β k)-Z ⟨k,sk⟩ (ψ+P k)| ≤ E :=
        step ⟨k,sk⟩ ⟨k+1,hk⟩ rfl (ψ+P k)
      linarith only [st,ih sk]
  have endt (ψ : ℝ) :
      |Z i (ψ+P i.val)-d z*cos ψ| ≤ 4*ν+4000*(q+ν) := by
    have pE : 0≤E := by unfold E;positivity
    have u : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
    refine (tel ψ i.val i.isLt).trans ?_
    have e : (n:ℝ)*E=4000*(q+ν) := by unfold E q;field_simp
    linarith only [mul_le_mul_of_nonneg_right u pE,e]
  have a0 := endt (-P i.val)
  have a1 := endt (π/2-P i.val)
  simp only [neg_add_cancel,Z,zero_sub,cos_zero,mul_one,sin_neg,cos_neg,mul_neg,←sub_eq_add_neg] at a0
  simp only [Z,sub_add_cancel,cos_pi_div_two,mul_zero,zero_add,sin_pi_div_two_sub,cos_pi_div_two_sub] at a1
  have br : |d i*t i| ≤ 32 := point (ra _ i.isLt).2 (good i).2
  have s1 : |d i*t i*sin (β i.val)| ≤ 32*ν := by
    rw [abs_mul];exact mul_le_mul br (small i) (abs_nonneg _) (by norm_num)
  have v1 : |cos (β i.val)-1| ≤ ν := by
    have c1 : 1/2 ≤ cos (β i.val) := (trig ν _ pv sv (ra _ i.isLt).1).2.1
    have u := small i
    have y := sin_sq_add_cos_sq (β i.val)
    have e : 0 ≤ |sin (β i.val)| *cos (β i.val) :=
      mul_nonneg (abs_nonneg _) (by linarith only [c1])
    have cc : 0 ≤ cos (β i.val) := by linarith only [c1]
    have tt : 1 ≤ |sin (β i.val)|+cos (β i.val) := by
      apply le_of_sq_le_sq _ (add_nonneg (abs_nonneg _) cc)
      rw [add_sq,sq_abs];linarith only [e,y]
    rw [abs_le];constructor <;> linarith only [tt,u,cos_le_one (β i.val),pv]
  have s2 : |d i*t i*(cos (β i.val)-1)| ≤ 32*ν := by
    rw [abs_mul];exact mul_le_mul br v1 (abs_nonneg _) (by norm_num)
  have d0 : 1/2 ≤ d z := by
    change 1/2 ≤ Real.sqrt (A 1)
    have lo : 3/4 ≤ A 1 := (ra 0 pn).1
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by linarith : 0 ≤ A 1)]
    linarith
  have pd : 0 < d z := by linarith
  have ratio : Real.sqrt (b (2*i.val+1)/b 1)=d i/d z := by
    rw [show b (2*i.val+1)/b 1 = A (2*i.val+1)/A 1 by unfold A CradlePhase.a;field_simp]
    exact Real.sqrt_div (by linarith only [(ra _ i.isLt).1]) _
  have th : (∑ j ∈ range i.val, 2*Real.arcsin (u/(2*b (2*j+1))))=P i.val := by
    apply sum_congr rfl
    intro j hj
    unfold β ν A CradlePhase.a
    have := c.p (2*j+1) (by omega) (by have := mem_range.mp hj;omega)
    rw [show u/L/(2*(b (2*j+1)/L)) = u/(2*b (2*j+1)) by field_simp]
  dsimp only
  rw [ratio,th,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_sub' pd.ne',div_sub' pd.ne',abs_div,abs_div,abs_of_pos pd,←add_div,div_le_iff₀ pd]
  change _ ≤ 1000000*(q+ν)*d z
  have ef : 500000*(q+ν) ≤ 1000000*(q+ν)*d z := by
    linarith only [mul_le_mul_of_nonneg_left d0 (add_nonneg pq pv)]
  apply le_trans _ ef
  have e1 : |d i*r i-d z*cos (P i.val)| ≤ 10000*(q+ν) := by
    rw [abs_le];constructor <;> linarith only [abs_le.mp a0,abs_le.mp s1,pv,pq]
  have e2 : |d i*t i-d z*sin (P i.val)| ≤ 10000*(q+ν) := by
    rw [abs_le];constructor <;> linarith only [abs_le.mp a1,abs_le.mp s2,pv,pq]
  linarith only [e1,e2,pv,pq]
