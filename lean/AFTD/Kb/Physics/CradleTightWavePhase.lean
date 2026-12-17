import AFTD.Prelude
import AFTD.Kb.Physics.CradleQuadraticWavePhase
import AFTD.Kb.Physics.SpringChainQuadraticLowModeDelocalization
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainQuadraticGapLower

/-!
# cradle_tight_wave_phase

Topic: classical_mechanics   Node: e72adaf293e5

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

Let n≥10²¹ and 1.00005≤B≤1.00015. Take a positive chain b with bᵢ²=(nB)²−(i−n)(i−n−1) on 1 through 2n. For 0≤u≤n/10²¹ let r,t satisfy the paired recurrence with r₀=1 and b₁t₀=u. At each i<n, multiply both coordinates by √(b₂ᵢ₊₁/b₁). Their summed absolute errors from cosine and sine at the sum of 2 arcsin(u/(2b₂ⱼ₊₁)) for j<i are at most 10¹⁶(1/n+u/n).
-/

namespace CradleTight
open CradleSegment CradlePoint Finset Real CradlePhase
noncomputable section
set_option maxHeartbeats 2500000
variable {n : ℕ} {b : Seq} {B u : ℝ}

theorem bonds (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : Chain (2*n) b) (g : Flat n B b)
    (i : ℕ) (pi : 0 < i) (si : i ≤ 2*n) :
    (n:ℝ)/100 ≤ b i ∧ b i ≤ 2*n ∧ (i=1 ∨ i+1=2*n → b i ≤ 2*((n:ℝ)/100)) := by
  have big : (10:ℝ)^21 ≤ n := by exact_mod_cast pn
  have np : (0:ℝ) ≤ n := by positivity
  have ip := c.p i pi si
  have mi : (1:ℝ) ≤ i := by exact_mod_cast pi
  have ma : (i:ℝ) ≤ 2*n := by exact_mod_cast si
  have l := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (n:ℝ)*(20001/20000))
    (mul_le_mul_of_nonneg_left pb np) 2
  have h := pow_le_pow_left₀ (mul_nonneg np (by linarith) : (0:ℝ) ≤ (n:ℝ)*B)
    (mul_le_mul_of_nonneg_left sb np) 2
  have x := g i pi si
  have q : (10:ℝ)^21 * n ≤ (n:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_left big np]
  refine ⟨le_of_sq_le_sq ?_ ip.le,le_of_sq_le_sq ?_ (by positivity),?_⟩
  · linarith only [x,l,mul_nonneg (sub_nonneg.mpr mi) (sub_nonneg.mpr ma),np,sq_nonneg (n:ℝ)]
  · linarith only [x,h,sq_nonneg ((i:ℝ)-n-1/2),q,big]
  intro last
  apply le_of_sq_le_sq _ (by positivity)
  have y : ((i:ℝ)-n)*((i:ℝ)-n-1) ≥ (n:ℝ)^2-3*n := by
    rcases last with r|r
    · rw [r,Nat.cast_one];linarith only [np]
    have t : (i:ℝ)+1=2*n := by exact_mod_cast r
    rw [show (i:ℝ)=2*n-1 by linarith only [t]]
    linarith
  linarith only [x,h,y,np,q]

theorem range_a (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : Chain (2*n) b) (g : Flat n B b) (i : ℕ) (pi : 0 < i) (si : i ≤ 2*n) :
    3/4 ≤ a b (n/100) i ∧ (i=1 ∨ i+1=2*n → a b (n/100) i ≤ 2) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  obtain ⟨l,_,h⟩ := bonds pn pb sb c g i pi si
  unfold a
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),fun x =>
    (div_le_iff₀ (by positivity)).mpr (h x)⟩

theorem vary (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : Chain (2*n) b) (g : Flat n B b)
    (i : ℕ) (pi : 0 < i) (si : i+2 ≤ 2*n) :
    let x := a b (n/100) i
    let y := a b (n/100) (i+1)
    let z := a b (n/100) (i+2)
    |z-x| ≤ 4*(10^5/(n:ℝ)) ∧ |Real.sqrt x*Real.sqrt z-y| ≤ 12*(10^5/(n:ℝ))^2 := by
  let x := a b (n/100) i
  let y := a b (n/100) (i+1)
  let z := a b (n/100) (i+2)
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have sx : 3/4 ≤ x := (CradleTight.range_a pn pb sb c g i pi (by omega)).1
  have sy : 3/4 ≤ y := (CradleTight.range_a pn pb sb c g (i+1) (by omega) (by omega)).1
  have sz : 3/4 ≤ z := (CradleTight.range_a pn pb sb c g (i+2) (by omega) si).1
  have dd : |z^2-x^2| ≤ 40000/(n:ℝ) := by
    unfold x z a
    rw [div_pow (b (i+2)),div_pow (b i),←sub_div,abs_div,abs_of_nonneg (sq_nonneg ((n:ℝ)/100)),
      div_le_div_iff₀ (by positivity) np]
    have h : |b (i+2)^2-b i^2| ≤ 4*(n:ℝ) := by
      linarith only [CradlePoint.diff g i pi (by omega),
        CradlePoint.diff g (i+1) (by omega) (by omega),
        abs_sub_le (b (i+2)^2) (b (i+1)^2) (b i^2)]
    linarith only [mul_le_mul_of_nonneg_right h np.le]
  have d : |z-x| ≤ 40000/(n:ℝ) := by
    rw [←mul_one |z-x|]
    refine (mul_le_mul_of_nonneg_left (by linarith : 1 ≤ z+x) (abs_nonneg _)).trans ?_
    rw [←abs_of_nonneg (by linarith : 0 ≤ z+x),←abs_mul,mul_comm (_-_) (_+_),←sq_sub_sq]
    exact dd
  have d2 : |x^2-2*y^2+z^2| ≤ 20000/(n:ℝ)^2 := by
    unfold x y z a
    rw [div_pow (b i),div_pow (b (i+1)),div_pow (b (i+2)),←mul_div_assoc,←sub_div,←add_div,
      g _ pi (by omega),g _ (by omega) (by omega),g _ (by omega) si]
    push_cast
    rw [abs_div,abs_of_nonneg (sq_nonneg ((n:ℝ)/100)),div_le_div_iff₀ (by positivity) (by positivity)]
    ring_nf
    norm_num
  have ds := pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [sq_abs,div_pow] at ds
  have dx : |x*z-y^2| ≤ 10^9/(n:ℝ)^2 := by
    simp only [div_eq_mul_inv] at d2 ds ⊢
    rw [abs_le];constructor <;>
      linarith only [abs_le.mp d2,ds,sq_nonneg (z-x),show 0 ≤ ((n:ℝ)^2)⁻¹ by positivity]
  refine ⟨by linarith only [d,show 0≤40000/(n:ℝ) by positivity,show 4*(10^5/(n:ℝ))=10*(40000/(n:ℝ)) by ring],?_⟩
  have eq : (Real.sqrt x*Real.sqrt z)^2=x*z := by
    rw [mul_pow,sq_sqrt (by linarith : 0 ≤ x),sq_sqrt (by linarith : 0 ≤ z)]
  have po : 3/4 ≤ Real.sqrt x*Real.sqrt z+y := by
    linarith only [sy,show 0 ≤ Real.sqrt x*Real.sqrt z by positivity]
  change |Real.sqrt x*Real.sqrt z-y| ≤ _
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ)<3/4)
  refine (mul_le_mul_of_nonneg_left po (abs_nonneg _)).trans ?_
  rw [←abs_of_nonneg (by linarith : 0 ≤ Real.sqrt x*Real.sqrt z+y),←abs_mul,mul_comm (_-_) (_+_),←sq_sub_sq,eq]
  rw [div_pow]
  simp only [div_eq_mul_inv] at dx ⊢
  linarith only [dx,show 0 ≤ ((n:ℝ)^2)⁻¹ by positivity]

theorem inc {x y z r t l m η q : ℝ}
    (sx : 3/4≤x) (sy : 3/4≤y) (sz : 3/4≤z)
    (d : |z-x| ≤ 4*q ∧ |Real.sqrt x*Real.sqrt z-y| ≤ 12*q^2)
    (pe : 0≤η) (se : η≤1) (pq : 0≤q)
    (f : y*l=x*r-η*t) (h : z*m=y*t+η*l)
    (r3 : |Real.sqrt x*r| ≤ 6) (r4 : |Real.sqrt x*t| ≤ 6)
    (sq : q ≤ 1/100) (sm : η ≤ 1/100) (φ : ℝ) :
    let β := Real.arcsin (η/(2*x))
    let γ := Real.arcsin (η/(2*z))
    |Real.sqrt z*l*cos (φ+2*β)+Real.sqrt z*m*sin (φ+2*β-γ)-
      (Real.sqrt x*r*cos φ+Real.sqrt x*t*sin (φ-β))| ≤ 4000*q*(q+η) := by
  let β := Real.arcsin (η/(2*x))
  let γ := Real.arcsin (η/(2*z))
  obtain ⟨a,b,e⟩ := trig η x pe se sx
  obtain ⟨c,p,g⟩ := trig η z pe se sz
  obtain ⟨u,v⟩ := coeff sx sy sz d.2 a c f h (by linarith) (by linarith)
  have q2 : q^2 ≤ 1/10000 := by nlinarith
  have r5 : |Real.sqrt z*l| ≤ 32 := by
    have m : |2*sin β*(Real.sqrt x*t)| ≤ 12 := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [mul_le_mul (abs_sin_le_one β) r4 (abs_nonneg _) zero_le_one]
    rw [abs_le];constructor <;> linarith only [abs_le.mp u,abs_le.mp r3,abs_le.mp m,q2]
  have r6 : |Real.sqrt z*m| ≤ 32 := by
    have v1 : |2*sin γ*(Real.sqrt z*l)| ≤ 1 := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [mul_le_mul (g.trans sm) r5 (abs_nonneg _) (by norm_num)]
    rw [abs_le];constructor <;> linarith only [abs_le.mp v,abs_le.mp r4,abs_le.mp v1,q2]
  obtain ⟨ss,sc⟩ := scale_trig sx d.1 pq a c b p g (φ+2*β)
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


theorem amplitude {R T β d ψ δ : ℝ} (d1 : d ≤ 2) (d2 : 0 ≤ d) (err : δ ≤ 1/10)
    (cb : 1/2 ≤ cos β) (sb : |sin β| ≤ 1/100)
    (tel : ∀ φ : ℝ, |R*cos (φ+ψ)+T*sin (φ+ψ-β)-d*cos φ| ≤ δ) :
    |R| ≤ 6 ∧ |T| ≤ 6 := by
  have a := tel (-ψ)
  have b := tel (π/2-ψ)
  simp only [neg_add_cancel,zero_sub,cos_zero,mul_one,sin_neg,cos_neg,mul_neg,←sub_eq_add_neg] at a
  simp only [sub_add_cancel,cos_pi_div_two,mul_zero,zero_add,sin_pi_div_two_sub,cos_pi_div_two_sub] at b
  have major (x) (hx : |x| ≤ 1) : |d*x| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg d2]
    simpa using mul_le_mul d1 hx (abs_nonneg _) (by norm_num)
  have u : |T*cos β| ≤ 3 := by
    linarith only [abs_sub_abs_le_abs_sub (T*cos β) (d*sin ψ),b,major _ (abs_sin_le_one ψ),err]
  have t : |T| ≤ 6 := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ cos β)] at u
    linarith only [u,mul_le_mul_of_nonneg_left cb (abs_nonneg T)]
  have v : |T*sin β| ≤ 1 := by
    rw [abs_mul];linarith only [mul_le_mul t sb (abs_nonneg _) (by norm_num)]
  exact ⟨abs_le.mpr (by constructor <;>
    linarith only [abs_le.mp a,abs_le.mp (major _ (abs_cos_le_one ψ)),abs_le.mp v,err]),t⟩

end
end CradleTight
open CradlePhase CradleSegment Finset Real
set_option maxHeartbeats 4200000

theorem cradle_tight_wave_phase {n : ℕ} {b : ℕ → ℝ} {B u : ℝ}
    (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (r t : Fin n → ℝ) (pu : 0 ≤ u) (su : u ≤ (n:ℝ)/10^21)
    (r0 : r ⟨0,by omega⟩=1) (t0 : b 1*t ⟨0,by omega⟩=u)
    (e : ∀ i j : Fin n, i.val+1=j.val →
      b (2*i.val+2)*r j=b (2*i.val+1)*r i-u*t i)
    (f : ∀ i j : Fin n, i.val+1=j.val →
      b (2*j.val+1)*t j=b (2*i.val+2)*t i+u*r j)
    (i : Fin n) :
    let a := Real.sqrt (b (2*i.val+1)/b 1)
    let θ := ∑ j ∈ Finset.range i.val, 2*Real.arcsin (u/(2*b (2*j+1)))
    |a*r i-Real.cos θ|+|a*t i-Real.sin θ| ≤
      10^16*(1/(n:ℝ)+u/(n:ℝ)) := by
  let L := (n:ℝ)/100
  let A := CradlePhase.a b L
  let d := fun j : Fin n => Real.sqrt (A (2*j.val+1))
  let ν := u/L
  let q := 10^5/(n:ℝ)
  let β := fun j : ℕ => Real.arcsin (ν/(2*A (2*j+1)))
  let P := fun j : ℕ => ∑ l ∈ range j, 2*β l
  let z : Fin n := ⟨0,by omega⟩
  have np : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have lp : 0<L := by unfold L;positivity
  have pv : 0≤ν := div_nonneg pu lp.le
  have sm : ν≤1/100 := (div_le_iff₀ lp).mpr (by unfold L;linarith)
  have sv : ν≤1 := by linarith
  have big : (10:ℝ)^21 ≤ n := by exact_mod_cast pn
  have sq : q ≤ 1/100 := (div_le_iff₀ np).mpr (by linarith)
  have pq : 0≤q := by unfold q;positivity
  have ra (j) (hj : j<n) : 3/4≤A (2*j+1) :=
    (CradleTight.range_a pn pb sb c g _ (by omega) (by omega)).1
  have first : A 1 ≤ 2 := (CradleTight.range_a pn pb sb c g 1 (by decide) (by omega)).2 (.inl rfl)
  have dp : d z ≤ 2 := by
    change Real.sqrt (A 1) ≤ _
    rw [Real.sqrt_le_iff]
    constructor <;> linarith only [first]
  have dzp : 0 ≤ d z := Real.sqrt_nonneg _
  have small (j : Fin n) : |sin (β j.val)| ≤ ν := (trig ν _ pv sv (ra _ j.isLt)).2.2
  have init : |d z*t z| ≤ 4*ν := by
    have qq : 3/4≤A 1 := ra 0 (by omega)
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
  have pE : 0≤E := by unfold E;positivity
  have whole : 4*ν+(n:ℝ)*E ≤ 10^14*(1/(n:ℝ)+u/(n:ℝ)) := by
    unfold E q ν L
    field_simp
    linarith
  have smallE (j : ℕ) (hj : j<n) : 4*ν+(j:ℝ)*E ≤ 1/10 := by
    have sj : (j:ℝ) ≤ n := by exact_mod_cast hj.le
    have a : 1/(n:ℝ) ≤ 1/10^21 := one_div_le_one_div_of_le (by norm_num) big
    have b : u/(n:ℝ) ≤ 1/10^21 := (div_le_iff₀ np).mpr (by linarith)
    linarith only [whole,mul_le_mul_of_nonneg_right sj pE,a,b]
  have step (i j : Fin n) (h : i.val+1=j.val)
      (good : |d i*r i| ≤ 6 ∧ |d i*t i| ≤ 6) (φ : ℝ) :
      |Z j (φ+2*β i.val)-Z i φ| ≤ E := by
    have y := (CradleTight.range_a pn pb sb c g (2*i.val+2) (by omega) (by omega)).1
    have v := CradleTight.vary pn pb sb c g (2*i.val+1) (by omega) (by omega)
    rw [show 2*i.val+1+2=2*j.val+1 by omega] at v
    have ve : |A (2*j.val+1)-A (2*i.val+1)| ≤ 4*q ∧
        |Real.sqrt (A (2*i.val+1))*Real.sqrt (A (2*j.val+1))-A (2*i.val+2)| ≤ 12*q^2 := by
      exact v
    have a : A (2*i.val+2)*r j=A (2*i.val+1)*r i-ν*t i := by
      unfold A CradlePhase.a ν
      simp only [div_mul_eq_mul_div,←sub_div,e i j h]
    have b : A (2*j.val+1)*t j=A (2*i.val+2)*t i+ν*r j := by
      unfold A CradlePhase.a ν
      simp only [div_mul_eq_mul_div,←add_div,f i j h]
    exact CradleTight.inc (ra _ i.isLt) y (ra _ j.isLt) ve pv sv pq a b good.1 good.2 sq sm φ
  have tel (k : ℕ) (hk : k<n) (ψ : ℝ) :
      |Z ⟨k,hk⟩ (ψ+P k)-d z*cos ψ| ≤ 4*ν+(k:ℝ)*E := by
    induction k generalizing ψ with
    | zero =>
      have t : P 0=0 := by simp [P]
      rw [t,add_zero,Nat.cast_zero,zero_mul,add_zero]
      change |Z z ψ-d z*cos ψ| ≤ 4*ν
      unfold Z
      rw [show r z=1 from r0,mul_one,add_sub_cancel_left,abs_mul]
      simpa only [mul_one] using mul_le_mul init (abs_sin_le_one (ψ-β z.val)) (abs_nonneg _) (by positivity)
    | succ k ih =>
      have sk : k<n := by omega
      have bd : |d ⟨k,sk⟩*r ⟨k,sk⟩| ≤ 6 ∧ |d ⟨k,sk⟩*t ⟨k,sk⟩| ≤ 6 :=
        CradleTight.amplitude (ψ:=P k) dp dzp (smallE k sk)
          (trig ν _ pv sv (ra k sk)).2.1 ((small ⟨k,sk⟩).trans sm) (ih sk)
      have eq : ψ+P (k+1)=ψ+P k+2*β k := by unfold P;rw [sum_range_succ,add_assoc]
      rw [eq]
      push_cast
      refine (abs_sub_le _ (Z ⟨k,sk⟩ (ψ+P k)) _).trans ?_
      have st : |Z ⟨k+1,hk⟩ (ψ+P k+2*β k)-Z ⟨k,sk⟩ (ψ+P k)| ≤ E :=
        step ⟨k,sk⟩ ⟨k+1,hk⟩ rfl bd (ψ+P k)
      linarith only [st,ih sk ψ]
  have endt (ψ : ℝ) := tel i.val i.isLt ψ
  have bd : |d i*r i| ≤ 6 ∧ |d i*t i| ≤ 6 :=
    CradleTight.amplitude (ψ:=P i.val) dp dzp (smallE _ i.isLt)
      (trig ν _ pv sv (ra _ i.isLt)).2.1 ((small i).trans sm) endt
  have budget : 4*ν+(i.val:ℝ)*E ≤ 10^14*(1/(n:ℝ)+u/(n:ℝ)) :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le : (i.val:ℝ) ≤ n) pE) _).trans whole
  have a0 := endt (-P i.val)
  have a1 := endt (π/2-P i.val)
  simp only [neg_add_cancel,Z,zero_sub,cos_zero,mul_one,sin_neg,cos_neg,mul_neg,←sub_eq_add_neg] at a0
  simp only [Z,sub_add_cancel,cos_pi_div_two,mul_zero,zero_add,sin_pi_div_two_sub,cos_pi_div_two_sub] at a1
  have br : |d i*t i| ≤ 32 := by linarith only [bd.2]
  have s1 : |d i*t i*sin (β i.val)| ≤ 32*ν := by
    rw [abs_mul];exact mul_le_mul br (small i) (abs_nonneg _) (by norm_num)
  have v1 : |cos (β i.val)-1| ≤ ν := by
    have c1 : 1/2 ≤ cos (β i.val) := (trig ν _ pv sv (ra _ i.isLt)).2.1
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
    have lo : 3/4 ≤ A 1 := ra 0 (by omega)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by linarith : 0 ≤ A 1)]
    linarith
  have pd : 0 < d z := by linarith
  have ratio : Real.sqrt (b (2*i.val+1)/b 1)=d i/d z := by
    rw [show b (2*i.val+1)/b 1 = A (2*i.val+1)/A 1 by unfold A CradlePhase.a;field_simp]
    exact Real.sqrt_div (by linarith only [(ra _ i.isLt)]) _
  have th : (∑ j ∈ range i.val, 2*Real.arcsin (u/(2*b (2*j+1))))=P i.val := by
    apply sum_congr rfl
    intro j hj
    unfold β ν A CradlePhase.a
    have := c.p (2*j+1) (by omega) (by have := mem_range.mp hj;omega)
    rw [show u/L/(2*(b (2*j+1)/L)) = u/(2*b (2*j+1)) by field_simp]
  dsimp only
  rw [ratio,th,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_sub' pd.ne',div_sub' pd.ne',abs_div,abs_div,abs_of_pos pd,←add_div,div_le_iff₀ pd]
  have ev : ν = 100*(u/(n:ℝ)) := by unfold ν L;field_simp
  have ew : 5000000000000000*(1/(n:ℝ)+u/(n:ℝ)) ≤ 10^16*(1/(n:ℝ)+u/(n:ℝ))*d z := by
    linarith only [mul_le_mul_of_nonneg_left d0 (show 0 ≤ 1/(n:ℝ)+u/(n:ℝ) by positivity)]
  apply le_trans _ ew
  have aa : 0 ≤ 1/(n:ℝ) := by positivity
  have e1 : |d i*r i-d z*cos (P i.val)| ≤ 10^15*(1/(n:ℝ)+u/(n:ℝ)) := by
    rw [abs_le];constructor <;> linarith only [abs_le.mp a0,abs_le.mp s1,pv,ev,aa,budget]
  have e2 : |d i*t i-d z*sin (P i.val)| ≤ 10^15*(1/(n:ℝ)+u/(n:ℝ)) := by
    rw [abs_le];constructor <;> linarith only [abs_le.mp a1,abs_le.mp s2,pv,ev,aa,budget]
  linarith only [e1,e2,pv,ev,aa]
