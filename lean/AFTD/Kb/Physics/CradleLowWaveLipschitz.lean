import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticLowModeDelocalization
import AFTD.Kb.Physics.SpringChainQuadraticSegmentSpectrum
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual

/-!
# cradle_low_wave_lipschitz

Topic: classical_mechanics   Node: c07202cdd0e6

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let n≥1, B≥16, with b satisfying CradleSegment.Flat n B b. Let (r,t) and (R,T) be length n lists obeying the two-step wave recurrences at real u,v, respectively. Thus b₂ᵢ₊₂ rᵢ₊₁=b₂ᵢ₊₁ rᵢ−u tᵢ and b₂ᵢ₊₃ tᵢ₊₁=b₂ᵢ₊₂ tᵢ+u rᵢ₊₁ at each step, with the analogous identities for R,T,v. Suppose r₀=R₀, b₁t₀=u r₀, b₁T₀=v R₀, u²≤(nB)² and |Rᵢ|,|Tᵢ|≤A. Then B²((rᵢ−Rᵢ)²+(tᵢ−Tᵢ)²)≤8192 A²(u−v)² at every index.
-/

namespace CradleNearby
open CradlePoint CradleSegment Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {b : Seq} {B u v A : ℝ}

theorem residual {a b c r t R T u z U V : ℝ}
    (f : b*R = a*r-u*t-z*U) (g : c*T = b*t+u*R+z*V) :
    E c u R T - E a u r t =
     (b^2-a^2)*t^2+(c^2-b^2)*R^2 + (b*t+c*T)*z*V - (a*r+b*R)*z*U := by
  unfold E
  linear_combination (a*r+b*R)*f + (b*t+c*T)*g

theorem term {a b r t Q A n B z V : ℝ}
    (pn : 0<n) (pb : 0<B)
    (sa : a^2 ≤ 2*(n*B)^2) (sb : b^2 ≤ 2*(n*B)^2)
    (sr : r^2 ≤ Q) (st : t^2 ≤ Q) (pv : |V| ≤ A) :
    |(a*r+b*t)*z*V| ≤ n*B^2/32*Q + 128*n*A^2*z^2 := by
  have one (w d : ℝ) (sw : w^2 ≤ 2*(n*B)^2) (sd : d^2 ≤ Q) :
      |w*d| *|z| *|V| ≤ n*B^2/64*Q + 64*n*A^2*z^2 := by
    have h : |w| ≤ 2*n*B := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs]
      nlinarith only [sw,sq_nonneg (n*B)]
    rw [abs_mul]
    calc
      _ ≤ 2*n*B*|d| *|z| *A := by gcongr
      _ ≤ _ := by
        have e := sq_nonneg (B*|d|-64*A*|z|)
        simp only [sub_sq,mul_pow,sq_abs] at e
        linarith only [mul_nonneg pn.le e,
          mul_le_mul_of_nonneg_left sd (show 0 ≤ n*B^2 by positivity)]
  rw [abs_mul,abs_mul]
  calc
    _ ≤ (|a*r|+|b*t|)*|z| *|V| := by gcongr;exact abs_add_le _ _
    _ ≤ _ := by linarith only [one a r sa sr,one b t sb st]

end
end CradleNearby

open CradlePoint CradleNearby CradleSegment Finset
set_option maxHeartbeats 2000000

theorem cradle_low_wave_lipschitz {n : ℕ} {b : ℕ → ℝ} {B u v A : ℝ}
    (pn : 1 ≤ n) (pb : 16 ≤ B) (g : Flat n B b)
    (r t R T : Fin n → ℝ) (q : u^2 ≤ ((n:ℝ)*B)^2)
    (h : ∀ i, |R i| ≤ A ∧ |T i| ≤ A)
    (a : r ⟨0,pn⟩=R ⟨0,pn⟩)
    (a₁ : b 1*t ⟨0,pn⟩=u*r ⟨0,pn⟩) (a₂ : b 1*T ⟨0,pn⟩=v*R ⟨0,pn⟩)
    (e : ∀ i j : Fin n, i.val+1=j.val → b (2*i.val+2)*r j = b (2*i.val+1)*r i-u*t i)
    (f : ∀ i j : Fin n, i.val+1=j.val → b (2*j.val+1)*t j = b (2*i.val+2)*t i+u*r j)
    (e' : ∀ i j : Fin n, i.val+1=j.val → b (2*i.val+2)*R j = b (2*i.val+1)*R i-v*T i)
    (f' : ∀ i j : Fin n, i.val+1=j.val → b (2*j.val+1)*T j = b (2*i.val+2)*T i+v*R j)
    (l : Fin n) : B^2*((r l-R l)^2+(t l-T l)^2) ≤ 8192*A^2*(u-v)^2 := by
  let dr := fun i => r i-R i
  let dt := fun i => t i-T i
  let Q := ((n:ℝ)*B)^2
  let W := fun i => (dr i)^2+(dt i)^2
  let P := fun i : Fin n => E (b (2*i.val+1)) u (dr i) (dt i)
  obtain ⟨k,_,mx⟩ := exists_max_image univ W ⟨l,mem_univ _⟩
  have np : (1:ℝ) ≤ n := by exact_mod_cast pn
  have np' : (0:ℝ) < n := by linarith
  have bp : 0 < B := by linarith
  have wp : 0 ≤ W k := by unfold W;positivity
  have r0 (i) : (dr i)^2 ≤ W k := (le_add_of_nonneg_right (sq_nonneg (dt i))).trans (mx i (mem_univ _))
  have t0 (i) : (dt i)^2 ≤ W k := (le_add_of_nonneg_left (sq_nonneg (dr i))).trans (mx i (mem_univ _))
  have adj (i j : Fin n) (ij : i.val+1=j.val) :
      |P j-P i| ≤ (4*(n:ℝ)+n*B^2/16)*W k + 256*n*A^2*(u-v)^2 := by
    have aa := (flat_bounds pn pb g (2*i.val+1) (by omega) (by omega)).2
    have bb := (flat_bounds pn pb g (2*i.val+2) (by omega) (by omega)).2
    have cc := (flat_bounds pn pb g (2*j.val+1) (by omega) (by omega)).2
    have t1 := term (z:=u-v) np' bp bb cc (t0 i) (t0 j) (h j).1
    have t2 := term (z:=u-v) np' bp aa bb (r0 i) (r0 j) (h i).2
    have da : |b (2*i.val+2)^2-b (2*i.val+1)^2| ≤ 2*(n:ℝ) :=
      diff g (2*i.val+1) (by omega) (by omega)
    have dc : |b (2*j.val+1)^2-b (2*i.val+2)^2| ≤ 2*(n:ℝ) := by
      rw [show 2*j.val+1=2*i.val+2+1 by omega]
      exact diff g _ (by omega) (by omega)
    have x : b (2*i.val+2)*dr j = b (2*i.val+1)*dr i-u*dt i-(u-v)*T i := by
      unfold dr dt;linear_combination e i j ij - e' i j ij
    have y : b (2*j.val+1)*dt j = b (2*i.val+2)*dt i+u*dr j+(u-v)*R j := by
      unfold dr dt;linear_combination f i j ij - f' i j ij
    unfold P
    rw [residual x y]
    rw [sub_eq_add_neg (_ + _)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_
    rw [abs_mul (_-_),abs_mul (_-_),
      abs_of_nonneg (sq_nonneg (dt i)),abs_of_nonneg (sq_nonneg (dr j))]
    linarith only [mul_le_mul da (t0 i) (sq_nonneg _) (by positivity),
      mul_le_mul dc (r0 j) (sq_nonneg _) (by positivity),t1,t2]
  let z : Fin n := ⟨0,pn⟩
  have base : P z ≤ (n:ℝ)^2*A^2*(u-v)^2 := by
    have zz : dr z=0 := sub_eq_zero.mpr a
    have vv : b 1*dt z=(u-v)*R z := by
      unfold dt z;rw [mul_sub,a₁,a₂,a,sub_mul]
    change E (b 1) u (dr z) (dt z) ≤ _
    rw [E,zz,zero_pow (by decide : 2≠0),zero_add,mul_zero,zero_mul,sub_zero,←mul_pow,vv,mul_pow]
    have av := pow_le_pow_left₀ (abs_nonneg _) (h z).1 2
    rw [sq_abs] at av
    have an : A^2 ≤ (n:ℝ)^2*A^2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ np)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (av.trans an) (sq_nonneg _)
  have ar := across pn P (by positivity) adj k z
  obtain ⟨al,ah⟩ := flat_bounds pn pb g (2*k.val+1) (by omega) (by omega)
  have comp : Q/4*W k ≤ P k := (CradlePoint.compare al ah q _ _).1
  have big : 256*(n:ℝ)^2 ≤ Q := by
    unfold Q
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 16*(n:ℝ)) (show 16*(n:ℝ) ≤ n*B by nlinarith) 2]
  change B^2 * W l ≤ _
  refine (mul_le_mul_of_nonneg_left (mx l (mem_univ _)) (sq_nonneg _)).trans ?_
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos np')
  unfold Q at comp big
  linarith only [ar,base,comp,mul_le_mul_of_nonneg_right big wp,
    show 0 ≤ (n:ℝ)^2*A^2*(u-v)^2 by positivity]
