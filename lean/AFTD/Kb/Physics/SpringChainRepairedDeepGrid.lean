import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainDeepParityRounding
import AFTD.Kb.Physics.SpringChainParityMomentUpdate
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.CradleParityWeightSelection
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.G

/-!
# spring_chain_repaired_deep_grid

Topic: classical_mechanics   Node: e716d5de1d28

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Round both initial segments in the target units. Apply the parity moment identity in normalized units after each step, multiplying the endpoint scales. The two windows are disjoint, so the second preserves the repairs of the first.

For quadratic spectral data with n≥10¹¹, B≥16, f=su satisfying CradleLowPick.Ref with G≥10¹⁰, let A=q+√2≥10⁸⁰ with q integral and sπ=A∑1/b₂ⱼ₊₁. Set R=nBs=100nG>0, AS=πR, X=u/(nB) and T=R/(10¹⁵A). Given spectral data on X², there is an increasing Y from zero with RY within 4 of f, on the prescribed parity lattice for f≤T and unchanged above. Symmetric data on Y² with endpoint product matched have relative squared norm error ≤10⁸/G through half degree. On every length L≥1 positive parity window with X≤t, 0≤t≤10⁻¹¹, At≤10⁻¹⁵ and A(10⁹(1/n+t)+8t²L)≤1/√L, there are representatives v of magnitude ≤3/2 giving S(Y−X)=−2πv/A and ASX=π(j+2z+2v) for integral z. They differ from centered values at ≤4004√L sites, with centered interval discrepancy ≤1000√L.
-/

open Finset CradleLowPick CradleScale Polynomial
set_option maxHeartbeats 4000000
set_option maxRecDepth 3600
namespace CradlePair
open CradleCuts hiding P
variable {n : ℕ} {G s R : ℝ} {X f y z m : Vec n} {k : Fin n → ℝ}
  {P U : Finset (Fin (n+1))} {σ c : ℝ}

lemma accumulate {l a b : ℝ} (pa : 0 ≤ a) (pl : 0 ≤ l) (sl : l ≤ 1)
    (h : |b-a| ≤ l*a) {d : ℝ} (u : |d-b| ≤ l*b) : |d-a| ≤ 3*l*a := by
  have k : b ≤ 2*a := by linarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right sl pa]
  rw [abs_le] at h u ⊢
  constructor <;> linarith only [h.1,h.2,u.1,u.2,mul_le_mul_of_nonneg_left k pl]

lemma strict (ref : Ref f s G) (pr : 0 < R) (near : Near f z) :
    StrictMono (fun j => z j/R) :=
  fun _ _ h => (div_lt_div_iff_of_pos_right pr).mpr (CradleLowPick.mono ref near h)

lemma pass (ref : Ref f s G) (pr : 0 < R)
    (V : Spectral (fun j => X j^2) m k) (pc : 0 < c)
    (u : ∀ i, R*X i=y i)
    (x0 : X 0=0) (mx : StrictMono X) (z0 : z 0=0) (nz : Near f z)
    (ss : σ^2=1) (fixed : ∀ j, j ∈ P ↔ (-1:ℝ)^j.val=σ)
    (dis : Disjoint P U) (stop : ∀ i ∉ U, z i=y i) (bound : ∀ i, |CradleSelect.adjust P U y z i| ≤ 10^7/G) :
    let Y := fun i => z i/R
    Y 0=0 ∧ StrictMono Y ∧ ∃ (M : Vec n) (K : Fin n → ℝ)
      (W : Spectral (fun i => Y i^2) M K) (d : ℝ),
      0 < d ∧ (∀ i, M i.rev=M i) ∧ (∀ i, K i.rev=K i) ∧
      d*(W.p 0*CradleWave.P (fun j => Y j^2))=c*(V.p 0*CradleWave.P (fun j => X j^2)) ∧
      ∀ g : ℝ[X], 2*g.natDegree ≤ n →
        |d*E W.p (ev (fun j => Y j^2) g)-c*E V.p (ev (fun j => X j^2) g)| ≤
          10^7/G*(c*E V.p (ev (fun j => X j^2) g)) := by
  intro Y
  have my : StrictMono Y := strict ref pr nz
  have zy : Y 0=0 := by simp [Y,z0]
  have v (j) : R*Y j=z j := mul_div_cancel₀ _ pr.ne'
  have same (i) (l : i ∉ U) : Y i=X i :=
    mul_left_cancel₀ pr.ne' ((v i).trans ((stop i l).trans (u i).symm))
  have a : ∀ j, |CradleSelect.adjust P U (fun i => R*X i) (fun i => R*Y i) j| ≤ 10^7/G := by
    rw [funext u,funext v];exact bound
  obtain ⟨M,K,W,d,pd,mm,kk,scale,energy,_⟩ := spring_chain_parity_moment_update ref.hn V pc pr
    x0 zy mx my ss fixed dis same a
  exact ⟨zy,my,M,K,W,d,pd,mm,kk,scale,energy⟩
end CradlePair

theorem spring_chain_repaired_deep_grid {n : ℕ} {B : ℝ}
    {b d : ℕ → ℝ} (pn : 10^11 ≤ n) (pb : 16 ≤ B)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (profile : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (mu : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    {A s G R S : ℝ} (q : ℤ) (pa : 10^80 ≤ A) (tune : A=q+Real.sqrt 2)
    (mult : s*Real.pi=A*(∑ l ∈ Finset.range n, 1/b (2*l+1)))
    (ref : CradleLowPick.Ref (fun j => s*u j) s G)
    (pg : 10^10 ≤ G) (pr : 0 < R) (rad : R=n*100*G) (dil : R=n*B*s) (ang : A*S=Real.pi*R)
    {X m : Fin (n+1) → ℝ} {k : Fin n → ℝ} (x : ∀ j, X j=u j/((n:ℝ)*B))
    (U : CradleCuts.Spectral (fun j => X j^2) m k) :
    let f := fun j => s*u j
    let T := R/(10^15*A)
    ∃ (Y M : Fin (n+1) → ℝ) (K : Fin n → ℝ) (W : CradleCuts.Spectral (fun i => Y i^2) M K)
      (z : ℝ), 0 < z ∧ Y 0=0 ∧ StrictMono Y ∧ CradleLowPick.Near f (fun j => R*Y j) ∧
      (∀ j, T < f j → Y j=X j) ∧ (∀ j, f j ≤ T → ∃ r : ℤ, R*Y j=(j.val:ℝ)+2*(r:ℝ)) ∧
      (∀ i, M i.rev=M i) ∧ (∀ i, K i.rev=K i) ∧
      z*(W.p 0*CradleWave.P (fun j => Y j^2))=U.p 0*CradleWave.P (fun j => X j^2) ∧
      (∀ r : Polynomial ℝ, 2*r.natDegree ≤ n →
        |z*CradleScale.E W.p (CradleScale.ev (fun j => Y j^2) r)-
          CradleScale.E U.p (CradleScale.ev (fun j => X j^2) r)| ≤
          (10^8/G)*CradleScale.E U.p (CradleScale.ev (fun j => X j^2) r)) ∧
      ∀ (F : ℕ → Fin (n+1)) (h k L : ℕ) (t : ℝ),
        h ≤ 1 → 1 ≤ L → 0 ≤ t → t ≤ 1/10^11 → A*t ≤ 1/10^15 →
        A*(10^9*(1/(n:ℝ)+t)+8*t^2*L) ≤ 1/Real.sqrt L →
        (∀ l ∈ Finset.Ico k (k+L), (F l).val=2*l+h ∧ 0 < (F l).val ∧ X (F l) ≤ t) →
        ∃ a v : ℕ → ℝ,
          let I := Finset.Ico k (k+L)
          (∀ l ∈ I, -1/2 ≤ a l ∧ a l < 1/2) ∧
          (∀ l ∈ I, |v l| ≤ 3/2) ∧
          ((I.filter (fun l => v l ≠ a l)).card:ℝ) ≤ 4004*Real.sqrt L ∧
          (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
            |((I.filter (fun l => α ≤ a l ∧ a l < γ)).card:ℝ) -
              (γ-α)*L| ≤ 1000*Real.sqrt L) ∧
          ∀ l ∈ I, (∃ z : ℤ, A*S*X (F l)=Real.pi*((F l).val+2*(z:ℝ)+2*v l)) ∧
            S*(Y (F l)-X (F l))= -(2*Real.pi*(1/A)*v l) := by
  intro f T
  have ap : 0 < A := by linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have lp : 0 < (n:ℝ)*B := by positivity
  have xf (i) : R*X i=f i := by rw [x,dil];unfold f;field_simp
  have xm : StrictMono X := fun i j hij => by
    rw [x,x];exact (div_lt_div_iff_of_pos_right lp).mpr (mu hij)
  have x0 : X 0=0 := by simp [x,u0]
  have st : T ≤ 3*((n:ℝ)*100*G)/5 := by
    rw [←rad,show T=R/(10^15*A) from rfl,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right pa pr.le,pr]
  let I := fun h : ℕ => univ.filter (fun j : Fin (n+1) => j.val%2=h ∧ f j≤T)
  have step := spring_chain_deep_parity_rounding pn pb c g profile mu u0 V q ap tune mult ref pg st
  obtain ⟨y,y0,ny,fixy,gridy,dy,ay,ry⟩ := step 0 (by decide) f ref.zero (self f) (by intros;rfl)
  have fresh (i) (hi : i ∈ I 1) : y i=f i := fixy i (by
    intro e
    have l := (mem_filter.mp e).2.1
    have r := (mem_filter.mp hi).2.1
    omega)
  obtain ⟨v,v0,nv,fixv,gridv,dv,av,rv⟩ := step 1 (by decide) y y0 ny fresh
  obtain ⟨zy,my,m1,k1,W1,d1,pd1,_,_,s1,e1⟩ := CradlePair.pass ref pr U one_pos xf x0 xm
    y0 ny (by norm_num : (-((-1:ℝ)^0))^2=1) (infix_set _ _) dy fixy ay
  have yy (i) : R*(y i/R)=y i := mul_div_cancel₀ _ pr.ne'
  obtain ⟨zv,mv,M,K,W,z,pz,mm,kk,s2,e2⟩ := CradlePair.pass ref pr W1 pd1 yy zy my
    v0 nv (by norm_num : (-((-1:ℝ)^1))^2=1) (infix_set _ _) dv fixv av
  let Y := fun i => v i/R
  have vy (i) : R*Y i=v i := mul_div_cancel₀ _ pr.ne'
  have even (j : Fin (n+1)) (hj : j.val%2=0) : v j=y j := fixv j (by
    intro e
    have l := (mem_filter.mp e).2.1
    omega)
  refine ⟨Y,M,K,W,z,pz,zv,mv,by rw [funext vy];exact nv,?_,?_,mm,kk,?_,?_,?_⟩
  · intro i hi
    apply mul_left_cancel₀ pr.ne'
    rw [vy,xf,fixv i (fun e => hi.not_ge (mem_filter.mp e).2.2),
      fixy i (fun e => hi.not_ge (mem_filter.mp e).2.2)]
  · intro j hj
    rw [vy]
    by_cases e : j.val%2=0
    · rw [even _ e]
      exact gridy j (mem_filter.mpr ⟨mem_univ _,e,hj⟩)
    exact gridv j (mem_filter.mpr ⟨mem_univ _,by omega,hj⟩)
  · simpa only [one_mul] using s2.trans s1
  · intro r dr
    have a := e1 r dr
    simp only [one_mul] at a
    have pe := ep (fun j => (U.pp j).le) (ev (fun j => X j^2) r)
    have gp' : 0 < G := by linarith
    have e := CradlePair.accumulate pe (by positivity)
      (by rw [div_le_iff₀ gp'];linarith) a (e2 r dr)
    exact e.trans (mul_le_mul_of_nonneg_right (by
      rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (by norm_num) gp'.le) pe)
  intro F h k L t hh hL pt ut at' good meet
  have meet' (l) (hl : l ∈ Ico k (k+L)) :
      (F l).val=2*l+h ∧ 0 < (F l).val ∧ f (F l) ≤ T ∧ u (F l) ≤ t*(n*B) := by
    obtain ⟨el,pl,lx⟩ := meet l hl
    refine ⟨el,pl,?_,(div_le_iff₀ lp).mp ((x _).symm.trans_le lx)⟩
    rw [←xf,show T=R/(10^15*A) from rfl,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lx ap.le) pr.le,
      mul_le_mul_of_nonneg_left at' pr.le]
  have rep : ∃ a r : ℕ → ℝ,
      let J := Finset.Ico k (k+L)
      (∀ l ∈ J, -1/2 ≤ a l ∧ a l < 1/2) ∧
      (∀ l ∈ J, |r l| ≤ 3/2) ∧
      ((J.filter (fun l => r l ≠ a l)).card:ℝ) ≤ 4004*Real.sqrt L ∧
      (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
        |((J.filter (fun l => α ≤ a l ∧ a l < γ)).card:ℝ) -
          (γ-α)*L| ≤ 1000*Real.sqrt L) ∧
      ∀ l ∈ J, (∃ z : ℤ, f (F l)=(F l).val+2*(z:ℝ)+2*r l) ∧ v (F l)=f (F l)-2*r l := by
    interval_cases h
    · obtain ⟨a,r,r1,r2,r3,r4,r5⟩ := ry F k L t hL pt ut good meet'
      refine ⟨a,r,r1,r2,r3,r4,fun l hl => ?_⟩
      have q := (meet l hl).1
      rw [even _ (by omega)]
      exact r5 l hl
    exact rv F k L t hL pt ut good meet'
  obtain ⟨a,r,r1,r2,r3,r4,r5⟩ := rep
  refine ⟨a,r,r1,r2,r3,r4,fun l hl => ?_⟩
  obtain ⟨⟨w,e⟩,u⟩ := r5 l hl
  refine ⟨⟨w,by rw [ang,mul_assoc,xf,e]⟩,?_⟩
  have change : R*(Y (F l)-X (F l)) = -2*r l := by rw [mul_sub,vy,xf,u];ring
  apply mul_left_cancel₀ ap.ne'
  rw [←mul_assoc,ang,mul_assoc,change]
  field_simp
