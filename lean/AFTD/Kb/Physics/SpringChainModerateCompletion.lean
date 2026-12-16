import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainModerateParityRounding
import AFTD.Kb.Physics.SpringChainShiftedWeightBounds
import AFTD.Kb.Physics.SpringChainNegativeResponseRows
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.PerfectCradleReferenceRounding
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# spring_chain_moderate_completion

Topic: classical_mechanics   Node: ca442d9bd34f

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Construct the negative evaluation kernel once on the initial normalized grid. Recheck the pointwise weights and response bounds on the intermediate grid after one moderate parity adjustment. Add the two signed changes and compose the norm comparisons.

Fix normalized quadratic data n≥1, B≥16, X increasing from zero, RX=f satisfying CradleLowPick.Ref with R=100nG, G≥10¹⁰, j≤10nX and low weights n d₀² V.p≤64. Take n+1≤2^L≤2(n+1), t>0, 10³⁶tG≥1 and T≤3R/5. Suppose Y starts at zero, increasing with RY within 4 of f and unchanged for f>T. Assume symmetric data on Y² with product matched and relative squared norm error ≤10⁸/G through half degree. Given degree-bounded interpolating rows p on X², there is an analogous grid Z retaining Y through T and X above 3R/5 with RZ on the required parity lattice at intervening positive labels. Its symmetric spectral data have relative squared norm error ≤10⁹/G. Both scaled weights are within factor 16 of the reference. The normalized negative evaluation kernels Dᵢ on the old grid have (t+y)|Dᵢ(y²)|≤512d₀² for y in [0,1] and the preceding stiffness bounds t² times the squared norm for i>0. For 1≤i≤n/2 the scaled pairings of pᵢ,Dᵢ on Y² and Z² differ by at most 2·10⁵⁸/G.
-/

open Finset Polynomial CradleScale CradleLowPick
set_option maxHeartbeats 4400000
set_option maxRecDepth 4000
namespace CradleFinish
open CradleCuts hiding P
variable {n : ℕ} {X Y f m : Vec n} {k : Fin n → ℝ}
  {B a R G c : ℝ} {b d : ℕ → ℝ}

lemma budget {u v w e : ℝ} (pg : 10^10 ≤ G) (pu : 0 ≤ u) (pe : 0 ≤ e)
    (se : e ≤ 1/2) (first : |v-u| ≤ e*u) (second : |w-v| ≤ 96/G*v) :
    |w-u| ≤ (e+192/G)*u := by
  have h : v ≤ 2*u := by
    linarith only [(abs_le.mp first).2,mul_le_mul_of_nonneg_right se pu,pu]
  have z : 0 < G := by linarith
  have g := second.trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 96/G))
  rw [show 96/G*(2*u)=192/G*u by ring] at g
  rw [abs_le] at first g ⊢
  constructor <;> linarith only [first.1,first.2,g.1,g.2]

lemma geometry (pn : 1 ≤ n) (pr : 0 < R) (large : 10^10*(n:ℝ) ≤ R)
    (fx : ∀ j, R*X j=f j) (idx : ∀ j, (j.val:ℝ)/10 ≤ n*X j)
    (y0 : Y 0=0) (w : Near f (fun j => R*Y j)) (j : Fin (n+1)) :
    (n:ℝ)*|Y j-X j| ≤ 1/10^8 ∧ (j.val:ℝ) ≤ 20*n*Y j ∧
    (f j ≤ 3*R/5 → X j ≤ 1 ∧ Y j ≤ 1) ∧ (3*R/5 < f j → 1/2 ≤ X j) := by
  have l : R*|Y j-X j| ≤ 4 := by rw [←abs_of_pos pr,←abs_mul,mul_sub,fx];exact w j
  have d : (n:ℝ)*|Y j-X j| ≤ 1/10^8 := by
    linarith only [l,mul_le_mul_of_nonneg_right large (abs_nonneg (Y j-X j))]
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast pn
  have small : |Y j-X j| ≤ 1/10^8 := (le_mul_of_one_le_left (abs_nonneg _) np).trans d
  refine ⟨d,?_,fun h => ?_,fun h => ?_⟩
  · by_cases e : j=0
    · simp [e,y0]
    have q : 1 ≤ (j.val:ℝ) := by exact_mod_cast Fin.pos_of_ne_zero e
    linarith only [idx j,q,d,mul_le_mul_of_nonneg_left (neg_le_abs (Y j-X j))
      (Nat.cast_nonneg (α:=ℝ) n)]
  · have z : X j ≤ 3/5 := by
      apply le_of_mul_le_mul_left _ pr
      rw [fx];linarith only [h]
    exact ⟨by linarith,by linarith only [z,(abs_le.mp small).2]⟩
  apply le_of_mul_le_mul_left _ pr
  rw [fx];linarith

lemma weights (pn : 1 ≤ n) (pb : 16 ≤ B)
    (b1 : CradleSegment.Chain (2*n) b) (b2 : CradleSegment.Flat n B b)
    (prof : CradleSegment.Profile n b d) (pa : 0 < a) (na : a*((n:ℝ)*B)=1)
    (V : Spectral (fun j => X j^2) (fun i => d i.val^2)
      (fun i => (a*CradleSegment.edge b d i.val)^2))
    (W : Spectral (fun j => Y j^2) m k) (x0 : X 0=0) (mx : StrictMono X)
    (y0 : Y 0=0) (my : StrictMono Y) (mm : ∀ i, m i.rev=m i) (kk : ∀ i, k i.rev=k i)
    (pc : 0 < c)
    (en : ∀ r : ℝ[X], 2*r.natDegree ≤ n →
      |c*E W.p (ev (fun j => Y j^2) r)-E V.p (ev (fun j => X j^2) r)| ≤
        (1/2)*E V.p (ev (fun j => X j^2) r))
    (pr : 0 < R) (large : 10^10*(n:ℝ) ≤ R)
    (fx : ∀ j, R*X j=f j) (idx : ∀ j, (j.val:ℝ)/10 ≤ n*X j)
    (w : Near f (fun j => R*Y j)) (stop : ∀ j, 3*R/5 < f j → Y j=X j)
    (j) : V.p j/16 ≤ c*W.p j ∧ c*W.p j ≤ 16*V.p j := by
  apply spring_chain_shifted_weight_bounds pn pb pa b1 b2 prof (square x0 mx) (square y0 my)
    V W mm kk pc _ j
  · have px : 0 ≤ X j := by simpa only [x0] using mx.monotone (Fin.zero_le j)
    have py : 0 ≤ Y j := by simpa only [y0] using my.monotone (Fin.zero_le j)
    by_cases z : Y j=X j
    · left;rw [z]
    have ne : j≠0 := fun e => z (by simp [e,x0,y0])
    have p : 0 < X j := by simpa only [x0] using mx (Fin.pos_of_ne_zero ne)
    have ds := geometry pn pr large fx idx y0 w j
    obtain ⟨lx,ly⟩ := ds.2.2.1 (le_of_not_gt (fun e => z (stop _ e)))
    have eg : (n:ℝ)*a*B=1 := by linarith only [na]
    right
    rw [eg,Real.sqrt_sq px,Real.sqrt_sq py]
    refine ⟨pow_pos p 2,pow_le_pow_left₀ px lx _,sq_nonneg _,pow_le_pow_left₀ py ly _,?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by exact_mod_cast pn)
    linarith only [ds.1,eg]
  intro r dr
  have z := abs_le.mp (en r dr)
  have nn := ep (fun j => (V.pp j).le) (ev (fun j => X j^2) r)
  simp only [E,ev] at z nn
  constructor <;> linarith only [z.1,z.2,nn]

end CradleFinish

theorem spring_chain_moderate_completion {n L : ℕ} {B a R G s t T : ℝ} {b d : ℕ → ℝ}
    (pn : 1 ≤ n) (pb : 16 ≤ B)
    (b1 : CradleSegment.Chain (2*n) b) (b2 : CradleSegment.Flat n B b)
    (prof : CradleSegment.Profile n b d) (pa : 0 < a) (na : a*((n:ℝ)*B)=1)
    {X Y f m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (V : CradleCuts.Spectral (fun j => X j^2) (fun i => d i.val^2)
      (fun i => (a*CradleSegment.edge b d i.val)^2))
    (W : CradleCuts.Spectral (fun j => Y j^2) m k) (x0 : X 0=0) (mx : StrictMono X)
    (y0 : Y 0=0) (my : StrictMono Y) (mm : ∀ i, m i.rev=m i) (kk : ∀ i, k i.rev=k i)
    {c : ℝ} (pc : 0 < c)
    (scale : c*(W.p 0*CradleWave.P (fun j => Y j^2))=V.p 0*CradleWave.P (fun j => X j^2))
    (en : ∀ r : Polynomial ℝ, 2*r.natDegree ≤ n →
      |c*CradleScale.E W.p (CradleScale.ev (fun j => Y j^2) r)-
        CradleScale.E V.p (CradleScale.ev (fun j => X j^2) r)| ≤
        10^8/G*CradleScale.E V.p (CradleScale.ev (fun j => X j^2) r))
    (pr : 0 < R) (pg : 10^10 ≤ G) (rad : R=n*100*G)
    (fx : ∀ j, R*X j=f j) (idx : ∀ j, (j.val:ℝ)/10 ≤ n*X j)
    (low : ∀ j, X j ≤ 1 → (n:ℝ)*(d 0^2*V.p j) ≤ 64)
    (ref : CradleLowPick.Ref f s G) (lo : n+1 ≤ 2^L) (hi : 2^L ≤ 2*(n+1))
    (pt : 0 < t) (tg : 1 ≤ 10^36*t*G) (cut : T ≤ 3*R/5)
    (w : CradleLowPick.Near f (fun j => R*Y j)) (stop : ∀ j, T < f j → Y j=X j)
    (p : Fin (n+1) → Polynomial ℝ)
    (dp : ∀ i, (p i).natDegree ≤ i.val) (vp : ∀ i j, (p i).eval (X j^2)=V.v i j) :
    ∃ (Z M : Fin (n+1) → ℝ) (K : Fin n → ℝ)
      (U : CradleCuts.Spectral (fun i => Z i^2) M K) (r : ℝ)
      (D : Fin (n+1) → Polynomial ℝ),
      0 < r ∧ Z 0=0 ∧ StrictMono Z ∧ CradleLowPick.Near f (fun j => R*Z j) ∧
      (∀ i, f i ≤ T → Z i=Y i) ∧ (∀ i, 3*R/5 < f i → Z i=X i) ∧
      (∀ i, i ≠ 0 → T < f i → f i ≤ 3*R/5 → ∃ l : ℤ, R*Z i=(i.val:ℝ)+2*(l:ℝ)) ∧
      (∀ i, M i.rev=M i) ∧ (∀ i, K i.rev=K i) ∧
      r*(U.p 0*CradleWave.P (fun j => Z j^2))=V.p 0*CradleWave.P (fun j => X j^2) ∧
      (∀ g : Polynomial ℝ, 2*g.natDegree ≤ n →
        |r*CradleScale.E U.p (CradleScale.ev (fun j => Z j^2) g)-
          CradleScale.E V.p (CradleScale.ev (fun j => X j^2) g)| ≤
          (10^9/G)*CradleScale.E V.p (CradleScale.ev (fun j => X j^2) g)) ∧
      (∀ j, V.p j/16 ≤ r*U.p j ∧ r*U.p j ≤ 16*V.p j) ∧
      (∀ j, V.p j/16 ≤ c*W.p j ∧ c*W.p j ≤ 16*V.p j) ∧
      (∀ y : ℝ, 0 ≤ y → y ≤ 1 → ∀ i, (t+y)*|(D i).eval (y^2)| ≤ 512*d 0^2) ∧
      ∀ i : Fin n, 0 < (p i.succ).eval (-(t^2)) ∧ (D i.succ).natDegree < i.succ.val ∧
        (∀ v : Polynomial ℝ, v.natDegree < i.succ.val →
          CradleScale.proj (fun j => X j^2) V.p v (D i.succ)=
            v.eval (-(t^2))/(p i.succ).eval (-(t^2))) ∧
        t^2*CradleScale.E V.p (CradleScale.ev (fun j => X j^2) (D i.succ)) ≤ (a*CradleSegment.edge b d i.val)^2 ∧
        (2*i.succ.val ≤ n →
          |CradleScale.proj (fun j => Z j^2) (fun j => r*U.p j) (p i.succ) (D i.succ) -
            CradleScale.proj (fun j => Y j^2) (fun j => c*W.p j) (p i.succ) (D i.succ)| ≤
            2*10^58/G) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have gp' : 0 < G := by linarith
  have large : 10^10*(n:ℝ) ≤ R := by rw [rad];linarith only [mul_le_mul_of_nonneg_left pg np.le,np]
  have non (g : ℝ[X]) := ep (fun j => (V.pp j).le) (ev (fun j => X j^2) g)
  obtain ⟨D,_,kernel,size,rows⟩ := spring_chain_negative_response_rows pn pb b1 b2 prof pa na
    (square x0 mx).injective (fun j => sq_nonneg _) (by simp [x0]) V dp vp pt
  let P := fun σ => CradleLowPick.fixed n σ
  let J := fun σ => (P σ).filter (fun j => f j ≤ 3*((n:ℝ)*100*G)/5)
  let S := fun σ => (movers f G σ).filter (fun i => T < f i)
  have data (σ : ℝ) {U : Fin (n+1) → ℝ} (uz : U 0=0) (um : StrictMono U)
      (un : Near f (fun j => R*U j)) (uh : ∀ j, 3*R/5 < f j → U j=X j)
      {z : Fin (n+1) → ℝ} (pz : ∀ j, 0 ≤ z j) (sz : ∀ j, z j ≤ 16*V.p j) :=
    rows (P σ) (J σ) U z (fun j => ⟨pz j,sz j⟩)
      (by
        intro j hj
        have l := (mem_filter.mp hj).2
        rw [←rad] at l
        have geom := CradleFinish.geometry pn pr large fx idx uz un j
        have xl := geom.2.2.1 l
        refine ⟨by simpa [uz] using um.monotone (Fin.zero_le j),xl.2,geom.2.1,?_⟩
        linarith only [low j xl.1,mul_le_mul_of_nonneg_left (sz j)
          (mul_nonneg np.le (sq_nonneg (d 0)))])
      (by
        intro j hj
        obtain ⟨l,r⟩ := mem_sdiff.mp hj
        have u : 3*R/5 < f j := lt_of_not_ge fun t => r (mem_filter.mpr ⟨l,by rwa [←rad]⟩)
        have p := (CradleFinish.geometry pn pr large fx idx uz un j).2.2.2 u
        rw [uh _ u]
        exact ⟨by nlinarith only [p],rfl⟩)
  have uy (j) (hj : 3*R/5 < f j) := stop j (cut.trans_lt hj)
  have half : 10^8/G ≤ 1/2 := by rw [div_le_iff₀ gp'];linarith
  have weight := CradleFinish.weights pn pb b1 b2 prof pa na V W x0 mx y0 my mm kk pc
    (fun g dg => (en g dg).trans (mul_le_mul_of_nonneg_right half (non g))) pr large fx idx w uy
  obtain ⟨s0,s1,s2,s3⟩ := data 1 y0 my w uy (fun j => (mul_pos pc (W.pp j)).le)
    (fun j => (weight j).2)
  obtain ⟨Y₁,M₁,K₁,W₁,c₁,pc₁,z₁,m₁,n₁,f₁,g₁,a₁,b₁,sc₁,e₁,d₁⟩ :=
    spring_chain_moderate_parity_rounding W ref lo hi pc pr pt tg y0 my
      (by norm_num : (1:ℝ)^2=1) w p D (T:=T)
      (fun i h => by rw [stop _ (mem_filter.mp h).2,fx]) s0 s1 s2 s3
  have up (i) (σ) (hi : i ∈ S σ) : f i ≤ 3*R/5 := by
    rw [rad]
    exact ((inm _ _ _ _).mp (mem_filter.mp hi).1).2.2
  have u₁ (j) (hj : 3*R/5 < f j) : Y₁ j=X j :=
    (f₁ j (fun h => hj.not_ge (up j 1 h))).trans (uy j hj)
  let E₁ := 10^8/G+192/G
  have eb : E₁ ≤ 1/2 := by unfold E₁;rw [←add_div,div_le_iff₀ gp'];linarith
  have en₁ (g : ℝ[X]) (dg : 2*g.natDegree ≤ n) :=
    CradleFinish.budget pg (non g) (by positivity) half (en g dg) (e₁ g dg)
  have weight₁ := CradleFinish.weights pn pb b1 b2 prof pa na V W₁ x0 mx z₁ m₁ a₁ b₁ pc₁
    (fun g dg => (en₁ g dg).trans (mul_le_mul_of_nonneg_right eb (non g))) pr large fx idx n₁ u₁
  obtain ⟨t0,t1,t2,t3⟩ := data (-1) z₁ m₁ n₁ u₁ (fun j => (mul_pos pc₁ (W₁.pp j)).le)
    (fun j => (weight₁ j).2)
  have excl (i) (hi : i ∈ S (-1)) : i ∉ S 1 := by
    intro t
    have a := ((inm _ _ _ _).mp (mem_filter.mp hi).1).2.1
    have b := ((inm _ _ _ _).mp (mem_filter.mp t).1).2.1
    exact (neg_one_pow_eq_or ℝ i.val).elim b a
  obtain ⟨Z,M,K,U,r,pz,z₂,m₂,n₂,f₂,g₂,a₂,b₂,sc₂,e₂,d₂⟩ :=
    spring_chain_moderate_parity_rounding W₁ ref lo hi pc₁ pr pt tg z₁ m₁
      (by norm_num : (-1:ℝ)^2=1) n₁ p D (T:=T)
      (fun i h => by rw [f₁ i (excl i h),stop _ (mem_filter.mp h).2,fx]) t0 t1 t2 t3
  have u₂ (j) (hj : 3*R/5 < f j) : Z j=X j :=
    (f₂ j (fun h => hj.not_ge (up j (-1) h))).trans (u₁ j hj)
  have en₂ (g : ℝ[X]) (dg : 2*g.natDegree ≤ n) :
      |r*E U.p (ev (fun j => Z j^2) g)-E V.p (ev (fun j => X j^2) g)| ≤
      (10^9/G)*E V.p (ev (fun j => X j^2) g) := by
    apply (CradleFinish.budget pg (non g) (by unfold E₁;positivity) eb (en₁ g dg) (e₂ g dg)).trans
    apply mul_le_mul_of_nonneg_right _ (non _)
    unfold E₁
    rw [←add_div,←add_div]
    exact div_le_div_of_nonneg_right (by norm_num) gp'.le
  have wt := CradleFinish.weights pn pb b1 b2 prof pa na V U x0 mx z₂ m₂ a₂ b₂ pz
    (fun g dg => (en₂ g dg).trans (mul_le_mul_of_nonneg_right (by
      rw [div_le_iff₀ gp'];linarith) (non g))) pr large fx idx n₂ u₂
  refine ⟨Z,M,K,U,r,D,pz,z₂,m₂,n₂,?_,u₂,?_,a₂,b₂,sc₂.trans (sc₁.trans scale),
    en₂,wt,weight,size,?_⟩
  · intro i l
    rw [f₂ i (fun h => l.not_gt (mem_filter.mp h).2),f₁ i (fun h => l.not_gt (mem_filter.mp h).2)]
  · intro i ne h u
    rw [rad] at u
    by_cases v : i ∈ S (-1)
    · exact g₂ i v
    rw [f₂ i v]
    have z : (-1:ℝ)^i.val ≠ 1 := by
      intro e
      apply v
      exact mem_filter.mpr ⟨(inm _ _ _ _).mpr ⟨ne,by change (-1:ℝ)^i.val ≠ -1;rw [e];norm_num,u⟩,h⟩
    exact g₁ i (mem_filter.mpr ⟨(inm _ _ _ _).mpr ⟨ne,z,u⟩,h⟩)
  intro i
  obtain ⟨hp,dd,rep,kd⟩ := kernel i
  refine ⟨hp,dd,rep,kd,fun hi => ?_⟩
  have d := dp i.succ
  have deg : (p i.succ).natDegree+(D i.succ).natDegree ≤ n := by omega
  refine (abs_sub_le _ (proj (fun j => Y₁ j^2) (fun j => c₁*W₁.p j) (p i.succ) (D i.succ)) _).trans ?_
  exact (add_le_add (d₂ _ deg) (d₁ _ deg)).trans_eq (by ring)
