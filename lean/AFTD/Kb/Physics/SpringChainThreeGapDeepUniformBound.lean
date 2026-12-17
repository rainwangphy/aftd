import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainThreeGapDeepGrid
import AFTD.Kb.Physics.SpringChainThreeGapLowMass
import AFTD.Kb.Physics.SpringChainResolventScaledComparison
import AFTD.Kb.Physics.SpringChainStiffnessFromMassComparison
import AFTD.Kb.Physics.SpringChainDilatedSpectralData
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainResolventIntervalComparability
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_three_gap_deep_uniform_bound

Topic: classical_mechanics   Node: d247ef2a8770

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

There is an absolute C for the following construction at n≥10⁶⁰. In the tight central quadratic reference with raw gaps in [2,11/2] and tuned scale s, replace su by increasing frequencies v with minimum spacing 1/100, maximum spacing 5, displacement ≤1.002 and no changes above u=n/10⁴⁴. All gaps of v through the cutoff are 1 or 3. For every reflection-symmetric realization of v there is a common scaling z such that all the masses and springs divided by z are within a factor C of the reference masses and the reference springs scaled by s², respectively.
-/

open Finset CradleSegment
set_option maxHeartbeats 4900000
set_option maxRecDepth 4000

namespace CradleTightEnd
lemma zero {n : ℕ} {x y m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    {z R : ℝ} (pz : 0 < z)
    (en : ∀ f : Polynomial ℝ, 2*f.natDegree ≤ n →
      let U := ∑ j, V.p j*f.eval (x j)^2
      let Z := z*(∑ j, W.p j*f.eval (y j)^2)
      U ≤ R*Z ∧ Z ≤ R*U) :
    m 0 ≤ R*(M 0/z) ∧ M 0/z ≤ R*m 0 := by
  have t := en 1 (by simp)
  have v := V.orth 0 0
  have w := W.orth 0 0
  simp only [V.init,W.init,mul_one,if_true] at v w
  simp only [Polynomial.eval_one,one_pow,mul_one,v,w] at t
  have p := V.hm 0
  have q := W.hm 0
  rw [←mul_div_assoc,mul_one,←mul_div_assoc,←mul_div_assoc,
    div_le_div_iff₀ q p,div_le_div_iff₀ p q] at t
  constructor
  · rw [←mul_div_assoc,le_div_iff₀ pz];linarith only [t.2]
  rw [div_le_iff₀ pz];linarith only [t.1]

lemma scaled {n : ℕ} {u m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (V : CradleCuts.Spectral (fun i => u i^2) m k) {L : ℝ} (pl : 0<L) :
    ∃ W : CradleCuts.Spectral (fun i => (u i/L)^2) m (fun i => k i/L^2), W.p=V.p ∧ W.v=V.v := by
  have e : (fun i => (u i/L)^2)=(fun i => (1/L*u i)^2) := by funext i;ring
  have f : (fun i => k i/L^2)=(fun i => (1/L)^2*k i) := by funext i;ring
  rw [e,f]
  exact spring_chain_dilated_spectral_data V (1/L) (by positivity)
end CradleTightEnd

theorem spring_chain_three_gap_deep_uniform_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} {B s : ℝ} {b d : ℕ → ℝ},
    10^60 ≤ n → 20001/20000 ≤ B → B ≤ 20003/20000 → 51/100 ≤ s → s ≤ 54/100 →
    CradleSegment.Chain (2*n) b → CradleSegment.Flat n B b → CradleSegment.Profile n b d →
    ∀ {u : Fin (n+1) → ℝ}, StrictMono u → u 0=0 →
    (∀ j : Fin n, 2 ≤ u j.succ-u j.castSucc ∧ u j.succ-u j.castSucc ≤ 11/2) →
    CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2) →
    s*Real.pi=(1+(Real.sqrt 2-1)/8)*(∑ j ∈ Finset.range n, 1/b (2*j+1)) →
    let T := (n:ℝ)/10^44
    ∃ v : Fin (n+1) → ℝ, v 0=0 ∧
      (∀ j, |v j-s*u j| ≤ 501/500) ∧ (∀ j, T < u j → v j=s*u j) ∧
      (∀ i : Fin n, u i.succ ≤ T → v i.succ-v i.castSucc=1 ∨ v i.succ-v i.castSucc=3) ∧
      (∀ i j : Fin (n+1), i ≤ j →
        ((j.val:ℝ)-i.val)/100 ≤ v j-v i ∧ v j-v i ≤ 5*((j.val:ℝ)-i.val)) ∧
      ∀ {m : Fin (n+1) → ℝ} {k : Fin n → ℝ},
      CradleCuts.Spectral (fun i => v i^2) m k →
      (∀ i, m i.rev=m i) → (∀ i, k i.rev=k i) →
      ∃ z : ℝ, 0<z ∧
        (∀ i : Fin (n+1), d i.val^2 ≤ C*(m i/z) ∧ m i/z ≤ C*d i.val^2) ∧
        (∀ i : Fin n, (s*CradleSegment.edge b d i.val)^2 ≤ C*(k i/z) ∧
          k i/z ≤ C*(s*CradleSegment.edge b d i.val)^2) := by
  obtain ⟨R,pr,compare⟩ := spring_chain_resolvent_scaled_comparison (10^26) (by norm_num)
  obtain ⟨C,pc,bound⟩ := spring_chain_three_gap_low_mass R pr
  let A := C+R
  have pa : 1 ≤ A := by unfold A;linarith
  have rp : 0<R := by linarith
  have ap : 0<A := by linarith
  refine ⟨A*R,one_le_mul_of_one_le_of_one_le pa pr,?_⟩
  intro n B s b d pn pb sb ps ss c g f u mono u0 gap V tune T
  obtain ⟨v,v0,mv,short,fixed,low,su,sv,cost,loc,yloc,top,sh,fix,rep⟩ :=
    spring_chain_three_gap_deep_grid pn pb sb ps ss c g f mono u0 gap V tune
  refine ⟨v,v0,short,fixed,low,sv,?_⟩
  intro m k W mm kk
  let L := (n:ℝ)/100
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have lp : 0<L := by unfold L;positivity
  have sp : 0<s := by linarith
  have sl : 0<s*L := mul_pos sp lp
  let X := fun j => u j/L
  let Y := fun j => v j/(s*L)
  have x0 : X 0=0 := by simp [X,u0]
  have y0 : Y 0=0 := by simp [Y,v0]
  have mx : StrictMono X := fun i j h => div_lt_div_of_pos_right (mono h) lp
  have my : StrictMono Y := fun i j h => div_lt_div_of_pos_right (mv h) sl
  obtain ⟨V',ep,_⟩ := CradleTightEnd.scaled V lp
  obtain ⟨W',_,_⟩ := CradleTightEnd.scaled W sl
  let z := V'.p 0*CradleWave.P (fun j => X j^2)/(W'.p 0*CradleWave.P (fun j => Y j^2))
  have den := mul_pos (W'.pp 0) (CradleWalk.prod_pos my y0)
  have pz : 0 < z := div_pos (mul_pos (V'.pp 0) (CradleWalk.prod_pos mx x0)) den
  have scale : z*(W'.p 0*CradleWave.P (fun j => Y j^2))=V'.p 0*CradleWave.P (fun j => X j^2) :=
    div_mul_cancel₀ _ den.ne'
  have ux : (fun j => s*L*X j)=(fun j => s*u j) := by funext j;unfold X;field_simp
  have vy : (fun j => s*L*Y j)=v := by funext j;unfold Y;field_simp
  have comp := compare (n:=n) (by omega) (X:=X) (Y:=Y) V' W' (s*L) sl
  have uxj (j) : s*L*X j=s*u j := congrFun ux j
  have vyj (j) : s*L*Y j=v j := congrFun vy j
  simp only [uxj,vyj] at comp
  have hx (j) : X j^2 ≤ 10^7 := by simpa using CradleTightEnd.top np loc (a:=0) (by norm_num) j
  have hy (j) : Y j^2 ≤ 10^7 := by simpa using CradleTightEnd.top np yloc (a:=0) (by norm_num) j
  obtain ⟨mom,cmp⟩ := comp (by simp [u0]) v0 su (fun i j h => (sv i j h).1)
    (fun j => (short j).trans (by norm_num)) cost hx hy z pz scale
  have dm (i : Fin (n+1)) : d i.rev.val^2=d i.val^2 := by
    rw [Fin.val_rev,show n+1-(i.val+1)=n-i.val by omega,f.rev _ (by omega)]
  have dk (i : Fin n) : edge b d i.rev.val^2/L^2=edge b d i.val^2/L^2 := by
    rw [Fin.val_rev,show n-(i.val+1)=n-1-i.val by omega,CradleSegment.rev_edge c g f _ i.isLt]
  have half (i : Fin (n+1)) (si : 2*i.val ≤ n) : d i.val^2 ≤ A*(m i/z) ∧ m i/z ≤ A*d i.val^2 := by
    have pm := W.hm i
    by_cases e : i=0
    · have h := CradleTightEnd.zero V' W' pz mom
      rw [←e] at h
      have r : R ≤ A := by unfold A;linarith
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right r (by positivity)),
        h.2.trans (mul_le_mul_of_nonneg_right r (sq_nonneg _))⟩
    have r : C ≤ A := by unfold A;linarith
    have h := bound pn pb sb c g f mono u0 my y0 V W' z pz loc yloc top sh fix
      (by intro p dp;rw [←ep];exact (mom p dp).2) (by rw [←ep];exact cmp) rep i
      (Fin.pos_of_ne_zero e) si
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right r (by positivity)),
      h.2.trans (mul_le_mul_of_nonneg_right r (sq_nonneg _))⟩
  have all (i : Fin (n+1)) : d i.val^2 ≤ A*(m i/z) ∧ m i/z ≤ A*d i.val^2 := by
    by_cases hi : 2*i.val ≤ n
    · exact half i hi
    have h := half i.rev (by rw [Fin.val_rev];omega)
    rwa [dm,mm] at h
  refine ⟨z,pz,?_,?_⟩
  · intro i
    have t : A ≤ A*R := le_mul_of_one_le_right ap.le pr
    exact ⟨(all i).1.trans (mul_le_mul_of_nonneg_right t (div_pos (W.hm _) pz).le),
      (all i).2.trans (mul_le_mul_of_nonneg_right t (sq_nonneg _))⟩
  intro i
  have h := spring_chain_stiffness_from_mass_comparison V' W' (by simp [u0]) (by simp [v0]) dm mm dk
    (fun a => by rw [kk]) ap rp pz scale mom all i
  have eq : (s*L)^2*(edge b d i.val^2/L^2) = (s*edge b d i.val)^2 := by field_simp
  have eq' : (s*L)^2*(k i/(s*L)^2/z) = k i/z := by field_simp
  rw [←eq,←eq',mul_left_comm (A*R) ((s*L)^2) (k i/(s*L)^2/z),
    mul_left_comm (A*R) ((s*L)^2) (edge b d i.val^2/L^2)]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (sq_nonneg _),mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)⟩
