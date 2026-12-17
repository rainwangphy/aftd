import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainThreeGapDyadicDrift
import AFTD.Kb.Physics.SpringChainResolventInitialLog
import AFTD.Kb.Physics.SpringChainTightResolventLower
import AFTD.Kb.Physics.SpringChainTightCarrierRows
import AFTD.Kb.Physics.SpringChainTightReflectedPhase
import AFTD.Kb.Physics.CradleThreeGapTrialTail
import AFTD.Kb.Physics.SpringChainDilatedSpectralData
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainResolventCoarseDoubling
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainDeepBandLogBound
import AFTD.Kb.Physics.CradleTightArcsineSlopes
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_three_gap_low_mass

Topic: classical_mechanics   Node: fc94ca2d494d

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

For each R≥1 there is a constant C comparing the masses dᵢ² and mᵢ/z for 1≤i≤n/2 in the tight three-gap setting for n≥10⁶⁰. Use the two normalized grids with the stated growth, support, phase and repair bounds, one-sided moment domination and inverse-weighted norm comparison within R for all half-degree polynomials and all positive parameters.
-/

section
open Finset CradleSegment
set_option maxHeartbeats 3500000
set_option maxRecDepth 3600

theorem spring_chain_tight_initial_energy {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^60 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : Chain (2*n) b) (g : Flat n B b) (f : Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (i : Fin (n+1)) (si : 2*i.val ≤ n)
    {S : ℝ} (ps : (n:ℝ)/200 ≤ S) (hs : S ≤ 2*n) :
    let X := fun j => u j/((n:ℝ)/100)
    (∀ j, (j.val:ℝ) ≤ n*X j ∧ n*X j ≤ 1000*j.val) →
    (∑ j, V.p j/(X j^2+1/S^2)*V.v i j^2) ≤ 10^142*(V.p 0/(1/S^2)) := by
  intro X loc
  have pn' : 10^50 ≤ n := by omega
  have nr : 10^60 ≤ (n:ℝ) := by exact_mod_cast pn
  have np : 0 < (n:ℝ) := by linarith
  have sp : 0 < S := by linarith
  have pd := f.pos 0 (by omega)
  have hx := CradleLowPick.square u0 mono
  let w := fun j => d 0^2*V.p j
  have pw (j) : 0 ≤ w j := mul_nonneg (sq_nonneg _) (V.pp j).le
  obtain ⟨_,p,_,_,_,vp,row⟩ := spring_chain_tight_carrier_rows (by omega) pb sb c g f hx.injective u0 V
  let h : Fin n := ⟨i.val,by omega⟩
  have ri := row h
  have small (y : ℝ) (hy : |y| ≤ 1/10^19) : |(p i).eval (y^2)| ≤ 10^12 :=
    ((ri.2.2.2.1 y hy).2.2.2.trans (by norm_num))
  have en : (∑ j, w j*((p i).eval (X j^2))^2) ≤ 10^121 := ri.2.2.2.2.2.trans (by norm_num)
  have lo (j) (hj : X j ≤ 1/10^25) : n*(w j/10^13) ≤ 1 := by
    have le : n*w j ≤ 10^12 := (spring_chain_tight_low_weight pn' pb sb c g f mono u0 V j hj).2
    rw [←mul_div_assoc];linarith
  have high (j) (_ : 1/10^25 ≤ X j) : X j=X j ∧ w j/10^13 ≤ w j :=
    ⟨rfl,div_le_self (pw _) (by norm_num)⟩
  have tail := (cradle_three_gap_trial_tail (n:=n) (by linarith) ps hs (by norm_num : (1:ℝ)≤1)
    (by norm_num : (1:ℝ)≤1) (by linarith) X X w (fun j => w j/10^13) pw
    (fun j => div_nonneg (pw j) (by positivity)) loc lo high).2 (p i) small en
  have empty : (univ : Finset (Fin (n+1))).filter
      (fun j => (10:ℝ)^8*1/1 ≤ j.val ∧ (j.val:ℝ) ≤ 1*1/10^8)=∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨a,e⟩ := (mem_filter.mp hj).2
    linarith
  dsimp only at tail
  rw [empty,compl_empty] at tail
  have x0 : X 0=0 := by simp [X,u0]
  have wt : 1/1000 ≤ (n:ℝ)*w 0 := (spring_chain_tight_low_weight pn' pb sb c g f mono u0 V 0
    (show X 0 ≤ _ by rw [x0];positivity)).1
  have sw : 1/200000 ≤ S*w 0 := by
    linarith only [wt,mul_le_mul_of_nonneg_right ps (pw 0)]
  let C := (1/S)*(d 0^2/10^13)
  have pc : 0 < C := by unfold C;positivity
  apply le_of_mul_le_mul_left _ pc
  rw [mul_sum]
  apply le_trans _ (le_trans tail ?_)
  · apply sum_le_sum
    intro j _
    have v : (p i).eval (X j^2)=V.v i j := vp i j
    rw [v,div_pow (1:ℝ) S,one_pow]
    unfold C w
    exact le_of_eq (by ring)
  have h0 : C*(10^142*(V.p 0/(1/S^2))) = 10^129*(S*w 0) := by
    unfold C w
    field_simp
    <;> ring
  rw [h0]
  linarith only [sw]
end

section
open Finset Polynomial
set_option maxHeartbeats 3200000
set_option maxRecDepth 3400

namespace CradleStop
open CradleWalk
variable {n : ℕ} {x y m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
  {a c R D : ℝ} {p q : ℝ[X]} {i : Fin (n+1)}

lemma square (V : CradleCuts.Spectral x m k) (px : ∀ j, 0 ≤ x j)
    (vp : ∀ j, p.eval (x j)=V.v i j)
    (pa : 1/10^122 ≤ a) (top : ∀ j, x j+a ≤ 10^7) :
    1/m i ≤ 10^7*norm x V.p a p ∧ norm x V.p a p ≤ 10^122*(1/m i) := by
  have eq : (∑ j, V.p j*(p.eval (x j))^2)=1/m i := by
    simp only [vp,pow_two,← mul_assoc,V.orth,if_true]
  have hp : 0<a := by linarith
  rw [←eq]
  unfold CradleWalk.norm CradleScale.E CradleScale.ev CradleScale.wt
  constructor
  · rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have pj := px j
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (top j) (V.pp j).le]
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have pj := px j
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (show 1/10^122 ≤ x j+a by linarith) (V.pp j).le]

lemma forward (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    (px : ∀ j, 0 ≤ x j) (py : ∀ j, 0 ≤ y j)
    (dp : p.natDegree ≤ i.val) (vp : ∀ j, p.eval (x j)=V.v i j)
    (dq : q.natDegree ≤ i.val) (vq : ∀ j, q.eval (y j)=W.v i j)
    (pc : 0<c) (pr : 1≤R) (pa : 1/10^122 ≤ a)
    (top : ∀ j, x j+a ≤ 10^7) (top' : ∀ j, y j+a ≤ 10^7)
    (cmp : c*norm y W.p a p ≤ R*norm x V.p a p)
    (bound : Real.log (q.eval (-a)/p.eval (-a)) ≤ D) :
    c*m i ≤ (10^129*R*Real.exp D^2)*M i := by
  have hp : 0<a := by linarith
  have rp : 0<R := by linarith
  have np := CradleDeep.nz V px dp vp hp
  have nq := CradleDeep.nz W py dq vq hp
  let r := q.eval (-a)/p.eval (-a)
  have nr : r ≠ 0 := div_ne_zero nq np
  have re : r^2 ≤ Real.exp D^2 := by
    have h := Real.exp_le_exp.mpr bound
    change Real.exp (Real.log r) ≤ _ at h
    rw [Real.exp_log_eq_abs nr] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have e : p.eval (-a)=r⁻¹*q.eval (-a) := by unfold r;rw [inv_div,div_mul_cancel₀ _ nq]
  have low := minimum W py dq vq hp dp e
  rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_ne_zero nr)] at low
  have nV := positive V px vp hp
  have v := (square V px vp pa top).2
  have u := (square W py vq pa top').1
  have qlim : c*norm y W.p a q ≤ Real.exp D^2 * (R*(10^122*(1/m i))) := by
    refine (mul_le_mul_of_nonneg_left low pc.le).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left cmp (sq_nonneg _)).trans
      (mul_le_mul re (mul_le_mul_of_nonneg_left v rp.le) (mul_nonneg rp.le nV.le) (sq_nonneg _))
  have h : c*(1/M i) ≤ 10^129*R*Real.exp D^2*(1/m i) := by
    linarith only [qlim,mul_le_mul_of_nonneg_left u pc.le]
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (W.hm i) (V.hm i)] at h
  simpa only [mul_one] using h
end CradleStop

theorem spring_chain_terminal_mass_estimate {n : ℕ}
    {x y m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    (px : ∀ j, 0 ≤ x j) (py : ∀ j, 0 ≤ y j)
    (i : Fin (n+1)) {p q : Polynomial ℝ}
    (dp : p.natDegree ≤ i.val) (vp : ∀ j, p.eval (x j)=V.v i j)
    (dq : q.natDegree ≤ i.val) (vq : ∀ j, q.eval (y j)=W.v i j)
    {c R a D : ℝ} (pc : 0<c) (pr : 1≤R) (pa : 1/10^122 ≤ a)
    (top : ∀ j, x j+a ≤ 10^7) (top' : ∀ j, y j+a ≤ 10^7)
    (cmp : ∀ f : Polynomial ℝ, f.natDegree ≤ i.val →
      let U := ∑ j, V.p j/(x j+a)*f.eval (x j)^2
      let Z := c*(∑ j, W.p j/(y j+a)*f.eval (y j)^2)
      Z ≤ R*U ∧ U ≤ R*Z)
    (bound : |Real.log (p.eval (-a)/q.eval (-a))| ≤ D) :
    let T := 10^129*R*Real.exp D^2
    m i ≤ T*(M i/c) ∧ M i/c ≤ T*m i := by
  intro T
  have h : Real.log (q.eval (-a)/p.eval (-a)) ≤ D := by
    rw [←inv_div,Real.log_inv]
    exact (neg_le_abs _).trans bound
  constructor
  · rw [←mul_div_assoc,le_div_iff₀ pc,mul_comm (m i)]
    exact CradleStop.forward V W px py dp vp dq vq pc pr pa top top' (cmp _ dp).1 h
  have rev : c⁻¹*CradleWalk.norm x V.p a q ≤ R*CradleWalk.norm y W.p a q := by
    rw [inv_mul_le_iff₀ pc,mul_left_comm c]
    exact (cmp q dq).2
  rw [div_eq_inv_mul]
  exact CradleStop.forward W V py px dq vq dp vp (inv_pos.mpr pc) pr pa top' top rev
    ((le_abs_self _).trans bound)
end

open Finset
set_option maxHeartbeats 4900000
set_option maxRecDepth 3600

namespace CradleTightEnd
lemma level {n S : ℝ} (ps : n/200 ≤ S) (hs : S ≤ 2*n) (hn : 10^60 ≤ n) :
    ∃ L : ℕ, (10^60)^2*2^L ≤ n^2 ∧ 1/10^122 ≤ 2^(L+1)/S^2 ∧ 2^(L+1)/S^2 ≤ 1 := by
  have sp : 0 < S := by linarith
  have pos : (0:ℝ) < (10^60)^2 := by norm_num
  have p2 : 1 ≤ n^2/(10^60)^2 := (one_le_div pos).mpr (pow_le_pow_left₀ (by positivity) hn _)
  obtain ⟨L,l,u⟩ := exists_nat_pow_near p2 (by norm_num : (1:ℝ)<2)
  have t := (le_div_iff₀ pos).mp l
  refine ⟨L,by rw [mul_comm];exact t,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ pos).mp u,pow_le_pow_left₀ sp.le hs 2,sq_nonneg n]
  rw [div_le_iff₀ (by positivity),pow_succ]
  linarith only [t,pow_le_pow_left₀ (by positivity) ps 2,pow_pos (by norm_num : (0:ℝ)<2) L]

lemma sep {n : ℕ} {S : ℝ} {X : Fin (n+1) → ℝ}
    (np : 0<(n:ℝ)) (ps : (n:ℝ)/200 ≤ S) (h : ∀ j, (j.val:ℝ) ≤ n*X j)
    (j) (hj : j≠0) : 1/S^2/100000 ≤ X j^2 := by
  have sp : 0<S := by linarith
  have a : (1:ℝ) ≤ j.val := by exact_mod_cast (show 1 ≤ j.val from Fin.pos_of_ne_zero hj)
  have x : 0 ≤ X j := nonneg_of_mul_nonneg_right (by linarith [h j] : 0 ≤ (n:ℝ)*X j) np
  have l : 1/200 ≤ S*X j := by linarith only [a,h j,mul_le_mul_of_nonneg_right ps x]
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by positivity) l 2]

lemma top {n : ℕ} {X : Fin (n+1) → ℝ} (np : 0<(n:ℝ))
    (h : ∀ j, (j.val:ℝ) ≤ n*X j ∧ n*X j ≤ 1000*j.val)
    {a : ℝ} (ha : a ≤ 1) (j) : X j^2+a ≤ 10^7 := by
  have x : 0 ≤ X j := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans (h j).1) np
  have v : X j ≤ 1000 := by
    apply le_of_mul_le_mul_left _ np
    linarith only [(h j).2,show (j.val:ℝ) ≤ n by exact_mod_cast Nat.le_of_lt_succ j.isLt]
  linarith only [ha,pow_le_pow_left₀ x v 2]
end CradleTightEnd

theorem spring_chain_three_gap_low_mass (R : ℝ) (pr : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} {B : ℝ} {b d : ℕ → ℝ},
    10^60 ≤ n → 20001/20000 ≤ B → B ≤ 20003/20000 →
    CradleSegment.Chain (2*n) b → CradleSegment.Flat n B b → CradleSegment.Profile n b d →
    ∀ {u Y m : Fin (n+1) → ℝ} {k : Fin n → ℝ},
    StrictMono u → u 0=0 → StrictMono Y → Y 0=0 →
    ∀ (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (W : CradleCuts.Spectral (fun j => Y j^2) m k) (z : ℝ), 0 < z →
    let X := fun j => u j/((n:ℝ)/100)
    let S := ∑ j ∈ Finset.range n, 2*((n:ℝ)/100/(2*b (2*j+1)))
    let A := 1+(Real.sqrt 2-1)/8
    (∀ j, (j.val:ℝ) ≤ n*X j ∧ n*X j ≤ 1000*j.val) →
    (∀ j, (j.val:ℝ) ≤ n*Y j ∧ n*Y j ≤ 1000*j.val) →
    (∀ j, |X j| ≤ 800) →
    (∀ j, |S*(Y j-X j)| ≤ 4) →
    (∀ j, 1/10^25 ≤ Y j → Y j=X j) →
    (∀ p : Polynomial ℝ, 2*p.natDegree ≤ n →
      z*(∑ j, W.p j*(p.eval (Y j^2))^2) ≤ R*(∑ j, V.p j*(p.eval (X j^2))^2)) →
    (∀ a : ℝ, 0<a → ∀ p : Polynomial ℝ, 2*p.natDegree ≤ n →
      let U := ∑ j, V.p j/(X j^2+a)*p.eval (X j^2)^2
      let Z := z*(∑ j, W.p j/(Y j^2+a)*p.eval (Y j^2)^2)
      Z ≤ R*U ∧ U ≤ R*Z) →
    (∀ (F : ℕ → Fin (n+1)) (h k L : ℕ) (t : ℝ),
      h ≤ 1 → 1 ≤ L → 0 ≤ t → t ≤ 1/10^50 →
      A*(10^19*(1/(n:ℝ)+t)+8*t^2*L) ≤ 1/Real.sqrt L →
      (∀ l ∈ Finset.Ico k (k+L), (F l).val=2*l+h ∧ 0 < (F l).val ∧ X (F l) ≤ t) →
      ∃ s v : ℕ → ℝ,
        let I := Finset.Ico k (k+L)
        (∀ l ∈ I, -1/2 ≤ s l ∧ s l < 1/2) ∧
        (∀ l ∈ I, |v l| ≤ 3/2) ∧
        ((I.filter (fun l => v l ≠ s l)).card:ℝ) ≤ 10^25*Real.sqrt L ∧
        (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
          |((I.filter (fun l => α ≤ s l ∧ s l < γ)).card:ℝ) -
            (γ-α)*L| ≤ 8000*Real.sqrt L) ∧
        ∀ l ∈ I, (∃ z : ℤ, A*S*X (F l)=Real.pi*((F l).val+2*(z:ℝ)+2*v l)) ∧
          S*(Y (F l)-X (F l))= -(2*Real.pi*(1/A)*v l)) →
    ∀ i : Fin (n+1), 1 ≤ i.val → 2*i.val ≤ n →
      d i.val^2 ≤ C*(m i/z) ∧ m i/z ≤ C*d i.val^2 := by
  obtain ⟨D,pD,first⟩ := spring_chain_resolvent_initial_log R (10^142) pr (by norm_num)
  let H := 10^122+256*Real.exp (200200+16*10^8)+10^73*R^2
  have ph : 10^122 ≤ H := by unfold H;linarith [Real.exp_pos (200200+16*10^8),sq_nonneg R]
  have br : 10^73*R^2 ≤ H := by unfold H;linarith [Real.exp_pos (200200+16*10^8)]
  have big : 256*Real.exp (200200+16*10^8) ≤ H := by unfold H;linarith [sq_nonneg R]
  let E := D+10^39*H^3
  have pH : 0<H := by linarith
  have pe : 1 ≤ Real.exp E := Real.one_le_exp_iff.mpr (by unfold E;positivity)
  refine ⟨10^129*R*Real.exp E^2,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) pr) (one_le_pow₀ pe),?_⟩
  intro n B b d pn pb sb c g f u Y m k mono u0 my y0 V W z pz X S A loc yloc top sh fixed mom cmp repairs i pi si
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have lp : 0 < (n:ℝ)/100 := by positivity
  have ha := (spring_chain_tight_reflected_phase (by omega) pb sb c g).1
  let a := fun j => (n:ℝ)/100/(2*b (2*j+1))
  have l := cradle_tight_arcsine_slopes a ha n le_rfl
  have ps := l.1
  have hs := l.2.1
  change (n:ℝ)/200 ≤ CradleSlope.slope a n 0 at ps
  change CradleSlope.slope a n 0 ≤ 2*n at hs
  rw [CradleSlope.zero] at ps hs
  change (n:ℝ)/200 ≤ S at ps
  change S ≤ 2*n at hs
  have sp : 0 < S := by linarith
  obtain ⟨L,cap,lo,hi⟩ := CradleTightEnd.level ps hs (by exact_mod_cast pn)
  have bound (a : ℝ) (pa : 0<a) (p : Polynomial ℝ) (dp : p.natDegree ≤ i.val) :=
    cmp a pa p (by omega)
  obtain ⟨p,dp,vp,drift⟩ := spring_chain_three_gap_dyadic_drift (by omega) pb sb c g f mono u0 my y0
    V W i pi si L pz pr ph big br cap loc yloc top sh fixed mom bound repairs
  obtain ⟨q,dq,vq⟩ := CradleScale.rows W
  have left := drift (q i) (dq i) (vq i)
  have ex : ∃ V' : CradleCuts.Spectral (fun j => X j^2) (fun i => d i.val^2)
      (fun i => (1/((n:ℝ)/100))^2*(CradleSegment.edge b d i.val)^2), V'.p=V.p ∧ V'.v=V.v := by
    have eq : (fun j => X j^2)=(fun j => (1/((n:ℝ)/100)*u j)^2) := by funext j; unfold X; ring
    rw [eq]
    exact (spring_chain_dilated_spectral_data V (1/((n:ℝ)/100)) (by positivity))
  obtain ⟨V',ep,ev⟩ := ex
  have vp' (j) : p.eval (X j^2)=V'.v i j := by rw [ev];exact vp j
  have x0 : X 0^2=0 := by simp [X,u0]
  have yz : Y 0^2=0 := by simp [y0]
  have base := spring_chain_tight_initial_energy pn pb sb c g f mono u0 V i si ps hs loc
  have start := first V' W (z:=1/S^2) (by positivity) x0 yz
    (CradleTightEnd.sep np ps (fun j => (loc j).1)) (CradleTightEnd.sep np ps (fun j => (yloc j).1))
    i dp vp' (dq i) (vq i) z pz (by simp only [ep,vp',ev];exact base) (by rw [ep];exact bound)
  apply spring_chain_terminal_mass_estimate V' W (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    i dp vp' (dq i) (vq i) pz pr lo (CradleTightEnd.top np loc hi) (CradleTightEnd.top np yloc hi)
    (by rw [ep];exact bound _ (by positivity))
  dsimp only at left
  rw [pow_zero] at left
  unfold E
  rw [add_comm D]
  have tri (a b : ℝ) : |a| ≤ |a-b|+|b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  exact (tri _ _).trans (add_le_add left start)
