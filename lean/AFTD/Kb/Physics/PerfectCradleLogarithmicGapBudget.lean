import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainLocalDiscrepancyStability
import AFTD.Kb.Physics.SpringChainLocalSpacingReference
import AFTD.Kb.Physics.PerfectCradleExponentialGapBudget
import AFTD.Kb.Physics.PerfectCradleReferenceRounding
import AFTD.Kb.Physics.PerfectCradleLinearGapBudget
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainDiscrepancyStability
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# perfect_cradle_logarithmic_gap_budget

Topic: classical_mechanics   Node: ed1d20cae8eb

Provenance: original. Related work: AFTD partial result on OP-3551, proposed on arXiv:2008.01685, Sections III–V. See also the earlier three-power budget perfect_cradle_exponential_gap_budget. This uses local frequency spacing and estimates for weighted sums at each site.

Let n,D,Q,L be natural numbers with n≥1, Q≥1 and D odd. The conditions 10²⁰Q²(L+1)≤D and 8(n+1)(nD)²≤2^L suffice for a symmetric free chain of n+1 positive masses and n positive springs with successive frequency gaps positive odd integers at most D and contrast at most 1+1/Q².
-/

namespace CradleEdge
open CradleScale
noncomputable section
set_option maxHeartbeats 2000000
def multiplier (s B : ℝ) (L : ℕ) :=
  (1+40*(1024*(8192*((L:ℝ)+1)/(s*B))))*Cst (512/(s*B)) L

theorem synthesis {n D L : ℕ} (hn : 0<n) (odd : Odd D)
    {t s B : ℝ} (ps : 3200 ≤ s) (pb : 16 ≤ B) (bn : B ≤ n)
    (both : 200000*B*s ≤ (D:ℝ)-4)
    (pt : 0<t) (ut : t≤1) (box : ((n:ℝ)*D)^2 ≤ t*2^L)
    (small : 2*t*(((n:ℝ)+1)*2) ≤ 1)
    (sd : 1024*(8192*((L:ℝ)+1)/(s*B)) ≤ 1/100)
    (lim : (multiplier s B L)^12*(1+2/B^2) ≤ 1+64/B^2) :
    ∃ (M : Fin (n+1) → ℝ) (K : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n D M K ∧
      spring_chain_contrast M K ≤ 1+64/B^2 := by
  let R := 1+2/B^2
  let P := (multiplier s B L)^6
  have pr : 0 < R := by unfold R;positivity
  have sp : 0 < s := by linarith
  have bp : 0 < B := by linarith
  have pp : 1 ≤ P := one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (cst (by positivity) _))
  have big : P*(P*R) ≤ 1+64/B^2 := by
    unfold P R;rw [←mul_assoc,←pow_add];exact lim
  have mid1 : P*R ≤ 1+64/B^2 :=
    (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans pp) pr.le) pp).trans big
  have sm := (le_mul_of_one_le_left pr.le pp).trans mid1
  obtain ⟨u,m,k,⟨V⟩,h0,mm,km,g,old,cr,ub,gs⟩ :=
    spring_chain_local_spacing_reference hn (by linarith) bn sp
  have bounds (i : Fin n) : s+4 ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ (D:ℝ)-4 :=
    ⟨by linarith [(g i).1],(g i).2.trans both⟩
  obtain ⟨f,v,f0,v0,gaps,uv,vf,s1,s2,fn',vn⟩ := CradleScale.paired_round h0 odd ps bounds
  have sep0 := CradleScale.separated (v:=u) ps bounds (by simp)
  have sep1 := CradleScale.separated ps bounds vn
  have sep2 := CradleScale.separated ps bounds fn'
  obtain ⟨_,bu⟩ := CradleScale.box h0 ps sep0
  obtain ⟨hv,bv⟩ := CradleScale.box v0 ps sep1
  obtain ⟨hf,_⟩ := CradleScale.box f0 ps sep2
  let y := fun i => v i^2
  let z := fun i => f i^2
  have y0 : y 0=0 := by simp [y,v0]
  have z0 : z 0=0 := by simp [z,f0]
  obtain ⟨ma,ka,ha,hb,hc,hd,he⟩ : ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      ∀ j, (spring_chain_stiffness k - y j • Matrix.diagonal m).det = 0 :=
    ⟨_,_,CradleCuts.spectrum y y0 hv⟩
  obtain ⟨W⟩ := CradleCuts.makeSpectral y0 hv.injective ha hb hc hd he
  have mid : spring_chain_contrast ma ka ≤ P*R ∧ ∀ i j, ka i ≤ P*R*((n:ℝ)*s*B)^2*ma j :=
    spring_chain_local_discrepancy_stability hn (σ:=1) V W h0 v0 ps pb bn
      (by simp) vn ub gs sep0.1 sep1.1 mm hc km hd
      (fun i => (bu i).trans box) pt ut (by norm_num) uv s1 pr.le sm old cr small sd
  obtain ⟨M,K,a,b,c,d,e⟩ : ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      ∀ j, (spring_chain_stiffness k - z j • Matrix.diagonal m).det = 0 :=
    ⟨_,_,CradleCuts.spectrum z z0 hf⟩
  obtain ⟨U⟩ := CradleCuts.makeSpectral z0 hf.injective a b c d e
  refine ⟨M,K,⟨a,b,c,d,f,f0,e,gaps⟩,?_⟩
  have bound : spring_chain_contrast M K ≤ P*(P*R) :=
    (spring_chain_local_discrepancy_stability hn (σ:=-1) W U v0 f0 ps pb bn
      vn fn' ub gs sep1.1 sep2.1 hc c hd d
      (fun i => (bv i).trans box) pt ut (by norm_num) vf s2 (mul_nonneg (zero_le_one.trans pp) pr.le)
      mid1 mid.1 mid.2 small sd).1
  exact bound.trans big

theorem scale {B s : ℝ} {L : ℕ} (pb : 16 ≤ B) (eq : s=10^12*B*((L:ℝ)+1)) :
    1024*(8192*((L:ℝ)+1)/(s*B)) ≤ 1/100 ∧
    (multiplier s B L)^12*(1+2/B^2) ≤ 1+64/B^2 := by
  have bp : 0 < B := by linarith
  have sp : 0 < s := by rw [eq];positivity
  let e := 1/B^2
  have pe : 0 < e := by unfold e;positivity
  have ue : e ≤ 1 := by unfold e;rw [div_le_iff₀ (by positivity)];nlinarith
  have a : (12:ℕ)*(40*(1024*(8192*((L:ℝ)+1)/(s*B)))) ≤ e/10 := by
    unfold e;rw [eq];push_cast;field_simp;norm_num
  have a' : ((12*(2*(L+1)+1):ℕ):ℝ)*(40*(512/(s*B))) ≤ e/10 := by
    unfold e;rw [eq];push_cast;field_simp;linarith [Nat.cast_nonneg (α:=ℝ) L]
  have h := CradleSegment.grow (by positivity) pe.le ue a
  have h' := CradleSegment.grow (by positivity) pe.le ue a'
  constructor
  · push_cast at a;linarith
  unfold multiplier Cst
  rw [mul_pow,←pow_mul,mul_comm (2*(L+1)+1) 12]
  have sq : (1+e/4)*(1+e/4) ≤ 1+e := by nlinarith
  have est := (mul_le_mul h h' (by positivity) (by positivity)).trans sq
  refine (mul_le_mul_of_nonneg_right est (by positivity : 0 ≤ 1+2/B^2)).trans ?_
  have g : 2/B^2 = 2*e := by unfold e;ring
  have j : 64/B^2 = 64*e := by unfold e;ring
  rw [g,j];nlinarith
end
end CradleEdge

theorem perfect_cradle_logarithmic_gap_budget {n D Q L : ℕ} (pn : 1 ≤ n) (pq : 1 ≤ Q)
    (odd : Odd D) (large : 10^20 * Q^2 * (L+1) ≤ D)
    (room : 8*(n+1)*(n*D)^2 ≤ 2^L) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1+1/(Q:ℝ)^2 := by
  let B := 16*(Q:ℝ)
  let s := 10^12*B*((L:ℝ)+1)
  let t := 1/(8*((n:ℝ)+1))
  have y : 1 ≤ (Q:ℝ) := by exact_mod_cast pq
  have pB : 16 ≤ B := by unfold B;linarith
  have h : 3200 ≤ s := by unfold s;nlinarith [Nat.cast_nonneg (α:=ℝ) L]
  have pt : 0 < t := by unfold t;positivity
  have ut : t ≤ 1 := by
    unfold t;rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have bl : 8*((n:ℝ)+1)*((n:ℝ)*D)^2 ≤ 2^L := by exact_mod_cast room
  have b : ((n:ℝ)*D)^2 ≤ t*2^L := by unfold t;field_simp;linarith only [bl]
  have big : 10^20*(Q:ℝ)^2*((L:ℝ)+1) ≤ D := by exact_mod_cast large
  have big' : 10^20*(Q:ℝ)^2 ≤ D := by
    linarith only [big,mul_nonneg (sq_nonneg (Q:ℝ)) (Nat.cast_nonneg (α:=ℝ) L)]
  have dp : 0 < (D:ℝ) := by nlinarith
  by_cases bn : B ≤ n
  · have both : 200000*B*s ≤ (D:ℝ)-4 := by
      unfold s B
      linarith only [big,one_le_pow₀ y (n:=2),mul_nonneg (sq_nonneg (Q:ℝ)) (Nat.cast_nonneg (α:=ℝ) L)]
    have small : 2*t*(((n:ℝ)+1)*2) ≤ 1 := by unfold t;field_simp;norm_num
    obtain ⟨sd,lim⟩ := CradleEdge.scale (L:=L) (s:=s) pB rfl
    obtain ⟨m,k,a,r⟩ := CradleEdge.synthesis pn odd h pB bn both pt ut b small sd lim
    refine ⟨m,k,a,r.trans (add_le_add_right ?_ 1)⟩
    unfold B;field_simp;norm_num
  have hd : 10^13*((n:ℝ)+1) ≤ D := by unfold B at bn;nlinarith
  obtain ⟨m,k,a,r⟩ := perfect_cradle_linear_gap_budget n D pn hd
  refine ⟨m,k,a,r.trans (add_le_add_right ?_ 1)⟩
  rw [div_le_div_iff₀ dp (by positivity)];nlinarith
