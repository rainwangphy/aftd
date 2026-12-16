import AFTD.Prelude
import AFTD.Kb.Physics.CradleResonantPhaseTrichotomy
import AFTD.Kb.Physics.CradleCarrierBranch
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.Physics.CradleHarmonicParityLift

/-!
# cradle_resonant_carrier_selection

Topic: classical_mechanics   Node: 5877c496aadd

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Choose the parity lift before the scale. At each scale the trichotomy controls the sign of the derivative relative to the negative boundary. Use the positive lower and upper slope increments for the whole prefix and the mean value theorem in the small case. The other boundary follows from separation of the irrational rotation.

Let n≥1, 0≤i≤n, q an integer at least ten and aⱼ in [1/4,1] for j<n. Put Pₕ(x)=∑_{j<h} 2 arcsin(aⱼx), Dₕ=Pₕ′, S=Dₙ(0), A=q+√2. For (q+4)2ᴸ≤S² there are cutoffs k(l) with sum of 2⁻ᵏ over 0≤l≤L at most 1024000 and endpoint distances at least 1024k, and integer lifts j(m). For positive k, J²=2ˡ with J positive and 0<|m|≤M=2^(4k), put X=J/S, K=j(m), V=Pᵢ+mASx−KPₙ, κ=V′(0)/S, E=|2Dᵢ(0)/S+mA−K|+|K|X². The lift has the parity of m and MX≤1/2. Either |κ+1|≤1 and |V+Pᵢ|≤M⁻⁴⁰ on [0,MX], or JE≥M⁶⁴ and one branch holds on [X/M,MX] with margin U=SE/(64M⁴). On the direct branch |κ|≤1 and |V′|+U≤Dᵢ. On the reflected branch |κ+1|≤1 and |V′+Dₙ|+U≤Dₙ−Dᵢ.
-/

open Finset
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000
namespace CradleSelection

theorem limits {M J S K q : ℝ} (pm : 16 ≤ M) (pj : 0 < J) (ps : 0 < S)
    (pq : 10 ≤ q) (sk : |K| ≤ M*(q+4))
    (top : (q+4)*J^2*M^256 ≤ S^2) :
    M*(J/S) ≤ 1/2 ∧ |K| *(J/S)^2*(M^64)^2 ≤ 1 := by
  have m1 : 1 ≤ M := by linarith
  have m0 : 0 < M := by linarith
  have h : 4*M^2 ≤ (q+4)*M^256 := mul_le_mul (by linarith)
    (pow_le_pow_right₀ m1 (by decide)) (by positivity) (by linarith)
  constructor
  · rw [← mul_div_assoc,div_le_div_iff₀ ps (by norm_num)]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [top,mul_le_mul_of_nonneg_right h (sq_nonneg J)]
  · rw [div_pow,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    apply le_trans _ top
    have hh : M*(M^64)^2 ≤ M^256 := by
      rw [← pow_mul,← pow_succ']
      exact pow_le_pow_right₀ m1 (by decide)
    linarith only [mul_le_mul_of_nonneg_right sk (show 0 ≤ J^2*(M^64)^2 by positivity),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (q+4)*J^2 by positivity)]

theorem bounds {M X x K t : ℝ} (pm : 16 ≤ M) (px : 0 ≤ x)
    (sx : x ≤ M*X) (lo : x^2/32 ≤ t) (up : t ≤ 2*x^2) :
    |K| *t ≤ M^4*(|K| *X^2) ∧ (X/M ≤ x → |K| *X^2/M^4 ≤ |K| *t) := by
  have m0 : 0 < M := by linarith
  have h : 32 ≤ M^2 := by nlinarith
  have h2 : 32*M^2 ≤ M^4 := by linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg M)]
  constructor
  · have x2 : x^2 ≤ (M*X)^2 := by gcongr
    have ht : t ≤ M^4*X^2 := by
      linarith only [up,x2,mul_le_mul_of_nonneg_right
        (show 2*M^2 ≤ M^4 by linarith) (sq_nonneg X)]
    linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg K)]
  · intro hx
    rw [div_le_iff₀ m0] at hx
    have x0 : 0 ≤ X := nonneg_of_mul_nonneg_right (px.trans sx) m0
    have xx : X^2 ≤ (x*M)^2 := by gcongr
    have ht : X^2 ≤ t*M^4 := by
      linarith only [xx,mul_le_mul_of_nonneg_right h2 (sq_nonneg x),
        mul_le_mul_of_nonneg_right lo (show 0 ≤ M^4 by positivity)]
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg K)]

theorem increment {a : ℕ → ℝ} {n : ℕ} (ha : ∀ j < n, 1/4 ≤ a j ∧ a j ≤ 1)
    {i : ℕ} (hi : i ≤ n) {x : ℝ} (px : 0 ≤ x) (sx : x ≤ 1/2) :
    CradleSlope.slope a i x - CradleSlope.slope a i 0 ≤
      CradleSlope.slope a n x - CradleSlope.slope a n 0 := by
  rw [CradleSlope.zero,CradleSlope.zero]
  unfold CradleSlope.slope
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum_of_subset_of_nonneg (range_mono hi)
  intro j hj _
  obtain ⟨p,s⟩ := ha j (mem_range.mp hj)
  have e := (CradleSlope.excess p s px sx).1
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2*a j)
    (show 0 ≤ CradleSlope.factor (a j) x - 1 by nlinarith)]

end CradleSelection
open CradleSelection CradleSlope

theorem cradle_resonant_carrier_selection {n : ℕ} (pn : 1 ≤ n) (a : ℕ → ℝ)
    (ha : ∀ j < n, 1/4 ≤ a j ∧ a j ≤ 1) (i : ℕ) (hi : i ≤ n)
    (q : ℤ) (pq : 10 ≤ q) (L : ℕ)
    (top : ((q:ℝ)+4)*2^L ≤ (∑ j ∈ Finset.range n, 2*a j)^2) :
    let P := fun (h : ℕ) (x : ℝ) => ∑ j ∈ Finset.range h, 2*Real.arcsin (a j*x)
    let D := fun (h : ℕ) (x : ℝ) => ∑ j ∈ Finset.range h, 2*a j*(1/Real.sqrt (1-(a j*x)^2))
    let S := D n 0
    let A := (q:ℝ)+Real.sqrt 2
    ∃ (k : ℕ → ℕ) (j : ℤ → ℤ),
      (∑ l ∈ Finset.range (L+1), (1:ℝ)/2^(k l)) ≤ 1024000 ∧
      ∀ l ≤ L, 1024*k l ≤ l ∧ 1024*k l ≤ L-l ∧
      ∀ J : ℝ, 0 < J → J^2 = 2^l → 0 < k l →
      ∀ m : ℤ, m ≠ 0 → |m| ≤ (2:ℤ)^(4*k l) →
        let M := (2:ℝ)^(4*k l)
        let X := J/S
        let K := (j m:ℝ)
        let E := |2*D i 0/S+((m:ℝ)*A-K)| + |K| *X^2
        let κ := D i 0/S + (m:ℝ)*A - K
        let W := fun x => D i x + (m:ℝ)*A*S - K*D n x
        let V := fun x => P i x + (m:ℝ)*A*S*x - K*P n x
        Even (j m-m) ∧ M*X ≤ 1/2 ∧
        ((|κ+1| ≤ 1 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ M*X → |V x+P i x| ≤ 1/M^40) ∨
          (M^64 ≤ J*E ∧
            ((|κ| ≤ 1 ∧ ∀ x : ℝ, X/M ≤ x → x ≤ M*X → |W x|+S*E/(64*M^4) ≤ D i x) ∨
             (|κ+1| ≤ 1 ∧ ∀ x : ℝ, X/M ≤ x → x ≤ M*X → |W x+D n x|+S*E/(64*M^4) ≤ D n x-D i x)))) := by
  intro P D S A
  have slopes := cradle_arcsine_slope_control a ha
  have dn := slopes n le_rfl
  have di := slopes i hi
  have ps : 0 < S := lt_of_lt_of_le (by positivity : (0:ℝ) < n/2) dn.1
  have eq : S = ∑ j ∈ range n, 2*a j := zero a n
  rw [← eq] at top
  have pi : 0 ≤ D i 0 := (by positivity : (0:ℝ) ≤ i/2).trans di.1
  have si : D i 0 ≤ S := by
    rw [eq]
    change slope a i 0 ≤ _
    rw [zero]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hi)
      fun j hj _ => by linarith [(ha j (mem_range.mp hj)).1]
  let τ := D i 0/S
  have pt : 0 ≤ τ := div_nonneg pi ps.le
  have st : τ ≤ 1 := (div_le_one ps).mpr si
  have lifts (m : ℤ) : ∃ j : ℤ, m ≠ 0 → Even (j-m) ∧
      let d := (j:ℝ)-(m:ℝ)*A
      1/(20*|(m:ℝ)|) ≤ d ∧ d ≤ 2-1/(20*|(m:ℝ)|) := by
    by_cases h : m = 0
    · exact ⟨0,fun hn => (hn h).elim⟩
    obtain ⟨j,hj⟩ := cradle_harmonic_parity_lift q m h
    exact ⟨j,fun _ => hj⟩
  choose j hj using lifts
  obtain ⟨k,hs,hh⟩ := cradle_resonant_phase_trichotomy L (2*τ)
    (fun m => j m - m*q) (fun m => (j m:ℝ)/S^2)
  refine ⟨k,j,hs,?_⟩
  intro l hl
  obtain ⟨le,ue,hk⟩ := hh l hl
  refine ⟨le,ue,?_⟩
  intro J pj ej pk m mz sm M X K E κ W V
  let d := K-(m:ℝ)*A
  let C := |K| *X^2
  let H := M^4
  let Q := M^64
  obtain ⟨ev,pd,sd⟩ := hj m mz
  have pm : 16 ≤ M := by
    unfold M
    exact (show (16:ℝ) ≤ 2^4 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have m1 : 1 ≤ M := by linarith
  have m0 : 0 < M := by linarith
  have h1 : 1 ≤ H := one_le_pow₀ m1
  have h0 : 0 < H := by linarith
  have q0 : 0 < Q := by unfold Q; positivity
  have pb : 0 ≤ C := by unfold C; positivity
  have pX : 0 < X := div_pos pj ps
  have pma : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs mz
  have sma : |(m:ℝ)| ≤ M := by unfold M; exact_mod_cast sm
  have md : 20*|(m:ℝ)| ≤ H := by
    have t : 20 ≤ M^3 := (show (20:ℝ) ≤ 16^3 by norm_num).trans (by gcongr)
    unfold H
    linarith only [mul_le_mul_of_nonneg_right t m0.le,sma]
  have inv := one_div_le_one_div_of_le (by positivity) md
  have pd' : 1/H ≤ d := inv.trans pd
  have sd' : d ≤ 2-1/H := sd.trans (by linarith)
  have dp : 0 ≤ d := (by positivity : (0:ℝ) ≤ 1/H).trans pd'
  have ds : d ≤ 2 := by linarith [show (0:ℝ) ≤ 1/H by positivity]
  have pq' : 10 ≤ (q:ℝ) := by exact_mod_cast pq
  have pa : 10 ≤ A := by unfold A; linarith [Real.sqrt_nonneg 2]
  have sa : A ≤ q+2 := by
    unfold A; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have eK : K = (m:ℝ)*A+d := by unfold d; ring
  have lp : 4 ≤ |K| := by
    have e : |(m:ℝ)*A| ≤ |K| + |d| := by
      simpa only [sub_eq_add_neg,abs_neg,show K + -d = (m:ℝ)*A by linarith] using
        (abs_add_le K (-d))
    rw [abs_mul, abs_of_nonneg (show 0 ≤ A by linarith), abs_of_nonneg dp] at e
    linarith only [e,ds,pa,le_mul_of_one_le_left (show 0 ≤ A by linarith) pma]
  have sp : |K| ≤ M*((q:ℝ)+4) := by
    rw [eK]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg dp, abs_of_nonneg (show 0 ≤ A by linarith)]
    linarith only [ds,m1,mul_le_mul sma sa (show 0 ≤ A by linarith) m0.le]
  have top' : ((q:ℝ)+4)*J^2*M^256 ≤ S^2 := by
    unfold M
    rw [ej,← pow_mul,mul_assoc,← pow_add]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
        (show l+4*k l*256 ≤ L by omega)) (by linarith : 0 ≤ (q:ℝ)+4)).trans top
  obtain ⟨sx,cs⟩ := limits pm pj ps pq' sp top'
  refine ⟨ev,sx,?_⟩
  change C*Q^2 ≤ 1 at cs
  have qm : 100*H^2 ≤ Q := by
    have z : 100 ≤ M^2 := by nlinarith
    unfold H Q
    apply (mul_le_mul_of_nonneg_right z (sq_nonneg _)).trans
    rw [← pow_mul M 4 2,← pow_add]
    exact pow_le_pow_right₀ m1 (by decide)
  have cq : Q*C ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (show Q ≤ Q^2 by nlinarith [one_le_pow₀ (n:=2) h1]) pb).trans cs
  have qa : (2:ℝ)^(256*k l)=Q := by
    unfold Q M
    rw [←pow_mul,show 256*k l=4*k l*64 by omega]
  have small : |(j m:ℝ)/S^2| *J^2*(2^(256*k l))^2 ≤ 1 := by
    rw [qa,abs_div,abs_of_nonneg (sq_nonneg S)]
    unfold C X K at cs
    rwa [div_pow,←mul_div_assoc,←div_mul_eq_mul_div] at cs
  have tri := (hk J pj ej).2 pk m mz sm small
  dsimp only at tri
  rw [qa,show 2*τ+(m:ℝ)*Real.sqrt 2-((j m-m*q:ℤ):ℝ)=2*τ-d by
    push_cast; unfold d A K; ring,
    show |(j m:ℝ)/S^2| *J^3=C*J by
      unfold C X K; rw [abs_div,abs_of_nonneg (sq_nonneg S)]; ring] at tri
  have br := cradle_carrier_branch pt st h1 qm pj pd' sd' lp pb cq tri
  have evE : E = |2*τ-d|+C := by
    unfold E τ d C
    rw [mul_div_assoc]
    ring_nf
  let t := fun x => (D n x-S)/S
  let p := fun x => (D i x-D i 0)/S
  have arg (x : ℝ) (px : 0 ≤ x) (ux : x ≤ M*X) :
      0 ≤ p x ∧ p x ≤ t x ∧ |K| *t x ≤ H*C ∧ (X/M ≤ x → C/H ≤ |K| *t x) := by
    have sx' : x ≤ 1/2 := ux.trans sx
    have e := (dn.2.2 x px sx').2
    have el : x^2/32 ≤ t x := (le_div_iff₀ ps).mpr (by rw [mul_comm]; exact e.1)
    have eu : t x ≤ 2*x^2 := (div_le_iff₀ ps).mpr (by rw [mul_comm]; exact e.2.1)
    have ex := (di.2.2 x px sx').2.1
    exact ⟨div_nonneg ((mul_nonneg pi (by positivity)).trans ex) ps.le,
      div_le_div_of_nonneg_right (increment ha hi px sx') ps.le,bounds pm px ux el eu⟩
  have em (x : ℝ) : S*(τ+p x) = D i x := by unfold τ p; field_simp; ring
  have et (x : ℝ) : S*(1+t x) = D n x := by unfold t; field_simp; ring
  have ew (x : ℝ) : S*(τ+p x-d-K*t x) = W x := by
    unfold W d
    linear_combination em x - K * et x
  have kappa : κ = τ-d := by unfold κ τ d;ring
  have im1 : 1 ≤ J := by
    have h : Q^2 ≤ J := by rw [←qa]; exact (hk J pj ej).1
    exact le_trans (one_le_pow₀ (show 1 ≤ Q by nlinarith)) h
  have slack : 2*(H*C) ≤ 1/H := by
    rw [le_div_iff₀ h0]
    linarith only [cq,mul_le_mul_of_nonneg_right qm pb,mul_nonneg (sq_nonneg H) pb]
  have lower (h : d-2*τ ≤ 1/H) : |κ| ≤ 1 := by
    rw [kappa,abs_le]
    constructor <;> linarith only [h,sd',dp,st]
  have upper (h : 2*τ-d ≤ 1/H) : |κ+1| ≤ 1 := by
    rw [kappa,abs_le]
    constructor <;> linarith only [h,pd',ds,pt]
  dsimp only at br
  rw [evE]
  rcases br with near|⟨margin,side⟩
  · left
    refine ⟨upper ?_,?_⟩
    · have e := near 0 0 le_rfl le_rfl (by rw [mul_zero]; positivity)
      rw [mul_zero,add_zero,sub_zero] at e
      have h : 1+2*H ≤ (Q*J)*(1/H) := by
        rw [← mul_div_assoc,mul_one,le_div_iff₀ h0]
        nlinarith [le_mul_of_one_le_right q0.le im1]
      exact (le_abs_self _).trans (le_of_mul_le_mul_left (e.trans h) (mul_pos q0 pj))
    intro x px ux
    let f := fun x => V x + P i x
    let g := fun x => W x + D i x
    have dg (y : ℝ) (hy : y ∈ Set.Icc 0 x) : HasDerivAt f (g y) y := by
      have sy : y ≤ 1/2 := hy.2.trans (ux.trans sx)
      have ei : HasDerivAt (P i) (D i y) y := (di.2.2 y hy.1 sy).1
      have en : HasDerivAt (P n) (D n y) y := (dn.2.2 y hy.1 sy).1
      have dy := (((ei.add ((hasDerivAt_id' y).const_mul ((m:ℝ)*A*S))).sub
        (en.const_mul K)).add ei)
      simp only [mul_one] at dy
      exact dy
    have fz : f 0 = 0 := by simp [f,V,P]
    change |f x| ≤ _
    rcases px.eq_or_lt with e|hx
    · rw [← e,fz,abs_zero]; positivity
    obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope f g hx
      (fun z hz => (dg z hz).continuousAt.continuousWithinAt)
      (fun z hz => dg z ⟨hz.1.le,hz.2.le⟩)
    rw [fz,sub_zero,sub_zero,eq_div_iff hx.ne'] at ey
    rw [← ey,abs_mul,abs_of_pos hx]
    obtain ⟨py,ty,uy,_⟩ := arg y hy.1.le (hy.2.le.trans ux)
    have n1 := near _ _ py ty uy
    have ge : g y = S*(2*(τ+p y)-d-K*t y) := by
      unfold g; rw [← ew y, ← em y]; ring
    rw [ge,abs_mul,abs_of_pos ps]
    let Z := |2*(τ+p y)-d-K*t y|
    have uu : S*x ≤ M*J := by unfold X at ux; field_simp at ux; linarith
    have z : Q*(S*Z*x) ≤ M*(1+2*H) := by
      change Q*J*Z ≤ _ at n1
      linarith only [mul_le_mul_of_nonneg_left n1 m0.le,
        mul_le_mul_of_nonneg_right uu (show 0 ≤ Q*Z by unfold Z; positivity)]
    apply le_of_mul_le_mul_left (z.trans _) q0
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    unfold Q H
    have hh : M*(1+2*M^4)*M^40 ≤ M^46 := by
      have : 1+2*M^4 ≤ M^5 := by
        linarith only [mul_le_mul_of_nonneg_right pm (show 0 ≤ M^4 by positivity),
          one_le_pow₀ (n:=4) m1]
      linarith only [mul_le_mul_of_nonneg_left this (show 0 ≤ M^41 by positivity)]
    exact hh.trans (pow_le_pow_right₀ m1 (by decide))
  · right
    refine ⟨?_,?_⟩
    · change Q ≤ _
      rw [show 64*H*J*((|2*τ-d|+C)/(64*H))=J*(|2*τ-d|+C) by field_simp] at margin
      exact margin
    have xx : X/M ≤ X := div_le_self pX.le m1
    have xu : X ≤ M*X := le_mul_of_one_le_left pX.le m1
    obtain ⟨px,tx,up,lo⟩ := arg X pX.le xu
    have tt : 4*t X ≤ H*C := by
      linarith only [up,mul_le_mul_of_nonneg_right lp (px.trans tx)]
    have kt : |K*t X| ≤ H*C := by rwa [abs_mul,abs_of_nonneg (px.trans tx)]
    have mu : 0 ≤ (|2*τ-d|+C)/(64*H) := by positivity
    rcases side with hd|hr
    · left
      refine ⟨lower ?_,?_⟩
      · have h := (abs_le.mp (le_sub_iff_add_le.mpr (hd (p X) (t X) px tx (lo xx) up))).1
        linarith only [h,slack,mu,tx,tt,(abs_le.mp kt).1,mul_nonneg h0.le pb]
      intro x lx ux
      obtain ⟨py,ty,uy,ly⟩ := arg x (le_trans (by positivity) lx) ux
      have h := mul_le_mul_of_nonneg_left (hd _ _ py ty (ly lx) uy) ps.le
      rw [mul_add,← abs_of_pos ps,← abs_mul,abs_of_pos ps,ew,em] at h
      rw [mul_div_assoc]
      exact h
    · right
      refine ⟨upper ?_,?_⟩
      · have h := (abs_le.mp (le_sub_iff_add_le.mpr (hr (p X) (t X) px tx (lo xx) up))).2
        linarith only [h,slack,mu,px,(abs_le.mp kt).2,mul_nonneg h0.le pb]
      intro x lx ux
      obtain ⟨py,ty,uy,ly⟩ := arg x (le_trans (by positivity) lx) ux
      have h := mul_le_mul_of_nonneg_left (hr _ _ py ty (ly lx) uy) ps.le
      rw [mul_add,← abs_of_pos ps,← abs_mul,abs_of_pos ps,mul_add,ew,et,mul_sub,et,em] at h
      rw [mul_div_assoc]
      exact h
