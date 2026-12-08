import AFTD.Prelude
import AFTD.Kb.Tcs.IsOnlineStoppingRule
import AFTD.Kb.Tcs.ProphetOnlineExpectedValue
import AFTD.Kb.Tcs.ProphetOfflineExpectedValue
import AFTD.Kb.Tcs.FinsetSupZero
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.OnlineStoppingValue
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Wt

/-!
# pairwise_independent_prophet_ratio_at_most_525_over_1109

Topic: online_algorithms   Node: 87ea520bdbbe

Provenance: formalization of a published result. Source: arXiv:2612.01408 (Price of ignorance in pairwise-independent prophet inequalities), Theorem 4.1. The Lean spells out 'no online algorithm is better than 525/1109-competitive' as: for every ε > 0 an instance with seven pairwise-independent nonnegative integrable values and positive prophet value on which every online stopping rule earns at most (525/1109 + ε) times the prophet (the paper's instance with k = 5 attains the ratio only in the limit q → 0, so no single instance has ratio exactly 525/1109). Stopping rules are deterministic; a randomized algorithm is a mixture of deterministic rules, so its expected reward obeys the same bound.

For every real ε > 0 there exist a type Ω (in Type) with a measurable space structure, a measure P on Ω and a family V : Fin 7 → Ω → ℝ of seven real random variables such that all of the following hold: P is a probability measure; every V i is measurable; V i ω ≥ 0 for all i and ω; every V i is integrable with respect to P; for all indices i ≠ j the functions V i and V j are independent under P (ProbabilityTheory.IndepFun (V i) (V j) P), i.e. V is pairwise independent; the prophet's expected value prophetOfflineExpectedValue P V (the P-expectation of the maximum of the seven values) is strictly positive; and for every stopping rule τ : (Fin 7 → ℝ) → Option (Fin 7) that is online (IsOnlineStoppingRule τ: whether τ stops at step i depends only on the values up to step i), the expected reward prophetOnlineExpectedValue P V τ is at most (525/1109 + ε) times prophetOfflineExpectedValue P V. In words: no online stopping rule is better than 525/1109-competitive against the prophet on pairwise-independent sequences, already for seven variables.
-/

namespace In1616
open MeasureTheory ProbabilityTheory

def mm (i : Fin 7) (ω : Fin 12) : Bool :=
  decide (i.val = 0) || (decide (i.val = 6) && decide (7 ≤ ω.val)) ||
    (decide (1 ≤ i.val) && decide (i.val ≤ 5) &&
      (decide (ω.val = 1) || decide (ω.val = i.val + 1) || decide (ω.val = i.val + 6)))
def wA (ω : Fin 12) : ℤ := if ω.val = 0 then 4 else if ω.val = 1 then 1 else if ω.val < 7 then 4 else 0
def wB (ω : Fin 12) : ℤ := if ω.val < 2 then 0 else if ω.val < 7 then -1 else 1
def vU (i : Fin 7) : ℤ := if i.val = 0 then 21 else if i.val = 6 then 0 else 25
def vT (i : Fin 7) : ℤ := if i.val = 6 then 20 else 0
def pick (ω : Fin 12) : Fin 7 :=
  if ω.val = 0 then 0 else if ω.val = 1 then 1 else if h : ω.val < 7 then ⟨ω.val - 1, by omega⟩ else 6
def andB (p p' : Fin 12 → Bool) : Fin 12 → Bool := fun ω => p ω && p' ω
def allB : Fin 12 → Bool := fun _ => true
def al (p : Fin 12 → Bool) : ℤ := ∑ ω, if p ω = true then wA ω else 0
def be (p : Fin 12 → Bool) : ℤ := ∑ ω, if p ω = true then wB ω else 0
noncomputable def wt (q : ℝ) (ω : Fin 12) : ℝ := (wA ω : ℝ) / 25 + q * ((wB ω : ℝ) / 5)
noncomputable def vl (q : ℝ) (i : Fin 7) : ℝ := (vU i : ℝ) / 21 + (vT i : ℝ) / 21 / q
noncomputable def VV (q : ℝ) (i : Fin 7) (ω : Fin 12) : ℝ := if mm i ω = true then vl q i else 0

lemma wAB : ∀ ω : Fin 12, (wA ω = 4 ∧ wB ω = 0) ∨ (wA ω = 1 ∧ wB ω = 0) ∨ (wA ω = 4 ∧ wB ω = -1) ∨
    (wA ω = 0 ∧ wB ω = 1) := by decide

lemma vUT : ∀ i : Fin 7, (vU i = 21 ∧ vT i = 0) ∨ (vU i = 25 ∧ vT i = 0) ∨ (vU i = 0 ∧ vT i = 20) := by
  decide

lemma indep_int : ∀ i j : Fin 7, i ≠ j →
    25 * al (andB (mm i) (mm j)) = al (mm i) * al (mm j) ∧
    25 * be (andB (mm i) (mm j)) = al (mm i) * be (mm j) + be (mm i) * al (mm j) ∧
    be (mm i) * be (mm j) = 0 := by decide +kernel

lemma total_int : al allB = 25 ∧ be allB = 0 := by decide +kernel

lemma wt_nonneg (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 1 / 2) (ω : Fin 12) : 0 ≤ wt q ω := by
  rcases wAB ω with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [wt, h1, h2] <;> push_cast <;> linarith

lemma vl_nonneg (q : ℝ) (hq : 0 < q) (i : Fin 7) : 0 ≤ vl q i := by
  rcases vUT i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [vl, h1, h2] <;> push_cast <;> positivity

lemma sumW (q : ℝ) (p : Fin 12 → Bool) :
    (∑ ω, if p ω = true then wt q ω else 0) = (al p : ℝ) / 25 + q * ((be p : ℝ) / 5) := by
  unfold al be
  push_cast
  rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : p ω = true <;> simp [h, wt]

lemma sum_wt (q : ℝ) : ∑ ω, wt q ω = 1 := by
  have h := sumW q allB
  simp only [allB, if_true] at h
  rw [h, total_int.1, total_int.2]; norm_num

lemma sum_ofReal (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 1 / 2) : ∑ ω, ENNReal.ofReal (wt q ω) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => wt_nonneg q hq hq2 ω), sum_wt, ENNReal.ofReal_one]

noncomputable def mkP (q : ℝ) (h1 : ∑ ω, ENNReal.ofReal (wt q ω) = 1) : Measure (Fin 12) :=
  (PMF.ofFintype (fun ω => ENNReal.ofReal (wt q ω)) h1).toMeasure

lemma integral_mkP (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 1 / 2) (h1 : ∑ ω, ENNReal.ofReal (wt q ω) = 1)
    (f : Fin 12 → ℝ) : ∫ ω, f ω ∂(mkP q h1) = ∑ ω, wt q ω * f ω := by
  unfold mkP
  rw [PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (wt_nonneg q hq hq2 ω), smul_eq_mul]

lemma measure_mkP (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 1 / 2) (h1 : ∑ ω, ENNReal.ofReal (wt q ω) = 1)
    (p : Fin 12 → Bool) :
    mkP q h1 {ω | p ω = true} = ENNReal.ofReal (∑ ω, if p ω = true then wt q ω else 0) := by
  unfold mkP
  rw [PMF.toMeasure_apply_fintype, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : p ω = true <;> simp [Set.indicator, h, PMF.ofFintype_apply]
  · intro ω _
    split_ifs
    · exact wt_nonneg q hq hq2 ω
    · exact le_rfl

lemma indep_VV (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 1 / 2) (h1 : ∑ ω, ENNReal.ofReal (wt q ω) = 1)
    (i j : Fin 7) (hij : i ≠ j) : IndepFun (VV q i) (VV q j) (mkP q h1) := by
  have : IsProbabilityMeasure (mkP q h1) := by unfold mkP; infer_instance
  have hnn : ∀ p : Fin 12 → Bool, 0 ≤ ∑ ω, if p ω = true then wt q ω else 0 := by
    intro p
    refine Finset.sum_nonneg fun ω _ => ?_
    split_ifs
    · exact wt_nonneg q hq hq2 ω
    · exact le_rfl
  have hmeas : mkP q h1 ({ω | mm i ω = true} ∩ {ω | mm j ω = true}) =
      mkP q h1 {ω | mm i ω = true} * mkP q h1 {ω | mm j ω = true} := by
    have hset : ({ω | mm i ω = true} ∩ {ω | mm j ω = true} : Set (Fin 12)) =
        {ω | andB (mm i) (mm j) ω = true} := by
      ext ω; simp [andB]
    rw [hset, measure_mkP q hq hq2 h1 (andB (mm i) (mm j)), measure_mkP q hq hq2 h1 (mm i),
      measure_mkP q hq hq2 h1 (mm j), ← ENNReal.ofReal_mul (hnn _)]
    congr 1
    rw [sumW, sumW, sumW]
    obtain ⟨e1, e2, e3⟩ := indep_int i j hij
    have e1' : (25 : ℝ) * (al (andB (mm i) (mm j)) : ℝ) = (al (mm i) : ℝ) * (al (mm j) : ℝ) := by
      exact_mod_cast e1
    have e2' : (25 : ℝ) * (be (andB (mm i) (mm j)) : ℝ) =
        (al (mm i) : ℝ) * (be (mm j) : ℝ) + (be (mm i) : ℝ) * (al (mm j) : ℝ) := by
      exact_mod_cast e2
    have e3' : (be (mm i) : ℝ) * (be (mm j) : ℝ) = 0 := by exact_mod_cast e3
    linear_combination (1 / 625) * e1' + (q / 125) * e2' - (q ^ 2 / 25) * e3'
  have hI : Indep (MeasurableSpace.generateFrom {({ω | mm i ω = true} : Set (Fin 12))})
      (MeasurableSpace.generateFrom {({ω | mm j ω = true} : Set (Fin 12))}) (mkP q h1) :=
    (indepSet_iff_measure_inter_eq_mul (s := {ω | mm i ω = true}) (t := {ω | mm j ω = true})
      MeasurableSet.of_discrete MeasurableSet.of_discrete (mkP q h1)).2 hmeas
  have hle : ∀ i : Fin 7, MeasurableSpace.comap (VV q i) inferInstance ≤
      MeasurableSpace.generateFrom {({ω | mm i ω = true} : Set (Fin 12))} := by
    intro i
    have hm : @Measurable (Fin 12) ℝ (MeasurableSpace.generateFrom {({ω | mm i ω = true} : Set (Fin 12))}) _
        (fun ω => if mm i ω = true then vl q i else 0) :=
      Measurable.ite (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
        measurable_const measurable_const
    exact measurable_iff_comap_le.1 hm
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hI (hle j)) (hle i)

lemma osv_eq {τ : (Fin 7 → ℝ) → Option (Fin 7)} {x : Fin 7 → ℝ} {j : Fin 7} (h : τ x = some j) :
    onlineStoppingValue τ x = x j := by
  unfold onlineStoppingValue; rw [h]

lemma osv_le {τ : (Fin 7 → ℝ) → Option (Fin 7)} {x : Fin 7 → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, τ x = some j → x j ≤ b) : onlineStoppingValue τ x ≤ b := by
  unfold onlineStoppingValue
  cases hx : τ x with
  | none => exact hb
  | some j => exact h j hx

lemma group_bound (q : ℝ) (hq : 0 < q) (τ : (Fin 7 → ℝ) → Option (Fin 7))
    (hτ : IsOnlineStoppingRule τ)
    (h0 : ∀ ω, τ (fun i => VV q i ω) ≠ some 0)
    (k : Fin 7) (ωz ωx ωy : Fin 12) (p0 p p' : ℝ)
    (hk : k.val ≠ 0 ∧ k.val ≠ 6)
    (hD : (∀ j, j ≤ k → mm j ωz = mm j ωx) ∧ (∀ j, j ≤ k → mm j ωx = mm j ωy) ∧ mm k ωx = true ∧
      (∀ j : Fin 7, j ≠ 0 → j ≠ k → mm j ωz = false ∨ j.val ≠ 6) ∧
      (∀ j : Fin 7, j ≠ 0 → j ≠ k → mm j ωx = false) ∧
      (∀ j : Fin 7, j ≠ 0 → j ≠ k → mm j ωy = false ∨ j.val = 6))
    (hp0 : 0 ≤ p0) (hp : 0 ≤ p) (hp' : 0 ≤ p')
    (hbal : p0 * (25 / 21) + p' * ((20 / 21) / q) ≤ (p0 + p + p') * (25 / 21)) :
    p0 * onlineStoppingValue τ (fun i => VV q i ωz) + p * onlineStoppingValue τ (fun i => VV q i ωx)
      + p' * onlineStoppingValue τ (fun i => VV q i ωy) ≤ (p0 + p + p') * (25 / 21) := by
  obtain ⟨hzx, hxy, hkx, hz, hx, hy⟩ := hD
  have hvk : vl q k = 25 / 21 := by simp [vl, vU, vT, hk.1, hk.2]
  have hv6 : ∀ j : Fin 7, j.val = 6 → vl q j = (20 / 21) / q := by
    intro j hj; simp [vl, vU, vT, hj]
  have hvo : ∀ j : Fin 7, j ≠ 0 → j.val ≠ 6 → vl q j = 25 / 21 := by
    intro j hj0 hj6
    have h' : j.val ≠ 0 := fun e => hj0 (Fin.ext e)
    simp [vl, vU, vT, h', hj6]
  have hM : (0 : ℝ) ≤ (20 / 21) / q := by positivity
  have ezx : ∀ j, j ≤ k → VV q j ωz = VV q j ωx := fun j hj => by simp only [VV, hzx j hj]
  have exy : ∀ j, j ≤ k → VV q j ωx = VV q j ωy := fun j hj => by simp only [VV, hxy j hj]
  have hxk : VV q k ωx = 25 / 21 := by simp [VV, hkx, hvk]
  by_cases hs : τ (fun i => VV q i ωx) = some k
  · have hsz : τ (fun i => VV q i ωz) = some k :=
      (hτ (fun i => VV q i ωz) (fun i => VV q i ωx) k ezx).2 hs
    have hsy : τ (fun i => VV q i ωy) = some k :=
      (hτ (fun i => VV q i ωx) (fun i => VV q i ωy) k exy).1 hs
    have rx : onlineStoppingValue τ (fun i => VV q i ωx) = 25 / 21 := by
      rw [osv_eq hs]; exact hxk
    have rz : onlineStoppingValue τ (fun i => VV q i ωz) = 25 / 21 := by
      rw [osv_eq hsz]; show VV q k ωz = 25 / 21; rw [ezx k le_rfl]; exact hxk
    have ry : onlineStoppingValue τ (fun i => VV q i ωy) = 25 / 21 := by
      rw [osv_eq hsy]; show VV q k ωy = 25 / 21; rw [← exy k le_rfl]; exact hxk
    rw [rx, ry, rz]; linarith
  · have hsz : τ (fun i => VV q i ωz) ≠ some k := fun e =>
      hs ((hτ (fun i => VV q i ωz) (fun i => VV q i ωx) k ezx).1 e)
    have hsy : τ (fun i => VV q i ωy) ≠ some k := fun e =>
      hs ((hτ (fun i => VV q i ωx) (fun i => VV q i ωy) k exy).2 e)
    have bz : onlineStoppingValue τ (fun i => VV q i ωz) ≤ 25 / 21 := by
      refine osv_le (by norm_num) fun j hj => ?_
      have hj0 : j ≠ 0 := by rintro rfl; exact h0 ωz hj
      have hjk : j ≠ k := by rintro rfl; exact hsz hj
      show VV q j ωz ≤ 25 / 21
      rcases hz j hj0 hjk with h | h
      · have e : VV q j ωz = 0 := by simp [VV, h]
        rw [e]; norm_num
      · unfold VV; split_ifs
        · rw [hvo j hj0 h]
        · norm_num
    have bx : onlineStoppingValue τ (fun i => VV q i ωx) ≤ 0 := by
      refine osv_le le_rfl fun j hj => ?_
      have hj0 : j ≠ 0 := by rintro rfl; exact h0 ωx hj
      have hjk : j ≠ k := by rintro rfl; exact hs hj
      show VV q j ωx ≤ 0
      simp [VV, hx j hj0 hjk]
    have by' : onlineStoppingValue τ (fun i => VV q i ωy) ≤ (20 / 21) / q := by
      refine osv_le hM fun j hj => ?_
      have hj0 : j ≠ 0 := by rintro rfl; exact h0 ωy hj
      have hjk : j ≠ k := by rintro rfl; exact hsy hj
      show VV q j ωy ≤ (20 / 21) / q
      rcases hy j hj0 hjk with h | h
      · have e : VV q j ωy = 0 := by simp [VV, h]
        rw [e]; exact hM
      · unfold VV; split_ifs
        · rw [hv6 j h]
        · exact hM
    have t1 := mul_le_mul_of_nonneg_left bz hp0
    have t2 := mul_le_mul_of_nonneg_left bx hp
    have t3 := mul_le_mul_of_nonneg_left by' hp'
    rw [mul_zero] at t2
    linarith

lemma sum12 (f : Fin 12 → ℝ) :
    ∑ ω, f ω = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_eight]
  rfl

lemma wt_val (q : ℝ) (ω : Fin 12) (a b : ℤ) (ha : wA ω = a) (hb : wB ω = b) :
    wt q ω = (a : ℝ) / 25 + q * ((b : ℝ) / 5) := by
  rw [wt, ha, hb]

lemma online_le_one (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 1 / 2) (τ : (Fin 7 → ℝ) → Option (Fin 7))
    (hτ : IsOnlineStoppingRule τ) :
    ∑ ω, wt q ω * onlineStoppingValue τ (fun i => VV q i ω) ≤ 1 := by
  have hm0 : ∀ ω : Fin 12, mm 0 ω = true := by decide
  have hV0 : ∀ ω, VV q 0 ω = 1 := by
    intro ω
    simp [VV, hm0 ω, vl, vU, vT]
  have hpre : ∀ ω (j : Fin 7), j ≤ 0 → VV q j 0 = VV q j ω := by
    intro ω j hj
    have hj' : j = 0 := le_antisymm hj (Fin.zero_le j)
    subst hj'
    rw [hV0, hV0]
  by_cases hs : τ (fun i => VV q i 0) = some 0
  · have hall : ∀ ω, onlineStoppingValue τ (fun i => VV q i ω) = 1 := by
      intro ω
      have h' : τ (fun i => VV q i ω) = some 0 :=
        (hτ (fun i => VV q i 0) (fun i => VV q i ω) 0 (hpre ω)).1 hs
      rw [osv_eq h']; exact hV0 ω
    simp only [hall, mul_one]
    exact le_of_eq (sum_wt q)
  · have h0 : ∀ ω, τ (fun i => VV q i ω) ≠ some 0 := fun ω e =>
      hs ((hτ (fun i => VV q i 0) (fun i => VV q i ω) 0 (hpre ω)).2 e)
    have hc : q / 5 * ((20 / 21) / q) = 4 / 21 := by
      field_simp
      norm_num
    have hm0' : ∀ j : Fin 7, j ≠ 0 → mm j 0 = false := by decide
    have b0 : onlineStoppingValue τ (fun i => VV q i 0) ≤ 0 := by
      refine osv_le le_rfl fun j hj => ?_
      have hj0 : j ≠ 0 := by rintro rfl; exact hs hj
      show VV q j 0 ≤ 0
      simp [VV, hm0' j hj0]
    have hpq : (0 : ℝ) ≤ 4 / 25 - q / 5 := by linarith
    have hpq' : (0 : ℝ) ≤ q / 5 := by positivity
    have g1 := group_bound q hq τ hτ h0 1 1 2 7 (1 / 25) (4 / 25 - q / 5) (q / 5) (by decide)
      (by decide) (by norm_num) hpq hpq' (by rw [hc]; linarith)
    have g2 := group_bound q hq τ hτ h0 2 3 3 8 0 (4 / 25 - q / 5) (q / 5) (by decide)
      (by decide) le_rfl hpq hpq' (by rw [hc]; linarith)
    have g3 := group_bound q hq τ hτ h0 3 4 4 9 0 (4 / 25 - q / 5) (q / 5) (by decide)
      (by decide) le_rfl hpq hpq' (by rw [hc]; linarith)
    have g4 := group_bound q hq τ hτ h0 4 5 5 10 0 (4 / 25 - q / 5) (q / 5) (by decide)
      (by decide) le_rfl hpq hpq' (by rw [hc]; linarith)
    have g5 := group_bound q hq τ hτ h0 5 6 6 11 0 (4 / 25 - q / 5) (q / 5) (by decide)
      (by decide) le_rfl hpq hpq' (by rw [hc]; linarith)
    have w0 : wt q 0 = 4 / 25 := by
      rw [wt_val q 0 4 0 (by decide) (by decide)]; push_cast; ring
    have w1 : wt q 1 = 1 / 25 := by
      rw [wt_val q 1 1 0 (by decide) (by decide)]; push_cast; ring
    have w2 : wt q 2 = 4 / 25 - q / 5 := by
      rw [wt_val q 2 4 (-1) (by decide) (by decide)]; push_cast; ring
    have w3 : wt q 3 = 4 / 25 - q / 5 := by
      rw [wt_val q 3 4 (-1) (by decide) (by decide)]; push_cast; ring
    have w4 : wt q 4 = 4 / 25 - q / 5 := by
      rw [wt_val q 4 4 (-1) (by decide) (by decide)]; push_cast; ring
    have w5 : wt q 5 = 4 / 25 - q / 5 := by
      rw [wt_val q 5 4 (-1) (by decide) (by decide)]; push_cast; ring
    have w6 : wt q 6 = 4 / 25 - q / 5 := by
      rw [wt_val q 6 4 (-1) (by decide) (by decide)]; push_cast; ring
    have w7 : wt q 7 = q / 5 := by
      rw [wt_val q 7 0 1 (by decide) (by decide)]; push_cast; ring
    have w8 : wt q 8 = q / 5 := by
      rw [wt_val q 8 0 1 (by decide) (by decide)]; push_cast; ring
    have w9 : wt q 9 = q / 5 := by
      rw [wt_val q 9 0 1 (by decide) (by decide)]; push_cast; ring
    have w10 : wt q 10 = q / 5 := by
      rw [wt_val q 10 0 1 (by decide) (by decide)]; push_cast; ring
    have w11 : wt q 11 = q / 5 := by
      rw [wt_val q 11 0 1 (by decide) (by decide)]; push_cast; ring
    rw [sum12, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]
    have b0' := mul_le_mul_of_nonneg_left b0 (by norm_num : (0 : ℝ) ≤ 4 / 25)
    rw [mul_zero] at b0'
    linarith

lemma sup_ge (x : Fin 7 → ℝ) (i : Fin 7) : x i ≤ finset_sup_zero Finset.univ x := by
  unfold finset_sup_zero
  rw [dif_pos ⟨i, Finset.mem_univ i⟩]
  exact Finset.le_sup' x (Finset.mem_univ i)

lemma offline_ge (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 1 / 2) :
    1109 / 525 - 25 / 21 * q ≤ ∑ ω, wt q ω * finset_sup_zero Finset.univ (fun i => VV q i ω) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hpick : ∀ ω : Fin 12, mm (pick ω) ω = true := by decide
  have h1 : ∑ ω, wt q ω * vl q (pick ω) = 1109 / 525 - 25 / 21 * q := by
    have s1 : (∑ ω, (wA ω : ℝ) * (vU (pick ω) : ℝ)) = 609 := by
      exact_mod_cast (by decide : ∑ ω, wA ω * vU (pick ω) = 609)
    have s2 : (∑ ω, (wB ω : ℝ) * (vU (pick ω) : ℝ)) = -125 := by
      exact_mod_cast (by decide : ∑ ω, wB ω * vU (pick ω) = -125)
    have s3 : (∑ ω, (wA ω : ℝ) * (vT (pick ω) : ℝ)) = 0 := by
      exact_mod_cast (by decide : ∑ ω, wA ω * vT (pick ω) = 0)
    have s4 : (∑ ω, (wB ω : ℝ) * (vT (pick ω) : ℝ)) = 100 := by
      exact_mod_cast (by decide : ∑ ω, wB ω * vT (pick ω) = 100)
    have e : ∀ ω, wt q ω * vl q (pick ω) =
        (1 / 525) * ((wA ω : ℝ) * (vU (pick ω) : ℝ)) + (q / 105) * ((wB ω : ℝ) * (vU (pick ω) : ℝ))
          + (1 / (525 * q)) * ((wA ω : ℝ) * (vT (pick ω) : ℝ))
          + (1 / 105) * ((wB ω : ℝ) * (vT (pick ω) : ℝ)) := by
      intro ω; unfold wt vl; field_simp; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, s1, s2, s3, s4]
    field_simp; ring
  rw [← h1]
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg q hq hq2 ω)
  have h2 : VV q (pick ω) ω = vl q (pick ω) := by simp [VV, hpick ω]
  rw [← h2]
  exact sup_ge (fun i => VV q i ω) (pick ω)

end In1616

theorem pairwise_independent_prophet_ratio_at_most_525_over_1109 :
    ∀ ε : ℝ, 0 < ε →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω) (V : Fin 7 → Ω → ℝ),
        MeasureTheory.IsProbabilityMeasure P ∧
        (∀ i, Measurable (V i)) ∧
        (∀ i ω, 0 ≤ V i ω) ∧
        (∀ i, MeasureTheory.Integrable (V i) P) ∧
        (∀ i j, i ≠ j → ProbabilityTheory.IndepFun (V i) (V j) P) ∧
        0 < prophetOfflineExpectedValue P V ∧
        ∀ τ : (Fin 7 → ℝ) → Option (Fin 7), IsOnlineStoppingRule τ →
          prophetOnlineExpectedValue P V τ ≤ (525 / 1109 + ε) * prophetOfflineExpectedValue P V := by
  intro ε hε
  have hq : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  have hq2 : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hqe : min ε (1 / 2) ≤ ε := min_le_left _ _
  generalize min ε (1 / 2) = q at hq hq2 hqe
  have h1 := In1616.sum_ofReal q hq hq2
  have : MeasureTheory.IsProbabilityMeasure (In1616.mkP q h1) := by
    unfold In1616.mkP; infer_instance
  have a2 := In1616.offline_ge q hq hq2
  have hL : (0 : ℝ) < 1109 / 525 - 25 / 21 * q := by linarith
  refine ⟨Fin 12, inferInstance, In1616.mkP q h1, In1616.VV q, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact Measurable.of_discrete
  · intro i ω
    unfold In1616.VV
    split_ifs
    · exact In1616.vl_nonneg q hq i
    · exact le_rfl
  · intro i; exact MeasureTheory.Integrable.of_finite
  · intro i j hij; exact In1616.indep_VV q hq hq2 h1 i j hij
  · unfold prophetOfflineExpectedValue
    rw [In1616.integral_mkP q hq hq2 h1]
    linarith
  · intro τ hτ
    unfold prophetOnlineExpectedValue prophetOfflineExpectedValue
    rw [In1616.integral_mkP q hq hq2 h1, In1616.integral_mkP q hq hq2 h1]
    have a1 := In1616.online_le_one q hq hq2 τ hτ
    have hεq := mul_le_mul_of_nonneg_left hq2 hε.le
    have a3 : 1 ≤ (525 / 1109 + ε) * (1109 / 525 - 25 / 21 * q) := by nlinarith
    calc _ ≤ 1 := a1
      _ ≤ (525 / 1109 + ε) * (1109 / 525 - 25 / 21 * q) := a3
      _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by positivity)
