import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaApproximateSupport
import AFTD.Kb.GameTheoryEconomics.MixedMannaLogPerturbation

/-!
# mixed_manna_price_regular

Topic: fair_division   Node: de6754c3ff7f

Provenance: helper lemma. OP-13, arXiv:1807.10684. Part of the weighted allocation argument for mixed_manna_price_alternative.

For every real table on three agents there is a selector F from triples of log weights to complete allocations and parameters D ≥ 1 and 0 < d ≤ 1 satisfying the following. At any point of the cube [0,20D]³, collect for each item all its owners in the closed d-neighborhood in maximum norm. The bipartite graph of possible owners contains no four- or six-cycle. The coordinates at the cube point for any two possible owners of an item differ by at most D. There is a single positive weight vector for which every such owner maximizes the weighted value of its item. At any log triple, if F has an EF1 failure, the source coordinate exceeds the target coordinate by at most D.
-/

set_option maxHeartbeats 2400000
namespace MannaRegular
open MannaMesh
variable {m : ℕ} {v u : Table m} {F : Point → Alloc m} {d D : ℝ} {s : Point}
  {x : Fin m} {i j : I}

noncomputable def score (v u : Table m) (s : Point) (i : I) (x : Fin m) :=
  Real.exp (s i + (u i x - Real.log (v i x))) * v i x

def selector (v u : Table m) (F : Point → Alloc m) :=
  (∀ s x j, score v u s j x ≤ score v u s (F s x) x) ∧
  (∀ s t x, v (F s x) x = 0 → F s x = F t x)

theorem select_exists (v u : Table m) : ∃ F, selector v u F := by
  classical
  let Z := fun x => ∃ i, v i x = 0 ∧ ∀ j, v j x ≤ 0
  have peak (s : Point) (x : Fin m) : ∃ i, ∀ j, score v u s j x ≤ score v u s i x := by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => score v u s j x) Finset.univ_nonempty
    exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩
  let F := fun s x => if hz : Z x then hz.choose else (peak s x).choose
  have hmax (s : Point) (x : Fin m) (j : I) : score v u s j x ≤ score v u s (F s x) x := by
    by_cases hz : Z x
    · simp only [F, dif_pos hz, score, hz.choose_spec.1, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hz.choose_spec.2 j)
    simp only [F, dif_neg hz]
    exact (peak s x).choose_spec j
  refine ⟨F,hmax,?_⟩
  intro s t x hzero
  have hz : Z x := by
    refine ⟨F s x,hzero,fun j => ?_⟩
    by_contra! h
    have hj := hmax s x j
    simp only [score,hzero,mul_zero] at hj
    exact (mul_pos (Real.exp_pos _) h).not_ge hj
  simp only [F,dif_pos hz]

theorem score_pos (h : 0 < v i x) : score v u s i x = Real.exp (s i + u i x) := by
  unfold score
  conv_rhs => rw [show s i + u i x = s i + (u i x - Real.log (v i x)) + Real.log (v i x)
    by ring, Real.exp_add, Real.exp_log h]

theorem score_neg (h : v i x < 0) : score v u s i x = -Real.exp (s i + u i x) := by
  unfold score
  conv_rhs => rw [show s i + u i x = s i + (u i x - Real.log (v i x)) + Real.log (v i x)
    by ring, Real.exp_add, Real.exp_log_of_neg h, mul_neg, neg_neg]

theorem good (H : selector v u F) (hi : F s x = i) (hj : 0 < v j x) :
    0 < v i x ∧ s j + u j x ≤ s i + u i x := by
  have h := H.1 s x j
  rw [hi,score_pos hj] at h
  have pos : 0 < v i x := by
    by_contra! bad
    exact ((Real.exp_pos _).trans_le h).not_ge
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le bad)
  rw [score_pos pos,Real.exp_le_exp] at h
  exact ⟨pos,h⟩

theorem chore (H : selector v u F) (hi : F s x = i) (hj : v i x < 0) (j : I) :
    v j x < 0 ∧ s i + u i x ≤ s j + u j x := by
  have h := H.1 s x j
  rw [hi,score_neg hj] at h
  have neg : v j x < 0 := by
    by_contra! bad
    exact (neg_lt_zero.mpr (Real.exp_pos _)).not_ge
      ((mul_nonneg (Real.exp_pos _).le bad).trans h)
  rw [score_neg neg,neg_le_neg_iff,Real.exp_le_exp] at h
  exact ⟨neg,h⟩

theorem tied (H : selector v u F) (hd : 0 < d) (hi : near F d s x i)
    (hj : near F d s x j) :
    |s i + u i x - (s j + u j x)| ≤ 2*d := by
  by_cases hij : i = j
  · subst j
    rw [sub_self,abs_zero]
    positivity
  obtain ⟨a,ha,ea⟩ := hi
  obtain ⟨b,hb,eb⟩ := hj
  have ai := abs_le.mp (ha i)
  have aj := abs_le.mp (ha j)
  have bi := abs_le.mp (hb i)
  have bj := abs_le.mp (hb j)
  rcases lt_trichotomy (v i x) 0 with h|h|h
  · obtain ⟨neg,h1⟩ := chore H ea h j
    have h2 := (chore H eb neg i).2
    rw [abs_le]
    constructor <;> linarith only [ai.1,ai.2,aj.1,aj.2,bi.1,bi.2,bj.1,bj.2,h1,h2]
  · exact (hij (ea.symm.trans ((H.2 a b x (ea.symm ▸ h)).trans eb))).elim
  · obtain ⟨pos,h2⟩ := good H eb h
    have h1 := (good H ea pos).2
    rw [abs_le]
    constructor <;> linarith only [ai.1,ai.2,aj.1,aj.2,bi.1,bi.2,bj.1,bj.2,h1,h2]

theorem acyclic (H : selector v u F) (hd : 0 < d) {r : ℝ} (hr : 6*d < r)
    (h2 : ∀ i j x y, i ≠ j → x ≠ y → r ≤ |u i x - u j x + (u j y - u i y)|)
    (h3 : ∀ i j k x y z, i ≠ j → j ≠ k → k ≠ i → x ≠ y → y ≠ z → z ≠ x →
      r ≤ |u i x - u j x + (u j y - u k y) + (u k z - u i z)|) :
    forest (near F d s) := by
  constructor
  · intro x y i j xi xj yi yj hij
    by_contra hxy
    have a := abs_le.mp (tied H hd xi xj)
    have b := abs_le.mp (tied H hd yj yi)
    apply (h2 i j x y hij hxy).not_gt
    rw [abs_lt]
    constructor <;> linarith only [a.1,a.2,b.1,b.2,hd,hr]
  · intro x y z i j k xi xj yj yk zk zi hij hjk hki hxy hyz hzx
    have a := abs_le.mp (tied H hd xi xj)
    have b := abs_le.mp (tied H hd yj yk)
    have c := abs_le.mp (tied H hd zk zi)
    apply (h3 i j k x y z hij hjk hki hxy hyz hzx).not_gt
    rw [abs_lt]
    constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2,hr]

theorem far (H : selector v u F) (hu : ∀ i j x, u j x - u i x ≤ D)
    (hf : MannaSplit.fails v (F s) i j) : s i ≤ s j + D := by
  by_contra! h
  have a : 0 ≤ MixedManna.value v (F s) i i := by
    apply Finset.sum_nonneg
    intro x hx
    have e := (Finset.mem_filter.mp hx).2
    by_contra! bad
    linarith only [(chore H e bad j).2,h,hu i j x]
  have b : MixedManna.value v (F s) i j ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    have e := (Finset.mem_filter.mp hx).2
    by_contra! bad
    linarith only [(good H e bad).2,h,hu i j x]
  exact hf.1.not_ge (b.trans a)

open Filter Topology in
theorem tolerance (v : Table m) (B δ : ℝ) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ ∀ i x (a b : ℝ), 0 ≤ a → a ≤ B → |b - a| < e →
      |Real.exp b * v i x - Real.exp a * v i x| < δ/2 := by
  apply MannaLogPerturb.positive
  refine eventually_all.mpr fun i => eventually_all.mpr fun x => ?_
  have hc : UniformContinuousOn (fun z => Real.exp z * v i x) (Set.Icc (-1) (B + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (by fun_prop)
  obtain ⟨r,hr,hh⟩ := Metric.uniformContinuousOn_iff.mp hc (δ/2) (half_pos hδ)
  filter_upwards [eventually_lt_nhds hr, eventually_lt_nhds (show (0 : ℝ) < 1 from one_pos)]
    with e her he
  intro a b ha ha' hab
  have d := abs_lt.mp hab
  rw [← Real.dist_eq]
  apply hh b (by constructor <;> linarith only [ha,ha',he,d.1,d.2])
    a (by constructor <;> linarith only [ha,ha'])
  rw [Real.dist_eq]
  exact hab.trans her

theorem supported (H : selector v u F) {e δ : ℝ}
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 20*D)
    (hδ : ∀ (t : Point), (∀ i, 0 ≤ t i ∧ t i ≤ 20*D) →
      ∃ w : Point, (∀ i, 0 < w i) ∧ ∀ i x,
        (∀ j, Real.exp (t j) * v j x ≤ Real.exp (t i) * v i x + δ) →
        ∀ j, w j * v j x ≤ w i * v i x)
    (he : ∀ i x (a b : ℝ), 0 ≤ a → a ≤ 20*D → |b - a| < e →
      |Real.exp b * v i x - Real.exp a * v i x| < δ/2)
    (hu : ∀ i x, |u i x - Real.log (v i x)| < e/2) (hd : d ≤ e/2) :
    ∃ w : Point, (∀ i, 0 < w i) ∧ best v w (near F d s) := by
  obtain ⟨w,hw,h⟩ := hδ s hs
  refine ⟨w,hw,?_⟩
  rintro x i ⟨t,ht,hi⟩
  apply h i x
  intro j
  have err (k : I) : |score v u t k x - Real.exp (s k) * v k x| < δ/2 := by
    apply he k x _ _ (hs k).1 (hs k).2
    have a := abs_le.mp (ht k)
    have b := abs_lt.mp (hu k x)
    rw [abs_lt]
    constructor <;> linarith only [a.1,a.2,b.1,b.2,hd]
  have hmax := H.1 t x j
  rw [hi] at hmax
  linarith only [hmax,(abs_lt.mp (err i)).2,(abs_lt.mp (err j)).1]
end MannaRegular

open MannaMesh MannaRegular

theorem mixed_manna_price_regular (m : ℕ) (v : MannaMesh.Table m) :
    ∃ D d F, MannaMesh.regular v D d F := by
  -- The sign comparisons above allow different signs across rows.
  let L : Table m := fun i x => Real.log (v i x)
  let D : ℝ := 4 + 2*‖L‖
  have hD : 1 ≤ D := by unfold D; linarith only [norm_nonneg L]
  obtain ⟨δ,hδ,happ⟩ := mixed_manna_approximate_support m v (20*D)
  obtain ⟨e,he,htol⟩ := tolerance v (20*D) δ hδ
  obtain ⟨u,r,hr,hu,h2,h3⟩ :=
    mixed_manna_log_perturbation m L (min 1 (e/2)) (lt_min one_pos (half_pos he))
  obtain ⟨F,H⟩ := select_exists v u
  let d := min 1 (min (e/2) (r/7))
  have hd : 0 < d := lt_min one_pos (lt_min (half_pos he) (by positivity))
  have hd1 : d ≤ 1 := min_le_left _ _
  have hde : d ≤ e/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdr : 6*d < r := by
    have h : d ≤ r/7 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h,hr]
  have hbound (i : I) (x : Fin m) : |u i x| ≤ ‖L‖ + 1 := by
    have a : |L i x| ≤ ‖L‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (L i) x).trans (norm_le_pi_norm L i)
    have b := abs_lt.mp ((lt_min_iff.mp (hu i x)).1)
    rw [abs_le] at a ⊢
    constructor <;> linarith only [a.1,a.2,b.1,b.2]
  have hdiff (i j : I) (x : Fin m) : u j x - u i x ≤ D - 2 := by
    unfold D
    linarith only [(abs_le.mp (hbound j x)).2,(abs_le.mp (hbound i x)).1]
  refine ⟨D,d,F,hD,hd,hd1,?_,?_⟩
  · intro s hbox
    refine ⟨acyclic H hd hdr h2 h3,?_,MannaRegular.supported H hbox happ htol
      (fun i x => (lt_min_iff.mp (hu i x)).2) hde⟩
    intro x i j hi hj
    linarith only [(abs_le.mp (tied H hd hi hj)).2,hd1,hdiff i j x]
  · intro s i j hf
    exact far H (fun a b x => (hdiff a b x).trans (by linarith)) hf
