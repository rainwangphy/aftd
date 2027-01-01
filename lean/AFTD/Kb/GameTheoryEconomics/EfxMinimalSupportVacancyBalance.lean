import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxFailureMinimalIntegerGrid
import AFTD.Kb.GameTheoryEconomics.AdditiveComparisonBalanceIff
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxSeated

/-!
# efx_minimal_support_vacancy_balance

Topic: fair_division   Node: ad7e3f97c03b

Provenance: original. Related work: OP-7, IN-3744. Strengthen the comparison test of additive_comparison_balance_iff for profiles minimal in the number of positive entries, using efx_failure_minimal_integer_grid. This selects one strict objection per actual vacancy in one row.

Let n,m be natural numbers and u the nonnegative itemwise real additive values of n agents for m goods. Assume every nonnegative real table of the same dimensions with fewer positive entries than u admits complete EFX. Fix agent i and good g positive in row i. Write R for the goods with positive value to i. Let P be a set of ordered pairs (D,A) of subsets of R such that i strictly prefers D to A in every pair. Require that for every complete assignment σ where all agents other than i pass EFX, there are a rival j different from i and a good x in the bundle of j such that P contains the ordered pair of the bundle of j after removal of x intersected with R, and the bundle of i intersected with R. Then the real convex hull of the vectors 1_D minus 1_A over P in the space of all m goods contains a strictly positive multiple of the unit vector at g.
-/

set_option maxHeartbeats 700000
namespace EfxVacancyCone
open Finset EfxIntegerGrid
variable {n m : ℕ}
abbrev Bag (m : ℕ) := Finset (Fin m)
abbrev V := @additive_valuation m
noncomputable def zone (f : Fin m → ℝ) := univ.filter fun x => 0 < f x

lemma chord (f w : Fin m → ℝ) (g : Fin m) (hg : 0 < f g) (z : w g = 0) :
    ∃ r : Fin m → ℝ, (∀ x, 0 ≤ r x) ∧ zone r ⊂ zone f ∧
      ∀ D A, D ⊆ zone f → A ⊆ zone f → V f A < V f D → V w A < V w D → V r A < V r D := by
  classical
  let B := (zone f).filter fun x => w x ≤ 0
  let step (x) := f x / (f x - w x)
  obtain ⟨k,hk,mn⟩ := B.exists_min_image step
    ⟨g,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hg⟩,z.le⟩⟩
  obtain ⟨pos,neg⟩ := mem_filter.mp hk
  have kp : 0 < f k := (mem_filter.mp pos).2
  have d : 0 < f k - w k := by linarith
  let t := step k
  have tpos : 0 < t := div_pos kp d
  have tle : t ≤ 1 := (div_le_one d).mpr (by linarith)
  let r (x) := if x ∈ zone f then (1-t)*f x + t*w x else 0
  have zero : r k = 0 := by
    have h : t * (f k - w k) = f k := div_mul_cancel₀ _ d.ne'
    rw [show r k = (1-t)*f k + t*w k by simp [r,pos]]
    linarith
  refine ⟨r,?_,⟨?_,?_⟩,?_⟩
  · intro x
    unfold r
    split_ifs with hx
    · have fp : 0 < f x := (mem_filter.mp hx).2
      by_cases a : w x ≤ 0
      · have dx : 0 < f x - w x := by linarith
        have b : t * (f x - w x) ≤ f x :=
          (le_div_iff₀ dx).mp (mn x (mem_filter.mpr ⟨hx,a⟩))
        linarith
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr tle) fp.le) (mul_nonneg tpos.le (le_of_not_ge a))
    exact le_rfl
  · intro x hx
    by_contra b
    have ha : 0 < r x := (mem_filter.mp hx).2
    simp [r,b] at ha
  · intro rev
    exact (show 0 < r k from (mem_filter.mp (rev pos)).2).ne zero.symm
  · have expand (S : Bag m) (h : S ⊆ zone f) : V r S = (1-t)*V f S + t*V w S := by
      unfold V additive_valuation
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun i hi => if_pos (h hi))
    intro D A hd ha hu hw
    rw [expand D hd,expand A ha]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le (sub_nonneg.mpr tle))
      (mul_lt_mul_of_pos_left hw tpos)

lemma restrict (f : Fin m → ℝ) (hf : ∀ x, 0 ≤ f x)
    {S : Bag m} (h : zone f ⊆ S) (D : Bag m) : V f (D ∩ S) = V f D := by
  apply sum_subset inter_subset_left
  intro x hx n
  exact le_antisymm (le_of_not_gt fun p =>
    n (mem_inter.mpr ⟨hx,h (mem_filter.mpr ⟨mem_univ _,p⟩)⟩)) (hf x)

lemma nozero (u : Fin n → Fin m → ℝ) (hu : ∀ i x, 0 ≤ u i x)
    (small : ∀ v : Fin n → Fin m → ℝ, (∀ i x, 0 ≤ v i x) →
      (supp v).card < (supp u).card → ∃ σ, is_efx_goods v σ)
    (i : Fin n) (g : Fin m) (hg : 0 < u i g)
    (P : Set (Bag m × Bag m))
    (inside : ∀ b ∈ P, b.1 ⊆ zone (u i) ∧ b.2 ⊆ zone (u i))
    (hp : ∀ b ∈ P, V (u i) b.2 < V (u i) b.1)
    (sel : ∀ σ, (∀ j, j ≠ i → efx_seated u σ j) →
      ∃ j, i ≠ j ∧ ∃ x ∈ bundle_of σ j,
        ((bundle_of σ j).erase x ∩ zone (u i), bundle_of σ i ∩ zone (u i)) ∈ P)
    (w : Fin m → ℝ) (hw : ∀ b ∈ P, V w b.2 < V w b.1) (z : w g = 0) : False := by
  obtain ⟨r,hr,s,h⟩ := chord (u i) w g hg z
  let v (j : Fin n) := if j = i then r else u j
  have nn : ∀ j x, 0 ≤ v j x := by
    intro j x
    unfold v
    split_ifs
    · exact hr x
    exact hu _ _
  have shrink : supp v ⊂ supp u := by
    constructor
    · rintro ⟨j,x⟩ hj
      have a : 0 < v j x := (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_cases ji : j = i
      · subst j
        have b : x ∈ zone r := mem_filter.mpr ⟨mem_univ _,by simpa [v] using a⟩
        exact (mem_filter.mp (s.1 b)).2
      simpa [v,ji] using a
    · intro sub
      apply s.2
      intro x hx
      have a : (i,x) ∈ supp u := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      have b : 0 < v i x := (mem_filter.mp (sub a)).2
      exact mem_filter.mpr ⟨mem_univ _,by simpa [v] using b⟩
  obtain ⟨σ,e⟩ := small v nn (card_lt_card shrink)
  have seats (j) (ji : j ≠ i) : efx_seated u σ j := by
    intro k jk x hx
    simpa only [v,if_neg ji] using e j k jk x hx
  obtain ⟨j,ij,x,hx,b⟩ := sel σ seats
  have bad := h _ _ (inside _ b).1 (inside _ b).2 (hp _ b) (hw _ b)
  rw [restrict r hr s.1,restrict r hr s.1] at bad
  exact bad.not_ge (by simpa only [v,if_pos rfl] using e i j ij x hx)
end EfxVacancyCone

theorem efx_minimal_support_vacancy_balance {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (i : Fin n) (g : Fin m) (hg : 0 < u i g)
    (P : Set (Finset (Fin m) × Finset (Fin m))) :
    let S := fun (v : Fin n → Fin m → ℝ) => Finset.univ.filter
      (fun a : Fin n × Fin m => 0 < v a.1 a.2)
    let R := Finset.univ.filter (fun x => 0 < u i x)
    let d := fun (a : Finset (Fin m) × Finset (Fin m)) =>
      (∑ x ∈ a.1, Pi.single x (1 : ℝ)) - ∑ x ∈ a.2, Pi.single x (1 : ℝ)
    (∀ v : Fin n → Fin m → ℝ, (∀ j x, 0 ≤ v j x) → (S v).card < (S u).card →
      ∃ σ, is_efx_goods v σ) →
    (∀ a ∈ P, a.1 ⊆ R ∧ a.2 ⊆ R) →
    (∀ a ∈ P, additive_valuation (u i) a.2 < additive_valuation (u i) a.1) →
    (∀ σ, (∀ j, j ≠ i → efx_seated u σ j) →
      ∃ j, i ≠ j ∧ ∃ x ∈ bundle_of σ j,
        ((bundle_of σ j).erase x ∩ R, bundle_of σ i ∩ R) ∈ P) →
    ∃ c : ℝ, 0 < c ∧ c • Pi.single g (1 : ℝ) ∈ convexHull ℝ (d '' P) := by
  classical
  intro S R d hmin inside hp sel
  let E : Set (Finset (Fin m) × Finset (Fin m)) := {({g},∅)}
  have bad : ¬ Disjoint (convexHull ℝ (d '' P))
      (↑(Submodule.span ℝ (d '' E)) : Set (Fin m → ℝ)) := by
    intro h
    obtain ⟨w,hw,hg'⟩ := (additive_comparison_balance_iff P E).mpr h
    apply EfxVacancyCone.nozero u hu hmin i g hg P inside hp sel w hw
    simpa [additive_valuation] using hg' ({g},∅) (Set.mem_singleton _)
  obtain ⟨y,hy,hs⟩ := Set.not_disjoint_iff.mp bad
  have es : d '' E = {Pi.single g (1 : ℝ)} := by simp [E,d]
  rw [es] at hs
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hs
  refine ⟨c,?_,hy⟩
  let f : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => ∑ x, y x * u i x
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_assoc] }
  have unit : (fun x => f (Pi.single x 1)) = u i := by
    funext x
    simp [f,Pi.single_apply]
  have pos : convexHull ℝ (d '' P) ⊆ {y | 0 < f y} := by
    apply convexHull_min _ (convex_halfSpace_gt f.isLinear 0)
    rintro _ ⟨a,ha,rfl⟩
    change 0 < f (d a)
    simp only [d,map_sub,map_sum]
    have h := sub_pos.mpr (hp _ ha)
    unfold additive_valuation at h
    rw [← unit] at h
    exact h
  have worth : 0 < f (c • Pi.single g (1 : ℝ)) := pos hy
  rw [map_smul,smul_eq_mul,show f (Pi.single g 1) = u i g from congrFun unit g] at worth
  exact pos_of_mul_pos_left worth hg.le
