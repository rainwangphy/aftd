import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxMinimalSupportVacancyBalance
import AFTD.Kb.GameTheoryEconomics.EfxFailureMinimalIntegerGrid
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal

/-!
# efx_tight_vacancy_lottery

Topic: fair_division   Node: c0e9c539234c

Provenance: original. Related work: OP-7, IN-3744. Strengthen efx_minimal_support_vacancy_balance by selecting a new supported valuation for one agent while leaving all other agents unchanged. See the simultaneous sums and the minimum-support argument in the campaign note pair-cut.md.

Let n agents have nonnegative additive real item values u on m goods. Suppose no complete EFX assignment exists and every nonnegative table with the same dimensions and strictly fewer positive entries admits a complete EFX assignment. Fix an agent i with a nonempty set R of positively valued goods. For a set S of goods let 1_S denote its incidence vector. Consider every assignment σ of all goods under which all agents other than i are seated, meaning that each of these agents passes EFX against every other bundle. Then there is a nonnegative real item vector w with positive support exactly R, with δ equal to the sum of its squared entries strictly positive, having the following two properties. In each such assignment σ, some bundle at j distinct from i has a deletion D of one good with w(D) at least w(A)+δ, where A is the bundle assigned to i and w sums item weights. For every set P of ordered pairs (B,C) of subsets of R satisfying w(B) at least w(C)+δ, if for every such σ at least one pair (D intersect R, A intersect R) belongs to P for some one-good deletion D of a bundle at j distinct from i, then w belongs to the real convex hull of 1_B minus 1_C for (B,C) in P.
-/

set_option maxHeartbeats 800000

namespace EfxMargin
open Finset EfxIntegerGrid EfxVacancyCone
variable {n m : ℕ}

abbrev Test (m : ℕ) := Finset (Fin m) × Finset (Fin m)
noncomputable def d (a : Test m) : Fin m → ℝ :=
  (∑ x ∈ a.1, Pi.single x (1 : ℝ)) - ∑ x ∈ a.2, Pi.single x (1 : ℝ)

noncomputable def lin (w : Fin m → ℝ) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun y := dotProduct y w
  map_add' := by intro x y; exact add_dotProduct x y w
  map_smul' := by intro a x; exact smul_dotProduct a x w

lemma one (w : Fin m → ℝ) (x : Fin m) : lin w (Pi.single x 1) = w x := by
  simp [lin,dotProduct,Pi.single_apply]

lemma gain (w : Fin m → ℝ) (a : Test m) :
    lin w (d a) = additive_valuation w a.1 - additive_valuation w a.2 := by
  simp only [d,map_sub,map_sum,one,additive_valuation]

lemma support (C : Set (Fin m → ℝ)) (hc : Convex ℝ C) {z} (hz : z ∈ C)
    (best : ∀ y ∈ C, dotProduct z z ≤ dotProduct y y) :
    ∀ y ∈ C, dotProduct z z ≤ lin z y := by
  intro y hy
  change dotProduct z z ≤ dotProduct y z
  by_contra! h
  let a := dotProduct z z - dotProduct y z
  let b := dotProduct (y-z) (y-z)
  have pa : 0 < a := sub_pos.mpr h
  have pb : 0 ≤ b := sum_nonneg fun x _ => mul_self_nonneg _
  have pos : 0 < a + b := by linarith
  let t := a / (a + b)
  have pt : 0 < t := div_pos pa pos
  have le : t ≤ 1 := (div_le_one pos).mpr (by linarith)
  have eq : t * (a + b) = a := div_mul_cancel₀ a pos.ne'
  have hz' : z + t • (y-z) ∈ C := by
    rw [show z + t • (y-z) = (1-t) • z + t • y by module]
    exact hc hz hy (sub_nonneg.mpr le) pt.le (by ring)
  have up := best _ hz'
  rw [add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul] at up
  have e : dotProduct (y-z) z = -a := by rw [sub_dotProduct];unfold a;ring
  rw [dotProduct_comm z (y-z),e] at up
  change dotProduct z z ≤ dotProduct z z + t * (-a) + (t * (-a) + t * (t * b)) at up
  have lt : t * b < 2 * a := by nlinarith [mul_pos pt pa]
  nlinarith [mul_lt_mul_of_pos_left lt pt]

lemma eq_of_bounds {w z : Fin m → ℝ} (h : dotProduct w w ≤ lin w z)
    (k : dotProduct z z ≤ dotProduct w w) : w = z := by
  change dotProduct w w ≤ dotProduct z w at h
  have a : 0 ≤ dotProduct (w-z) (w-z) := sum_nonneg fun x _ => mul_self_nonneg _
  have b : dotProduct (w-z) (w-z) ≤ 0 := by
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm w z]
    linarith
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (le_antisymm b a))

lemma nearest {P : Set (Test m)} (hne : P.Nonempty) :
    ∃ z ∈ convexHull ℝ (d '' P), ∀ y ∈ convexHull ℝ (d '' P),
      dotProduct z z ≤ dotProduct y y := by
  have hc := ((Set.toFinite P).image d).isCompact_convexHull ℝ
  have cont : Continuous (fun z : Fin m → ℝ => dotProduct z z) := by
    unfold dotProduct
    fun_prop
  obtain ⟨a,ha⟩ := hne
  exact hc.exists_isMinOn ⟨d a,subset_convexHull ℝ _ (Set.mem_image_of_mem _ ha)⟩ cont.continuousOn

def covers (u : Fin n → Fin m → ℝ) (i : Fin n) (R : Finset (Fin m)) (P : Set (Test m)) :=
  ∀ σ, (∀ j, j ≠ i → efx_seated u σ j) →
    ∃ j, i ≠ j ∧ ∃ x ∈ bundle_of σ j,
      ((bundle_of σ j).erase x ∩ R, bundle_of σ i ∩ R) ∈ P

def good (u : Fin n → Fin m → ℝ) (i : Fin n) (P : Set (Test m)) :=
  covers u i (EfxVacancyCone.zone (u i)) P ∧ (∀ a ∈ P, a.1 ⊆ EfxVacancyCone.zone (u i) ∧ a.2 ⊆ EfxVacancyCone.zone (u i)) ∧
    ∃ v : Fin m → ℝ, (∀ x, 0 ≤ v x) ∧ EfxVacancyCone.zone v = EfxVacancyCone.zone (u i) ∧
      ∀ a ∈ P, additive_valuation v a.2 < additive_valuation v a.1

lemma rays (u : Fin n → Fin m → ℝ) (hu : ∀ i x, 0 ≤ u i x)
    (small : ∀ v : Fin n → Fin m → ℝ, (∀ j x, 0 ≤ v j x) →
      (EfxIntegerGrid.supp v).card < (EfxIntegerGrid.supp u).card → ∃ σ, is_efx_goods v σ)
    (i : Fin n) {P} (ok : good u i P) (g : Fin m) (hg : g ∈ EfxVacancyCone.zone (u i)) :
    ∃ c : ℝ, 0 < c ∧ c • Pi.single g (1 : ℝ) ∈ convexHull ℝ (d '' P) := by
  classical
  obtain ⟨cov,inc,v,vp,vz,pref⟩ := ok
  let U := fun j => if j = i then v else u j
  have ui : U i = v := if_pos rfl
  have non (j x) : 0 ≤ U j x := by
    by_cases h : j = i
    · rw [h,ui]; exact vp x
    simpa [U,h] using hu j x
  have se : EfxIntegerGrid.supp U = EfxIntegerGrid.supp u := by
    ext ⟨j,x⟩
    by_cases h : j = i
    · subst j
      have hx : x ∈ EfxVacancyCone.zone v ↔ x ∈ EfxVacancyCone.zone (u i) := by rw [vz]
      simpa [EfxIntegerGrid.supp,EfxVacancyCone.zone,ui] using hx
    simp [EfxIntegerGrid.supp,U,h]
  have vi : EfxVacancyCone.zone (U i) = EfxVacancyCone.zone (u i) := by rw [ui,vz]
  have gv : 0 < U i g := (mem_filter.mp (show g ∈ EfxVacancyCone.zone (U i) by rwa [vi])).2
  apply efx_minimal_support_vacancy_balance U non i g gv P
  · intro w hw h
    exact small w hw (by rwa [← se])
  · change ∀ a ∈ P, a.1 ⊆ EfxVacancyCone.zone (U i) ∧ a.2 ⊆ EfxVacancyCone.zone (U i)
    rwa [vi]
  · rwa [ui]
  · change covers U i (EfxVacancyCone.zone (U i)) P
    rw [vi]
    intro σ h
    exact cov σ fun j ji => by simpa only [efx_seated,U,if_neg ji] using h j ji

lemma closed {P : Set (Test m)} {R : Finset (Fin m)}
    (inc : ∀ a ∈ P, a.1 ⊆ R ∧ a.2 ⊆ R) {x : Fin m} (hx : x ∉ R)
    {w : Fin m → ℝ} (hw : w ∈ convexHull ℝ (d '' P)) : w x = 0 := by
  let L := LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin m => ℝ) x
  have sub : convexHull ℝ (d '' P) ⊆ (LinearMap.ker L : Set (Fin m → ℝ)) := by
    apply convexHull_min _ (LinearMap.ker L).convex
    rintro _ ⟨a,ha,rfl⟩
    change L (d a) = 0
    have a1 := mt (fun h => (inc a ha).1 h) hx
    have a2 := mt (fun h => (inc a ha).2 h) hx
    simp [d,L,Pi.single_apply,a1,a2,Finset.sum_apply]
  exact sub hw

end EfxMargin
open EfxMargin EfxIntegerGrid EfxVacancyCone Finset

theorem efx_tight_vacancy_lottery {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (no : ¬ ∃ σ, is_efx_goods u σ)
    (i : Fin n) (positive : ∃ g, 0 < u i g)
    (small : ∀ v : Fin n → Fin m → ℝ, (∀ j x, 0 ≤ v j x) →
      (Finset.univ.filter (fun a : Fin n × Fin m => 0 < v a.1 a.2)).card <
      (Finset.univ.filter (fun a : Fin n × Fin m => 0 < u a.1 a.2)).card →
        ∃ σ, is_efx_goods v σ) :
    let R := Finset.univ.filter (fun g => 0 < u i g)
    let d := fun a : Finset (Fin m) × Finset (Fin m) =>
      (∑ x ∈ a.1, Pi.single x (1 : ℝ)) - ∑ x ∈ a.2, Pi.single x (1 : ℝ)
    ∃ w : Fin m → ℝ, (∀ x, 0 ≤ w x) ∧ Finset.univ.filter (fun g => 0 < w g) = R ∧
      let δ := ∑ x, w x * w x
      0 < δ ∧
      (∀ σ, (∀ j, j ≠ i → efx_seated u σ j) →
        ∃ j, i ≠ j ∧ ∃ x ∈ bundle_of σ j,
          additive_valuation w (bundle_of σ i) + δ ≤
            additive_valuation w ((bundle_of σ j).erase x)) ∧
      ∀ P : Set (Finset (Fin m) × Finset (Fin m)),
        (∀ a ∈ P, a.1 ⊆ R ∧ a.2 ⊆ R ∧
          additive_valuation w a.2 + δ ≤ additive_valuation w a.1) →
        (∀ σ, (∀ j, j ≠ i → efx_seated u σ j) →
          ∃ j, i ≠ j ∧ ∃ x ∈ bundle_of σ j,
            ((bundle_of σ j).erase x ∩ R, bundle_of σ i ∩ R) ∈ P) →
        w ∈ convexHull ℝ (d '' P) := by
  classical
  intro R D
  have rz : R = EfxVacancyCone.zone (u i) := rfl
  obtain ⟨g,hg⟩ := positive
  let F := {P : Set (EfxMargin.Test m) // EfxMargin.good u i P}
  have ne (p : F) : p.val.Nonempty := by
    obtain ⟨_,_,h⟩ := EfxMargin.rays u hu small i p.property g (mem_filter.mpr ⟨mem_univ _,hg⟩)
    by_contra b
    rw [Set.not_nonempty_iff_eq_empty.mp b,Set.image_empty,convexHull_empty] at h
    exact h
  choose W mem low using fun p : F => EfxMargin.nearest (ne p)
  let P₀ := {a : EfxMargin.Test m | a.1 ⊆ R ∧ a.2 ⊆ R ∧
    additive_valuation (u i) a.2 < additive_valuation (u i) a.1}
  have init : EfxMargin.good u i P₀ := by
    refine ⟨?_,fun a ha => ⟨ha.1,ha.2.1⟩,u i,hu i,rfl,fun a ha => ha.2.2⟩
    intro σ seats
    by_contra! h
    apply no
    refine ⟨σ,?_⟩
    intro r j rj x hx
    by_cases ri : r = i
    · subst r
      by_contra! b
      apply h j rj x hx
      refine ⟨inter_subset_right,inter_subset_right,?_⟩
      change EfxVacancyCone.V (u i) (_ ∩ R) < EfxVacancyCone.V (u i) (_ ∩ R)
      rwa [EfxVacancyCone.restrict _ (hu i) (le_of_eq rz.symm),EfxVacancyCone.restrict _ (hu i) (le_of_eq rz.symm)]
    exact seats r ri j rj x hx
  obtain ⟨p,_,opt⟩ := (univ : Finset F).exists_max_image
    (fun p => dotProduct (W p) (W p)) ⟨⟨P₀,init⟩,mem_univ _⟩
  let w := W p
  let δ := dotProduct w w
  have bound : ∀ y ∈ convexHull ℝ (EfxMargin.d '' p.val), δ ≤ EfxMargin.lin w y :=
    EfxMargin.support _ (convex_convexHull _ _) (mem p) (low p)
  have pos : 0 < δ := by
    have nn : 0 ≤ δ := sum_nonneg fun x _ => mul_self_nonneg _
    obtain ⟨f,_,_,h⟩ := p.property.2.2
    have hs : convexHull ℝ (EfxMargin.d '' p.val) ⊆ {y | 0 < EfxMargin.lin f y} := by
      apply convexHull_min _ (convex_halfSpace_gt (EfxMargin.lin f).isLinear 0)
      rintro _ ⟨a,ha,rfl⟩
      change 0 < EfxMargin.lin f (EfxMargin.d a)
      rw [EfxMargin.gain]
      exact sub_pos.mpr (h a ha)
    have pos' : 0 < EfxMargin.lin f w := hs (mem p)
    exact lt_of_le_of_ne nn fun eq => by
      have zero : w = 0 := dotProduct_self_eq_zero.mp eq.symm
      rw [zero,map_zero] at pos'
      exact lt_irrefl _ pos'
  have onR (x) (hx : x ∈ R) : 0 < w x := by
    obtain ⟨c,hc,hit⟩ := EfxMargin.rays u hu small i p.property x hx
    have h := bound _ hit
    rw [map_smul,smul_eq_mul,one] at h
    exact pos_of_mul_pos_right (pos.trans_le h) hc.le
  have offR (x) (hx : x ∉ R) : w x = 0 := EfxMargin.closed p.property.2.1 hx (mem p)
  have nn (x) : 0 ≤ w x := by
    by_cases h : x ∈ R
    · exact (onR x h).le
    rw [offR x h]
  have zoneW : EfxVacancyCone.zone w = R := by
    ext x
    refine ⟨fun h => Classical.byContradiction fun hn => (mem_filter.mp h).2.ne' (offR x hn),
      fun h => mem_filter.mpr ⟨mem_univ _,onR x h⟩⟩
  refine ⟨w,nn,zoneW,pos,?_,?_⟩
  · intro σ seats
    obtain ⟨j,ij,x,hx,hit⟩ := p.property.1 σ seats
    have b := bound _ (subset_convexHull ℝ _ (Set.mem_image_of_mem EfxMargin.d hit))
    rw [EfxMargin.gain] at b
    change δ ≤ EfxVacancyCone.V w (_ ∩ R) - EfxVacancyCone.V w (_ ∩ R) at b
    rw [EfxVacancyCone.restrict _ nn (le_of_eq zoneW),EfxVacancyCone.restrict _ nn (le_of_eq zoneW)] at b
    exact ⟨j,ij,x,hx,by rw [add_comm];exact le_sub_iff_add_le.mp b⟩
  intro Q inc cover
  let q : F := ⟨Q,cover,fun a ha => ⟨(inc a ha).1,(inc a ha).2.1⟩,w,nn,zoneW,
    fun a ha => (lt_add_of_pos_right _ pos).trans_le (inc a ha).2.2⟩
  have all : convexHull ℝ (EfxMargin.d '' Q) ⊆ {y | δ ≤ EfxMargin.lin w y} := by
    apply convexHull_min _ (convex_halfSpace_ge (EfxMargin.lin w).isLinear δ)
    rintro _ ⟨a,ha,rfl⟩
    change δ ≤ EfxMargin.lin w (EfxMargin.d a)
    rw [EfxMargin.gain,le_sub_iff_add_le,add_comm]
    exact (inc a ha).2.2
  have eq : w = W q := EfxMargin.eq_of_bounds (all (mem q)) (opt q (mem_univ _))
  rw [eq]
  exact mem q
