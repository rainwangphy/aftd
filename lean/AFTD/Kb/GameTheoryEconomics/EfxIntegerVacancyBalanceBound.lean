import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxMinimalSupportVacancyBalance
import AFTD.Kb.GameTheoryEconomics.EfxIntegerFailureActivation
import AFTD.Kb.GameTheoryEconomics.EfxFailureMinimalIntegerGrid
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace

/-!
# efx_integer_vacancy_balance_bound

Topic: fair_division   Node: 9daab136487f

Provenance: helper lemma. OP-7, IN-3744. Apply efx_minimal_support_vacancy_balance to efx_failure_minimal_integer_grid. Split the comparisons using actual solutions after zeroing an entry. At cost one there is exact balance on the repaired assignments alone.

Fix an integer table of nonnegative additive values of n agents for m goods with no complete EFX assignment, minimizing the number of positive entries among all failing real nonnegative tables of these dimensions. Choose an agent i and an item g worth μ>0 to i. Write w for the table obtained by setting that one entry to zero. Consider assignments where every agent other than i passes the original EFX tests. For any deletion of a single good from a rival bundle which i strictly prefers to her own bundle in the original table, take the incidence vector of that deletion minus the incidence vector of her own bundle, setting components on goods of zero original value to i to zero. P comprises these vectors from assignments that become EFX at w. N comprises such vectors for deletions still strictly preferred under w. Some p in the real convex hull of P, y in the real convex hull of N together with the zero vector and t between 0 and μ−1 inclusive satisfy p+t y = c times the unit vector of g for some real c>0.
-/

set_option maxHeartbeats 700000
namespace EfxVacancyWeights
open Finset EfxVacancyCone EfxIntegerGrid
variable {n m : ℕ}
abbrev Contrast (m : ℕ) := Bag m × Bag m
noncomputable def dv (a : Contrast m) : Fin m → ℝ :=
  (∑ x ∈ a.1, Pi.single x (1 : ℝ)) - ∑ x ∈ a.2, Pi.single x (1 : ℝ)
noncomputable def ev (w : Fin m → ℝ) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ x, y x * w x
  map_add' := by intros; simp [add_mul, sum_add_distrib]
  map_smul' := by intros; simp [mul_sum, mul_assoc]

lemma value (w : Fin m → ℝ) (a : Contrast m) :
    ev w (dv a) = EfxVacancyCone.V w a.1 - EfxVacancyCone.V w a.2 := by
  have unit : (fun x => ev w (Pi.single x 1)) = w := by
    funext x; simp [ev, Pi.single_apply]
  simp only [dv,map_sub,map_sum,unit]
  rfl

lemma split (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) (g : Fin m) (fz : f (Pi.single g 1) = 0)
    (P N : Set (Fin m → ℝ)) (μ : ℝ) (μ1 : 1 ≤ μ)
    (hp : ∀ p ∈ P, 1 - μ ≤ f p) (hn : ∀ y ∈ N, 1 ≤ f y)
    (h : ∃ c : ℝ, 0 < c ∧ c • Pi.single g (1 : ℝ) ∈ convexHull ℝ (P ∪ N)) :
    ∃ p ∈ convexHull ℝ P, ∃ y ∈ convexHull ℝ (insert 0 N), ∃ t c : ℝ,
      0 ≤ t ∧ t ≤ μ - 1 ∧ 0 < c ∧ p + t • y = c • Pi.single g (1 : ℝ) := by
  obtain ⟨c,cp,hc⟩ := h
  have bh : convexHull ℝ N ⊆ {y | 1 ≤ f y} :=
    convexHull_min (fun y hy => hn y hy) (convex_halfSpace_ge f.isLinear _)
  have bp : convexHull ℝ P ⊆ {p | 1 - μ ≤ f p} :=
    convexHull_min (fun y hy => hp y hy) (convex_halfSpace_ge f.isLinear _)
  have pn : P.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.empty_union] at hc
    have le : 1 ≤ f (c • Pi.single g 1) := bh hc
    norm_num [fz] at le
  by_cases nn : N.Nonempty
  · rw [convexHull_union pn nn] at hc
    obtain ⟨p,a,y,b,l,r,hl,hr,eq,vc⟩ := mem_convexJoin.mp hc
    have fp : 1 - μ ≤ f p := bp a
    have fy : 1 ≤ f y := bh b
    have z := congrArg f vc
    simp only [map_add,map_smul,smul_eq_mul,fz,mul_zero] at z
    have lpos : 0 < l := by
      by_contra! e
      have : l = 0 := le_antisymm e hl
      rw [this,zero_mul,zero_add] at z
      exact (mul_pos (show 0 < r by linarith) (show 0 < f y by linarith)).ne' z
    refine ⟨p,a,y,convexHull_mono (Set.subset_insert 0 N) b,r/l,c/l,
      div_nonneg hr hl,(div_le_iff₀ lpos).mpr ?_,div_pos cp lpos,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left fp hl,mul_le_mul_of_nonneg_left fy hr]
    · apply (smul_right_injective (Fin m → ℝ) lpos.ne')
      change l • (p + (r / l) • y) = l • ((c / l) • Pi.single g (1 : ℝ))
      rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ lpos.ne',mul_div_cancel₀ _ lpos.ne']
      exact vc
  · rw [Set.not_nonempty_iff_eq_empty.mp nn,Set.union_empty] at hc
    exact ⟨_,hc,0,subset_convexHull ℝ _ (Set.mem_insert _ _),0,c,le_rfl,
      sub_nonneg.mpr μ1,cp,by simp⟩

def drop (a : Fin m → ℕ) (g : Fin m) (x : Fin m) : ℕ :=
  if x = g then 0 else a x

lemma change (a : Fin m → ℕ) (g : Fin m) (B : Bag m) :
    EfxVacancyCone.V (fun x => (drop a g x : ℝ)) B = EfxVacancyCone.V (fun x => (a x : ℝ)) B -
      if g ∈ B then (a g : ℝ) else 0 := by
  have eq : (fun x => (drop a g x : ℝ)) =
      fun x => (a x : ℝ) - (if x = g then (a g : ℝ) else 0) := by
    funext x; by_cases h : x = g <;> simp [drop,h]
  rw [eq]
  simp [EfxVacancyCone.V,additive_valuation,sum_sub_distrib]

lemma together (a : Fin m → ℕ) (g : Fin m) (A : Bag m)
    (D : Set (Bag m))
    (bad : ∃ B ∈ D, EfxVacancyCone.V (fun x => (a x : ℝ)) A < EfxVacancyCone.V (fun x => (a x : ℝ)) B)
    (after : ∃ B ∈ D, EfxVacancyCone.V (fun x => (drop a g x : ℝ)) A < EfxVacancyCone.V (fun x => (drop a g x : ℝ)) B) :
    ∃ B ∈ D, EfxVacancyCone.V (fun x => (a x : ℝ)) A < EfxVacancyCone.V (fun x => (a x : ℝ)) B ∧
      EfxVacancyCone.V (fun x => (drop a g x : ℝ)) A < EfxVacancyCone.V (fun x => (drop a g x : ℝ)) B := by
  by_cases h : g ∈ A
  · obtain ⟨B,hB,b⟩ := bad
    refine ⟨B,hB,b,?_⟩
    rw [change,change,if_pos h]
    split_ifs <;> linarith [show (0 : ℝ) ≤ a g by positivity]
  · obtain ⟨B,hB,b⟩ := after
    refine ⟨B,hB,?_,b⟩
    rw [change,change,if_neg h] at b
    split_ifs at b <;> linarith [show (0 : ℝ) ≤ a g by positivity]

abbrev original (a : Fin n → Fin m → ℕ) := NatRow a
abbrev reduced (a : Fin n → Fin m → ℕ) (i : Fin n) (g : Fin m) :=
  fun (j : Fin n) x => if j = i then (drop (a i) g x : ℝ) else NatRow a j x

def raw (a : Fin n → Fin m → ℕ) (i : Fin n)
    (σ : Fin m → Fin n) (b : Contrast m) :=
  (∀ j, j ≠ i → efx_seated (original a) σ j) ∧
    (∃ j, i ≠ j ∧ ∃ x ∈ bundle_of σ j, b =
      ((bundle_of σ j).erase x ∩ zone (original a i), bundle_of σ i ∩ zone (original a i))) ∧
    EfxVacancyCone.V (original a i) b.2 < EfxVacancyCone.V (original a i) b.1

def repaired (a : Fin n → Fin m → ℕ) (i : Fin n) (g : Fin m) : Set (Contrast m) :=
  {b | ∃ σ, raw a i σ b ∧ is_efx_goods (reduced a i g) σ}

def surviving (a : Fin n → Fin m → ℕ) (i : Fin n) (g : Fin m) : Set (Contrast m) :=
  {b | ∃ σ, raw a i σ b ∧ EfxVacancyCone.V (reduced a i g i) b.2 < EfxVacancyCone.V (reduced a i g i) b.1}

lemma reduced_i (a : Fin n → Fin m → ℕ) (i : Fin n) (g : Fin m) :
    reduced a i g i = fun x => (drop (a i) g x : ℝ) := by
  funext x; simp [reduced]

lemma select (a : Fin n → Fin m → ℕ) (i : Fin n) (g : Fin m)
    (no : ¬ ∃ σ, is_efx_goods (original a) σ)
    (σ : Fin m → Fin n) (h : ∀ j, j ≠ i → efx_seated (original a) σ j) :
    ∃ j, i ≠ j ∧ ∃ x ∈ bundle_of σ j,
      ((bundle_of σ j).erase x ∩ zone (original a i), bundle_of σ i ∩ zone (original a i))
        ∈ repaired a i g ∪ surviving a i g := by
  classical
  let R := zone (original a i)
  let A := bundle_of σ i
  let D : Set (Bag m) := {B | ∃ j, i ≠ j ∧ ∃ x ∈ bundle_of σ j, B = (bundle_of σ j).erase x}
  have bad (v : Fin n → Fin m → ℝ) (miss : ¬ is_efx_goods v σ)
      (other : ∀ j, j ≠ i → efx_seated v σ j) : ∃ B ∈ D, EfxVacancyCone.V (v i) A < EfxVacancyCone.V (v i) B := by
    have hi : ¬ efx_seated v σ i := by
      intro seated
      apply miss
      intro r
      by_cases ri : r = i
      · subst r; exact seated
      exact other r ri
    unfold efx_seated at hi
    push Not at hi
    obtain ⟨j,ij,x,hx,b⟩ := hi
    exact ⟨_,⟨j,ij,x,hx,rfl⟩,b⟩
  have nn : ∀ x, 0 ≤ original a i x := by intro; unfold original NatRow; positivity
  have bad1 := bad _ (fun e => no ⟨σ,e⟩) h
  have hr (B : Bag m) : EfxVacancyCone.V (original a i) (B ∩ R) = EfxVacancyCone.V (original a i) B :=
    restrict _ nn (Subset.refl _) _
  by_cases ok : is_efx_goods (reduced a i g) σ
  · obtain ⟨B,⟨j,ij,x,hx,rfl⟩,hh⟩ := bad1
    refine ⟨j,ij,x,hx,Or.inl ⟨σ,⟨h,⟨j,ij,x,hx,rfl⟩,?_⟩,ok⟩⟩
    rw [hr,hr]; exact hh
  have bad2 := bad _ ok (by
    intro j ji
    have eq : reduced a i g j = original a j := by funext x; simp [reduced,ji,original]
    simpa only [efx_seated,eq] using h j ji)
  rw [reduced_i] at bad2
  obtain ⟨B,⟨j,ij,x,hx,rfl⟩,b,c⟩ := together (a i) g A D bad1 bad2
  refine ⟨j,ij,x,hx,Or.inr ⟨σ,⟨h,⟨j,ij,x,hx,rfl⟩,?_⟩,?_⟩⟩
  · rw [hr,hr]; exact b
  · let w := fun x => (drop (a i) g x : ℝ)
    have sub : zone w ⊆ R := by
      intro x hx
      have pos : 0 < w x := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_cases xg : x = g
      · simp [w,drop,xg] at pos
      simpa [w,drop,xg,original,NatRow] using pos
    have hw (B : Bag m) := restrict w (by intro; unfold w; positivity) sub B
    rw [reduced_i,hw,hw]; exact c

lemma result (a : Fin n → Fin m → ℕ) (i : Fin n) (g : Fin m) (pos : 0 < a i g)
    (no : ¬ ∃ σ, is_efx_goods (original a) σ)
    (small : ∀ v : Fin n → Fin m → ℝ, (∀ j x, 0 ≤ v j x) →
      (supp v).card < (supp (original a)).card → ∃ σ, is_efx_goods v σ) :
    ∃ p ∈ convexHull ℝ (dv '' repaired a i g),
      ∃ y ∈ convexHull ℝ (insert 0 (dv '' surviving a i g)), ∃ t c : ℝ,
        0 ≤ t ∧ t ≤ (a i g : ℝ) - 1 ∧ 0 < c ∧ p + t • y = c • Pi.single g (1 : ℝ) := by
  classical
  let P := repaired a i g
  let N := surviving a i g
  have orig (b) (h : b ∈ P ∪ N) : ∃ σ, raw a i σ b := by
    rcases h with ⟨σ,r,_⟩|⟨σ,r,_⟩ <;> exact ⟨σ,r⟩
  have inside (b) (h : b ∈ P ∪ N) : b.1 ⊆ zone (original a i) ∧ b.2 ⊆ zone (original a i) := by
    obtain ⟨σ,_,⟨_,_,_,_,rfl⟩,_⟩ := orig _ h
    exact ⟨inter_subset_right,inter_subset_right⟩
  have strict (b) (h : b ∈ P ∪ N) : EfxVacancyCone.V (original a i) b.2 < EfxVacancyCone.V (original a i) b.1 := by
    obtain ⟨σ,_,_,hh⟩ := orig _ h
    exact hh
  have h := efx_minimal_support_vacancy_balance (original a)
    (by intros; unfold original NatRow; positivity) i g (Nat.cast_pos.mpr pos)
    (P ∪ N) small inside strict (select a i g no)
  let w := fun x => (drop (a i) g x : ℝ)
  have unit : ev w (Pi.single g 1) = w g := by simp [ev,Pi.single_apply]
  apply split (ev w) g (by rw [unit]; simp [w,drop]) _ _ (a i g)
    (by exact_mod_cast (show 1 ≤ a i g from pos))
  · rintro _ ⟨b,hb,rfl⟩
    have lb := EfxSupportActivation.gap (a i) (strict b (Or.inl hb))
    rw [value]
    unfold w
    rw [change,change]
    split_ifs <;> linarith [show (0 : ℝ) ≤ a i g by positivity]
  · rintro _ ⟨b,⟨σ,_,hb⟩,rfl⟩
    rw [reduced_i] at hb
    rw [value]
    exact le_sub_iff_add_le'.mpr (EfxSupportActivation.gap (drop (a i) g) hb)
  · rw [← Set.image_union]
    exact h
end EfxVacancyWeights

theorem efx_integer_vacancy_balance_bound {n m : ℕ} (a : Fin n → Fin m → ℕ)
    (i : Fin n) (g : Fin m) (pos : 0 < a i g) :
    let u := fun j x => (a j x : ℝ)
    let w := fun (j : Fin n) x => if j = i then
      ((if x = g then 0 else a i x : ℕ) : ℝ) else u j x
    let S := fun (v : Fin n → Fin m → ℝ) => Finset.univ.filter
      (fun b : Fin n × Fin m => 0 < v b.1 b.2)
    let R := Finset.univ.filter (fun x => 0 < u i x)
    let d := fun (b : Finset (Fin m) × Finset (Fin m)) =>
      (∑ x ∈ b.1, Pi.single x (1 : ℝ)) - ∑ x ∈ b.2, Pi.single x (1 : ℝ)
    let objection := fun (σ : Fin m → Fin n) (b : Finset (Fin m) × Finset (Fin m)) =>
      (∀ j, j ≠ i → efx_seated u σ j) ∧
      (∃ j, i ≠ j ∧ ∃ x ∈ bundle_of σ j,
        b = ((bundle_of σ j).erase x ∩ R, bundle_of σ i ∩ R)) ∧
      additive_valuation (u i) b.2 < additive_valuation (u i) b.1
    let P := {b | ∃ σ, objection σ b ∧ is_efx_goods w σ}
    let N := {b | ∃ σ, objection σ b ∧
      additive_valuation (w i) b.2 < additive_valuation (w i) b.1}
    (¬ ∃ σ, is_efx_goods u σ) →
    (∀ v : Fin n → Fin m → ℝ, (∀ j x, 0 ≤ v j x) → (S v).card < (S u).card →
      ∃ σ, is_efx_goods v σ) →
    ∃ p ∈ convexHull ℝ (d '' P), ∃ y ∈ convexHull ℝ (insert 0 (d '' N)), ∃ t c : ℝ,
      0 ≤ t ∧ t ≤ (a i g : ℝ) - 1 ∧ 0 < c ∧ p + t • y = c • Pi.single g (1 : ℝ) := by
  exact EfxVacancyWeights.result a i g pos
