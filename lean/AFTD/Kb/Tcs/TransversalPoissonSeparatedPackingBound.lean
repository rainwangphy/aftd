import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalPoissonOneUnexposedTransversalBound
import AFTD.Kb.Tcs.SingleLeafOneRepresentativeWeight
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.UniformTransversalDistinguishedRowCoverageBound
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.G

/-!
# transversal_poisson_separated_packing_bound

Topic: combinatorics   Node: 6981d34c48bf

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

An arbitrary pairwise disjoint collection of full unmarked rows can be left out of the exponent if every other row meets at most one of those full rows. This gives the deficit bound whenever their cardinality equals the unexposed transversal number.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem safe_row (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (B : Finset V) (sz : B.card=s)
    (sep : ∀ E∈F,E⊆B ∨ Disjoint E B) :
    uniform_minimal_transversal_weight s F ≤ uniform_minimal_transversal_weight s (insert B F) := by
  classical
  by_cases sub : ∃ E∈F,E⊆B
  · obtain ⟨R,r,rr⟩ := sub
    have eq (T : Finset V) : hits (insert B F) T ↔ hits F T := by
      refine ⟨fun h E e => h E (mem_insert_of_mem e),?_⟩
      intro h E e
      rcases mem_insert.mp e with rfl|ee
      · exact fun dj => h R r (dj.mono_right rr)
      · exact h E ee
    simp [weight_eq,minima,eq]
  · have dj (E) (e : E∈F) : Disjoint E B := (sep E e).resolve_left (fun h => sub ⟨E,e,h⟩)
    have reg (x) (hx : x∈B) : TransversalLeaf.value s F B {x}=uniform_minimal_transversal_weight s F := by
      apply congrArg (uniform_minimal_transversal_weight s)
      have same : F.filter (fun E => Disjoint E {x})=F := filter_true_of_mem (fun E e => (dj E e).mono_right (singleton_subset_iff.mpr hx))
      unfold TransversalLeaf.residual; rw [same]
      conv_rhs => rw [←(image_id : F.image id=F)]
      exact image_congr (fun E e => sdiff_eq_self_of_disjoint (dj E e))
    have lo := single_leaf_one_representative_weight s hs F B sz
    have eq : ∑ x∈B,TransversalLeaf.value s F B {x}=(s:ℝ)*uniform_minimal_transversal_weight s F := by
      calc _ = ∑ _∈B,uniform_minimal_transversal_weight s F := sum_congr rfl reg
           _ = _ := by simp [sz]
    rw [eq] at lo; convert lo using 1 <;> field_simp
theorem safe_family (s : ℕ) (hs : 0 < s) (B C : Finset (Finset V))
    (sz : ∀ E∈B,E.card=s) (pair : ∀ E∈B,∀ R∈B,E≠R → Disjoint E R)
    (sep : ∀ E∈C,∀ R∈B,E⊆R ∨ Disjoint E R) :
    uniform_minimal_transversal_weight s C ≤ uniform_minimal_transversal_weight s (B∪C) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert R B nr ih =>
    have bb := subset_insert R B
    have prev := ih (fun _ e => sz _ (bb e)) (fun E e K k => pair E (bb e) K (bb k)) (fun E e K k => sep E e K (bb k))
    rw [insert_union]
    refine prev.trans (safe_row s hs _ R (sz R (mem_insert_self ..)) ?_)
    intro E e
    rcases mem_union.mp e with eb|ec
    · exact Or.inr (pair E (bb eb) R (mem_insert_self ..) (fun er => nr (er ▸ eb)))
    · exact sep E ec R (mem_insert_self ..)
theorem row_packing_probability (s : ℕ) (hs : 0 < s) (B G : Finset (Finset V))
    (sz : ∀ E∈B,E.card=s) (pair : ∀ E∈B,∀ R∈B,E≠R → Disjoint E R)
    (sep : ∀ E∈G,∀ R∈B,Disjoint E R ∨ E∩B.biUnion id⊆R) :
    avg (1/(s:ℝ)) univ (fun T => flag (hits G T)) ≤ uniform_minimal_transversal_weight s (B∪G) := by
  classical
  let U := B.biUnion id
  let D := (univ : Finset V)\U
  let q := 1/(s:ℝ)
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have q1 : q ≤ 1 := (div_le_one (by exact_mod_cast hs)).mpr (by exact_mod_cast hs)
  have split : D ∪ U=univ := sdiff_union_of_subset (subset_univ U)
  have dj : Disjoint D U := disjoint_sdiff_self_left
  have bu (E) (e : E∈B) : E⊆U := fun _ h => mem_biUnion.mpr ⟨E,e,h⟩
  rw [←split,factor _ D U _ dj]
  refine (mono q q0 q1 D (g:=TransversalLeaf.value s (B∪G) D) ?_).trans (marked_value_le s hs _ D)
  intro Q qd
  let C := TransversalLeaf.residual G D Q
  have dep (E : Finset V) : E\D=E∩U := by ext x; simp [D]
  have bclean (E) (e : E∈B) : Disjoint E Q := (dj.symm.mono_left (bu E e)).mono_right qd
  have ores : TransversalLeaf.residual B D Q=B := by
    unfold TransversalLeaf.residual
    rw [filter_true_of_mem bclean]
    conv_rhs => rw [←(image_id : B.image id=B)]
    exact image_congr (fun E e => (dep E).trans (inter_eq_left.mpr (bu E e)))
  have ar : TransversalLeaf.residual (B∪G) D Q=B∪C := by
    simp only [TransversalLeaf.residual,filter_union,image_union] at *; rw [ores]; rfl
  have sp (E) (e : E∈C) (R) (r : R∈B) : E⊆R ∨ Disjoint E R := by
    obtain ⟨Y,yy,rfl⟩ := mem_image.mp e
    rcases sep Y (mem_filter.mp yy).1 R r with h|h
    · exact Or.inr (h.mono_left sdiff_subset)
    · exact Or.inl ((dep Y) ▸ h)
  rw [TransversalLeaf.value,ar]
  refine ((congr_on q U (g := fun T => flag (hits C T)) ?_).le.trans (ordinary_cover_le_weight s hs C U)).trans (safe_family s hs B C sz pair sp)
  intro T tu; rw [(residual_hits (F:=G) (Q:=Q) (dj.symm.mono_left tu)).symm]
theorem separated_packing (s : ℕ) (hs : 0 < s) (B G : Finset (Finset V)) (D : Finset V)
    (sz : ∀ E∈B∪G,E.card=s) (pure : ∀ E∈B,Disjoint E D)
    (pair : ∀ E∈B,∀ R∈B,E≠R → Disjoint E R)
    (sep : ∀ E∈G,∀ R∈B,Disjoint E R ∨ E∩B.biUnion id⊆R) :
    (1-Real.exp (-1))^G.card ≤ poisson_leaf_core_objective s (B∪G) D := by
  classical
  apply poisson_coverage s hs _ G D (fun E e => sz E (mem_union_right _ e))
  intro Q qd
  let C := TransversalLeaf.residual G D Q
  have ores : TransversalLeaf.residual B D Q=B := by
    unfold TransversalLeaf.residual
    rw [filter_true_of_mem (fun E e => (pure E e).mono_right qd)]
    conv_rhs => rw [←(image_id : B.image id=B)]
    exact image_congr (fun E e => sdiff_eq_self_of_disjoint (pure E e))
  have ar : TransversalLeaf.residual (B∪G) D Q=B∪C := by
    simp only [TransversalLeaf.residual,filter_union,image_union] at *; rw [ores]; rfl
  rw [TransversalLeaf.value,ar]
  apply row_packing_probability s hs B C (fun E e => sz E (mem_union_left _ e)) pair
  intro E e R r
  obtain ⟨Y,yy,rfl⟩ := mem_image.mp e
  rcases sep Y (mem_filter.mp yy).1 R r with h|h
  · exact Or.inl (h.mono_left sdiff_subset)
  · exact Or.inr (fun x hx => h (mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩))
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem transversal_poisson_separated_packing_bound {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) (B G : Finset (Finset V)) (D : Finset V)
    (sz : ∀ E∈B∪G,E.card=s) (pure : ∀ E∈B,Disjoint E D)
    (pair : ∀ E∈B,∀ R∈B,E≠R → Disjoint E R)
    (sep : ∀ E∈G,∀ R∈B,Disjoint E R ∨ E∩B.biUnion id⊆R) :
    (1-Real.exp (-1))^G.card ≤ poisson_leaf_core_objective s (B∪G) D := by
  exact TransversalBernoulli.separated_packing s hs B G D sz pure pair sep
