import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.SingleLeafPoissonCoreLowerBound
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound

/-!
# uniform_transversal_short_row_extension_bound

Topic: combinatorics   Node: a1dfe82280c7

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

For any family with all row sizes at most s and any chosen color set C, the total weight of minimal transversals containing C is at most s raised to minus |C|. More generally the weight with prescribed intersection X on a palette B is at most s to minus |X| times the outside residual weight.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem trim_minimal {F : Finset (Finset V)} {T : Finset V} (ht : T∈minima F) (B : Finset V) :
    T\B ∈ minima (TransversalLeaf.residual F B (T ∩ B)) := by
  classical
  obtain ⟨_,hitT,small⟩ := mem_filter.mp ht
  have eq : T ∩ B ∪ (T\B) = T := by ext x; simp; tauto
  refine mem_filter.mpr ⟨mem_univ _,(residual_hits disjoint_sdiff_self_left).mpr (by rw [eq]; exact hitT),?_⟩
  intro P hp ph
  have d : Disjoint P B := disjoint_sdiff_self_left.mono_left hp.le
  have hit' := (residual_hits d).mp ph
  apply small _ _ hit'
  refine Finset.ssubset_iff_subset_ne.mpr ⟨union_subset inter_subset_left (hp.le.trans sdiff_subset),?_⟩
  intro e
  apply hp.ne
  ext x
  constructor
  · exact fun hx => hp.le hx
  · intro h
    rcases mem_sdiff.mp h with ⟨xt,xb⟩
    rcases mem_union.mp (e.symm ▸ xt) with x0|x1
    · exact False.elim (xb (mem_inter.mp x0).2)
    · exact x1
theorem fiber_bound (s : ℕ) (F : Finset (Finset V)) (B X : Finset V) :
    ∑ T∈(minima F).filter (fun T => T∩B=X), (1/(s:ℝ))^T.card ≤
      (1/(s:ℝ))^X.card*TransversalLeaf.value s F B X := by
  classical
  let H := (minima F).filter (fun T => T∩B=X)
  let f (T : Finset V) := T\B
  have sub : H.image f ⊆ minima (TransversalLeaf.residual F B X) := by
    intro U h
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    obtain ⟨hm,e⟩ := mem_filter.mp ht
    simpa [f,e] using trim_minimal hm B
  have inj : Set.InjOn f (↑H) := by
    intro T ht U hu eq
    have t := (mem_filter.mp ht).2
    have u := (mem_filter.mp hu).2
    have e1 : T∩B=U∩B := t.trans u.symm
    change T\B=U\B at eq
    ext x; by_cases xb : x∈B
    · simpa [xb] using Finset.ext_iff.mp e1 x
    · simpa [xb] using Finset.ext_iff.mp eq x
  have cx (T) (ht : T∈H) : T.card=X.card+(f T).card := by
    have h := card_sdiff_add_card_inter T B
    rw [(mem_filter.mp ht).2] at h; change T.card=X.card+(T\B).card; omega
  rw [TransversalLeaf.value,weight_eq,mul_sum]
  calc _ = ∑ U∈H.image f,(1/(s:ℝ))^X.card*(1/(s:ℝ))^U.card := by
             rw [sum_image inj]; apply sum_congr rfl; intro T ht; rw [cx T ht,pow_add]
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

theorem extension_bound (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (hF : ∀ E∈F,E.card≤ s)
    (C : Finset V) :
    ∑ T∈(minima F).filter (fun T => C⊆T),(1/(s:ℝ))^T.card ≤ (1/(s:ℝ))^C.card := by
  classical
  have b := fiber_bound s F C C
  have e : (minima F).filter (fun T => T∩C=C) = (minima F).filter (fun T => C⊆T) := by
    ext T; simp [inter_eq_right]
  rw [e] at b
  have hb : TransversalLeaf.value s F C C≤1 := (TransversalLeaf.bounded_weight s hs _
    (fun R hr => by obtain ⟨E,he,rfl⟩ := mem_image.mp hr; exact (card_le_card sdiff_subset).trans (hF _ (mem_filter.mp he).1))).2
  exact b.trans (mul_le_of_le_one_right (by positivity) hb)

theorem private_witness {F : Finset (Finset V)} {T : Finset V} (ht : T∈minima F) {x : V} (xt : x∈T) :
    ∃ E∈F,T∩E={x} := by
  classical
  obtain ⟨_,hitT,small⟩ := mem_filter.mp ht
  have missing := small _ (erase_ssubset xt)
  simp only [hits,not_forall,not_not] at missing
  obtain ⟨E,he,dis⟩ := missing
  obtain ⟨y,yt,ye⟩ := not_disjoint_iff.mp (hitT E he)
  have unique (z) (zt : z∈T) (ze : z∈E) : z=x := by
    by_contra h; exact disjoint_left.mp dis (mem_erase.mpr ⟨h,zt⟩) ze
  have yx := unique y yt ye
  refine ⟨E,he,?_⟩
  ext z; simp only [mem_inter,mem_singleton]
  constructor
  · rintro ⟨zt,ze⟩; exact unique z zt ze
  · rintro rfl; exact ⟨xt,yx ▸ ye⟩
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem uniform_transversal_short_row_extension_bound {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (hF : ∀ E∈F,E.card≤ s)
    (C : Finset V) :
    ∑ T∈(minima F).filter (fun T => C⊆T),(1/(s:ℝ))^T.card ≤ (1/(s:ℝ))^C.card := by
  exact TransversalBernoulli.extension_bound s hs F hF C
