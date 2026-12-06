import AFTD.Prelude
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_one_strong_preimage_similarity

Topic: algorithms   Node: 993535e55b40

Provenance: helper lemma. OP-1304. Related work: arXiv:2611.08546, sections 1 and 6, and previously checked AFTD cube results.

The preimage of a one-strongly Euclidean set under a map multiplying every distance by a fixed positive scalar is one-strongly Euclidean in its domain.
-/

theorem ose_one_strong_preimage_similarity.{u} {Y X : Type u} [MetricSpace Y] [MetricSpace X]
    (f : Y → X) (s : ℝ) (hs : 0<s) (hf : ∀ a b,dist (f a) (f b)=s*dist a b)
    (U : Set X) (hU : IsOneStronglyEuclidean U) : IsOneStronglyEuclidean (f ⁻¹' U) := by
  intro y
  obtain ⟨H,_,_,_,g,hg⟩ := hU (f y)
  let l (z : (f ⁻¹' U ∪ {y} : Set Y)) : (U ∪ {f y} : Set X) := ⟨f z.val,by
    rcases z.property with h|h
    · exact Or.inl h
    · exact Or.inr (congrArg f (Set.mem_singleton_iff.mp h))⟩
  refine ⟨H,inferInstance,inferInstance,inferInstance,fun z => s⁻¹ • g (l z),isometry_iff_dist_eq.mpr ?_⟩
  intro a b
  rw [dist_smul₀,hg.dist_eq]
  change ‖s⁻¹‖*dist (f a.val) (f b.val)=dist a.val b.val
  rw [hf,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
