import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalPoissonCoreProfileCongruence
import AFTD.Kb.Tcs.UniformTransversalUniformCloneInvariance
import AFTD.Kb.Tcs.UniformTransversalWeightInjectiveRelabel
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.Weight

/-!
# transversal_poisson_core_clone_invariance

Topic: combinatorics   Node: 42469b1d4efc

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

Cloning each color n times and scaling both the designated palette and the normalization preserves the marked Poisson objective exactly. An injective relabeling with extra invisible designated colors likewise preserves it.
-/

open Finset
namespace TransversalClone
open scoped Classical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
theorem poisson_clone (n s : ℕ) (hn : 0 < n) (F : Finset (Finset V)) (D : Finset V) :
    poisson_leaf_core_objective (n*s) (F.image (row n)) (row n D) = poisson_leaf_core_objective s F D := by
  classical
  conv_rhs => rw [←(Finset.image_id : F.image id = F)]
  apply TransversalCoreProfile.profile_congr
  · intro T _
    have inter : row n D ∩ T.biUnion (row n) = row n (D ∩ T.biUnion id) := by
      ext ⟨x,j⟩; simp [row]
    rw [inter]; simp [row,card_product]; push_cast; field_simp
  · intro U
    have eq : U.image (fun i => row n i \ row n D) = (U.image (fun i => i\D)).image (row n) := by
      rw [image_image]; apply image_congr; intro E _; ext ⟨x,j⟩; simp [row]
    rw [eq,weight n s hn]; rfl
theorem poisson_embed (s : ℕ) (F : Finset (Finset V)) (D : Finset V) (H : Finset W)
    (f : V → W) (hf : Function.Injective f) (hd : ∀ x,f x∈H ↔ x∈D) :
    poisson_leaf_core_objective s (F.image (fun E => E.image f)) H=poisson_leaf_core_objective s F D := by
  classical
  conv_rhs => rw [←(Finset.image_id : F.image id = F)]
  apply TransversalCoreProfile.profile_congr
  · intro T _
    have inter : H ∩ T.biUnion (fun E => E.image f)=(D∩T.biUnion id).image f := by
      ext y
      constructor
      · intro h
        obtain ⟨yh,yt⟩ := mem_inter.mp h
        obtain ⟨E,e,ey⟩ := mem_biUnion.mp yt
        obtain ⟨x,xe,rfl⟩ := mem_image.mp ey
        exact mem_image.mpr ⟨x,mem_inter.mpr ⟨(hd x).mp yh,mem_biUnion.mpr ⟨E,e,xe⟩⟩,rfl⟩
      · intro h
        obtain ⟨x,xx,rfl⟩ := mem_image.mp h
        obtain ⟨xd,xx⟩ := mem_inter.mp xx; obtain ⟨E,e,xe⟩ := mem_biUnion.mp xx
        exact mem_inter.mpr ⟨(hd x).mpr xd,mem_biUnion.mpr ⟨E,e,mem_image_of_mem f xe⟩⟩
    rw [inter,card_image_of_injective _ hf]
  · intro U
    have eq : U.image (fun E => E.image f \ H) = (U.image (fun E => E\D)).image (fun E => E.image f) := by
      rw [image_image]; apply image_congr; intro E _; ext y
      constructor
      · intro h; obtain ⟨ey,yh⟩ := mem_sdiff.mp h; obtain ⟨x,xe,rfl⟩ := mem_image.mp ey
        exact mem_image_of_mem _ (mem_sdiff.mpr ⟨xe,fun xd => yh ((hd x).mpr xd)⟩)
      · intro h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_sdiff.mp hx).1,fun xh => (mem_sdiff.mp hx).2 ((hd x).mp xh)⟩
    rw [eq,uniform_transversal_weight_injective_relabel s _ f hf]; rfl
end TransversalClone

open TransversalClone Finset in
open scoped Classical in
theorem transversal_poisson_core_clone_invariance {V : Type*} [Fintype V] [DecidableEq V] (n s : ℕ) (hn : 0 < n) (F : Finset (Finset V)) (D : Finset V) :
    poisson_leaf_core_objective (n*s) (F.image (row n)) (row n D) = poisson_leaf_core_objective s F D := by
  exact TransversalClone.poisson_clone n s hn F D
