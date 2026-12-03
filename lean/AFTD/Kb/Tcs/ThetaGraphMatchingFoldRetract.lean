import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# theta_graph_matching_fold_retract

Topic: combinatorics   Node: 04c52ab844f3

Provenance: helper lemma. Proposed independent boundary retracts for odd-scale cube Čech complexes, OP-2862; arXiv:2212.05871 and arXiv:2309.06222 for context; experiment 48711.

Let C be an independent dominating set of a finite simple graph. Let f inject C into its complement, with image independent and every edge from C to its image joining a vertex to its own image. Fold each vertex of C onto its image and fix all other vertices. Every proper subset of the complement of C misses an edge, the fold fixes the complement, and the image under the fold of any set missing an edge is a proper subset of the complement.
-/

namespace CubeFoldIn1460
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def fold (C : Finset V) (f : V → V) (x : V) : V := if x ∈ C then f x else x

theorem fiber_singleton (C : Finset V) (f : V → V) (y : V)
    (hyC : y ∉ C) (hyD : y ∉ C.image f) :
    ∀ x, fold C f x = y → x = y := by
  intro x h
  by_cases hx : x ∈ C
  · have : f x = y := by simpa [fold, hx] using h
    exact False.elim (hyD (mem_image.mpr ⟨x, hx, this⟩))
  · simpa [fold, hx] using h

theorem fiber_pair (C : Finset V) (f : V → V) (u : V)
    (hu : u ∈ C) (hf : f u ∉ C)
    (hinj : ∀ x ∈ C, ∀ y ∈ C, f x = f y → x = y) :
    ∀ x, fold C f x = f u → x = u ∨ x = f u := by
  intro x h
  by_cases hx : x ∈ C
  · left
    exact hinj x hx u hu (by simpa [fold, hx] using h)
  · right
    simpa [fold, hx] using h

theorem edge_has_fiber (G : SimpleGraph V) (C : Finset V) (f : V → V)
    (hf : ∀ x ∈ C, f x ∉ C)
    (hinj : ∀ x ∈ C, ∀ y ∈ C, f x = f y → x = y)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y)
    (hD : ∀ x ∈ C.image f, ∀ y ∈ C.image f, ¬ G.Adj x y)
    (hcross : ∀ x ∈ C, ∀ y ∈ C, G.Adj x (f y) → x = y)
    (u v : V) (huv : G.Adj u v) :
    ∃ y, y ∉ C ∧ ∀ x, fold C f x = y → x = u ∨ x = v := by
  have one : ∀ a b, G.Adj a b → a ∈ C → b ∉ C →
      ∃ y, y ∉ C ∧ ∀ x, fold C f x = y → x = a ∨ x = b := by
    intro a b hab ha hb
    by_cases hbD : b ∈ C.image f
    · obtain ⟨c, hc, hcb⟩ := mem_image.mp hbD
      have hac : a = c := hcross a ha c hc (hcb ▸ hab)
      have hb_eq : f a = b := by simpa [hac] using hcb
      refine ⟨b, hb, ?_⟩
      intro x hx
      have hp := fiber_pair C f a ha (hf a ha) hinj x (by simpa [hb_eq] using hx)
      exact hp.imp_right (by intro he; simpa [hb_eq] using he)
    · refine ⟨b, hb, ?_⟩
      intro x hx
      exact Or.inr (fiber_singleton C f b hb hbD x hx)
  by_cases hu : u ∈ C
  · have hv : v ∉ C := fun hv => hC u hu v hv huv
    exact one u v huv hu hv
  · by_cases hv : v ∈ C
    · obtain ⟨y, hy, hyf⟩ := one v u huv.symm hv hu
      exact ⟨y, hy, fun x hx => (hyf x hx).symm⟩
    · by_cases huD : u ∈ C.image f
      · have hvD : v ∉ C.image f := fun hvD => hD u huD v hvD huv
        exact ⟨v, hv, fun x hx => Or.inr (fiber_singleton C f v hv hvD x hx)⟩
      · exact ⟨u, hu, fun x hx => Or.inl (fiber_singleton C f u hu huD x hx)⟩

def thetaFace (G : SimpleGraph V) (F : Finset V) : Prop :=
  ∃ u v, G.Adj u v ∧ u ∉ F ∧ v ∉ F

theorem fold_theta_retract (G : SimpleGraph V) (C : Finset V) (f : V → V)
    (hf : ∀ x ∈ C, f x ∉ C)
    (hinj : ∀ x ∈ C, ∀ y ∈ C, f x = f y → x = y)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y)
    (hD : ∀ x ∈ C.image f, ∀ y ∈ C.image f, ¬ G.Adj x y)
    (hcross : ∀ x ∈ C, ∀ y ∈ C, G.Adj x (f y) → x = y)
    (hdom : ∀ y, y ∉ C → ∃ c ∈ C, G.Adj y c) :
    (∀ F : Finset V, F ⊂ univ \ C → thetaFace G F) ∧
    (∀ x, fold C f x ∈ univ \ C) ∧
    (∀ x ∈ univ \ C, fold C f x = x) ∧
    (∀ F : Finset V, thetaFace G F → F.image (fold C f) ⊂ univ \ C) := by
  have hrange : ∀ x, fold C f x ∈ univ \ C := by
    intro x
    by_cases hx : x ∈ C
    · simpa [fold, hx] using hf x hx
    · simpa [fold, hx] using hx
  refine ⟨?_, hrange, ?_, ?_⟩
  · intro F hF
    obtain ⟨y, hyM, hyF⟩ := exists_of_ssubset hF
    have hyC : y ∉ C := by simpa using hyM
    obtain ⟨c, hc, hyc⟩ := hdom y hyC
    have hcF : c ∉ F := by
      intro hcF
      have hcM := hF.subset hcF
      have : c ∉ C := by simpa using hcM
      exact this hc
    exact ⟨y, c, hyc, hyF, hcF⟩
  · intro x hx
    have hxC : x ∉ C := by simpa using hx
    simp [fold, hxC]
  · intro F hF
    obtain ⟨u, v, huv, huF, hvF⟩ := hF
    obtain ⟨y, hyC, hfiber⟩ := edge_has_fiber G C f hf hinj hC hD hcross u v huv
    have hsub : F.image (fold C f) ⊆ univ \ C := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact hrange x
    apply (ssubset_iff_of_subset hsub).mpr
    refine ⟨y, by simpa using hyC, ?_⟩
    intro hy
    obtain ⟨x, hxF, hxy⟩ := mem_image.mp hy
    rcases hfiber x hxy with hxu | hxv
    · exact huF (hxu ▸ hxF)
    · exact hvF (hxv ▸ hxF)

end CubeFoldIn1460

theorem theta_graph_matching_fold_retract {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) (f : V → V)
    (hf : ∀ x ∈ C, f x ∉ C)
    (hinj : ∀ x ∈ C, ∀ y ∈ C, f x = f y → x = y)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y)
    (hD : ∀ x ∈ C.image f, ∀ y ∈ C.image f, ¬ G.Adj x y)
    (hcross : ∀ x ∈ C, ∀ y ∈ C, G.Adj x (f y) → x = y)
    (hdom : ∀ y, y ∉ C → ∃ c ∈ C, G.Adj y c) :
    (∀ F : Finset V, F ⊂ Finset.univ \ C → ∃ u v, G.Adj u v ∧ u ∉ F ∧ v ∉ F) ∧
    (∀ x, (if x ∈ C then f x else x) ∈ Finset.univ \ C) ∧
    (∀ x ∈ Finset.univ \ C, (if x ∈ C then f x else x) = x) ∧
    (∀ F : Finset V, (∃ u v, G.Adj u v ∧ u ∉ F ∧ v ∉ F) → F.image (fun x => if x ∈ C then f x else x) ⊂ Finset.univ \ C) := by
  exact CubeFoldIn1460.fold_theta_retract G C f hf hinj hC hD hcross hdom
