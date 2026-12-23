import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsBlockSelection
import AFTD.Kb.GameTheoryEconomics.MmsCoverGraphs
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingExtension
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_cover_graphs_necessary

Topic: fair_division   Node: f8b4d7d3b647

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Universal block selection for n agents implies the existence of a finite family of class-labeled graphs with the two coloring properties.
-/

theorem mms_cover_graphs_necessary {n : ℕ} (h : mms_block_selection n) :
    mms_cover_graphs n := by
  classical
  let m := Fintype.card (Fin n → Fin n)
  let p : Fin m ≃ (Fin n → Fin n) := (Fintype.equivFin _).symm
  let P := fun i (x : Fin m) => p x i
  let V := (Fin m → Fin n) × (Fin n → Fin n)
  let E := fun (i : Fin n) (u v : V) =>
    u.2 i = v.2 i ∧ ∀ x : Fin m, P i x = u.2 i → u.1 x = i ∨ v.1 x = i
  refine ⟨V,inferInstance,Prod.snd,E,?_,?_,?_⟩
  · rintro i u v ⟨ha,hb⟩
    exact ⟨ha,ha.symm,fun x hx => (hb x (hx.trans ha.symm)).symm⟩
  · intro f
    by_contra no
    let F := fun (i j : Fin n) (S : Finset (Fin m)) =>
      ∃ u : V, f u = i ∧ u.2 i = j ∧ S = bundle_of (P i) j \ bundle_of u.1 i
    have build (i j : Fin n) : ∃ W, mms_self_dual (bundle_of (P i) j) W ∧
        ∀ S, F i j S → W S := by
      apply mms_intersecting_extension
      · obtain ⟨x,hx⟩ := p.surjective (fun _ => j)
        exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrFun hx i⟩⟩
      · rintro S ⟨u,_,_,rfl⟩
        exact Finset.sdiff_subset
      · rintro S T ⟨u,hu,hu',rfl⟩ ⟨v,hv,hv',rfl⟩ hd
        apply no
        refine ⟨i,u,v,hu,hv,hu'.trans hv'.symm,?_⟩
        intro x hx
        have hmem : x ∈ bundle_of (P i) j :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.trans hu'⟩
        by_contra! hn
        exact Finset.disjoint_left.mp hd
          (Finset.mem_sdiff.mpr ⟨hmem,fun hh => hn.1 (Finset.mem_filter.mp hh).2⟩)
          (Finset.mem_sdiff.mpr ⟨hmem,fun hh => hn.2 (Finset.mem_filter.mp hh).2⟩)
    choose W hw hf using build
    obtain ⟨σ,hs⟩ := h m P W hw
    choose b hb using hs
    let u : V := (σ,b)
    let i := f u
    exact ((hw i (b i)).2 _).mp (hb i)
      (hf i (b i) _ ⟨u,rfl,rfl,rfl⟩)
  · intro g
    obtain ⟨x,hx⟩ := p.surjective g
    exact ⟨fun u => u.1 x,fun i u v he ha => he.2 x ((congrFun hx i).trans ha.symm)⟩
