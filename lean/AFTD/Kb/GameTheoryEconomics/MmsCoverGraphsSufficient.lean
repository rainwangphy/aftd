import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsBlockSelection
import AFTD.Kb.GameTheoryEconomics.MmsCoverGraphs
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mms_cover_graphs_sufficient

Topic: fair_division   Node: 398113aeede5

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

A disjoint-cover graph certificate for n agents suffices to allocate one win each for any partition profile with monotone self-dual class rules.
-/

theorem mms_cover_graphs_sufficient {n : ℕ} (h : mms_cover_graphs n) :
    mms_block_selection n := by
  classical
  obtain ⟨V,_,a,E,he,hfail,hgood⟩ := h
  intro m P W hw
  choose give hg using hgood
  let σ := fun (v : V) (x : Fin m) => give (fun i => P i x) v
  by_contra! no
  have bad (v : V) : ∃ i, ¬ W i (a v i) (bundle_of (σ v) i) := by
    obtain ⟨i,hi⟩ := no (σ v)
    exact ⟨i,hi _⟩
  choose f hf using bad
  obtain ⟨i,u,v,hu,hv,hed⟩ := hfail f
  have h₁ := hf u
  have h₂ := hf v
  rw [hu] at h₁
  rw [hv,← (he i u v hed).1] at h₂
  apply h₂
  have hwin : W i (a u i) (bundle_of (P i) (a u i) \ bundle_of (σ u) i) :=
    Classical.byContradiction fun hneg => h₁ ((hw i (a u i)).2 _ |>.mpr hneg)
  refine (hw i (a u i)).1 _ _ ?_ hwin
  intro x hx
  obtain ⟨hlabel,hn⟩ := Finset.mem_sdiff.mp hx
  have heq : P i x = a u i := (Finset.mem_filter.mp hlabel).2
  rcases hg (fun j => P j x) i u v hed heq.symm with hu | hv
  · exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)).elim
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
