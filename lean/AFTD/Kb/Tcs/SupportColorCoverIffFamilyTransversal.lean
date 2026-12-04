import AFTD.Prelude
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence

/-!
# support_color_cover_iff_family_transversal

Topic: combinatorics   Node: d66397a663b1

Provenance: helper lemma. Finite support-cover counting toward arXiv:2612.00371, Conjecture 8.2.

A finite color set covers all active list indices exactly when it intersects every list in the family formed from the support classes.
-/

open Finset Classical
set_option maxHeartbeats 3000000

theorem support_color_cover_iff_family_transversal
    {I K C : Type*} [Fintype K] [Fintype C] [DecidableEq I] [DecidableEq K] [DecidableEq C]
    (J : Finset I) (support : K → Finset I) (valid : K → Finset C) (X : Finset (K × C)) :
    ts1521_color_cover J support valid X ↔
      ∀ E ∈ J.image (fun j => (Finset.univ : Finset (K × C)).filter
          (fun c => c.2 ∈ valid c.1 ∧ j ∈ support c.1)), (X ∩ E).Nonempty := by
  classical
  constructor
  · intro h E hE
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨c, hc, hv, hs⟩ := h j hj
    exact ⟨c, Finset.mem_inter.mpr ⟨hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hs⟩⟩⟩
  · intro h j hj
    let E := (Finset.univ : Finset (K × C)).filter
      (fun c => c.2 ∈ valid c.1 ∧ j ∈ support c.1)
    have hE : E ∈ J.image (fun j => (Finset.univ : Finset (K × C)).filter
        (fun c => c.2 ∈ valid c.1 ∧ j ∈ support c.1)) := Finset.mem_image.mpr ⟨j,hj,rfl⟩
    obtain ⟨c, hc⟩ := h E hE
    have hc' := Finset.mem_inter.mp hc
    have hvalid := (Finset.mem_filter.mp hc'.2).2
    exact ⟨c, hc'.1, hvalid.1, hvalid.2⟩
