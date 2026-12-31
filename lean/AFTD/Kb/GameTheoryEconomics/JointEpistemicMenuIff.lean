import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfClosedMenu
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# joint_epistemic_menu_iff

Topic: fair_division   Node: 12f865171c6c

Provenance: helper lemma. OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Converse to the deletion test of eefx_reverse_menu. See experiments 95777 and 95800.

Fix all valuations except that of r. A nonempty deletion-closed menu of valid allocations exists precisely when every normalized monotone row for r admits a valid allocation in which r herself has actual EFX. Validity requires known forward certificates, reverse feasibility for r and a reverse certificate for each known target against known observers while fixing both the target and r.
-/

namespace EpistemicMenu
open Finset
open scoped Classical

variable {n m : ℕ}

theorem rank {v : Fin n → Finset (Fin m) → ℝ} {r : Fin n}
    (C : Finset (Fin m → Fin n)) (ok : ∀ σ ∈ C, Valid v r σ)
    (bad : ¬∃ D, Closed v r D) :
    ∃ u : Finset (Fin m) → ℝ, is_monotone_valuation u ∧ u ∅ = 0 ∧
      ∀ σ ∈ C, ∃ j, j ≠ r ∧ ∃ g ∈ bundle_of σ j,
        u (bundle_of σ r) < u ((bundle_of σ j).erase g) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hc : C.Nonempty
    · have stuck : ¬∀ σ ∈ C, ∀ j : Fin n, j ≠ r → ∀ g ∈ bundle_of σ j,
          ∃ τ ∈ C, (bundle_of σ j).erase g ⊆ bundle_of τ r :=
        fun h => bad ⟨C,hc,ok,h⟩
      push Not at stuck
      obtain ⟨ρ,hr,j,ne,g,hg,miss⟩ := stuck
      obtain ⟨u,mon,zero,win⟩ := ih (C.erase ρ) (erase_ssubset hr)
        (fun σ hσ => ok σ (mem_of_mem_erase hσ))
      let seen (S : Finset (Fin m)) := ∃ τ ∈ C, S ⊆ bundle_of τ r
      let w (S : Finset (Fin m)) := if seen S then u S else u univ + 1
      have le (S : Finset (Fin m)) : u S ≤ w S := by
        unfold w
        split
        · exact le_rfl
        · exact (mon.2 S _ (subset_univ _)).trans (by linarith)
      have wz : w ∅ = 0 := (if_pos (show seen ∅ from ⟨ρ,hr,empty_subset _⟩)).trans zero
      refine ⟨w,⟨wz.ge,?_⟩,wz,?_⟩
      · intro A B hab
        by_cases ha : seen A
        · rw [show w A = u A from if_pos ha]
          exact (mon.2 A B hab).trans (le B)
        · have hb : ¬seen B := by
            rintro ⟨τ,hτ,h⟩
            exact ha ⟨τ,hτ,hab.trans h⟩
          simp only [w,if_neg ha,if_neg hb,le_refl]
      · intro σ hs
        have he : w (bundle_of σ r) = u (bundle_of σ r) :=
          if_pos (show seen (bundle_of σ r) from ⟨σ,hs,Subset.refl _⟩)
        rw [he]
        by_cases h : σ = ρ
        · subst σ
          have no : ¬ seen ((bundle_of ρ j).erase g) := by
            rintro ⟨τ,hτ,hsub⟩
            exact miss τ hτ hsub
          refine ⟨j,ne,g,hg,?_⟩
          rw [show w ((bundle_of ρ j).erase g) = u univ + 1 from if_neg no]
          exact (mon.2 _ _ (subset_univ _)).trans_lt (by linarith)
        · obtain ⟨k,nk,b,hb,hb'⟩ := win σ (mem_erase.mpr ⟨h,hs⟩)
          exact ⟨k,nk,b,hb,hb'.trans_le (le _)⟩
    · rw [not_nonempty_iff_eq_empty.mp hc]
      exact ⟨fun _ => 0,⟨le_rfl,fun _ _ _ => le_rfl⟩,rfl,fun σ h => (notMem_empty _ h).elim⟩

end EpistemicMenu

theorem joint_epistemic_menu_iff {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (r : Fin n) :
    (∃ C, EpistemicMenu.Closed v r C) ↔
    (∀ u : Finset (Fin m) → ℝ, is_monotone_valuation u → u ∅ = 0 →
      ∃ σ : Fin m → Fin n, EpistemicMenu.Valid v r σ ∧
        ∀ j, j ≠ r → ∀ g ∈ bundle_of σ j,
          u ((bundle_of σ j).erase g) ≤ u (bundle_of σ r)) := by
  classical
  constructor
  · rintro ⟨C,h,valid,closed⟩ u hu _
    obtain ⟨σ,hσ,best⟩ := Finset.exists_max_image C (fun τ => u (bundle_of τ r)) h
    refine ⟨σ,valid σ hσ,?_⟩
    intro j ne g hg
    obtain ⟨τ,hτ,inc⟩ := closed σ hσ j ne g hg
    exact (hu.2 _ _ inc).trans (best τ hτ)
  · intro all
    by_contra h
    obtain ⟨u,hu,hz,loss⟩ := EpistemicMenu.rank
      (Finset.univ.filter (EpistemicMenu.Valid v r)) (fun _ hx => (Finset.mem_filter.mp hx).2) h
    obtain ⟨σ,ok,fair⟩ := all u hu hz
    obtain ⟨j,ne,g,hg,lt⟩ := loss σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩)
    exact lt.not_ge (fair j ne g hg)
