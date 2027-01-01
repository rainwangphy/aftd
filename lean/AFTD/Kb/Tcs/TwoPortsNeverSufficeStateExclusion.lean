import AFTD.Prelude
import AFTD.Kb.Tcs.IsPovm
import AFTD.Kb.Tcs.PortProj1
import AFTD.Kb.Tcs.PortProj2
import AFTD.Kb.Tcs.EmbedA1c
import AFTD.Kb.Tcs.EmbedC
import AFTD.Kb.Tcs.EmbedCBellProjZero
import AFTD.Kb.Tcs.TwoPortBranchAnnihilatesBell
import AFTD.Kb.Tcs.BellProj

/-!
# two_ports_never_suffice_state_exclusion

Topic: quantum   Node: 809c99702033

Provenance: formalization of a published result. Source: arXiv:2612.48981 Lemma 2

Two ports never suffice for exact state exclusion (Lemma 2 of arXiv:2612.48981): for any natural number d with 2 ≤ d and any finite types B and A with B nonempty, there do not exist a POVM E indexed by B on Fin d, a family of positive semidefinite operators M indexed by B and A on Fin d × Fin d with ∑ α, M β α = embed_c d (E β), and positive semidefinite branch effects G₁, G₂ indexed by B and A on Fin d × Fin d × Fin d such that G₁ β α + G₂ β α = embed_a1c d (M β α), G₁ β α * port_proj_1 d = 0, and G₂ β α * port_proj_2 d = 0.
-/

open scoped ComplexOrder in
/-- Two ports never suffice for exact state exclusion in port-based teleportation (Lemma 2 of arXiv:2612.48981). -/
theorem two_ports_never_suffice_state_exclusion (d : ℕ) (hd : 2 ≤ d)
    {B A : Type} [Fintype B] [Nonempty B] [Fintype A]
    (E : B → Matrix (Fin d) (Fin d) ℂ)
    (hE_povm : is_povm d E)
    (M : B → A → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hM_pos : ∀ β α, (M β α).PosSemidef)
    (hM_sum : ∀ β, ∑ α, M β α = embed_c d (E β))
    (G₁ G₂ : B → A → Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
    (hG₁_pos : ∀ β α, (G₁ β α).PosSemidef)
    (hG₂_pos : ∀ β α, (G₂ β α).PosSemidef)
    (hG_sum : ∀ β α, G₁ β α + G₂ β α = embed_a1c d (M β α))
    (hG₁_orth : ∀ β α, G₁ β α * port_proj_1 d = 0)
    (hG₂_orth : ∀ β α, G₂ β α * port_proj_2 d = 0) :
    False := by
  have hM_ann : ∀ β α, M β α * bell_proj d = 0 := by
    intro β α
    exact two_port_branch_annihilates_bell d hd (M β α) (G₁ β α) (G₂ β α)
      (hG₁_pos β α) (hG₂_pos β α) (hG_sum β α) (hG₁_orth β α) (hG₂_orth β α)
  have hE_zero : ∀ β, E β = 0 := by
    intro β
    apply embed_c_bell_proj_zero d
    rw [← hM_sum β, Finset.sum_mul]
    simp [hM_ann β]
  have h_sum : ∑ β, E β = 0 := by
    simp [hE_zero]
  have h_one : (1 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
    rw [← hE_povm.2, h_sum]
  have h00 := congr_fun (congr_fun h_one ⟨0, by omega⟩) ⟨0, by omega⟩
  simp at h00
