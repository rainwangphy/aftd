import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicResidualExtension
import AFTD.Kb.GameTheoryEconomics.EpistemicSlotMatching
import AFTD.Kb.GameTheoryEconomics.EefxWithUnenviedTarget
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epistemic_partial_reservation

Topic: fair_division   Node: e98d31474c2a

Provenance: helper lemma. OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Use the deficient set of forward slots with r omitted. It must meet the unassigned slots, since all other slots have distinct assigned acceptors outside r. Rematch around a slot in the intersection and redistribute outside the deficient set.

Fix any finite profile of monotone valuations, an agent r, a partition P indexed by the agents and a set A of agents including r. Suppose each agent outside A has a factor-one forward EEFX certificate for their own part of P. Then there exists a complete allocation giving r exactly one of the parts indexed by A and giving each agent other than r a factor-one forward EEFX certificate. Reassignment is allowed.
-/

open JointCut Finset

theorem epistemic_partial_reservation {n m : ℕ} (v : ProfileM n m)
    (hv : ∀ i, is_monotone_valuation (v i)) (r : Fin n) (P : PartsM n m)
    (hp : Part P) (A : Finset (Fin n)) (hr : r ∈ A)
    (fixed0 : ∀ i, i ∉ A → is_alpha_eefx_bundle (v i) n 1 (P i)) :
    ∃ j ∈ A, ∃ σ : Fin m → Fin n, bundle_of σ r = P j ∧
      ∀ i, i ≠ r → is_alpha_eefx_bundle (v i) n 1 (bundle_of σ i) := by
  classical
  let E (i j) := is_alpha_eefx_bundle (v i) n 1 (P j)
  obtain ⟨B,rb,_,p,_,_,avoid,rematch⟩ := epistemic_slot_matching univ r (mem_univ _) E

  have meet : ∃ t ∈ B, p t ∈ A := by
    by_contra! miss
    have sub : B.image p ⊆ B.erase r := by
      intro j hj
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
      have out := miss t ht
      refine mem_erase.mpr ⟨fun e => out (e.symm ▸ hr),?_⟩
      by_contra h
      exact avoid _ (mem_univ _) h t ht (fixed0 _ out)
    have u := card_le_card sub
    rw [card_image_of_injective _ p.injective] at u
    exact (card_erase_lt_of_mem rb).not_ge u
  obtain ⟨t,ht,pt⟩ := meet
  let X := P ∘ p
  have hx : Part X := permute hp p
  obtain ⟨q,fixed,qr,paid⟩ := rematch t ht
  have reject : Reject v X (univ \ B) := by
    intro i hi j hj acc
    have jb : j ∈ B := by
      by_contra h
      exact hj (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    exact avoid i (mem_univ _) (mem_sdiff.mp hi).2 j jb acc.1
  obtain ⟨Z,hz,lock,sol⟩ := epistemic_residual_extension hv _ _ hx reject
  have eq (j) (hj : j ∈ B) : Z j = X j := lock j (fun h => (mem_sdiff.mp h).2 hj)
  have a := permute hz q
  obtain ⟨σ,hs⟩ := EpistemicBridge.realize _ a.1 a.2
  refine ⟨p t,pt,σ,by rw [hs,Function.comp_apply,qr,eq _ ht]; rfl,?_⟩
  intro i ne
  rw [hs,Function.comp_apply]
  by_cases ib : i ∈ B
  · rw [eq _ (kept fixed i ib)]
    exact paid i ib ne
  rw [fixed i ib]
  exact (sol i (mem_sdiff.mpr ⟨mem_univ _,ib⟩)).1
