import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFourProfileCut

/-!
# not_ulam_four_profile_pairing

Topic: combinatorics   Node: 0f724097c937

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/rotation-3959.md

No permutation of the profiles of nine ordinary letters among five gaps permits a transport at every profile where each displacement has magnitude at least two and at most one cell is used for each of the displacements +2 and −2.
-/

open UFourHall

theorem not_ulam_four_profile_pairing : ¬ UFourHall.Pairing := by
  obtain ⟨big,tiny,inj,cut⟩ := ulam_four_profile_cut
  rintro ⟨e, he⟩
  have separate (p q : Ticket) : e (pack p) ≠ pack q := by
    intro eq
    obtain ⟨w, hw⟩ := he (pack p)
    rw [eq] at hw
    exact cut p q ⟨w,hw⟩
  let g : Ticket ⊕ Ticket → Profile := Sum.elim pack (e ∘ pack)
  have hg : Function.Injective g := by
    rintro (p | p) (q | q) h
    · exact congrArg Sum.inl (inj h)
    · exact (separate q p h.symm).elim
    · exact (separate p q h).elim
    · exact congrArg Sum.inr (inj (e.injective h))
  have count := Fintype.card_le_of_injective g hg
  rw [Fintype.card_sum, tiny, big] at count
  omega
