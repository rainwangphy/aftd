import AFTD.Prelude
import AFTD.Kb.Tcs.ExistsTwoDistinctUnusedPositions
import AFTD.Kb.Tcs.RealizationPrescribedDifferencesStep

/-!
# realization_prescribed_differences_in_subset

Topic: combinatorics   Node: cd130c885235

Provenance: formalization of a published result. Source: arXiv:2612.26628 -- A proof of Snevily's rearrangement conjecture, Lemma 2

Let n and k be natural numbers, let a : Fin k → ZMod n, and let I be a finite subset of ZMod n with k + 1 ≤ I.card. Then there exists an injective map p : Fin k → ZMod n such that p i ∈ I for all i : Fin k and the map (fun i : Fin k => p i + a i) is injective.
-/

/-- Realization of prescribed differences in a subset of size at least k + 1 (Lemma 2 of arXiv:2612.26628). -/
theorem realization_prescribed_differences_in_subset (n k : ℕ)
    (a : Fin k → ZMod n) (I : Finset (ZMod n)) (hI : k + 1 ≤ I.card) :
    ∃ p : Fin k → ZMod n, Function.Injective p ∧ (∀ i : Fin k, p i ∈ I) ∧
      Function.Injective (fun i : Fin k => p i + a i) := by
  induction k with
  | zero =>
    refine ⟨fun x => x.elim0, ?_, ?_, ?_⟩
    · intro x; exact x.elim0
    · intro x; exact x.elim0
    · intro x; exact x.elim0
  | succ j ih =>
    have hI_j : j + 1 ≤ I.card := by omega
    have hI_2 : j + 2 ≤ I.card := by omega
    obtain ⟨p, hp_inj, hp_mem, hp_out⟩ := ih (fun i => a (Fin.castSucc i)) hI_j
    obtain ⟨s, t, hs, ht, hst, hs_notin, ht_notin⟩ := exists_two_distinct_unused_positions I j p hI_2
    exact realization_prescribed_differences_step n j a I p hp_inj hp_mem hp_out s t hs ht hst hs_notin ht_notin
