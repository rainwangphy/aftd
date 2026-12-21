import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSimultaneousHighObstructions
import AFTD.Kb.GameTheoryEconomics.EpmmsObstructingTriple
import AFTD.Kb.GameTheoryEconomics.EpmmsPeakForcesHighFailure
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide

/-!
# exact_epmms_two_dividers_with_transitive_voters

Topic: fair_division   Node: 8dc4038f66ef

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

Choose two voters. Each other voter except possibly one must either accept every bundle accepted by one of the two voters, or have no nontransitive failure A to B to C between disjoint bundles where both A and B are rejected. Then exact EPMMS exists for arbitrary agent and good counts.
-/

set_option maxHeartbeats 2000000
open E3130 Finset
namespace E3130
variable {n m : ℕ}
def covers (u : Fin n → Fin m → ℝ) (k i : Fin n) := ∀ b, takes u i b → takes u k b
def transitiveRejections (u : Fin n → Fin m → ℝ) (k : Fin n) :=
  ∀ A B C, ¬ takes u k A → ¬ takes u k B → ¬ barrier (u k) A B C
lemma cover_nb {u : Fin n → Fin m → ℝ} {k i : Fin n} {T : Finset (Slot n m)}
    (h : covers u k i) (hi : i ∈ nb (votes u) T) : k ∈ nb (votes u) T := by
  obtain ⟨b,hb,w⟩ := mem_biUnion.mp hi
  exact incl hb (voter.mpr (h _ (voter.mp w)))
end E3130

theorem exact_epmms_two_dividers_with_transitive_voters {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (i j r : Fin n)
    (h : ∀ k, k = r ∨ covers u k i ∨ covers u k j ∨ transitiveRejections u k) :
    ∃ σ : Fin m → Fin n, is_alpha_epmms_goods 1 u σ := by
  classical
  by_contra bad
  obtain ⟨P,T,K,_,s,hc,obs⟩ := epmms_simultaneous_high_obstructions u hu bad i j
  have sub : univ \ nb (votes u) T ⊆ {r} := by
    intro k hk
    have nk := (mem_sdiff.mp hk).2
    rcases h k with e|c|c|tr
    · exact mem_singleton.mpr e
    · exact (nk (cover_nb c (s (by simp)))).elim
    · exact (nk (cover_nb c (s (by simp)))).elim
    obtain ⟨A,B,C,_,_,rA,rB,b⟩ := obs k nk
    exact (tr A B.2 C rA rB b).elim
  have le := card_le_card sub
  rw [card_singleton] at le
  omega
