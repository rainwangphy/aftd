import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.SahooTournamentMatrix
import AFTD.Kb.Tcs.HermitianTournamentRigidity
import AFTD.Kb.Tcs.OrderedTournamentTopValue

/-!
# sahoo_transitive_tournament_maximizes_top_eigenvalue

Topic: graphs   Node: 9c284ed5611e

Provenance: formalization of a published result. Source: Gopinath Sahoo, Hermitian Spectra and Determinants of Tournaments, arXiv:2612.48747, Conjecture 9.3, p. 12. https://arxiv.org/pdf/2612.48747#page=12

For every natural n with 0 < n and every bundled digraph T of type Digraph (Fin n) satisfying digraph_is_tournament T, let the real number c be cot(π/(4n)) − 1. Every real t in spectrum ℝ (sahoo_tournament_matrix T) is at most c. In addition, c is in that real spectrum if and only if there exists a permutation σ of Fin n such that for all i,j in Fin n, T.Adj (σ i) (σ j) holds exactly when i < j. Equivalently, the largest eigenvalue is at most c and attains c exactly on transitive tournaments.
-/

theorem sahoo_transitive_tournament_maximizes_top_eigenvalue
    (n : ℕ) (hn : 0 < n) (T : Digraph (Fin n)) (hT : digraph_is_tournament T) :
    let c := Real.cot (Real.pi / (4 * (n : ℝ))) - 1
    (∀ t ∈ spectrum ℝ (sahoo_tournament_matrix T), t ≤ c) ∧
    (c ∈ spectrum ℝ (sahoo_tournament_matrix T) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i j, T.Adj (σ i) (σ j) ↔ i < j) := by
  classical
  let c := Real.cot (Real.pi / (4 * (n : ℝ))) - 1
  let Ω := {U : Digraph (Fin n) // digraph_is_tournament U}
  let S : Set ℝ := ⋃ U : Ω, spectrum ℝ (sahoo_tournament_matrix U.val)
  have fin : S.Finite := Set.finite_iUnion fun U => HT.finSpectrum _ (HT.herm U.property)
  have mem (U : Digraph (Fin n)) (ok : digraph_is_tournament U)
      (s : ℝ) (hs : s ∈ spectrum ℝ (sahoo_tournament_matrix U)) : s ∈ S :=
    Set.mem_iUnion.mpr ⟨⟨U, ok⟩, hs⟩
  have bound (U : Digraph (Fin n)) (ok : digraph_is_tournament U)
      (s : ℝ) (hs : s ∈ spectrum ℝ (sahoo_tournament_matrix U)) : s ≤ c := by
    have nonempty : S.Nonempty := ⟨s, mem U ok s hs⟩
    obtain ⟨t, ht, top⟩ := fin.exists_maximal nonempty
    obtain ⟨V, hv⟩ := Set.mem_iUnion.mp ht
    have mx : ∀ W : Digraph (Fin n), digraph_is_tournament W →
        ∀ u ∈ spectrum ℝ (sahoo_tournament_matrix W), u ≤ t :=
      fun W hw u hu => le_of_not_gt fun lt => lt.not_ge (top (mem W hw u hu) lt.le)
    obtain ⟨σ, hσ⟩ := hermitian_tournament_rigidity V.val V.property t hv mx
    exact (mx U ok s hs).trans ((ordered_tournament_top_value hn V.val V.property σ hσ).2 t hv)
  refine ⟨bound T hT, fun h => hermitian_tournament_rigidity T hT c h bound, ?_⟩
  rintro ⟨σ, hσ⟩
  exact (ordered_tournament_top_value hn T hT σ hσ).1
