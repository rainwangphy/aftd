import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionIntervalCount
import AFTD.Kb.Tcs.MatchingRetentionDeletionInjection

/-!
# matching_retention_downset_layers

Topic: combinatorics   Node: 69901d950185

Provenance: helper lemma. IN-3269. OP-4566, arXiv:1801.05471 Conjecture 3. A relative version of the layer count, by the interval inequality. Gives a factor p+1 inside each downset.

Let H be a finite hypergraph of nonempty edges and W a finite vertex set containing no p+1 pairwise disjoint edges of H. Let D be any family of subsets of W closed under taking subsets. For every natural number q at most p, the number of X in D containing p pairwise disjoint edges is at most the number of Y in D for which H restricted to Y has matching number exactly q.
-/

open Finset Retain

theorem matching_retention_downset_layers {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V) (p : ℕ)
    (hne : ∀ a ∈ H, a.Nonempty) (cap : ¬ Pack H W (p+1))
    (D : Finset (Finset V)) (inside : D ⊆ W.powerset)
    (down : ∀ X ∈ D, ∀ Y ⊆ X, Y ∈ D) (q : ℕ) (le : q ≤ p) :
    (D.filter fun X => Pack H X p).card ≤
      (D.filter fun Y => hypergraph_matching_number (H.filter fun e => e ⊆ Y) = q).card := by
  classical
  let S := D.filter fun X => Pack H X p
  have chooseE (X : Finset V) :
      ∃ E ⊆ X, X ∈ S → Pack H E (p-q) ∧ Pack H (X \ E) q := by
    by_cases hx : X ∈ S
    · have h := (mem_filter.mp hx).2
      rw [← Nat.sub_add_cancel le] at h
      obtain ⟨E,ex,a,b⟩ := split_pack hne h
      exact ⟨E, mem_powerset.mp ex, fun _ => ⟨a,b⟩⟩
    exact ⟨∅,empty_subset _,fun m => (hx m).elim⟩
  choose E sub win using chooseE
  obtain ⟨f,inj,ok⟩ := matching_retention_deletion_injection H W (p-q) q hne
    (by rwa [Nat.sub_add_cancel le]) S ((filter_subset _ _).trans inside) E
    (fun X hx => ⟨sub X,win X hx⟩)
  have hsub : univ.image f ⊆
      D.filter fun Y => hypergraph_matching_number (H.filter fun e => e ⊆ Y) = q := by
    intro Y hy
    obtain ⟨X,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨down X (mem_filter.mp X.property).1 _ (ok X).2.1,(ok X).2.2⟩
  have h := card_le_card hsub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at h
  exact h
