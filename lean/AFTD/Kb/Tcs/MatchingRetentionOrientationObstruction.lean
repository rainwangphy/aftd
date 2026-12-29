import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionFixedPivotObstruction

/-!
# matching_retention_orientation_obstruction

Topic: combinatorics   Node: 28d256dd156c

Provenance: helper lemma. IN-3269. OP-4566, arXiv:1801.05471 Conjecture 3. Experiments 88816 and 88823. Refutes the endpoint condition needed for distinguishing the two opposite cut faces for every top set.

There exists a hypergraph H on nine vertices with every edge of size at least three and with no three pairwise disjoint edges, such that the complement of each edge-free set contains two disjoint edges. Moreover, no assignment of natural numbers to all vertex sets has the following property. Each X containing two disjoint edges admits a subset U such that U and X minus U both contain edges and have distinct labels, the label of U equals the label of the complement of (X minus U), and the label of X minus U equals the label of the complement of U. Both complements are taken in the full nine-vertex set.
-/

namespace Retain.RingCuts
open Finset Retain.Fixed

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def pairs : List (ℕ × ℕ) := [(161,84),(84,259),(259,224),(224,268),(268,161)]

lemma link {a b : ℕ} (h : (a,b) ∈ pairs) :
    ∃ X, Pack F X 2 ∧ ∀ U ⊆ X, Pack F U 1 → Pack F (X \ U) 1 →
      (U = decode a ∧ X \ U = decode b) ∨ (U = decode b ∧ X \ U = decode a) := by
  have check : ∀ p ∈ pairs, (p.1 ||| p.2) < 512 ∧
      single (opp (p.1 ||| p.2)) = false ∧
      ∀ i : Fin 512, i.val &&& (p.1 ||| p.2) = i.val → single i.val = true →
        single ((p.1 ||| p.2) ^^^ i.val) = true →
        (i.val = p.1 ∧ ((p.1 ||| p.2) ^^^ i.val) = p.2) ∨
        (i.val = p.2 ∧ ((p.1 ||| p.2) ^^^ i.val) = p.1) := by decide +kernel
  let c := a ||| b
  obtain ⟨hc,hno,ht⟩ := check (a,b) h
  change Retain.Fixed.small c at hc
  refine ⟨decode c, ?_, ?_⟩
  · have eq := saturate (decode (opp c))
    rw [← single_iff (opp_small hc), opp_d, compl_compl] at eq
    exact eq.mp (by rw [show single (opp c) = false from hno]; decide)
  · intro U hs h1 h2
    obtain ⟨u,hu,rfl⟩ := decode_surj U
    have hd := rem_d hs
    have hcu : Retain.Fixed.small (c ^^^ u) := by
      apply lim
      intro i hi'
      simp [Nat.testBit_xor,hi hc hi',hi hu hi']
    rw [← hd] at h2 ⊢
    rcases ht ⟨u,hu⟩ ((sub_d hu _).mpr hs) ((single_iff hu).mpr h1)
        ((single_iff hcu).mpr h2) with ⟨r,s⟩|⟨r,s⟩
    · exact Or.inl ⟨congrArg decode r,congrArg decode s⟩
    · exact Or.inr ⟨congrArg decode r,congrArg decode s⟩

end Retain.RingCuts

open Finset Retain Retain.Fixed Retain.RingCuts

theorem matching_retention_orientation_obstruction :
    ∃ H : Finset (Finset (Fin 9)), (∀ e ∈ H, 3 ≤ e.card) ∧ ¬ Pack H univ 3 ∧
      (∀ X, ¬ Pack H X 1 → Pack H Xᶜ 2) ∧
      ∀ key : Finset (Fin 9) → ℕ, ¬ ∀ X, Pack H X 2 →
        ∃ U ⊆ X, Pack H U 1 ∧ Pack H (X \ U) 1 ∧ key U ≠ key (X \ U) ∧
          key U = key (X \ U)ᶜ ∧ key (X \ U) = key Uᶜ := by
  refine ⟨F,card_min,cap,fun X => (saturate X).mp,?_⟩
  intro key ok
  have edge (a b : ℕ) (h : (a,b) ∈ pairs) :
      key (decode a) ≠ key (decode b) ∧
      key (decode a) = key (decode b)ᶜ ∧ key (decode b) = key (decode a)ᶜ := by
    obtain ⟨X,hX,hp⟩ := Retain.RingCuts.link h
    obtain ⟨U,hu,hl,hr,hne,l,r⟩ := ok X hX
    rcases hp U hu hl hr with ⟨x,y⟩|⟨x,y⟩
    · rw [← x,← y]
      exact ⟨hne,l,r⟩
    · rw [← x,← y]
      exact ⟨Ne.symm hne,r,l⟩
  have e := edge 161 84 (by decide)
  have f := edge 84 259 (by decide)
  have g := edge 259 224 (by decide)
  have i := edge 224 268 (by decide)
  have j := edge 268 161 (by decide)
  exact e.1 (j.2.2.trans (i.2.1.symm.trans (g.2.2.trans f.2.1.symm)))
