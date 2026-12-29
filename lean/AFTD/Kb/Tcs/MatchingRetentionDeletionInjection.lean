import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionIntervalCount

/-!
# matching_retention_deletion_injection

Topic: combinatorics   Node: 5f5226d16062

Provenance: helper lemma. IN-3269. OP-4566, arXiv:1801.05471 Conjecture 3. Deletion form of disjoint occurrence for arbitrary chosen splittings. Related to the single-count bound in arXiv:1801.05471 Theorem 4 and the multiple-output test in experiment 88880.

Let H be a finite hypergraph of nonempty edges, W a finite vertex set and k and q natural numbers. Suppose W contains no k+q+1 pairwise disjoint edges of H. For each X in a family S of subsets of W prescribe a subset E(X) of X such that E(X) contains k pairwise disjoint edges and X minus E(X) contains q pairwise disjoint edges. There is an injective function on S sending each X to a subset Y of X containing X minus E(X), with the matching number of H restricted to Y exactly q.
-/

open Finset Retain

theorem matching_retention_deletion_injection {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V) (k q : ℕ)
    (hne : ∀ a ∈ H, a.Nonempty) (cap : ¬ Pack H W (k+q+1))
    (S : Finset (Finset V)) (inside : S ⊆ W.powerset)
    (E : Finset V → Finset V)
    (split : ∀ X ∈ S, E X ⊆ X ∧ Pack H (E X) k ∧ Pack H (X \ E X) q) :
    ∃ f : ↥S → Finset V, Function.Injective f ∧
      ∀ X : ↥S, X.val \ E X ⊆ f X ∧ f X ⊆ X.val ∧
        hypergraph_matching_number (H.filter fun e => e ⊆ f X) = q := by
  classical
  let L (X : ↥S) := X.val.powerset.filter fun Y =>
    X.val \ E X ⊆ Y ∧ hypergraph_matching_number (H.filter fun e => e ⊆ Y) = q
  suffices ∀ s : Finset ↥S, s.card ≤ (s.biUnion L).card by
    obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp this
    refine ⟨f,inj,?_⟩
    intro X
    obtain ⟨sub,low,num⟩ := mem_filter.mp (ok X)
    exact ⟨low,mem_powerset.mp sub,num⟩
  intro s
  rw [← card_image_of_injective s (show Function.Injective (fun x : ↥S => x.val) from Subtype.val_injective)]
  refine matching_retention_interval_count W _ _ (fun Y => ¬ Pack H Y (q+1)) E ?_ ?_ ?_ ?_
  · intro X hx
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    exact inside x.property
  · intro A B ab h t
    exact h (grow t ab)
  · intro X hx
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨ex,p,_⟩ := split x x.property
    refine ⟨ex,?_⟩
    intro hu
    apply cap
    rw [Nat.add_assoc]
    exact grow (join_pack hne p hu disjoint_sdiff_self_right)
      (union_subset (ex.trans (mem_powerset.mp (inside x.property))) sdiff_subset)
  · intro X hx Y lo up small
    obtain ⟨x,xs,rfl⟩ := mem_image.mp hx
    refine mem_biUnion.mpr ⟨x,xs,mem_filter.mpr ⟨mem_powerset.mpr up,lo,?_⟩⟩
    exact Nat.le_antisymm (Nat.le_of_not_gt small) (grow (split x x.property).2.2 lo)
