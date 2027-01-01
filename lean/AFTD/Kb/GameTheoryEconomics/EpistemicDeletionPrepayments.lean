import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicDisjointReverseSlots
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.EpistemicResidualExtension
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epistemic_deletion_prepayments

Topic: fair_division   Node: 3c2ad9cbb333

Provenance: helper lemma. OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. For epistemic_restricted_packing. A serial selection of payments from the bad slots in a packing.

Given a set L of agents, indexed bundles X and a set B of more indices than there are agents in L, assume every bundle indexed by B is nonempty. There is a remaining index s in B, an assignment f of distinct indices in B other than s to members of L, and a choice of one good from each assigned bundle, such that each assigned agent values her assigned bundle minus its chosen good at least as much as every one-good deletion of X s. The index and good selections are total functions on the agent type with these requirements only on L.
-/

namespace PartialSeats
open Finset JointCut EpistemicTriple SeatPacking
open scoped Classical
variable {n m : ℕ} {v : ProfileM n m} {X : PartsM n m}

/-- Fill the unused goods into a single free position. -/
lemma fill (B : Finset (Fin n)) (t : Fin n) (ht : t ∉ B) (X : PartsM n m)
    (d : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (X i) (X j)) :
    ∃ Y, Part Y ∧ ∀ i ∈ B, Y i = X i := by
  let Y (i) := if i ∈ B then X i else if i = t then (B.biUnion X)ᶜ else ∅
  have eq (i) (hi : i ∈ B) : Y i = X i := if_pos hi
  refine ⟨Y,⟨?_,?_⟩,eq⟩
  · intro i j ne
    have aux (l) (h : l ∈ B) : Disjoint (X l) (B.biUnion X)ᶜ :=
      disjoint_left.mpr fun _ a b => mem_compl.mp b (mem_biUnion.mpr ⟨l,h,a⟩)
    by_cases hi : i ∈ B
    · rw [eq i hi]
      by_cases hj : j ∈ B
      · rw [eq j hj]
        exact d i hi j hj ne
      by_cases e : j = t
      · simpa [Y,hj,e,ht] using aux i hi
      simp [Y,hj,e]
    by_cases hj : j ∈ B
    · rw [eq j hj]
      by_cases e : i = t
      · simpa [Y,hi,e,ht] using (aux j hj).symm
      simp [Y,hi,e]
    by_cases e : i = t
    · subst i
      simp [Y,hj,ne.symm]
    simp [Y,hi,e]
  · intro g
    by_cases h : g ∈ B.biUnion X
    · obtain ⟨i,hi,hg⟩ := mem_biUnion.mp h
      exact ⟨i,by rwa [eq _ hi]⟩
    exact ⟨t,by simp [Y,ht,h]⟩

lemma nonemptyBad (hn : 3 ≤ n) {r : Fin n} {S : Bag m} (h : ¬ Reverse v r S) : S.Nonempty := by
  by_contra no
  obtain ⟨k,_,nk⟩ := exists_mem_notMem_of_card_lt_card (s := ({r} : Finset (Fin n))) (t := univ)
    (by rw [card_singleton,card_univ,Fintype.card_fin]; omega)
  have ne : k ≠ r := fun e => nk (mem_singleton.mpr e)
  apply h
  rw [not_nonempty_iff_eq_empty.mp no]
  exact ⟨fun _ => k,by ext; simp [bundle_of,ne],by simp⟩

end PartialSeats
open PartialSeats Finset JointCut EpistemicTriple

theorem epistemic_deletion_prepayments {m n : ℕ} (v : ProfileM n m) (X : PartsM n m)
    (L B : Finset (Fin n)) (many : L.card < B.card) (ne : ∀ t ∈ B, (X t).Nonempty) :
    ∃ (s : Fin n) (f : Fin n → Fin n) (g : Fin n → Fin m), s ∈ B ∧
      (∀ i ∈ L, f i ∈ B ∧ f i ≠ s ∧ g i ∈ X (f i) ∧ Safe (v i) ((X (f i)).erase (g i)) (X s)) ∧
      ∀ i ∈ L, ∀ j ∈ L, f i = f j → i = j := by
  classical
  have someB : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨t,ht⟩ := someB
  obtain ⟨a,_⟩ := ne t ht
  clear ht
  induction L using Finset.induction_on generalizing B with
  | empty =>
    obtain ⟨s,hs⟩ := card_pos.mp (show 0 < B.card by omega)
    exact ⟨s,id,fun _ => a,hs,by simp,by simp⟩
  | @insert i L hi ih =>
    rw [card_insert_of_notMem hi] at many
    have top (t) (ht : t ∈ B) := (X t).exists_max_image (fun g => v i ((X t).erase g)) (ne t ht)
    choose best good largest using top
    let b (t) := if h : t ∈ B then best t h else a
    obtain ⟨k,hk,max⟩ := B.exists_max_image (fun t => v i ((X t).erase (b t))) (card_pos.mp (by omega))
    have small : L.card < (B.erase k).card := by rw [card_erase_of_mem hk]; omega
    obtain ⟨s,f,g,hs,pay,inj⟩ := ih (B.erase k) small
      (fun t ht => ne t (mem_erase.mp ht).2)
    let F := Function.update f i k
    let G := Function.update g i (b k)
    have mem := (mem_erase.mp hs).2
    have avoid (j) (h : j ∈ L) : f j ≠ k := (mem_erase.mp (pay j h).1).1
    refine ⟨s,F,G,mem,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with e|h
      · subst j
        simp only [F,G,Function.update_self]
        refine ⟨hk,(mem_erase.mp hs).1.symm,by simpa [b,hk] using good k hk,?_⟩
        intro u hu
        have le := max s mem
        rw [show b s = best s mem by simp [b,mem]] at le
        exact (largest s mem u hu).trans le
      · have ji : j ≠ i := fun e => hi (e ▸ h)
        simp only [F,G,Function.update_of_ne ji]
        exact ⟨(mem_erase.mp (pay j h).1).2,(pay j h).2⟩
    · intro j hj l hl eq
      simp only [mem_insert] at hj hl
      simp only [F,Function.update_apply] at eq
      split_ifs at eq <;> grind
