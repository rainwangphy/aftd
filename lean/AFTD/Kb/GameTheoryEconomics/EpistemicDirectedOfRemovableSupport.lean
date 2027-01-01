import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicEssentialPivot
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle

/-!
# epistemic_directed_of_removable_support

Topic: fair_division   Node: b90145d0e14b

Provenance: helper lemma. OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Use ordinary EFX when possible. Otherwise split the exterior of H into the removable support T and K augmented by the rest of Q. The blocked pair supplies independent payments for Q.

For three monotone valuations a,b,c assume every Q whose every single deletion strictly reduces its a-value contains T with every deletion of T at most the empty-set value for a, such that adjoining Q minus T to any K disjoint from Q does not increase its a-value. Then some partition Q,H,K has c accepting Q, b accepting K, a on H covering K, H admitting a forward EEFX certificate for a with three agents at factor one, and some split Q,P,C has both a on P and b on C covering Q. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace EpistemicSupport
open EpistemicTriple Finset
variable {m : ℕ} {a b c : Row m} {Q H K P C : Bag m}

lemma cert (d : Split H K Q) (e : Seat a H K Q) : is_alpha_eefx_bundle a 3 1 H := by
  let Y : Fin (3-1) → Bag m := ![K,Q]
  refine ⟨Y,?_,?_,?_⟩
  · intro i j ne
    have dis : Disjoint K Q := disjoint_left.mpr fun g hg => (d g).2.2.2 hg
    fin_cases i <;> fin_cases j <;> simp [Y] at ne ⊢ <;> first | exact dis | exact dis.symm
  · ext g
    have h := d g
    simp [Y,Fin.exists_fin_two]
    tauto
  · intro i
    simp only [one_mul]
    fin_cases i
    · exact e.1
    · exact e.2

lemma separate (ha : is_monotone_valuation a) (d : Split Q H K)
    (le : a K ≤ a H) {T : Bag m} (sub : T ⊆ Q) (loss : Safe a ∅ T)
    (rest : a (K ∪ (Q \ T)) ≤ a K) : is_alpha_eefx_bundle a 3 1 H := by
  have s : Split H T (K ∪ (Q \ T)) := by
    intro g
    have := d g
    have u : g ∈ T → g ∈ Q := fun h => sub h
    simp only [mem_union,mem_sdiff]
    tauto
  exact cert s ⟨fun g hg => (loss g hg).trans (ha.2 _ _ (empty_subset _)),Safe.of_ge ha (rest.trans le)⟩

end EpistemicSupport
open EpistemicTriple EpistemicSupport Finset

theorem epistemic_directed_of_removable_support {m : ℕ} (a b c : Row m)
    (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c)
    (h : ∀ Q, (∀ g ∈ Q, a (Q.erase g) < a Q) →
      ∃ T ⊆ Q, Safe a ∅ T ∧ ∀ K, Disjoint K Q → a (K ∪ (Q \ T)) ≤ a K) :
    ∃ Q H K P C, Split Q H K ∧ Seat c Q H K ∧ Seat b K Q H ∧ Safe a H K ∧
      is_alpha_eefx_bundle a 3 1 H ∧ Split Q P C ∧ Safe a P Q ∧ Safe b C Q := by
  by_cases e : Exact a b c
  · obtain ⟨H,K,Q,s,p,w,t⟩ := e
    exact ⟨Q,H,K,H,K,s.last.swap,t,w.flip,p.1,cert s p,s.last.swap,p.2,w.2⟩
  obtain ⟨Q,H,K,P,C,d,t,k,_,le,s,p,_,w,_,u,_,_⟩ :=
    epistemic_essential_pivot a b c ha hb hc e
  obtain ⟨T,sub,loss,rest⟩ := h Q u
  have ds : Disjoint K Q := disjoint_left.mpr fun g hg hq => (d g).2.2.1 hq hg
  exact ⟨Q,H,K,P,C,d,t,k,Safe.of_ge ha le,separate ha d le sub loss (rest K ds),s,p.1,w.2⟩
