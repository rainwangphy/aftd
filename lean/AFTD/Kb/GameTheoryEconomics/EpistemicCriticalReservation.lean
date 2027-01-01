import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicAllCriticalDeletions
import AFTD.Kb.GameTheoryEconomics.ReefxWithOnePossibleEnvy
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# epistemic_critical_reservation

Topic: fair_division   Node: a9e215cfaa0a

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Critical reduction for the simultaneous epistemic question after the all-subsets theorem. Experiments 100166, 100242 and 100250.

Assume each of the three real functions a,b,c is monotone under inclusion with nonnegative empty-set value, and assume no partition assigns a,b,c an accepted bundle each (the hypothesis ¬ Exact a b c). Then there is a partition X,B,C of all goods with X a highest exterior, b accepting B and c accepting C, and a first miss Q satisfying the following. For each divider among b,c there is a partition H,K,Q of all goods where that divider accepts H and K. In every such partition a strictly prefers some one-good deletion of Q to both H and K, and the remaining non-divider among b,c also strictly prefers some one-good deletion of Q to both H and K. The deletions can differ. Moreover a on X covers Q and either Q is a strict subset of C with b covering Q from the remainder outside Q and X, or Q is a strict subset of B with c covering Q from that remainder. An exterior X occurs in a partition X,B,C of all goods with b accepting B and c accepting C. A set is supported if it lies in some exterior. A highest exterior is inclusion-maximal among exteriors and maximizes a among all supported sets. A first miss is an unsupported set all of whose single deletions are supported. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace PivotChoice
open EpistemicTriple Finset
open scoped Classical
variable {m : ℕ} {a b c : Row m} {B C Q X : Bag m}

def FirstMiss (b c : Row m) (Q : Bag m) : Prop :=
  ¬ Fits b c Q ∧ ∀ g ∈ Q, Fits b c (Q.erase g)

def Highest (a b c : Row m) (X : Bag m) : Prop :=
  (∃ B C, Raw b c X B C) ∧ (∀ Y B C, Raw b c Y B C → X ⊆ Y → Y = X) ∧
    ∀ Y, Fits b c Y → a Y ≤ a X

lemma pay (hb : is_monotone_valuation b) (s : Split X B C) (w : Seat b B X C)
    (q : Q ⊆ C) (p : Safe a X Q) :
    ∃ R, Split Q X R ∧ Safe a X Q ∧ Safe b R Q := by
  refine ⟨B ∪ (C \ Q),?_,p,?_⟩
  · intro g
    have := s g
    have u : g ∈ Q → g ∈ C := fun h => q h
    simp only [mem_union,mem_sdiff]
    tauto
  exact fun g h => (Safe.smaller hb w.2 q g h).trans (hb.2 _ _ subset_union_left)

lemma pick (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c) : ∃ X, Highest a b c X := by
  let R := univ.filter (fun Y => ∃ B C, Raw b c Y B C)
  obtain ⟨U,H,K,_,_,s,t,k,_⟩ := near ha hb hc
  obtain ⟨X,h,e⟩ := exists_max_image R (score a)
    ⟨H,mem_filter.mpr ⟨mem_univ _,K,U,s.swap.last,k.flip,t⟩⟩
  refine ⟨X,(mem_filter.mp h).2,?_,?_⟩
  · intro Y B C d sub
    have le := e _ (mem_filter.mpr ⟨mem_univ _,B,C,d⟩)
    exact Subset.antisymm (by
      by_contra u
      exact (strict ha ⟨sub,u⟩).not_ge le) sub
  intro Y t
  obtain ⟨U,B,C,r,inc⟩ := t
  exact (ha.2 _ _ inc).trans (value (e _ (mem_filter.mpr ⟨mem_univ _,B,C,r⟩)))

lemma extract {Y : Bag m} (s : ¬ Fits b c Y) :
    ∃ T ⊆ Y, FirstMiss b c T := by
  let U := Y.powerset.filter (fun T => ¬ Fits b c T)
  obtain ⟨T,h,low⟩ := exists_min_image U card ⟨Y,by simp [U,s]⟩
  obtain ⟨sub,t⟩ := mem_filter.mp h
  refine ⟨T,mem_powerset.mp sub,t,?_⟩
  intro g hg
  by_contra u
  exact (card_erase_lt_of_mem hg).not_ge (low _
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)),u⟩))

lemma original (x : Highest a b c X) (no : ¬ Exact a b c) (s : Raw b c X B C) :
    ∃ T, (T ⊂ B ∨ T ⊂ C) ∧ FirstMiss b c T := by
  have side (Y : Bag m) (h : ¬ Safe a X Y) : ∃ T, T ⊂ Y ∧ FirstMiss b c T := by
    unfold Safe at h
    push Not at h
    obtain ⟨g,hg,l⟩ := h
    obtain ⟨T,t,w⟩ := extract (Y := Y.erase g) (fun z => l.not_ge (x.2.2 _ z))
    exact ⟨T,Finset.ssubset_of_subset_of_ssubset t (erase_ssubset hg),w⟩
  by_cases z : Safe a X B
  · obtain ⟨T,t,w⟩ := side C (fun h => no ⟨X,B,C,s.1,⟨z,h⟩,s.2⟩)
    exact ⟨T,Or.inr t,w⟩
  obtain ⟨T,t,w⟩ := side B z
  exact ⟨T,Or.inl t,w⟩

lemma affords (x : Highest a b c X) (q : FirstMiss b c Q) : Safe a X Q :=
  fun g hg => x.2.2 _ (q.2 g hg)

end PivotChoice
open EpistemicTriple PivotChoice

theorem epistemic_critical_reservation {m : ℕ} (a b c : Row m)
    (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c) (no : ¬ Exact a b c) :
    ∃ X B C Q, Highest a b c X ∧ Raw b c X B C ∧ PivotChoice.FirstMiss b c Q ∧
      Both a b c Q ∧ Safe a X Q ∧
      ((Q ⊂ C ∧ ∃ R, Split Q X R ∧ Safe b R Q) ∨
       (Q ⊂ B ∧ ∃ R, Split Q X R ∧ Safe c R Q)) := by
  obtain ⟨X,x⟩ := pick ha hb hc
  obtain ⟨B,C,s,t⟩ := epistemic_all_critical_deletions a b c ha hb hc no X x.1 x.2.1
  obtain ⟨Q,u,q⟩ := original x no s
  have p := affords x q
  refine ⟨X,B,C,Q,x,s,q,t Q u q.1,p,?_⟩
  rcases u with u|u
  · obtain ⟨R,d,_,w⟩ := pay hc s.1.last s.2.2 u.1 p
    exact Or.inr ⟨u,R,d,w⟩
  obtain ⟨R,d,_,w⟩ := pay hb s.1 s.2.1 u.1 p
  exact Or.inl ⟨u,R,d,w⟩
