import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicDirectedOfRemovableSupport
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle

/-!
# epistemic_directed_intersecting_blocks

Topic: fair_division   Node: 06b1747ef29d

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. One hypothesis on a single row supplies the missing forward certificate of epistemic_directed_extension.

For three monotone valuations a,b,c suppose L is a finite family of pairwise disjoint blocks of goods. Each bundle valued by a strictly above the empty set attains its value on its intersection with one block. Within any block, any two subsets valued by a strictly above the empty set intersect. Then some partition Q,H,K has c accepting Q, b accepting K, a on H covering K, H admitting a forward EEFX certificate for a with three agents at factor one, and there exists a second three-way partition Q,P,C of all goods, with Q held fixed, having both a on P and b on C covering Q. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

open EpistemicTriple EpistemicSupport Finset

theorem epistemic_directed_intersecting_blocks {m : ℕ} (a b c : Row m)
    (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c) (L : Finset (Bag m))
    (blocks : ∀ I ∈ L, ∀ J ∈ L, I ≠ J → Disjoint I J)
    (att : ∀ S, a ∅ < a S → ∃ I ∈ L, a (S ∩ I) = a S)
    (hit : ∀ I ∈ L, ∀ X ⊆ I, ∀ Y ⊆ I, a ∅ < a X → a ∅ < a Y → ¬ Disjoint X Y) :
    ∃ Q H K P C, Split Q H K ∧ Seat c Q H K ∧ Seat b K Q H ∧ Safe a H K ∧
      is_alpha_eefx_bundle a 3 1 H ∧ Split Q P C ∧ Safe a P Q ∧ Safe b C Q := by
  apply epistemic_directed_of_removable_support a b c ha hb hc
  intro Q core
  by_cases pos : a ∅ < a Q
  swap
  · exact ⟨Q,Subset.rfl,Safe.of_ge ha (le_of_not_gt pos),fun K _ => by simp⟩
  obtain ⟨I,hi,eq⟩ := att Q pos
  have sub : Q ⊆ I := by
    intro g hg
    by_contra bad
    have u : Q ∩ I ⊆ Q.erase g := fun x hx =>
      mem_erase.mpr ⟨fun e => bad (e ▸ (mem_inter.mp hx).2),(mem_inter.mp hx).1⟩
    exact (core g hg).not_ge (eq.ge.trans (ha.2 _ _ u))
  let F := Q.powerset.filter (fun T => a ∅ < a T)
  obtain ⟨T,ht,small⟩ := exists_min_image F card ⟨Q,by simp [F,pos]⟩
  obtain ⟨t,p⟩ := mem_filter.mp ht
  have tq := mem_powerset.mp t
  refine ⟨T,tq,?_,?_⟩
  · intro g hg
    by_contra! gt
    exact (card_erase_lt_of_mem hg).not_ge (small _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans tq),gt⟩))
  intro K ds
  by_contra! gt
  have plus := (ha.2 _ _ (empty_subset K)).trans_lt gt
  obtain ⟨J,hj,e⟩ := att _ plus
  by_cases same : I = J
  · subst J
    apply hit I hi T (tq.trans sub) _ inter_subset_right p (e.symm ▸ plus)
    refine disjoint_left.mpr ?_
    intro g hg hx
    rcases mem_union.mp (mem_inter.mp hx).1 with k|v
    · exact disjoint_left.mp ds k (tq hg)
    · exact (mem_sdiff.mp v).2 hg
  have out : (K ∪ (Q \ T)) ∩ J ⊆ K := by
    intro g hg
    rcases mem_union.mp (mem_inter.mp hg).1 with k|v
    · exact k
    exact False.elim (disjoint_left.mp (blocks I hi J hj same)
      (sub (mem_sdiff.mp v).1) (mem_inter.mp hg).2)
  exact gt.not_ge (e.ge.trans (ha.2 _ _ out))
