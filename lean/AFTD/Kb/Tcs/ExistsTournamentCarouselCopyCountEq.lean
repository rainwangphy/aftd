import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselInducedCopyCountLeRegular
import AFTD.Kb.Tcs.RegularOddSubtournamentSetsCardLe
import AFTD.Kb.Tcs.Op3412ExactMaximum
import AFTD.Kb.Tcs.AlternatingTransitiveCount
import AFTD.Kb.Tcs.IsAlternatingTransitiveSet
import AFTD.Kb.Tcs.DigraphInducedCopyCount
import AFTD.Kb.Tcs.DigraphHasInducedCopy
import AFTD.Kb.Tcs.DigraphInduce
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.CarouselTournament
import AFTD.Kb.Tcs.CarouselPhi
import AFTD.Kb.Tcs.OddCarouselPositionColors
import AFTD.Kb.Tcs.OddCarouselDoubledAdjacency
import AFTD.Kb.Tcs.RegularSubtournamentSets
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# exists_tournament_carousel_copy_count_eq

Topic: combinatorics   Node: 9518bfc16b6f

Provenance: helper lemma. step towards odd_carousel_regular_extremum

For every natural n and k ≥ 1 with m = 2k+1, there exists a tournament on Fin n having exactly B(n) induced copies of carousel_tournament k, attained by switching the linear transitive tournament AltAttain.line n across the parity coloring AltAttain.col n.
-/

/-- For every natural n and k ≥ 1 with m = 2k+1, there exists a tournament on Fin n having exactly B(n) induced copies of carousel_tournament k. -/
theorem exists_tournament_carousel_copy_count_eq (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    let m := 2 * k + 1
    let B := fun n : ℕ => ((n + m) / 2).choose m + ((n + m - 1) / 2).choose m
    ∃ T : Digraph (Fin n), digraph_is_tournament T ∧
      digraph_induced_copy_count (carousel_tournament k) T = B n := by
  classical
  intro m B
  let c := AltAttain.col n
  let T : Digraph (Fin n) := ⟨fun i j =>
    (i < j ∧ c i = c j) ∨ (j < i ∧ c i ≠ c j)⟩
  have ht : digraph_is_tournament T := by
    refine ⟨fun i => by simp [T], fun i j h => ?_⟩
    change (i < j ∧ c i = c j) ∨ (j < i ∧ c i ≠ c j) ↔
      ¬((j < i ∧ c j = c i) ∨ (i < j ∧ c j ≠ c i))
    rcases lt_or_gt_of_ne h with lt|gt
    · simp [lt, not_lt_of_ge lt.le, eq_comm]
    · simp [gt, not_lt_of_ge gt.le, eq_comm]
  refine ⟨T, ht, le_antisymm
    ((carousel_induced_copy_count_le_regular k hk n T ht).trans
      (regular_odd_subtournament_sets_card_le k hk n T ht)) ?_⟩
  refine le_trans (AltAttain.lower n (2*k+1) (by omega)) ?_
  unfold digraph_induced_copy_count alternating_transitive_count
  rw [ZMod.card]
  apply Finset.card_le_card
  intro X hX
  obtain ⟨hsize,_,f,inj,himage,hord,hc⟩ := Finset.mem_filter.mp hX
  refine Finset.mem_filter.mpr ⟨hsize,?_⟩
  have mono : StrictMono f := fun _ _ h => hord _ _ h
  let q := fun a : ZMod (2*k+1) =>
    (⟨(carousel_phi (2*k+1) a).val, ZMod.val_lt _⟩ : Fin (2*k+1))
  have qinj : Function.Injective q := by
    intro a b h
    have hh := congrArg Fin.val h
    change (carousel_phi (2*k+1) a).val = (carousel_phi (2*k+1) b).val at hh
    simp only [carousel_phi, two_mul] at hh
    have wrap (x : ZMod (2*k+1)) :
        (x+x).val = x.val + x.val ∨ x.val + x.val = (x+x).val + (2*k+1) :=
      (lt_or_ge (x.val+x.val) (2*k+1)).imp ZMod.val_add_of_lt ZMod.val_add_val_of_le
    have ha := wrap a
    have hb := wrap b
    apply ZMod.val_injective
    omega
  let g : ZMod (2*k+1) ↪ X :=
    ⟨fun a => ⟨f (q a), by rw [← himage]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
      fun _ _ h => qinj (inj (congrArg Subtype.val h))⟩
  refine ⟨g,?_⟩
  intro a b
  have ec : c (f (q a)) = c (f (q b)) ↔ (q a).val%2 = (q b).val%2 :=
    odd_carousel_position_colors (fun i => c (f i)) hc _ _
  change ((f (q a) < f (q b) ∧ c (f (q a)) = c (f (q b))) ∨
    (f (q b) < f (q a) ∧ c (f (q a)) ≠ c (f (q b)))) ↔ _
  rw [mono.lt_iff_lt, mono.lt_iff_lt, ne_eq, ec]
  exact (odd_carousel_doubled_adjacency a b).symm
