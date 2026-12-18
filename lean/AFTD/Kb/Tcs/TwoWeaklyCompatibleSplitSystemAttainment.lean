import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesRunMiddleAttainment
import AFTD.Kb.Tcs.TwoWeaklyCompatibleUnionPeripheral
import AFTD.Kb.Tcs.SplitSidesPeripheralCard
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# two_weakly_compatible_split_system_attainment

Topic: combinatorics   Node: f569a01057e8

Provenance: original. Related work: OP-3554, a follow-up to the quadratic bound on the problem of arXiv:2612.01710 §6. The forbidden pattern and empty-split convention are those of arXiv:2608.23275 §2. The construction specializes AFTD experiment 60280 to two labels in its short run. Experiments 67448–67450 motivated the six-label description and the lift tests.

For every natural n at least 8, there exists a finite family S of subsets of Fin n whose members all omit label 0, satisfying split_sides_two_weakly_compatible and having exactly (3n²−11n+16)/2 members. This counts unordered splits once and permits the empty split.
-/

theorem two_weakly_compatible_split_system_attainment (n : ℕ) (hn : 8 ≤ n) :
    ∃ S : Finset (Finset (Fin n)), (∀ B ∈ S, (⟨0, by omega⟩ : Fin n) ∉ B) ∧
      split_sides_two_weakly_compatible S ∧ S.card = (3 * n^2 - 11 * n + 16) / 2 := by
  obtain ⟨S,hb,hc,hcard⟩ := split_sides_run_middle_attainment n hn
  let z : Fin n := ⟨0,by omega⟩
  let T := (Finset.univ.erase z).powerset.filter (fun B => B.card ≤ 2 ∨ n-2 ≤ B.card)
  have ht : ∀ B ∈ T, B.card ≤ 2 ∨ n-2 ≤ B.card := fun B h => (Finset.mem_filter.mp h).2
  refine ⟨S ∪ T,?_,two_weakly_compatible_union_peripheral S T hc ht,?_⟩
  · intro B h
    rcases Finset.mem_union.mp h with h|h
    · exact (hb B h).1
    · exact fun e => (Finset.notMem_erase _ _)
        ((Finset.mem_powerset.mp (Finset.mem_filter.mp h).1) e)
  · have d : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro B h k
      have := (hb B h).2
      have := ht B k
      omega
    have e : T.card = (n - 1) * (n - 2) / 2 + 2 * n := split_sides_peripheral_card n (by omega)
    rw [Finset.card_union_of_disjoint d,e,hcard]
    have aux : (n-1)*(n-2) + 3*n = n^2 + 2 := by
      obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le hn
      rw [h,show 8+u-1=7+u by omega,show 8+u-2=6+u by omega]
      ring
    have x : 6*n ≤ n^2 := by nlinarith
    have y : 11*n ≤ 3*n^2 := by nlinarith
    omega
