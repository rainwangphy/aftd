import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056AlphabetMultiplicityBound
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.Tcs.Rate

/-!
# op1056_wcp_forces_large_prefix_deficit

Topic: combinatorics   Node: f5ad795c38c4

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. Induct on the alphabet to bound the total number of coordinates of size at most 64, then count the remaining contributions to the deficit.

Let a length-t product with alphabets at least two have all positive powers well-covered, and let j be a zero-based coordinate with j at least 4 times 193 raised to 64 plus 4. On deleting any one of the first j coordinates, the sum of the remaining alphabet deficits is at least 4(5j+3).
-/

private theorem bounded_alphabet_sites (t Q : ℕ) (a : Fin t → ℕ) (lo : ∀ i,2 ≤ a i)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    (Finset.univ.filter (fun i => a i ≤ Q)).card+1 ≤ (3*Q+1)^Q := by
  classical
  let A (v : ℕ) := Finset.univ.filter (fun i => a i≤v)
  have H (v : ℕ) (h : v≤Q) : (A v).card+1 ≤ (3*Q+1)^v := by
    induction v with
    | zero =>
      have empty : A 0=∅ := Finset.filter_eq_empty_iff.mpr (fun i _ => by have := lo i; omega)
      simp [empty]
    | succ v ih =>
      let B := Finset.univ.filter (fun i => a i=v+1)
      have split : A (v+1)=A v ∪ B := by ext i; simp [A,B]; omega
      have size := Finset.card_union_le (A v) B
      have ih' := ih (by omega)
      have m : B.card ≤ 3*(v+1)*((A v).card+1) := by
        by_cases ge : 2≤v+1
        · simpa [A,B,Nat.lt_succ_iff] using op1056_alphabet_multiplicity_bound t (v+1) a ge (fun i => by have := lo i; omega) wc
        · have empty : B=∅ := Finset.filter_eq_empty_iff.mpr (fun i _ => by have := lo i; omega)
          simp [empty]
      have rate := Nat.mul_le_mul_right ((A v).card+1) (show 3*(v+1) ≤ 3*Q by omega)
      have total := Nat.mul_le_mul_left (3*Q+1) ih'
      rw [pow_succ,split,Nat.mul_comm ((3*Q+1)^v)] 
      nlinarith
  exact H Q le_rfl

theorem op1056_wcp_forces_large_prefix_deficit (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (l : Fin j.val) (lo : ∀ i,2 ≤ a i)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a))
    (large : 4*((3*64+1)^64)+4 ≤ j.val) :
    4*(5*j.val+3) ≤ ∑ k∈Finset.univ.erase l,(a (k.castLE j.isLt.le)-1) := by
  classical
  let I := (Finset.univ : Finset (Fin j.val)).erase l
  let L := I.filter (fun k => a (k.castLE j.isLt.le) ≤ 64)
  let T := I\L
  have low := bounded_alphabet_sites t 64 a lo wc
  have le : L.card ≤ (Finset.univ.filter (fun i : Fin t => a i≤64)).card := by
    apply Finset.card_le_card_of_injOn (Fin.castLE j.isLt.le)
    · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩
    · intro k _ i _ e; exact Fin.ext (congrArg (fun z : Fin t => z.val) e)
  have sz := Finset.card_sdiff_add_card_eq_card (show L ⊆ I from Finset.filter_subset _ _)
  change T.card+L.card=I.card at sz
  have total : I.card+1=j.val := by simpa [I] using Finset.card_erase_add_one (Finset.mem_univ l)
  have bound : T.card*64 ≤ ∑ k∈I,(a (k.castLE j.isLt.le)-1) := by
    calc _ = ∑ _k∈T,64 := by simp
         _ ≤ ∑ k∈T,(a (k.castLE j.isLt.le)-1) := by
           apply Finset.sum_le_sum; intro k hk
           obtain ⟨hm,miss⟩ := Finset.mem_sdiff.mp hk
           have high : ¬a (k.castLE j.isLt.le) ≤ 64 := fun e => miss (Finset.mem_filter.mpr ⟨hm,e⟩)
           omega
         _ ≤ _ := Finset.sum_le_sum_of_subset Finset.sdiff_subset
  change 4*(5*j.val+3) ≤ ∑ k∈I,_
  omega
