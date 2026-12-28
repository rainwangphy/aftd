import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergAssignment
import AFTD.Kb.Tcs.AlternatingTverbergWeakTests
import AFTD.Kb.Tcs.AlternatingTverbergManyTight
import AFTD.Kb.Tcs.AlternatingTverbergSparseRow
import AFTD.Kb.Tcs.AlternatingTverbergWeightedSite
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness

/-!
# alternating_tverberg_rank_site

Topic: combinatorics   Node: 07ce2a7347ce

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For r ≥ 2 and m ≥ d+1 with m(r−3) < (r−1)(d+1), any nondecreasing separated assignment of n cyclic labels on m homogeneous points yields an insertion witness of length n.
-/

set_option maxHeartbeats 1600000

/-- For r ≥ 2 and m ≥ d+1 with m(r−3) < (r−1)(d+1), any nondecreasing separated assignment of n cyclic labels on m homogeneous points yields an insertion witness of length n. -/
theorem alternating_tverberg_rank_site {d m n r : ℕ} (hr : 2 ≤ r)
    (hm : d+1 ≤ m) (hsize : m*(r-3) < (r-1)*(d+1))
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (u : Fin n → Fin m) (hu : alternating_tverberg_assignment r p u) :
    alternating_tverberg_insertion_witness d r n := by
  classical
  obtain ⟨hmono,D,c,he,hg⟩ := hu
  let P (j : Fin m) (i : Fin r) := ∃ k, u k = j ∧ k.val % r = i.val
  obtain ⟨L,b,hL,hb⟩ := alternating_tverberg_weak_tests hr p P D c he (by
    rintro j i ⟨k,rfl,hk⟩
    exact hg _ _ hk)
  obtain ⟨F,a,S,hf,hg',hz,hs⟩ := alternating_tverberg_many_tight p hp P
    (fun _ _ => True) (by intros; trivial)
    (fun _ => ⟨Fin.castLEOrderEmb hm,fun _ => trivial⟩) L b hL hb
  let row (j : Fin m) := Finset.univ.filter fun i : Fin r => (j,i) ∈ S
  have big : ∃ j, r ≤ (row j).card + 2 := by
    by_contra! h
    have hsum : S.card = ∑ j, (row j).card := by
      calc
        _ = ∑ z : Fin m × Fin r, if z ∈ S then (1 : ℕ) else 0 := by simp
        _ = _ := by rw [Fintype.sum_prod_type]; simp [row]
    have hle : S.card ≤ m*(r-3) := by
      rw [hsum]
      simpa using (Finset.sum_le_sum (s := Finset.univ)
        (f := fun j => (row j).card) (g := fun _ => r-3) (by intro j _; have := h j; omega))
    rw [Nat.sub_mul,one_mul] at hsize
    omega
  obtain ⟨j,hj⟩ := big
  obtain ⟨x,hx⟩ := alternating_tverberg_sparse_row hr
    (fun i => F i (p j) - a i) (hf (p j)) (row j)
    (fun i hi => sub_eq_zero.mpr (hz (j,i) (Finset.mem_filter.mp hi).2).2) hj
  exact alternating_tverberg_weighted_site hm p hp u hmono F a hf
    (fun k i hi => hg' _ _ ⟨k,rfl,hi⟩) j x hx
