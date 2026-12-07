import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056UnitLocatorPrefixObstruction
import AFTD.Kb.Tcs.Op1056RecursiveTailTagCapacity
import AFTD.Kb.Tcs.Op1056LastFailureTailWindow
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower

/-!
# op1056_single_prime_window_obstruction

Topic: combinatorics   Node: 9b9e6b8291b7

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. Truncate to the support window and use p to obtain coprime locator differences throughout the window.

In a nondecreasing length-t product of alphabets at least two with last failure at index j at least two, let p be a prime at least 5j+3 and at least every alphabet before j. If twice p is at most one plus the sum of deficits through j, then power t-j is not well-covered.
-/

theorem op1056_single_prime_window_obstruction (t : ℕ) (a : Fin t → ℕ) (j : Fin t) (p : ℕ)
    (hj : 2 ≤ j.val) (ha : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Finset.Iio j,(a i-1))
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k)
    (prime : p.Prime) (length : 5*j.val+3 ≤ p) (pre : ∀ i,i<j → a i≤p)
    (fit : 2*p ≤ (∑ i∈Finset.Iio j,(a i-1))+(a j-1)+1) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  intro wc
  let n := min t (5*j.val+3)
  have nt : n≤t := min_le_left _ _
  let c (i : Fin n) := a (i.castLE nt)
  let h : Fin n := ⟨j.val,lt_min j.isLt (by omega)⟩
  have eqh : h.castLE nt=j := rfl
  have sums (i : Fin n) : (∑ k∈Finset.Iio i,(c k-1))=∑ k∈Finset.Iio (i.castLE nt),(a k-1) := by
    apply Finset.sum_bij (fun k _ => k.castLE nt)
    · exact fun k hk => Finset.mem_Iio.mpr (show k < i from Finset.mem_Iio.mp hk)
    · intro k _ q _ e; exact Fin.ext (congrArg (fun z : Fin t => z.val) e)
    · intro k hk
      have ki : k.val < i.val := (show k < i.castLE nt from Finset.mem_Iio.mp hk)
      exact ⟨⟨k.val,ki.trans i.isLt⟩,Finset.mem_Iio.mpr (show k.val < i.val from ki),rfl⟩
    · intro k _; rfl
  have cf : c h≤∑ i∈Finset.Iio h,(c i-1) := by rw [sums,eqh]; exact fail
  have ctl (i : Fin n) (hi : h < i) : 1+∑ k∈Finset.Iio i,(c k-1) ≤ c i := by
    rw [sums]; exact tail _ (eqh ▸ (show h.castLE nt < i.castLE nt from hi))
  apply op1056_unit_locator_prefix_obstruction n c h p (fun i => ha _) (fun _ _ lt => mono lt) hj prime.two_le
    (fun k pos lt => prime.coprime_iff_not_dvd.mpr (fun d => (Nat.le_of_dvd pos d).not_gt
      (lt.trans_le ((min_le_right _ _).trans length))) |>.symm)
    (fun i lt => pre _ (eqh ▸ (show i.castLE nt < h.castLE nt from lt))) cf _
    (op1056_last_failure_tail_window t j a tail wc)
  apply op1056_recursive_tail_tag_capacity n c h ctl p
  rw [sums,eqh]; exact fit
