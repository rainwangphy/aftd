import AFTD.Prelude
import AFTD.Kb.Tcs.UlamOrderSliceExpansion
import AFTD.Kb.Tcs.UlamDistinctSuborders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_fixed_cylinder_stability

Topic: combinatorics   Node: d9f2d86fe3ac

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the five-list result ulam_five_blocks on a triple and the colored gap matching of ulam_peel_matching on the full support. See state/campaigns/ulam_anticode_conjecture/thick-4048.md

For every t≥3 and every positive integer k, there is a positive integer M independent of n. Let F be any family of permutations of n symbols sharing t symbols in order pairwise. For any set C of t symbols and permutation w let P consist of all permutations b whose relative order on C agrees with w (UBound.Same b w C). If M times |P ∖ F| < n!, then k times |F ∖ P| ≤ |P ∖ F|.
-/

set_option maxHeartbeats 1800000
open UBound UPoint Finset
open scoped Classical
set_option maxHeartbeats 1050000

theorem ulam_fixed_cylinder_stability (t k : ℕ) (ht : 3 ≤ t) (hk : 0 < k) :
    ∃ M : ℕ, 0 < M ∧ ∀ {n : ℕ} (C : Pool n), C.card = t →
    ∀ (F : Fam n) (w : Word n), Anti F (n-t) →
    let P := (univ : Fam n).filter fun b => Same b w C
    M*(P \ F).card < n.factorial → k*(F \ P).card ≤ (P \ F).card := by
  obtain ⟨M,mp,test⟩ := ulam_order_slice_expansion t (k*t.factorial) ht
    (Nat.mul_pos hk (Nat.factorial_pos t))
  refine ⟨M,mp,?_⟩
  intro n C tc F w ha
  have eq : ((univ : Fam n).filter fun b => Same b w C) = cylinder w (univ \ C) := by
    ext a
    simp [mem_cylinder]
  dsimp only
  rw [eq]
  intro small
  let P := cylinder w (univ \ C)
  let B := F \ P
  rcases B.eq_empty_or_nonempty with em|bn
  · change k * B.card ≤ _
    simp [em]
  let key (a : Word n) := UPoint.read a C
  have sz : (univ.image key).card ≤ t.factorial := by
    unfold key
    rw [ulam_distinct_suborders,tc]
  obtain ⟨l,_,G,gb,gn,le,eq⟩ := UBound.pin B bn key (univ.image key)
    (fun a _ => mem_image_of_mem _ (mem_univ _)) sz
  obtain ⟨p,pg⟩ := gn
  have bad : ¬ Same p w C := fun h =>
    (mem_sdiff.mp (gb pg)).2 (mem_cylinder.mpr (by simpa using h))
  have pay := test C tc F G p w ha (gb.trans sdiff_subset) bad
    (fun a h => same_read ((eq a h).trans (eq p pg).symm)) small
  exact (Nat.mul_le_mul_left k le).trans (by rw [← Nat.mul_assoc]; exact pay)
