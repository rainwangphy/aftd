import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRelabelingAnticode

/-!
# ulam_bloom_two

Topic: combinatorics   Node: 0e07229279b3

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/choices-4048.md

Let S and X be disjoint label sets. In a word w all x in X have the same set of predecessors in S. For another word a suppose that the order on S plus x is at distance at most one from that of w for every x in X. Suppose u and v in S are inverted between w and a. Then there are at most two different sets of predecessors in S for x in X in a, and after removing u,v these sets of predecessors equal the ones in w.
-/

set_option maxHeartbeats 1300000
open UBound Finset UPoint

namespace UBloom

def profile {n : ℕ} (a : Word n) (S : Pool n) (x : Fin n) :=
  S.filter (fun i => pos a i < pos a x)

end UBloom

open UBloom

theorem ulam_bloom_two {n : ℕ} (w a : Word n) (S X : Pool n) (dis : Disjoint S X)
    (gap : ∀ x ∈ X, ∀ y ∈ X, profile w S x = profile w S y)
    (close : ∀ x ∈ X, UBound.dist w a (insert x S) ≤ 1)
    {u v : Fin n} (us : u ∈ S) (vs : v ∈ S)
    (rev : pos w u < pos w v) (flip : pos a v < pos a u) :
    (X.image (profile a S)).card ≤ 2 ∧
      ∀ x ∈ X, profile a (S \ {u,v}) x = profile w (S \ {u,v}) x := by
  have sides (x : Fin n) (hx : x ∈ X) :
      (∀ i ∈ S, i ≠ u → i ≠ v → Side w a i x) ∧ (Side w a u x ∨ Side w a v x) := by
    obtain ⟨D, _, size, agree⟩ := deletion w a (insert x S)
    have small := card_le_one.mp (size.le.trans (close x hx))
    have hit : u ∈ D ∨ v ∈ D := by
      by_contra! miss
      exact flip.asymm ((agree u (mem_sdiff.mpr ⟨mem_insert_of_mem us, miss.1⟩)
        v (mem_sdiff.mpr ⟨mem_insert_of_mem vs, miss.2⟩)).mp rev)
    have ends (i : Fin n) (hi : i ∈ D) : i = u ∨ i = v :=
      hit.imp (small i hi u) (small i hi v)
    have xd : x ∉ D := by
      intro h
      refine disjoint_left.mp dis ?_ hx
      rcases ends x h with rfl | rfl
      · exact us
      · exact vs
    have keep (i : Fin n) (hi : i ∈ S) (out : i ∉ D) : Side w a i x :=
      agree i (mem_sdiff.mpr ⟨mem_insert_of_mem hi, out⟩) x
        (mem_sdiff.mpr ⟨mem_insert_self _ _, xd⟩)
    refine ⟨fun i hi iu iv => keep i hi (fun h => (ends i h).elim iu iv), ?_⟩
    by_cases hu : u ∈ D
    · exact Or.inr (keep v vs (fun hv => rev.ne (congrArg (pos w) (small u hu v hv))))
    · exact Or.inl (keep u us hu)
  refine ⟨?_, ?_⟩
  · obtain rfl | ⟨z, hz⟩ := X.eq_empty_or_nonempty
    · simp
    have old (x : Fin n) (hx : x ∈ X) (i : Fin n) (hi : i ∈ S) :
        pos w i < pos w x ↔ pos w i < pos w z := by
      have e : i ∈ profile w S x ↔ i ∈ profile w S z := by rw [gap x hx z hz]
      simpa only [profile, mem_filter, hi, true_and] using e
    -- Inspect u if the original gap follows it, and v otherwise.
    let k := if pos w u < pos w z then u else v
    have ks : k ∈ S := by unfold k; split <;> assumption
    refine le_trans (b := (univ : Finset Bool).card) ?_ (by decide)
    refine card_le_card_of_injOn (fun P : Pool n => decide (k ∈ P)) (fun _ _ => mem_univ _) ?_
    intro P hp Q hq e
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    have eq : pos a k < pos a x ↔ pos a k < pos a y := by
      simpa only [decide_eq_decide, profile, mem_filter, ks, true_and] using e
    have pair : (pos a u < pos a x ↔ pos a u < pos a y) ∧
        (pos a v < pos a x ↔ pos a v < pos a y) := by
      have ux := old x hx u us
      have uy := old y hy u us
      have vx := old x hx v vs
      have vy := old y hy v vs
      have sx := (sides x hx).2
      have sy := (sides y hy).2
      unfold Side at sx sy
      unfold k at eq
      split_ifs at eq <;> omega
    apply filter_congr
    intro i hi
    by_cases iu : i = u
    · subst i; exact pair.1
    by_cases iv : i = v
    · subst i; exact pair.2
    exact (Iff.symm ((sides x hx).1 i hi iu iv)).trans ((old x hx i hi).trans
      ((old y hy i hi).symm.trans ((sides y hy).1 i hi iu iv)))
  · intro x hx
    apply filter_congr
    intro i hi
    obtain ⟨hi, out⟩ := mem_sdiff.mp hi
    simp only [mem_insert, mem_singleton, not_or] at out
    exact Iff.symm ((sides x hx).1 i hi out.1 out.2)
