import AFTD.Prelude
import AFTD.Kb.Tcs.UlamBloomTwo
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_bloom_place

Topic: combinatorics   Node: 776332a17ceb

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/choices-4048.md

Let S,X be disjoint sets of labels, R contained in S, and w,a permutations. Assign an integer between zero and |R| to each label of X, nonincreasing in a order. Then there is a word b agreeing with w on S, reversing the a order of X and having the assigned number of predecessors in R for each label in X.
-/

set_option maxHeartbeats 1300000
open UBound Finset UPoint

namespace UBloom

lemma initial_count {n : ℕ} (w : Word n) (R : Pool n) (m : ℕ) (le : m ≤ R.card) :
    (R.filter fun i => rk w R i < m).card = m := by
  have inj : Set.InjOn (rk w R) (R : Set (Fin n)) := by
    intro i hi j hj eq
    rcases lt_trichotomy (pos w i) (pos w j) with h|h|h
    · exact (((rk_lt (a := w) hi hj).mpr h).ne eq).elim
    · exact pos_inj w h
    · exact (((rk_lt (a := w) hj hi).mpr h).ne eq.symm).elim
  have full : R.image (rk w R) = range R.card := by
    apply eq_of_subset_of_card_le
    · refine image_subset_iff.mpr fun i hi => mem_range.mpr ?_
      have sub := filter_subset (fun j => pos w j < pos w i) R
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨i,hi,by simp⟩)
    rw [card_range,card_image_of_injOn inj]
  let T := R.filter fun i => rk w R i < m
  have imageT : T.image (rk w R) = range m := by
    ext k
    constructor
    · intro hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (mem_filter.mp hi).2
    intro hk
    have small := mem_range.mp hk
    have mem : k ∈ R.image (rk w R) := by
      rw [full]
      exact mem_range.mpr (small.trans_le le)
    obtain ⟨i,hi,eq⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,eq.symm ▸ small⟩,eq⟩
  have injT : Set.InjOn (rk w R) (T : Set (Fin n)) := by
    intro i hi j hj
    exact inj (mem_filter.mp hi).1 (mem_filter.mp hj).1
  change T.card = m
  rw [← card_image_of_injOn injT,imageT,card_range]

end UBloom

open UBloom

theorem ulam_bloom_place {n : ℕ} (w a : Word n) (S X R : Pool n)
    (dis : Disjoint S X) (rs : R ⊆ S) (f : Fin n → ℕ)
    (le : ∀ x ∈ X, f x ≤ R.card)
    (mono : ∀ x ∈ X, ∀ y ∈ X, pos a y < pos a x → f x ≤ f y) :
    ∃ b : Word n, Same b w S ∧
      (∀ x ∈ X, ∀ y ∈ X, pos b x < pos b y ↔ pos a y < pos a x) ∧
      ∀ x ∈ X, (profile b R x).card = f x := by
  -- Each gap begins with the letters assigned to it in reverse a order.
  -- The remaining letters in the gap retain w order, ending in its R letter.
  let key (i : Fin n) :=
    if i ∈ X then f i * (2*n+1) + (n - pos a i)
    else rk w R i * (2*n+1) + n + 1 + pos w i
  obtain ⟨b,hb⟩ := UChart.realizing key
  have outside (i : Fin n) (hi : i ∈ S) : i ∉ X := disjoint_left.mp dis hi
  have ord (i : Fin n) (hi : i ∈ S) (j : Fin n) (hj : j ∈ S)
      (lt : pos w i < pos w j) : pos b i < pos b j := by
    have ranks : rk w R i ≤ rk w R j := by
      unfold rk
      exact card_le_card fun _ h => mem_filter.mpr
        ⟨(mem_filter.mp h).1,lt_trans (mem_filter.mp h).2 lt⟩
    have block := Nat.mul_le_mul_right (2*n+1) ranks
    apply hb
    simp only [key,if_neg (outside i hi),if_neg (outside j hj)]
    omega
  have rev (i : Fin n) (hi : i ∈ X) (j : Fin n) (hj : j ∈ X)
      (lt : pos a j < pos a i) : pos b i < pos b j := by
    have block := Nat.mul_le_mul_right (2*n+1) (mono i hi j hj lt)
    have bound : pos a i < n := (a.symm i).isLt
    apply hb
    simp only [key,if_pos hi,if_pos hj]
    omega
  refine ⟨b,?_,?_,?_⟩
  · intro i hi j hj
    refine ⟨fun h => ?_,ord i hi j hj⟩
    rcases lt_trichotomy (pos w i) (pos w j) with l|e|l
    · exact l
    · exact (h.ne (congrArg (pos b) (pos_inj w e))).elim
    · exact (h.asymm (ord j hj i hi l)).elim
  · intro i hi j hj
    refine ⟨fun h => ?_,rev i hi j hj⟩
    rcases lt_trichotomy (pos a j) (pos a i) with l|e|l
    · exact l
    · exact (h.ne (congrArg (pos b) (pos_inj a e.symm))).elim
    · exact (h.asymm (rev j hj i hi l)).elim
  intro x hx
  change (R.filter fun i => pos b i < pos b x).card = f x
  refine Eq.trans ?_ (initial_count w R (f x) (le x hx))
  apply congrArg Finset.card
  refine filter_congr fun i hi => ?_
  have out := outside i (rs hi)
  by_cases lt : rk w R i < f x
  · refine iff_of_true (hb i x ?_) lt
    have bound : pos w i < n := (w.symm i).isLt
    have block := Nat.mul_le_mul_right (2*n+1) (show rk w R i + 1 ≤ f x from lt)
    rw [Nat.add_mul,Nat.one_mul] at block
    simp only [key,if_neg out,if_pos hx]
    omega
  refine iff_of_false (hb x i ?_).asymm lt
  have block := Nat.mul_le_mul_right (2*n+1) (le_of_not_gt lt)
  simp only [key,if_neg out,if_pos hx]
  omega
