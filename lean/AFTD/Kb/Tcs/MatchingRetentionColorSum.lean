import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.Tcs.MatchingRetentionSignatureSum
import AFTD.Kb.Tcs.MatchingRetentionMarkedColors

/-!
# matching_retention_color_sum

Topic: combinatorics   Node: 7de6c5aaff01

Provenance: helper lemma. IN-3305, OP-4566. Weighted sum for matching_retention_fractional_coloring. Experiment 89815.

Suppose disjoint edges have disjoint palettes. Let M be a packing in X whose edges each have b colors. For every subset S of the union of the palettes, let h count the edges whose palette meets S. Weight 2^h times (|M|−h+1) by t^|S|, for a real t. The sum is z^|M| + |M| times z^(|M|−1), where z = 2(t+1)^b−1 and the subtraction in the exponent is natural subtraction.
-/

namespace Retain.Palette
open Finset Retain.Cuts
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {H M : Finset (Finset V)} {W X : Finset V} {p b : ℕ}
  {c : Finset V → Finset C} {S Q : Finset C}

lemma parts {D R : Finset C} (h : Disjoint D R) (f : Finset C → ℝ) :
    ∑ A ∈ (D ∪ R).powerset, f A =
      ∑ B ∈ R.powerset, ∑ T ∈ D.powerset, f (T ∪ B) := by
  rw [← sum_product' R.powerset D.powerset (fun B T => f (T ∪ B))]
  symm
  refine sum_bij' (fun z _ => z.2 ∪ z.1) (fun A _ => (A ∩ R,A ∩ D)) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro z hz
    obtain ⟨y,x⟩ := mem_product.mp hz
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp x) (mem_powerset.mp y))
  · exact fun A _ => mem_product.mpr
      ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨B,T⟩ ht
    obtain ⟨y,x⟩ := mem_product.mp ht
    have br := mem_powerset.mp y
    have td := mem_powerset.mp x
    apply Prod.ext
    · ext i
      simp only [mem_inter,mem_union]
      exact ⟨fun ⟨o,m⟩ => o.resolve_left fun a => disjoint_left.mp h (td a) m,
        fun m => ⟨Or.inr m,br m⟩⟩
    · ext i
      simp only [mem_inter,mem_union]
      exact ⟨fun ⟨o,m⟩ => o.resolve_right fun a => disjoint_left.mp h m (br a),
        fun m => ⟨Or.inl m,td m⟩⟩
  · intro A ha
    exact (inter_union_distrib_left A D R).symm.trans
      (inter_eq_left.mpr (mem_powerset.mp ha))

lemma binomial (t : ℝ) (Q : Finset C) :
    ∑ S ∈ Q.powerset, t ^ S.card = (t+1)^Q.card := by
  simpa using (prod_add (fun _ : C => t) (fun _ => (1 : ℝ)) Q).symm

lemma part_active {a : Finset V} (d : Disjoint (c a) (M.biUnion c))
    {T : Finset C} (u : T ⊆ c a) (v : S ⊆ M.biUnion c) :
    active c (T ∪ S) (insert a M) =
      if T = ∅ then active c S M else insert a (active c S M) := by
  have on : Disjoint (T ∪ S) (c a) ↔ T = ∅ := by
    constructor
    · intro ht
      exact eq_empty_iff_forall_notMem.mpr fun i hi =>
        disjoint_left.mp ht (mem_union_left _ hi) (u hi)
    · rintro rfl
      rw [empty_union]
      exact Disjoint.mono_left v d.symm
  have off : active c (T ∪ S) M = active c S M := by
    apply filter_congr
    intro e he
    have te : Disjoint T (c e) := Disjoint.mono_left u
      ((disjoint_biUnion_right _ _ _).mp d e he)
    simp only [disjoint_union_left, te, true_and]
  unfold active at *
  simp only [filter_insert, off, on]
  by_cases h : T = ∅ <;> simp [h]

lemma one_group {D : Finset C} {g : Finset C → ℝ} (t x y : ℝ)
    (hf : ∀ T ⊆ D, g T = if T = ∅ then x + y else 2*x) :
    ∑ T ∈ D.powerset, t ^ T.card * g T = (2*(t+1)^D.card-1)*x + y := by
  calc
    _ = ∑ T ∈ D.powerset, (t ^ T.card * (2*x) + if T = ∅ then y-x else 0) := by
      apply sum_congr rfl
      intro T ht
      rw [hf T (mem_powerset.mp ht)]
      by_cases h : T = ∅ <;> simp [h]
      ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, binomial]
      simp
      ring

lemma inc_score {a : Finset V} (ha : a ∉ M) (d : Disjoint (c a) (M.biUnion c))
    {T : Finset C} (u : T ⊆ c a) (v : S ⊆ M.biUnion c) :
    (score c (T ∪ S) (insert a M) : ℝ) =
      if T = ∅ then (score c S M : ℝ) + 2^(active c S M).card
      else 2*(score c S M : ℝ) := by
  have an : a ∉ active c S M := fun h => ha (mem_filter.mp h).1
  have nn : a ∉ M \ active c S M := fun h => ha (mem_sdiff.mp h).1
  unfold score
  rw [part_active d u v]
  split
  · rw [insert_sdiff_of_notMem _ an, card_insert_of_notMem nn]
    push_cast
    ring
  · rw [card_insert_of_notMem an,insert_sdiff_insert, sdiff_insert_of_notMem ha]
    push_cast
    ring

lemma weighted_step {a : Finset V} (d : Disjoint (c a) (M.biUnion c))
    (t : ℝ) (g : Finset C → ℝ) (x y : Finset C → ℝ)
    (h : ∀ S ⊆ M.biUnion c, ∀ T ⊆ c a,
       g (T ∪ S) = if T = ∅ then x S + y S else 2*x S) :
    ∑ F ∈ ((insert a M).biUnion c).powerset, t ^ F.card * g F =
      (2*(t+1)^(c a).card-1) * (∑ S ∈ (M.biUnion c).powerset, t^S.card * x S) +
      ∑ S ∈ (M.biUnion c).powerset, t^S.card * y S := by
  rw [biUnion_insert,parts d, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S hs => ?_
  have v := mem_powerset.mp hs
  calc
    _ = t^S.card * ∑ T ∈ (c a).powerset, t^T.card * g (T ∪ S) := by
      rw [mul_sum]
      refine sum_congr rfl fun T ht => ?_
      rw [card_union_of_disjoint (Disjoint.mono (mem_powerset.mp ht) v d),pow_add]
      ring
    _ = _ := by
      rw [one_group (g := fun T => g (T ∪ S)) t (x S) (y S) (h S v)]
      ring

end Retain.Palette

open Finset Retain Retain.Cuts Retain.Palette in
theorem matching_retention_color_sum {V C : Type} [DecidableEq V] [DecidableEq C]
    (H : Finset (Finset V)) (X : Finset V) (c : Finset V → Finset C)
    (M : Finset (Finset V)) (b : ℕ) (t : ℝ) (hc : valid H c)
    (f : fits H X M) (hb : ∀ e ∈ M, (c e).card = b) :
    let z := 2*(t+1)^b-1
    (∑ S ∈ (M.biUnion c).powerset, t^S.card * score c S M : ℝ) =
      z^M.card + M.card * z^(M.card-1) := by
  let z := 2*(t+1)^b-1
  have both :
      (∑ S ∈ (M.biUnion c).powerset, t^S.card * 2^(active c S M).card) = z^M.card ∧
      (∑ S ∈ (M.biUnion c).powerset, t^S.card * score c S M : ℝ) =
        z^M.card + M.card * z^(M.card-1) := by
    induction M using Finset.induction_on with
    | empty => simp [score, active]
    | @insert a M ha ih =>
      have sub : M ⊆ insert a M := subset_insert _ _
      have d : Disjoint (c a) (M.biUnion c) := by
        rw [disjoint_biUnion_right]
        intro e he
        have u := mem_insert_self a M
        exact hc a (f.1 a u).1 e (f.1 e (sub he)).1
          (f.2 a u e (sub he) (by rintro rfl; contradiction))
      obtain ⟨n,r⟩ := ih (part f sub (fun e he => (f.1 e (sub he)).2))
        (fun e he => hb e (sub he))
      have w := hb a (mem_insert_self _ _)
      have step := weighted_step d t (fun S => (2:ℝ)^(active c S (insert a M)).card)
        (fun S => (2:ℝ)^(active c S M).card) (fun _ => 0) (by
          intro S v T u
          have an : a ∉ active c S M := fun h => ha (mem_filter.mp h).1
          rw [part_active d u v]
          split
          · simp
          · rw [card_insert_of_notMem an, pow_succ, mul_comm])
      have val := weighted_step d t (fun S => (score c S (insert a M) : ℝ))
        (fun S => (score c S M : ℝ)) (fun S => (2:ℝ)^(active c S M).card)
        (fun _ v _ u => inc_score ha d u v)
      rw [n,w] at step
      rw [n,r,w] at val
      rw [card_insert_of_notMem ha]
      constructor
      · rw [step,pow_succ]
        simp only [z, mul_zero, sum_const_zero,add_zero]
        ring
      · rw [val, pow_succ, Nat.add_sub_cancel]
        change z * (z^M.card + M.card * z^(M.card-1)) + z^M.card =
          z^M.card * z + ((M.card+1 : ℕ) : ℝ) * z^M.card
        cases M.card with
        | zero => simp [mul_comm]
        | succ k =>
          rw [Nat.add_one_sub_one, pow_succ]
          push_cast
          ring
  exact both.2
