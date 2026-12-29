import AFTD.Prelude

/-!
# matching_retention_pivotal_cap

Topic: combinatorics   Node: 04725c0d2d61

Provenance: helper lemma. IN-3377, OP-4566. Multi-site variance argument toward arXiv:1801.05471 Conjecture 3. Compare arXiv:2603.18948 Theorem 1.2.

For a finite system of sets B(x) of pivotal coordinates from a nonempty set W and any cap L≥0, suppose every choice of at most t coordinates meets at most D rows. Then t times the sum over rows of min(|B(x)∩W|,L) is bounded by (|W|+tL)D.
-/

namespace Retain.Multi
open Finset
variable {V R : Type} [DecidableEq V]

def hits (A : Finset R) (B : R → Finset V) (U : Finset V) :=
  A.filter fun x => ¬ Disjoint (B x) U

noncomputable def cap (W : Finset V) (B : Finset V) (L : ℝ) :=
  min ((B ∩ W).card : ℝ) L

lemma greedy_step (A : Finset R) (W U : Finset V) (B : R → Finset V)
    (hw : W.Nonempty) (L : ℝ) :
    ∃ i ∈ W, (∑ x ∈ A, cap W (B x) L) - L * (hits A B U).card ≤
      (W.card : ℝ) * ((hits A B (insert i U)).card - ((hits A B U).card : ℝ)) := by
  let h := fun (U : Finset V) (x : R) => if ¬Disjoint (B x) U then (1:ℝ) else 0
  have hs (U : Finset V) : (∑ x ∈ A, h U x) = (hits A B U).card := by
    unfold h hits
    rw [← sum_filter]
    simp
  have point (x : R) : cap W (B x) L - L * h U x ≤
      ∑ i ∈ W, (h (insert i U) x - h U x) := by
    by_cases hx : Disjoint (B x) U
    · have e (i : V) : h (insert i U) x - h U x = if i ∈ B x then 1 else 0 := by
        simp [h,disjoint_insert_right,hx]
      simp_rw [e]
      rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one, filter_mem_eq_inter,inter_comm]
      simpa [cap,h,hx] using (min_le_left (((B x ∩ W).card : ℝ)) L)
    · have e (i : V) : h (insert i U) x - h U x = 0 := by
        simp [h,disjoint_insert_right,hx]
      simp_rw [e]
      simpa [h,hx,cap] using (min_le_right (((B x ∩ W).card : ℝ)) L)
  let g := fun i => ((hits A B (insert i U)).card : ℝ) - (hits A B U).card
  obtain ⟨i,hi,hm⟩ := exists_max_image W g hw
  refine ⟨i, hi, ?_⟩
  have s := sum_le_sum (s := A) (fun x _ => point x)
  rw [sum_sub_distrib, ← mul_sum,hs,sum_comm] at s
  simp_rw [sum_sub_distrib,hs] at s
  refine s.trans ?_
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul,g,mul_sub] using sum_le_sum (s := W) (fun j hj => hm j hj)

end Retain.Multi

open Finset Retain.Multi in
/-- For a finite system of sets B(x) of pivotal coordinates from a nonempty set W and any cap L≥0, suppose every choice of at most t coordinates meets at most D rows. Then t times the sum over rows of min(|B(x)∩W|,L) is bounded by (|W|+tL)D. -/
theorem matching_retention_pivotal_cap {V R : Type} [DecidableEq V]
    (A : Finset R) (W : Finset V) (B : R → Finset V)
    (hw : W.Nonempty) (t : ℕ) (L D : ℝ) (hl : 0 ≤ L)
    (hd : ∀ U ⊆ W, U.card ≤ t → ((hits A B U).card : ℝ) ≤ D) :
    (t : ℝ) * (∑ x ∈ A, cap W (B x) L) ≤ (W.card + (t : ℝ) * L) * D := by
  let M := ∑ x ∈ A, cap W (B x) L
  have greedy (k : ℕ) (hk : k ≤ t) :
      ∃ U ⊆ W, U.card ≤ k ∧
        (k : ℝ) * (M - L * D) ≤ (W.card : ℝ) * (hits A B U).card := by
    induction k with
    | zero => exact ⟨∅,empty_subset W,by simp,by simp; positivity⟩
    | succ k ih =>
      obtain ⟨U,u,c,z⟩ := ih (by omega)
      obtain ⟨i,hi,e⟩ := greedy_step A W U B hw L
      refine ⟨insert i U,insert_subset hi u,(card_insert_le _ _).trans (by omega),?_⟩
      push_cast
      change M - _ ≤ _ at e
      linarith only [z,e,mul_le_mul_of_nonneg_left (hd U u (by omega)) hl]
  obtain ⟨U,u,c,h⟩ := greedy t le_rfl
  change (t : ℝ) * M ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left (hd U u c) (Nat.cast_nonneg (α := ℝ) W.card)]
