import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsBoxEscape
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking

/-!
# mms_sparse_endpoint_tests

Topic: fair_division   Node: d6ef0f421c1f

Provenance: helper lemma. OP-4106, IN-2811. Helper for mms_sparse_permutation, using the plan and constants from IN-2760 in state/campaigns/subadditive_half_mms/permutation.md, experiments 78997 and 79711. Adapted from the two tiers in mms_sparse_box_escape and mms_sparse_bid_packing.

At each of finitely many positions take a pair of independent lists of 200 draws from a position-dependent probability law, independently across positions. Assume a test on one draw has probability at most q under every law. For an injective choice of positions and any finite selection of test coordinates from their first lists, the mass passing all selected tests is at most q to the number of tests.
-/

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2200 in
open Finset MmsBids MmsRetryBox in
theorem mms_sparse_endpoint_tests {I Y A : Type} [Fintype I] [DecidableEq I] [Fintype Y]
    (p : I → Y → ℝ) (p0 : ∀ i y, 0 ≤ p i y) (pn : ∀ i, ∑ y, p i y = 1)
    (D : Y → Prop) {q : ℝ} (hq : 0 ≤ q)
    (hd : ∀ i, (∑ y, p i y * ind (D y)) ≤ q)
    (f : A → I) (hf : Function.Injective f) (U : Finset (A × Fin 200)) :
    (∑ z : I → (Fin 200 → Y) × (Fin 200 → Y),
      (∏ i, twice (fun x => ∏ t, p i (x t)) (z i)) *
        ind (∀ e ∈ U, D ((z (f e.1)).1 e.2))) ≤ q^U.card := by
  classical
  let X := Fin 200 → Y
  let P (i : I) (x : X) := ∏ t, p i (x t)
  let Q (i : I) := twice (P i)
  have hp (i x) : 0 ≤ P i x := prod_nonneg fun t _ => p0 _ _
  have hp1 (i) : ∑ x, P i x = 1 := mass (fun _ : Fin 200 => p i) (fun _ => pn _)
  have h0 (i v) : 0 ≤ Q i v := mul_nonneg (hp _ _) (hp _ _)
  have h1 (i) : ∑ v, Q i v = 1 := twice_sum (hp1 i)
  let B (S : Finset (A × Fin 200)) (z : I → X × X) := ∀ e ∈ S, D ((z (f e.1)).1 e.2)
  let w (z : I → X × X) := ∏ i, Q i (z i)
  change (∑ z, w z * ind (B U z)) ≤ q^U.card
  induction U using Finset.induction_on with
  | empty =>
    have a (z) : B ∅ z := by simp [B]
    simpa only [ind_true (a _),mul_one,card_empty,pow_zero] using
      (show (∑ z, w z * ind (B ∅ z)) ≤ 1 by
        simp only [ind_true (a _),mul_one]; exact (mass Q h1).le)
  | @insert e S ne ih =>
    let g (z) := ind (B (insert e S) z) - ind (B S z) * q
    have h : ∑ z, w z * g z ≤ 0 := by
      refine resample Q h0 h1 (f e.1) g _ fun z => ?_
      rw [Fintype.sum_prod_type,sum_comm]
      refine sum_nonpos fun v _ => ?_
      have one : ∑ x, P (f e.1) x *
          g (Function.update z (f e.1) (x,v)) ≤ 0 := by
        refine resample (fun _ : Fin 200 => p (f e.1)) (fun _ => p0 _) (fun _ => pn _)
          e.2 (fun x => g (Function.update z (f e.1) (x,v))) _ fun x => ?_
        let Z (y : Y) := Function.update z (f e.1) (Function.update x e.2 y,v)
        let z' := Function.update z (f e.1) (x,v)
        have same (y) : B S (Z y) ↔ B S z' := by
          apply forall_congr'
          intro r
          apply forall_congr'
          intro hr
          by_cases a : r.1 = e.1
          · have b : r.2 ≠ e.2 := fun h => ne (Prod.ext a h ▸ hr)
            simp only [Z,z',a,Function.update_self,Function.update_of_ne b]
          · have b : f r.1 ≠ f e.1 := fun h => a (hf h)
            simp only [Z,z',Function.update_of_ne b]
        have eq (y) : g (Z y) = (ind (D y) - q) * ind (B S z') := by
          have add : B (insert e S) (Z y) ↔ D y ∧ B S z' := by
            rw [← same y]
            simp only [B,forall_mem_insert,Z,Function.update_self]
          unfold g
          rw [propext add,propext (same y)]
          by_cases a : B S z' <;> simp [ind,a]
        change ∑ y, p (f e.1) y * g (Z y) ≤ 0
        simp only [eq,← mul_assoc,← sum_mul,mul_sub,sum_sub_distrib,pn,one_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hd _)) (ind_nonneg _)
      simp only [Q,twice]
      simp only [mul_comm _ (P (f e.1) v),mul_assoc,← mul_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (hp _ _) one
    rw [card_insert_of_notMem ne,pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih hq)
    apply sub_nonpos.mp
    simpa only [g,mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul] using h
