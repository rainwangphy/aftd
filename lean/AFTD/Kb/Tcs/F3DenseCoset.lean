import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCount
import AFTD.Kb.Tcs.F3Defect
import AFTD.Kb.Tcs.F3DefectParity
import AFTD.Kb.Tcs.F3DefectSum
import AFTD.Kb.Tcs.F3GoodDifferences
import AFTD.Kb.Tcs.F3SubgroupBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# f3_dense_coset

Topic: combinatorics   Node: 55fa109a15ec

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

Let d ≥ 3, q = 3^d and |S| = q+1. If S contains at least q(q−1)/6 lines then a translate of an additive subgroup of size at most q contains more than (|S|+12)/2 points of S.
-/

open Classical in
theorem f3_dense_coset {n d : ℕ} (S : Finset (Fin n → ZMod 3)) (hd : 3 ≤ d)
    (hs : S.card = 3^d + 1) (hl : 3^d * (3^d-1) ≤ 6 * f3_line_count S) :
    ∃ H : AddSubgroup (Fin n → ZMod 3), ∃ a : Fin n → ZMod 3,
      Nat.card H ≤ 3^d ∧ S.card + 12 < 2 * (S.filter (fun x => x-a ∈ H)).card := by
  classical
  have hlarge : 27 ≤ 3^d := Nat.pow_le_pow_right (by decide : 0 < 3) hd
  have heven : Even S.card := by
    rw [hs]
    exact Odd.add_one (Odd.pow (show Odd (3:ℕ) from ⟨1,rfl⟩))
  have hsum := f3_defect_sum S
  have he : (∑ x ∈ S, f3_defect S x) ≤ 2 * 3^d := by
    rw [Nat.mul_sub,Nat.mul_one] at hl
    rw [hs] at hsum
    have := Nat.sub_le_iff_le_add.mp hl
    nlinarith
  let G := S.filter (fun x => f3_defect S x ≤ 3)
  have hb : S.card + 12 < 2 * G.card := by
    obtain ⟨v,hv⟩ := heven
    have hlow : (∑ x ∈ S, (1 + if ¬ f3_defect S x ≤ 3 then 4 else 0)) ≤ 2 * 3^d := by
      refine le_trans (Finset.sum_le_sum ?_) he
      intro x hx
      obtain ⟨t,ht⟩ := f3_defect_parity hx
      split <;> omega
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one] at hlow
    have hv' := Finset.card_filter_add_card_filter_not (s := S) (fun x => f3_defect S x ≤ 3)
    unfold G
    omega
  obtain ⟨H,hg,hH⟩ := f3_good_differences S G (Finset.filter_subset _ _) hb
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < G.card by omega)
  refine ⟨H,a,f3_subgroup_bound S H hlarge hs hH,hb.trans_le (Nat.mul_le_mul_left 2 ?_)⟩
  apply Finset.card_le_card
  exact fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,hg x hx a ha⟩
