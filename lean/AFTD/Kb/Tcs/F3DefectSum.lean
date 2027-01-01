import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCount
import AFTD.Kb.Tcs.F3Defect
import AFTD.Kb.Tcs.F3DefectDegree

/-!
# f3_defect_sum

Topic: combinatorics   Node: 29993d77dc40

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

For every finite ternary point set S, the sum over its points of f3_defect S x plus six times its line count plus its size equals its squared size.
-/

theorem f3_defect_sum {n : ℕ} (S : Finset (Fin n → ZMod 3)) :
    (∑ x ∈ S, f3_defect S x) + 6 * f3_line_count S + S.card = S.card * S.card := by
  let L := (S.powersetCard 3).filter (fun T => ∑ u ∈ T, u = 0)
  have hi : (∑ x ∈ S, (L.filter (fun T => x ∈ T)).card) = L.card * 3 := by
    calc
      _ = ∑ T ∈ L, (S.filter (fun x => x ∈ T)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := S) (t := L) (fun x T => x ∈ T)
      _ = L.card * 3 := by
        apply Finset.sum_const_nat
        intro T hT
        obtain ⟨hsub,ht⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
        have he : (S.filter fun x => x ∈ T) = T := by
          ext x
          exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hsub h,h⟩⟩
        rw [he,ht]
  have hsum : (∑ x ∈ S, (f3_defect S x + 2 * (L.filter fun T => x ∈ T).card + 1)) =
      S.card * S.card := Finset.sum_const_nat (fun _ hx => f3_defect_degree hx)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hi,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum
  change (∑ x ∈ S, f3_defect S x) + 6 * L.card + S.card = S.card * S.card
  omega
