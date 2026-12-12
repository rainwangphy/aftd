import AFTD.Prelude
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuTransferDet
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuTransferCycleBound
import AFTD.Kb.Tcs.LuSignedTraceGirth
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphEgirthLowerBound
import AFTD.Kb.Tcs.M

/-!
# lu_trace_girth

Topic: graphs   Node: f089ad600111

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

If w is a word of nonzero elements over any field and its two transfer diagonal entries sum to zero modulo X to its length after scaling the second by any nonzero d, then at k ≥ 2 with k+4 or k+5 equal to twice the length the graph has girth twice the length.
-/

namespace LUCurve
open Polynomial
variable {F : Type} [Field F]

noncomputable def D (a : F) : Matrix (Fin 2) (Fin 2) F[X] := !![1,0;0,C a]

theorem odd_twist (w : List F) (d : F) (hd : d ≠ 0) (hz : ∀ a ∈ w, a ≠ 0)
    (ho : Odd w.length) :
    ∃ v : List F, v.length = w.length ∧ (∀ a ∈ v, a ≠ 0) ∧
      C d • lu_transfer v = D d * lu_transfer w * D d := by
  have hi : C d * C (d⁻¹) = (1:F[X]) := by rw [← map_mul,mul_inv_cancel₀ hd,map_one]
  match w with
  | [] => simp at ho
  | [a] =>
    refine ⟨[d⁻¹*a],rfl,by simp [hd,show a ≠ 0 from hz a (by simp)],?_⟩
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [D,lu_transfer]
    linear_combination C a*X*hi
  | a::b::w =>
    simp only [List.forall_mem_cons] at hz
    obtain ⟨v,hl,hn,hv⟩ := odd_twist w d hd hz.2.2 (by
      obtain ⟨m,hm⟩ := ho
      simp only [List.length_cons] at hm
      exact ⟨m-1,by omega⟩)
    have h : D d * lu_transfer [d⁻¹*a,d*b] = lu_transfer [a,b] * D d := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [D,lu_transfer]
      all_goals first | ring1 | linear_combination (C b*C a*X^2) * hi | linear_combination C a * X * hi
    refine ⟨[d⁻¹*a,d*b]++v,by simp [hl],by
      intro x hx
      rcases List.mem_append.mp hx with he|he
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl
        · exact mul_ne_zero (inv_ne_zero hd) hz.1
        · exact mul_ne_zero hd hz.2.1
      · exact hn x he,?_⟩
    change C d • lu_transfer ([d⁻¹*a,d*b]++v) = D d * lu_transfer ([a,b]++w) * D d
    rw [lu_transfer_append,lu_transfer_append,← Matrix.smul_mul,hv,Matrix.mul_assoc,h]
    simp only [Matrix.mul_assoc]

theorem odd_upper (k : ℕ) (hk : 2 ≤ k) (w : List F) (d : F) (hd : d ≠ 0)
    (hz : ∀ a ∈ w, a ≠ 0) (ho : Odd w.length) (hkn : k+4 ≤ 2*w.length)
    (ht : X ^ w.length ∣ lu_transfer w 0 0 + C d * lu_transfer w 1 1) :
    (lazebnik_ustimenko_lambda_graph F k).egirth ≤ ((2*w.length : ℕ) : ℕ∞) := by
  obtain ⟨v,hl,hn,hv⟩ := odd_twist w d hd hz ho
  let M := lu_transfer w * D d
  have he : M.det = -C d := by
    rw [show M = _ from rfl,Matrix.det_mul,lu_transfer_det,ho.neg_one_pow]
    simp [D,Matrix.det_fin_two]
  have htr : X^w.length ∣ M.trace := by
    simpa [M,D,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using ht
  have hm : C d • (lu_transfer (v++w) - 1) = M.trace • M := by
    rw [lu_transfer_append,smul_sub,← Matrix.mul_smul,hv,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,Matrix.mul_assoc (lu_transfer w * _)]
    change M * M - _ = _
    rw [LUWalk.cayley,he,neg_smul,sub_neg_eq_add,add_sub_cancel_right]
  have hlen : (v++w).length = 2*w.length := by simp [hl,two_mul]
  rw [← hlen]
  apply lu_transfer_cycle_bound F k w.length hk hkn (v++w)
    (List.length_pos_iff.mp (by omega)) (by
      intro x hx
      exact (List.mem_append.mp hx).elim (hn x) (hz x))
  intro i j
  rw [← ((isUnit_iff_ne_zero.mpr hd).map (C : F →+* F[X])).dvd_mul_left]
  change X^w.length ∣ (C d • (lu_transfer (v++w)-1)) i j
  rw [hm,Matrix.smul_apply,smul_eq_mul]
  exact dvd_mul_of_dvd_left htr _
end LUCurve

open Polynomial in
theorem lu_trace_girth {F : Type} [Field F] (w : List F) (d : F)
    (hd : d ≠ 0) (hz : ∀ a ∈ w, a ≠ 0)
    (ht : X ^ w.length ∣ lu_transfer w 0 0 + C d * lu_transfer w 1 1)
    (k : ℕ) (hk : 2 ≤ k) (hkn : k+4 = 2*w.length ∨ k+5 = 2*w.length) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*w.length := by
  rcases Nat.even_or_odd w.length with he|ho
  · obtain ⟨h0,h1⟩ := LUJac.zero_diag w he
    have e := X_pow_dvd_iff.mp ht 0 (by omega)
    rw [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_C,h0,h1,mul_one] at e
    have hd' : d = -1 := by linear_combination e
    rw [hd',map_neg,map_one,neg_one_mul,← sub_eq_add_neg] at ht
    exact lu_signed_trace_girth F w hz ht k hk hkn
  · have hu := LUCurve.odd_upper k hk w d hd hz ho (by omega) ht
    have hl := lazebnik_ustimenko_lambda_graph_egirth_lower_bound F k hk
    have ee : (if Even k then k+4 else k+5) = 2*w.length := by
      simp only [Nat.even_iff]
      split <;> omega
    rw [ee] at hl
    simp [SimpleGraph.girth,le_antisymm hu hl]
