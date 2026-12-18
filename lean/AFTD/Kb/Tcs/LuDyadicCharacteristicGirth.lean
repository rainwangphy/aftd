import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonomialInflation
import AFTD.Kb.Tcs.LuMixedPowerWord
import AFTD.Kb.Tcs.LuTransferCycleBound
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphEgirthLowerBound
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuTransfer

/-!
# lu_dyadic_characteristic_girth

Topic: graphs   Node: 8be77388203a

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Compare arXiv:2209.01896 Theorem 2 and (36) for dyadic lifting. Experiment 66022. Reproof by a change of variable in the increment transfer.

For a field of characteristic p and nonnegative i and j, the girth is between k+4 and 2·2^i·p^j when k≥2 and k+4≤2(2^i(p^j−1)+1).
-/

namespace LUInflate
open Polynomial
lemma initial (F : Type) [Field F] (p j : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ w : List F, w.length=2*p^j ∧ (∀ a ∈ w, a ≠ 0) ∧
      ∀ i k, X^(p^j) ∣ (lu_transfer w - 1) i k := by
  let v : List F := [1,1]
  obtain ⟨hl,hz⟩ := LUWalk.replicate_info v (by simp [v]) (p^j)
  refine ⟨_,hl,hz,?_⟩
  let B : Mat F := !![X,1;1,0]
  have e : lu_transfer v = (X:F[X]) • B + 1 := by
    apply Matrix.ext; intro i k
    fin_cases i <;> fin_cases k <;>
      simp [v,B,lu_transfer,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have he := add_pow_char_pow_of_commute p j (Commute.one_right ((X:F[X]) • B))
  intro i k
  rw [LUWalk.repeat_word,e,he,one_pow,add_sub_cancel_right,_root_.smul_pow,
    Matrix.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _
end LUInflate
open Polynomial in
theorem lu_transfer_near_doubling {F : Type} [Field F] (w : List F) (n : ℕ)
    (ev : Even w.length) (nz : ∀ a ∈ w, a ≠ 0)
    (h : ∀ i j, X^(n+1) ∣ (lu_transfer w - 1) i j) :
    ∃ v : List F, v.length = 2*w.length ∧ (∀ a ∈ v, a ≠ 0) ∧
      ∀ i j, X^(2*n+1) ∣ (lu_transfer v - 1) i j
:= by
  exact lu_monomial_inflation (h:=0) ⟨[1],1,rfl,by simp,one_ne_zero,by simp [lu_transfer]⟩ w n ev nz h
open Polynomial in
theorem lu_dyadic_characteristic_walk (F : Type) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (i j : ℕ) :
    ∃ w : List F, w.length = 2*(2^i*p^j) ∧ (∀ a ∈ w, a ≠ 0) ∧
      ∀ r s, X^(2^i*(p^j-1)+1) ∣ (lu_transfer w - 1) r s
:= by
  induction i with
  | zero =>
    have pp : Nat.Prime p := Fact.out
    have pos : 0 < p^j := pow_pos pp.pos _
    simpa only [pow_zero,one_mul,Nat.sub_add_cancel pos] using LUInflate.initial F p j
  | succ i ih =>
    obtain ⟨w,len,nz,h⟩ := ih
    have ev : Even w.length := by rw [len];exact even_two_mul _
    obtain ⟨v,l,z,e⟩ := lu_transfer_near_doubling w _ ev nz h
    refine ⟨v,?_,z,?_⟩
    · rw [l,len,pow_succ' 2 i];ring
    · rw [pow_succ' 2 i, Nat.mul_assoc 2 (2^i)]
      exact e

theorem lu_dyadic_characteristic_girth (F : Type) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (i j k : ℕ) (hk : 2 ≤ k) (h : k+4 ≤ 2*(2^i*(p^j-1)+1)) :
    k+4 ≤ (lazebnik_ustimenko_lambda_graph F k).girth ∧
      (lazebnik_ustimenko_lambda_graph F k).girth ≤ 2*(2^i*p^j) := by
  obtain ⟨w,len,nz,e⟩ := lu_dyadic_characteristic_walk F p i j
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have non : w ≠ [] := by
    apply List.length_pos_iff.mp
    rw [len];positivity
  have hu := lu_transfer_cycle_bound F k _ hk h w non nz e
  rw [len] at hu
  have low := lazebnik_ustimenko_lambda_graph_egirth_lower_bound F k hk
  have below : ((k+4:ℕ):ℕ∞) ≤ (lazebnik_ustimenko_lambda_graph F k).egirth :=
    le_trans (by split <;> norm_cast <;> omega) low
  have nt := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hu
  exact ⟨by simpa only [SimpleGraph.girth,ENat.toNat_natCast] using ENat.toNat_le_toNat below nt,
         by simpa only [SimpleGraph.girth,ENat.toNat_natCast] using ENat.toNat_le_toNat hu (ENat.natCast_ne_top _)⟩
