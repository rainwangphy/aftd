import AFTD.Prelude
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LuEdgeCycleTransferCount
import AFTD.Kb.Tcs.LuEdgeCycleHalfWordCount
import AFTD.Kb.Tcs.LuTransferFixedBound
import AFTD.Kb.Tcs.LuTransferDet
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuCycleHalfTrace
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.C

/-!
# lu_edge_cycle_uniform_asymptotic_balanced

Topic: graphs   Node: d97145bfe06b

Provenance: helper lemma. OP-3535. Counting extension of the transfer, polynomial divisor, character variance and shift methods used for OP-3475 in lu_girth_linear_coprime and its dependencies.

There is an absolute positive natural b such that for k at least two outside residue three modulo four, 2n equal to k+4 or k+5 and n at most q, the number of simple 2n-cycles with given first edge over any finite field of odd characteristic differs from q^(floor((n+1)/2)+1) by at most bn q^floor((n+1)/2).
-/

set_option maxHeartbeats 2800000

namespace LUEdge
open Polynomial Finset Classical LUShift LUCount
variable {F : Type} [Field F] {n : ℕ} {K a b z t : F} {u v : List F} {A B P D Q : F[X]}
noncomputable section


variable [Fintype F] {r q m a : ℕ}

theorem pop_add (F : Type) [Field F] [Fintype F] (n r : ℕ) :
    pop F n (r+1+c n) = pop F n (r+c n) + LUPoly.population F n (c n) (r+1) := by
  unfold pop LUPoly.population
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro K _
  rw [← LUPoly.amount_layer,show r+1+c n=r+c n+1 by omega,total_sum,total_sum,sum_range_succ]

theorem pop_base (h2 : (2:F) ≠ 0) (hn : 0 < n) : pop F n (c n) ≤ 2*Nat.card F := by
  have h : c n=0 ∨ c n=1 := by unfold LUCount.c;omega
  rcases h with h|h
  · simp [h,pop,total_sum]
  · apply le_trans _ (LUPoly.population_zero h2 hn (c n))
    unfold pop LUPoly.population
    apply le_of_eq
    apply sum_congr rfl
    intro K _
    rw [←LUPoly.amount_layer,total_sum,h]
    simp

def Mean (F : Type) [Field F] [Fintype F] (n a : ℕ) :=
  ∀ r : ℕ, 0 < r → r ≤ n →
    Nat.dist (LUPoly.population F n (c n) r) (Nat.card F^(r+1)) ≤ a*n*Nat.card F^r

theorem pop_lt (h2 : (2:F) ≠ 0) (hn : 0 < n) (hq : n ≤ Nat.card F)
    (h : Mean F n a) (hr : r ≤ n) :
    pop F n (r+c n) ≤ 2*(a+1)*Nat.card F^(r+1) := by
  let q := Nat.card F
  have hq' : 2 ≤ q := Finite.one_lt_card
  induction r with
  | zero =>
    rw [zero_add,pow_one]
    apply (pop_base h2 hn).trans
    exact Nat.mul_le_mul_right _ (by omega)
  | succ r ih =>
    rw [pop_add,pow_succ _ (r+1)]
    have hb := h (r+1) (by omega) hr
    have he : LUPoly.population F n (c n) (r+1) ≤ (a+1)*q^(r+1)*q := by
      have hh := (Nat.dist_tri_left' (LUPoly.population F n (c n) (r+1)) (Nat.card F^(r+1+1))).trans (Nat.add_le_add_right hb _)
      apply hh.trans
      rw [pow_succ _ (r+1)]
      have k := Nat.mul_le_mul_right (Nat.card F^(r+1)) (Nat.mul_le_mul_left a hq)
      dsimp [q]
      linarith only [k]
    apply (Nat.add_le_add (ih (by omega)) he).trans
    have hh := Nat.mul_le_mul_left ((a+1)*q^(r+1)) hq'
    dsimp [q] at *
    linarith only [hh]

theorem numeric {q n r a B N C : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (ht : Nat.dist C (q^(r+1)) ≤ a*n*q^r) (hb : B ≤ 2*(a+1)*q^r)
    (hu : N ≤ (q-1)*(B+C)) (hl : (q-1)*(B+C) ≤ N+(q-1)*(n*B)) :
    Nat.dist N (q^(r+2)) ≤ (3*a+3)*n*q^(r+1) := by
  have he : q-1+1=q := by omega
  have h1 : Nat.dist N ((q-1)*C) ≤ q*(n*B) := by
    rw [Nat.mul_add] at hu hl
    have hh : (q-1)*B ≤ q*(n*B) := by
      exact Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ hn)
    have hh' := Nat.mul_le_mul_right (n*B) (show q-1 ≤ q by omega)
    unfold Nat.dist;omega
  have h2 : Nat.dist ((q-1)*C) ((q-1)*q^(r+1)) ≤ q*(a*n*q^r) := by
    rw [Nat.dist_mul_left]
    exact Nat.mul_le_mul (by omega) ht
  have h3 : Nat.dist ((q-1)*q^(r+1)) (q^(r+2)) = q^(r+1) := by
    rw [pow_succ' q (r+1),Nat.dist_mul_right,Nat.dist_eq_sub_of_le (by omega),
      show q-(q-1)=1 by omega,one_mul]
  have h := (Nat.dist.triangle_inequality N ((q-1)*C) _).trans
    (Nat.add_le_add h1 ((Nat.dist.triangle_inequality _ ((q-1)*q^(r+1)) (q^(r+2))).trans
      (Nat.add_le_add h2 h3.le)))
  apply h.trans
  rw [pow_succ]
  linarith only [Nat.mul_le_mul_left q (Nat.mul_le_mul_left n hb),
    Nat.mul_le_mul_right (q^r*q) hn]

theorem pure_bound (h2 : (2:F) ≠ 0) (hn : 3 ≤ n) (hq : n ≤ Nat.card F)
    (h : Mean F n a) :
    Nat.dist (pureCard F n) (Nat.card F^((n+1)/2+1)) ≤ (3*a+3)*n*Nat.card F^((n+1)/2) := by
  let r := n/2-1-c n
  have top : r+1+c n=n/2 := by unfold r LUCount.c;omega
  have off : r+c n=n/2-1 := by omega
  have e : (n+1)/2=r+1+1 := by unfold r LUCount.c;omega
  obtain ⟨hu,hl⟩ := lu_edge_cycle_state_bounds F h2 n hn
  rw [←top,pop_add] at hu
  rw [←off] at hl
  rw [←top,pop_add] at hl
  rw [e]
  exact numeric (by omega) Finite.one_lt_card (h _ (by omega) (by omega))
    (pop_lt h2 (by omega) hq h (by omega)) hu hl


end
end LUEdge

theorem lu_edge_cycle_uniform_asymptotic_balanced :
    ∃ b : ℕ, 0 < b ∧ ∀ (F : Type) [Field F] [Finite F], (2 : F) ≠ 0 →
      ∀ k n : ℕ, 2 ≤ k → (k+4 = 2*n ∨ k+5 = 2*n) → k%4 ≠ 3 → n ≤ Nat.card F →
      ∀ x y : LUWalk.V F k, (lazebnik_ustimenko_lambda_graph F k).Adj x y →
        Nat.dist (simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F k)
          x y (2*n)) (Nat.card F ^ ((n+1)/2+1)) ≤ b*n*Nat.card F ^ ((n+1)/2) := by
  obtain ⟨a,ha,h⟩ := lu_edge_divisor_mean
  refine ⟨3*a+3,by omega,?_⟩
  intro F _ _ h2 k n hk hkn hmod hq x y adj
  letI := Fintype.ofFinite F
  have hodd : k+4=2*n ∨ Odd n := by rw [Nat.odd_iff];omega
  rw [lu_edge_cycle_half_word_count hk hkn hodd adj]
  exact LUEdge.pure_bound (a:=a) h2 (by omega) hq
    (fun r hr hrn => h F h2 n (by omega) hq r _ hr hrn le_rfl)
