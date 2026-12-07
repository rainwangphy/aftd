import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ks2_padding_dimension_bound

Topic: np_completeness   Node: fde59f4487ad

Provenance: helper lemma. arXiv:2611.27740, Theorem 3.1 and Lemmas 3.1–3.5. Semantic construction of the real repeated frame. The binary-cube orthogonality step uses the existing BooleanAnalysis.sum_chiS_mul_eq theorem.

Pad each vertex star to its least power-of-two size and give every padding slot a private coordinate. For any finite r-uniform hypergraph, the resulting ambient dimension is at most (r+1) times its edge count plus its vertex count, including isolated vertices.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
def ks2_edge_star {V E : Type*} [DecidableEq V] [Fintype E] (edge : E → Finset V) (v : V) : Finset E :=
  univ.filter fun h => v ∈ edge h

def ks2_pad_exp {V E : Type*} [DecidableEq V] [Fintype E] (edge : E → Finset V) (v : V) : ℕ :=
  Nat.clog 2 (ks2_edge_star edge v).card

def ks2_pad_amount {V E : Type*} [DecidableEq V] [Fintype E] (edge : E → Finset V) (v : V) : ℕ :=
  2^(ks2_pad_exp edge v) - (ks2_edge_star edge v).card

abbrev ks2_padded_coord {V E : Type*} [DecidableEq V] [Fintype E] (edge : E → Finset V) :=
  E ⊕ (Σ v, Fin (ks2_pad_amount edge v))

theorem ks2_padding_bound (n : ℕ) : 2^(Nat.clog 2 n)-n ≤ n+1 := by
  by_cases h : 1<n
  · have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have hk : 0 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using h)
    change 2^(Nat.clog 2 n-1) < n at hh
    rw [show Nat.clog 2 n = (Nat.clog 2 n-1)+1 by omega, pow_succ]
    omega
  · interval_cases n <;> decide

theorem ks2_padding_dimension_bound {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (edge : E → Finset V) (r : ℕ) (hc : ∀ h, (edge h).card = r) :
    Fintype.card (ks2_padded_coord edge) ≤ (r+1)*Fintype.card E + Fintype.card V := by
  classical
  have hsum : ∑ v, (ks2_edge_star edge v).card = r*Fintype.card E := by
    calc
      _ = ∑ v : V, ∑ h : E, if v ∈ edge h then 1 else 0 := by simp [ks2_edge_star,← sum_filter]
      _ = ∑ h : E, ∑ v : V, if v ∈ edge h then 1 else 0 := sum_comm
      _ = _ := by simp [← sum_filter,hc,Nat.mul_comm]
  have hpad : ∑ v, ks2_pad_amount edge v ≤ ∑ v, ((ks2_edge_star edge v).card+1) :=
    sum_le_sum (fun v _ => ks2_padding_bound _)
  simp only [sum_add_distrib, hsum, sum_const, card_univ, nsmul_eq_mul,mul_one] at hpad
  simp only [ks2_padded_coord,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  nlinarith
