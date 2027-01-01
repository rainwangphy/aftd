import AFTD.Prelude

/-!
# odd_prime_floor_union_estimate

Topic: graphs   Node: 552f92789ec6

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

For integers c > 0, 2 ≤ u < v and n ≥ 0, put F=(u+v−1)/(uv). Then floor(n/(cu))+floor(n/(cv))−floor(n/(cuv)) lies between nF/c−2 and nF/c+1.
-/

theorem odd_prime_floor_union_estimate {c u v : ℕ} (hc : 0 < c) (hu : 2 ≤ u) (hv : u < v)
    (n : ℕ) :
    let D := n/(c*u)+n/(c*v)-n/(c*u*v)
    let F := ((u:ℝ)+v-1)/(u*v)
    n/(c:ℝ)*F - 2 ≤ (D:ℝ) ∧ (D:ℝ) ≤ n/(c:ℝ)*F + 1 := by
  intro D F
  have div (a : ℕ) (ha : 0 < a) :
      (n:ℝ)/a - 1 ≤ ↑(n/a : ℕ) ∧ ↑(n/a : ℕ) ≤ (n:ℝ)/a := by
    refine ⟨?_,Nat.cast_div_le⟩
    have hr : 0 < (a:ℝ) := by exact_mod_cast ha
    have b := Nat.lt_mul_div_succ n ha
    rw [sub_le_iff_le_add,div_le_iff₀ hr,mul_comm]
    exact_mod_cast b.le
  have up : 0 < u := by omega
  have vp : 0 < v := by omega
  have l := div (c*u) (by positivity)
  have r := div (c*v) (by positivity)
  have i := div (c*u*v) (by positivity)
  have hsub : n/(c*u*v) ≤ n/(c*u)+n/(c*v) := by
    exact le_trans (Nat.div_le_div_left (Nat.le_mul_of_pos_right _ vp) (by positivity))
      (Nat.le_add_right _ _)
  have eq : (n:ℝ)/c*F = (n:ℝ)/↑(c*u:ℕ)+(n:ℝ)/↑(c*v:ℕ)-(n:ℝ)/↑(c*u*v:ℕ) := by
    unfold F
    push_cast
    field_simp
    ring
  unfold D
  rw [eq,Nat.cast_sub hsub,Nat.cast_add]
  constructor <;> linarith only [l.1,l.2,r.1,r.2,i.1,i.2]
