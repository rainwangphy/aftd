import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_window_rounding

Topic: fair_division   Node: 22087f468f8c

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

If a,b are positive and 2(a+b) ≤ d, write d=x+y with x≥2a, y≥2b, d a < x(a+b+1) and d b < y(a+b+1).
-/

theorem mms_window_rounding {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : 2*(a+b) ≤ d) :
    ∃ x y : ℕ, x+y = d ∧ 2*a ≤ x ∧ 2*b ≤ y ∧
      d*a < x*(a+b+1) ∧ d*b < y*(a+b+1) := by
  let s := a+b+1
  have hs : 0 < s := by dsimp [s]; omega
  let z := d*a/s+1
  have hz : d*a < z*s ∧ z*s ≤ d*a+s := by
    have ht := Nat.mod_add_div (d*a) s
    have hl := Nat.mod_lt (d*a) hs
    dsimp [z]
    rw [Nat.add_mul,one_mul,mul_comm (d*a/s)]
    omega
  let x := max (2*a) z
  have hx : 2*a ≤ x := le_max_left ..
  have hl : d*a < x*s := hz.1.trans_le (Nat.mul_le_mul_right s (le_max_right ..))
  have hu : x*s + d*b < d*s := by
    rcases max_choice (2*a) z with e | e <;> dsimp [x] <;> rw [e]
    · dsimp [s]
      nlinarith [Nat.mul_le_mul_right a h]
    · have h₁ := hz.2
      dsimp [s] at h₁ ⊢
      nlinarith
  have hy : x + 2*b ≤ d := by
    by_contra! hbig
    have le := Nat.mul_le_mul_right s (show d+1 ≤ x+2*b by omega)
    dsimp [s] at hu le
    have ux : x = z := by
      rcases max_choice (2*a) z with e | e
      · have : x = 2*a := e
        omega
      · exact e
    have ub := hz.2
    rw [← ux] at ub
    dsimp [s] at ub
    nlinarith [Nat.mul_le_mul_right b h]
  refine ⟨x,d-x,by omega,hx,by omega,hl,?_⟩
  rw [Nat.sub_mul]
  dsimp [s] at hu
  omega
