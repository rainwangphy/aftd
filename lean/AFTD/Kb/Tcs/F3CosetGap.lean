import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# f3_coset_gap

Topic: combinatorics   Node: ea077e8e9148

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

For natural numbers with a+b=q+1, a ≤ q, a>b+1, 6u+a ≤ a² and v ≤ u plus b choose two, the bound 6v ≥ q(q−1) forces a=q and equality in that bound.
-/

theorem f3_coset_gap {q a b u v : ℕ} (hsize : a+b=q+1) (ha : a ≤ q) (hbig : b+1 < a)
    (hu : 6*u+a ≤ a*a) (hv : v ≤ u + b.choose 2) (hl : q*(q-1) ≤ 6*v) :
    a = q ∧ 6*v = q*(q-1) := by
  have hb : 1 ≤ b := by omega
  have hq : 1 ≤ q := by omega
  have hq' : q*(q-1)+q = q*q := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hq)]
  have hb' : b*(b-1)+b = b*b := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hb)]
  rw [Nat.choose_two_right] at hv
  have hvm : 6*v ≤ 6*u + 3*(b*(b-1)) := by omega
  have hsq := congrArg (fun x : ℕ => x*x) hsize
  have bo : b = 1 := by
    by_contra h
    have h1 := Nat.mul_lt_mul_of_pos_right hbig (show 0 < b-1 by omega)
    have h2 := congrArg (fun x : ℕ => a*x) (Nat.sub_add_cancel hb)
    nlinarith only [h1,h2,hb',Nat.sub_add_cancel hb,hsq,hsize,hq',hu,hvm,hl]
  subst b
  have h : a = q := by omega
  subst a
  exact ⟨rfl,by norm_num at hv; omega⟩
