import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrGridSpace

/-!
# ejr_variant_slot_bound

Topic: social_choice   Node: f081b0bcb4d9

Provenance: helper lemma. IN-3637, OP-22, arXiv:2007.01795 §7.1 Question 2. Obstruction to the sufficient condition in ejr_prepaid_of_seed_alternative. Experiment 95145 checks the numerical parameters. The ranking problem remains open.

For L below 48, twelve base rows of capacity four and sixteen seed columns of capacity three each have at least 48−L available slots. Suppose each active triple with an auxiliary row pays the fee and, when the special core is active, its missing fee has the stated upper bound. Then aggregate prices on the slots, the special row allowance R and a correction 28HK cover all 48−L fees.
-/

namespace EJRVariant
open Finset

lemma findSlot {n d : ℕ} (A X : Fin n → ℕ) (h : (∑ i, A i) < n*d) :
    ∃ i, A i < d ∧ ∀ j, A j < d → X i ≤ X j := by
  let s := univ.filter fun i => A i < d
  have ns : s.Nonempty := by
    by_contra no
    have lo : (∑ _i : Fin n, d) ≤ ∑ i, A i := by
      refine sum_le_sum fun i _ => le_of_not_gt fun lt => ?_
      exact no ⟨i, mem_filter.mpr ⟨mem_univ i, lt⟩⟩
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at lo
    exact h.not_ge lo
  obtain ⟨i, hi, mi⟩ := exists_min_image s X ns
  exact ⟨i, (mem_filter.mp hi).2, fun j hj => mi j (mem_filter.mpr ⟨mem_univ j,hj⟩)⟩

lemma paySlots {n d b : ℕ} (A X : Fin n → ℕ) (lo : ∀ i, A i < d → b ≤ X i) :
    (n*d - ∑ i, A i)*b ≤ ∑ i, (d-A i)*X i := by
  have h := ejr_grid_space (X := univ) A d
  rw [card_univ,Fintype.card_fin] at h
  refine (Nat.mul_le_mul_right b h).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rcases lt_or_ge (A i) d with hi|hi
  · exact Nat.mul_le_mul_left _ (lo i hi)
  · simp only [Nat.sub_eq_zero_of_le hi,zero_mul,le_refl]
end EJRVariant
open EJRVariant Finset

theorem ejr_variant_slot_bound {H K L h : ℕ} (hl : L < 48) (A : Fin 12 → ℕ) (B : Fin 16 → ℕ)
    (C : Fin 9 → ℕ) (ax : ∑ i, A i = L) (byy : ∑ i, B i = L) (cz : (∑ i, C i) + h = L)
    (X : Fin 12 → ℕ) (Y : Fin 16 → ℕ) (Z : Fin 9 → ℕ) (R : ℕ)
    (zcap : ∀ i, Z i ≤ 4*H*K)
    (fee : ∀ i j k, A i ≤ 4 → B j ≤ 2 → C k ≤ 4 →
      K*(28*H+64) ≤ X i+Y j+Z k)
    (spec : ∀ i j, A i ≤ 4 → B j ≤ 2 → h ≤ 4 → ∃ b : ℕ, b ≤ 4*H*K ∧
      K*(28*H+64) ≤ X i+Y j+b ∧ (12-h)*b ≤ R+28*H*K) :
    (48-L)*(K*(28*H+64)) ≤ (∑ i, (4-A i)*X i) + (∑ j, (3-B j)*Y j) +
      (∑ k, (4-C k)*Z k) + R + 28*H*K := by
  obtain ⟨i,hi,mi⟩ := findSlot (d:=4) A X (by omega)
  obtain ⟨j,hj,mj⟩ := findSlot (d:=3) B Y (by omega)
  have hi' : A i ≤ 4 := by omega
  have hj' : B j ≤ 2 := by omega
  have xa := paySlots A X mi
  have yb := paySlots B Y mj
  rw [ax,show 12*4=48 by rfl] at xa
  rw [byy,show 16*3=48 by rfl] at yb
  let b := K*(28*H+64) - (X i+Y j)
  have rem (z : ℕ) (hz : K*(28*H+64) ≤ X i+Y j+z) : b ≤ z := by
    unfold b
    omega
  have zc := paySlots (b:=b) (d:=4) C Z (fun k hk =>
    rem _ (fee i j k hi' hj' (by omega)))
  have sr : (12-h)*b ≤ R+28*H*K := by
    by_cases good : h ≤ 4
    · obtain ⟨z,_,hz,price⟩ := spec i j hi' hj' good
      exact (Nat.mul_le_mul_left _ (rem _ hz)).trans price
    obtain ⟨k,hk,_⟩ := findSlot (d:=5) C Z (by omega)
    have bc := (rem _ (fee i j k hi' hj' (by omega))).trans (zcap k)
    have price : (12-h)*b ≤ 7*(4*H*K) := Nat.mul_le_mul (by omega) bc
    have eq : 7*(4*H*K) = 28*H*K := by ring
    exact price.trans (eq.le.trans (Nat.le_add_left _ _))
  have slots : 48-L ≤ (9*4 - ∑ k, C k) + (12-h) := by omega
  have sb := Nat.mul_le_mul_right b slots
  rw [add_mul] at sb
  have pay : (48-L)*(K*(28*H+64)) ≤ (48-L)*(X i+Y j+b) :=
    Nat.mul_le_mul_left _ (by unfold b; omega)
  rw [mul_add (48-L) (X i+Y j) b,mul_add (48-L) (X i) (Y j)] at pay
  omega
