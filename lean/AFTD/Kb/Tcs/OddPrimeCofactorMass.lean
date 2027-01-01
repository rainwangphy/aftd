import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeMomentCeiling
import AFTD.Kb.Tcs.OddPrimeMomentWeight

/-!
# odd_prime_cofactor_mass

Topic: graphs   Node: 7ef4c82ce70c

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. An exact comparison on short intervals of odd cofactors.

Let Y be a set of odd natural numbers at most M, S a finite set of positive integers, P a finite set of naturals and a a map on naturals. Each y in Y has a divisor in S mapped into P. If each group p in P has reciprocal sum at most 1/p, then |Y| ≤ (M+1−|Y|)∑_{p in P}1/p.
-/

open Finset in
theorem odd_prime_cofactor_mass {M : ℕ} (Y : Finset ℕ)
    (hy : ∀ y ∈ Y, Odd y ∧ y ≤ M)
    (S : Finset ℕ) (a : ℕ → ℕ) (pr : ∀ r ∈ S, 0 < r)
    (P : Finset ℕ)
    (cap : ∀ p ∈ P, (∑ r ∈ S.filter (fun r => a r=p), 1/(r:ℝ)) ≤ 1/(p:ℝ))
    (sat : ∀ y ∈ Y, ∃ r ∈ S, a r ∈ P ∧ r ∣ y) :
    (Y.card:ℝ) ≤ ((M:ℝ)+1-Y.card) * ∑ p ∈ P, 1/(p:ℝ) := by
  let A := (M:ℝ)+1-Y.card
  let μ := fun y : ℕ => max (2*A-(y:ℝ)) 0
  let R := S.filter (fun r => a r ∈ P)
  have pos : 0 < A := by
    have sub : Y ⊆ Icc 1 M := by
      intro y h
      obtain ⟨⟨k,hk⟩,le⟩ := hy y h
      exact mem_Icc.mpr ⟨by omega,le⟩
    have b := card_le_card sub
    rw [Nat.card_Icc] at b
    have t : (Y.card:ℝ) ≤ M := by exact_mod_cast (show Y.card ≤ M by omega)
    unfold A
    linarith only [t]
  have nn (y : ℕ) : 0 ≤ μ y := le_max_right _ _
  have rc : (∑ r ∈ R, 1/(r:ℝ)) ≤ ∑ p ∈ P, 1/(p:ℝ) := by
    have mp : ∀ r ∈ R, a r ∈ P := fun _ h => (mem_filter.mp h).2
    rw [← sum_fiberwise_of_maps_to mp (fun r : ℕ => 1/(r:ℝ))]
    exact sum_le_sum fun p hp => le_trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (show R ⊆ S from filter_subset _ _)) (by intros; positivity)) (cap p hp)
  have cost : (∑ y ∈ Y, (2*A-(y:ℝ))) ≤ A^2 * ∑ p ∈ P, 1/(p:ℝ) := by
    calc
      _ ≤ ∑ y ∈ Y, ∑ r ∈ R, if r ∣ y then μ y else 0 := by
        apply sum_le_sum
        intro y h
        obtain ⟨r,hr,hp,hd⟩ := sat y h
        refine le_trans ?_ (single_le_sum (f:=fun r => if r ∣ y then μ y else 0)
          (fun t _ => by split; exact nn y; exact le_rfl)
          (show r ∈ R from mem_filter.mpr ⟨hr,hp⟩))
        rw [if_pos hd]
        exact le_max_left _ _
      _ ≤ ∑ r ∈ R, A^2 * (1/(r:ℝ)) := by
        rw [sum_comm]
        apply sum_le_sum
        intro r h
        rw [← sum_filter,mul_one_div]
        exact odd_prime_moment_weight Y (fun y hy' => (hy _ hy').1) A r (pr r (mem_filter.mp h).1)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left rc (sq_nonneg _)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at cost
  have ceil := odd_prime_moment_ceiling M Y hy
  rw [← Nat.cast_le (α:=ℝ)] at ceil
  push_cast at ceil
  apply le_of_mul_le_mul_left _ pos
  unfold A at *
  linarith only [ceil,cost]
