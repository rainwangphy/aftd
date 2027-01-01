import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rank_pair_delete_cuts

Topic: social_choice   Node: 8c5ed65f383a

Provenance: helper lemma. IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Reduction by deleting the minimum pair in a rank inventory.

Let each rank in an interval [L,M] be available at least once. For a strictly increasing list of natural target sums, suppose that at every threshold u the total positive shortfall from 2u is bounded by the available ranks' total positive shortfall from u. For any proposed pair a,b in the interval summing to the first target, the tail shortfall plus that of the two removed ranks still satisfies the bound.
-/

open Finset
namespace RankPeel

private lemma before {n L M u : ℕ} {T : Fin (n+1) → ℕ}
    (inc : StrictMono T) (hu : u ≤ M) (base : L+u ≤ T 0)
    (_pos : L < u) :
    (∑ i : Fin n, (2*u - T i.succ)) + (u-L) ≤ ∑ r ∈ Icc L M, (u-r) := by
  let f (r : ℕ) := u-r
  have step (i : Fin (n+1)) : T 0 + i.val ≤ T i := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := inc (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      omega
  calc
    _ ≤ ∑ i : Fin (n+1), f (L+i.val) := by
      rw [Fin.sum_univ_succ,add_comm]
      refine Nat.add_le_add (by simp [f]) (sum_le_sum fun i _ => ?_)
      have := step i.succ
      unfold f
      omega
    _ = ∑ r ∈ Ico L (L+(n+1)), f r := by
      rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
      exact Fin.sum_univ_eq_sum_range (fun j => f (L+j)) _
    _ ≤ ∑ r ∈ Icc L M, f r := by
      let D := Ico L (L+(n+1))
      have sub : D ∩ Icc L M ⊆ D := inter_subset_left
      rw [← sum_subset sub (f:=f) (by
        intro r hr ne
        have a := (mem_Ico.mp hr).1
        have b : M < r := by
          by_contra! h
          exact ne (mem_inter.mpr ⟨hr,mem_Icc.mpr ⟨a,h⟩⟩)
        unfold f
        omega)]
      exact sum_le_sum_of_subset inter_subset_right

end RankPeel

theorem rank_pair_delete_cuts (n L M a b : ℕ) (T : Fin (n+1) → ℕ) (inc : StrictMono T)
    (lo : L ≤ a) (ab : a ≤ b) (hi : b ≤ M) (first : T 0 = a+b)
    (w : ℕ → ℕ) (support : ∀ r ∈ Icc L M, 1 ≤ w r)
    (cuts : ∀ u, (∑ i, (2*u - T i)) ≤ ∑ r ∈ Icc L M, w r * (u-r)) :
    ∀ u, (∑ i : Fin n, (2*u - T i.succ)) + (u-a) + (u-b) ≤
      ∑ r ∈ Icc L M, w r * (u-r) := by
  intro u
  by_cases cut : b ≤ u
  · have h := cuts u
    rw [Fin.sum_univ_succ] at h
    omega
  by_cases sm : u ≤ L
  · have z : ∀ i : Fin n, 2*u - T i.succ = 0 := fun i => by
      have := inc.monotone (Fin.zero_le i.succ)
      omega
    simp [z, Nat.sub_eq_zero_of_le (show u ≤ a by omega),Nat.sub_eq_zero_of_le (show u ≤ b by omega)]
  have h := RankPeel.before (L:=L) (M:=M) (u:=u) inc (by omega) (by omega) (by omega)
  have l : ∑ r ∈ Icc L M, (u-r) ≤ ∑ r ∈ Icc L M, w r * (u-r) := by
    exact sum_le_sum fun r hr => Nat.le_mul_of_pos_left _ (support r hr)
  omega
