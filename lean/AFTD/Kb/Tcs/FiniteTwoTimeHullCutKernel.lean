import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteFallingFactorialMomentSeparation

/-!
# finite_two_time_hull_cut_kernel

Topic: graphs   Node: 6e4edd9338fc

Provenance: helper lemma. Arbitrary-cut extension of the missing-edge argument in arXiv:2612.02091v1, Lemma F.4, for nearest-terminal orbit rank in Conjecture 4.4.

Given finitely many weighted early histories, each remaining label has a fixed set of sites it would add, and each history has a finite set of sites still missing. Vanishing of every weighted histogram indexed by the number of added labels and the number of still-missing sites is equivalent to vanishing of every histogram indexed by the number of cut sites among the initially missing sites and the number of remaining labels whose paths avoid those cuts. The weights are arbitrary rational numbers and the finite sets can vary with the early history.
-/

open Finset

namespace HullCut

variable {E L : Type*} [DecidableEq E] [DecidableEq L]

def missing (F : Finset E) (P : L → Finset E) (B : Finset L) : Finset E :=
  F.filter (fun e => ∀ j ∈ B, e ∉ P j)

def allowed (U : Finset L) (P : L → Finset E) (D : Finset E) : Finset L :=
  U.filter (fun j => Disjoint D (P j))

private theorem disjoint_swap (F : Finset E) (U : Finset L) (P : L → Finset E)
    {B : Finset L} {D : Finset E} (hB : B ⊆ U) (hD : D ⊆ F) :
    D ⊆ missing F P B ↔ B ⊆ allowed U P D := by
  constructor
  · intro h j hj
    refine mem_filter.mpr ⟨hB hj, Finset.disjoint_left.mpr ?_⟩
    intro e he
    exact (mem_filter.mp (h he)).2 j hj
  · intro h e he
    refine mem_filter.mpr ⟨hD he, ?_⟩
    intro j hj
    exact Finset.disjoint_left.mp (mem_filter.mp (h hj)).2 he

private theorem card_subsets_inside {α : Type*} [DecidableEq α] (A F : Finset α)
    (hAF : A ⊆ F) (k : ℕ) :
    ∑ D ∈ F.powersetCard k, (if D ⊆ A then 1 else 0 : ℕ) = A.card.choose k := by
  classical
  have he : (F.powersetCard k).filter (fun D => D ⊆ A) = A.powersetCard k := by
    ext D
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hAF,h.2⟩,h.1⟩⟩
  rw [← card_powersetCard k A, ← he, card_filter]

theorem hull_cut_binomial_swap (F : Finset E) (U : Finset L) (P : L → Finset E)
    (k r : ℕ) :
    ∑ B ∈ U.powersetCard k, (missing F P B).card.choose r =
      ∑ D ∈ F.powersetCard r, (allowed U P D).card.choose k := by
  classical
  calc
    _ = ∑ B ∈ U.powersetCard k, ∑ D ∈ F.powersetCard r,
          (if D ⊆ missing F P B then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro B _
        exact (card_subsets_inside _ _ (filter_subset _ _) _).symm
    _ = ∑ D ∈ F.powersetCard r, ∑ B ∈ U.powersetCard k,
          (if B ⊆ allowed U P D then 1 else 0 : ℕ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro D hD
        apply sum_congr rfl
        intro B hB
        simp only [disjoint_swap F U P (mem_powersetCard.mp hB).1 (mem_powersetCard.mp hD).1]
    _ = _ := by
        apply sum_congr rfl
        intro D _
        exact card_subsets_inside _ _ (filter_subset _ _) _

end HullCut

open Finset in
private theorem finite_cut_binomial_moment_separation (S : Finset ℕ) (a : ℕ → ℚ)
    (h : ∀ k, ∑ s ∈ S, a s * (s.choose k : ℚ) = 0) :
    ∀ s ∈ S, a s = 0 := by
  apply finite_falling_factorial_moment_separation
  intro k
  have he := congrArg (fun z : ℚ => z * (k.factorial : ℚ)) (h k)
  simpa only [Finset.sum_mul, mul_assoc, ← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm _ k.factorial,
    zero_mul] using he

private theorem family_histogram_binomial_transform {I J : Type*} (A : Finset I)
    (B : I → Finset J) (w : I → ℚ) (f : I → J → ℕ) (N k : ℕ)
    (hb : ∀ i ∈ A, ∀ j ∈ B i, f i j ≤ N) :
    (∑ h ∈ range (N+1),
      (∑ i ∈ A, w i * (((B i).filter (fun j => f i j = h)).card : ℚ)) *
        (h.choose k : ℚ)) =
    ∑ i ∈ A, w i * ∑ j ∈ B i, ((f i j).choose k : ℚ) := by
  classical
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum]
  congr 1
  have hside (h : ℕ) :
      (((B i).filter (fun j => f i j = h)).card : ℚ) * (h.choose k : ℚ) =
        ∑ j ∈ (B i).filter (fun j => f i j = h), ((f i j).choose k : ℚ) := by
    calc
      _ = ∑ _j ∈ (B i).filter (fun j => f i j = h), (h.choose k : ℚ) := by simp
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        rw [(mem_filter.mp hj).2]
  simp_rw [hside]
  exact sum_fiberwise_of_maps_to (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (hb i hi j hj))) _

private theorem family_histogram_binomial_zero_iff {I J : Type*} (A : Finset I)
    (B : I → Finset J) (w : I → ℚ) (f : I → J → ℕ) (N : ℕ)
    (hb : ∀ i ∈ A, ∀ j ∈ B i, f i j ≤ N) :
    (∀ k : ℕ, (∑ i ∈ A, w i * ∑ j ∈ B i, ((f i j).choose k : ℚ)) = 0) ↔
    ∀ h : ℕ, (∑ i ∈ A, w i * (((B i).filter (fun j => f i j = h)).card : ℚ)) = 0 := by
  classical
  constructor
  · intro hm h
    by_cases hN : h ≤ N
    · apply finite_cut_binomial_moment_separation (range (N+1))
          (fun a => ∑ i ∈ A, w i * (((B i).filter (fun j => f i j = a)).card : ℚ))
          _ h (mem_range.mpr (by omega))
      intro k
      rw [family_histogram_binomial_transform A B w f N k hb, hm]
    · apply sum_eq_zero
      intro i hi
      have he : (B i).filter (fun j => f i j = h) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro j hj heq
        exact hN (heq ▸ hb i hi j hj)
      simp [he]
  · intro hz k
    rw [← family_histogram_binomial_transform A B w f N k hb]
    simp [hz]

open Finset HullCut in
theorem finite_two_time_hull_cut_kernel {I E L : Type*} [DecidableEq E] [DecidableEq L]
    [Fintype E] [Fintype L] (A : Finset I) (F : I → Finset E) (U : I → Finset L)
    (P : I → L → Finset E) (w : I → ℚ) :
    (∀ k h : ℕ, (∑ i ∈ A, w i * ((((U i).powersetCard k).filter
        (fun B => (missing (F i) (P i) B).card = h)).card : ℚ)) = 0) ↔
    ∀ r s : ℕ, (∑ i ∈ A, w i * ((((F i).powersetCard r).filter
        (fun D => (allowed (U i) (P i) D).card = s)).card : ℚ)) = 0 := by
  classical
  have swap (k r : ℕ) :
      (∑ i ∈ A, w i * ∑ B ∈ (U i).powersetCard k, (((missing (F i) (P i) B).card).choose r : ℚ)) =
        ∑ i ∈ A, w i * ∑ D ∈ (F i).powersetCard r, (((allowed (U i) (P i) D).card).choose k : ℚ) := by
    apply sum_congr rfl
    intro i _
    congr 1
    exact_mod_cast hull_cut_binomial_swap (F i) (U i) (P i) k r
  have left (k : ℕ) := family_histogram_binomial_zero_iff A (fun i => (U i).powersetCard k) w
    (fun i B => (missing (F i) (P i) B).card) (Fintype.card E)
    (fun _ _ _ _ => card_le_univ _)
  have right (r : ℕ) := family_histogram_binomial_zero_iff A (fun i => (F i).powersetCard r) w
    (fun i D => (allowed (U i) (P i) D).card) (Fintype.card L)
    (fun _ _ _ _ => card_le_univ _)
  exact ⟨fun h r => (right r).mp (fun k => (swap k r) ▸ (left k).mpr (h k) r),
    fun h k => (left k).mp (fun r => (swap k r).symm ▸ (right r).mpr (h r) k)⟩
