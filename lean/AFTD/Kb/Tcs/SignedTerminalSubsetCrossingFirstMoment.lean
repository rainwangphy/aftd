import AFTD.Prelude

/-!
# signed_terminal_subset_crossing_first_moment

Topic: graphs   Node: 2d3ac9682e19

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4. Auxiliary statement for the nearest-layer rank approach.

For a prescribed size, the signed incidence over subsets crossing a cut equals the full binomial mass minus the binomial masses on both sides.
-/

open Finset
namespace SplitPairMass
variable {I : Type*} [DecidableEq I]

def mass (b : I → ℚ) (A : Finset I) : ℚ := ∑ i∈A,b i

theorem subset_mass (b : I → ℚ) (A : Finset I) (k : ℕ) :
    ∑ U∈A.powersetCard (k+1),mass b U = (Nat.choose (A.card-1) k : ℚ)*mass b A := by
  classical
  unfold mass
  calc
    _ = ∑ U∈A.powersetCard (k+1), ∑ i∈A,if i∈U then b i else 0 := by
      apply sum_congr rfl; intro U hU
      rw [←sum_filter]
      have e : A.filter (fun i => i∈U)=U := by
        ext i; simp only [mem_filter,and_iff_right_iff_imp]; exact fun hi => (mem_powersetCard.mp hU).1 hi
      rw [e]
    _ = ∑ i∈A,∑ U∈A.powersetCard (k+1),if i∈U then b i else 0 := by rw [sum_comm]
    _ = _ := by
      rw [mul_sum]; apply sum_congr rfl; intro i hi
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      congr 2
      have e : ((A.powersetCard (k+1)).filter (fun U => i∈U)).card =
          ((A.powersetCard (k+1)).filter ({i} ⊆ ·)).card := by simp only [singleton_subset_iff]
      rw [e,card_filter_powersetCard_subset (s:={i}) (t:=A) (n:=k+1) (singleton_subset_iff.mpr hi) (by simp)]
      simp


end SplitPairMass

open Finset SplitPairMass in
theorem signed_terminal_subset_crossing_first_moment {I : Type*} [DecidableEq I] (b : I → ℚ) (A D : Finset I) (k : ℕ) :
    ∑ U∈A.powersetCard (k+1),
      (if ¬U⊆D ∧ ¬U⊆A\D then mass b U else 0) =
      (Nat.choose (A.card-1) k : ℚ)*mass b A
      - (Nat.choose ((A∩D).card-1) k : ℚ)*mass b (A∩D)
      - (Nat.choose ((A\D).card-1) k : ℚ)*mass b (A\D) := by
  classical
  have choose_side (T : Finset I) : (∑ U∈A.powersetCard (k+1),if U⊆T then mass b U else 0)
      = (Nat.choose ((A∩T).card-1) k : ℚ)*mass b (A∩T) := by
    rw [←sum_filter,←subset_mass]
    congr 1
    ext U
    simp only [mem_filter,mem_powersetCard,subset_inter_iff]
    tauto
  have point (U) (hu : U∈A.powersetCard (k+1)) :
      (if ¬U⊆D ∧ ¬U⊆A\D then mass b U else 0)
        = mass b U-(if U⊆D then mass b U else 0)-(if U⊆A\D then mass b U else 0) := by
    by_cases a : U⊆D <;> by_cases c : U⊆A\D <;> simp [a,c]
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<U.card by rw [(mem_powersetCard.mp hu).2]; omega)
    exact False.elim ((mem_sdiff.mp (c hi)).2 (a hi))
  rw [sum_congr rfl point,sum_sub_distrib,sum_sub_distrib,subset_mass,choose_side,choose_side]
  rw [inter_eq_right.mpr sdiff_subset]
