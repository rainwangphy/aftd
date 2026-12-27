import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyTwoShortEightHalfRange
import AFTD.Kb.GameTheoryEconomics.SubsidyOfFixedRowDeletions
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEnvyFreeWithSubsidy

/-!
# monotone_goods_one_dollar_subsidy_eight_three_levels

Topic: fair_division   Node: 5912fd919d66

Provenance: original. Related work: OP-4525, IN-2974. Minimizing the sum of two assignment scores in the eight-good residual. Local incidence types tested in experiments 84114 and 84121.

Let v be arbitrary real set functions of five agents on eight goods, both indexed from zero. Let w consist of four real set functions on those goods, indexed 0 through 3, let t be four real numbers, and let δ be real with 0 ≤ δ and 2δ ≤ 1. Every w(i,B) is 0, 1 or 2 for every subset B. Require w(i,{x,y}) ≤ w(i,{x}) for all i and distinct x,y. For all i from 0 to 3 and every set B of size one or two, require v(i+1,B)=t(i)+δw(i,B) plus one if B has size two and plus zero otherwise. There are no other restrictions on v, including no restrictions on agent 0. There exist an allocation of all eight goods to the five agents and real payments in [0,1] such that each agent weakly prefers its own bundle with its payment to every other bundle with that bundle’s payment.
-/

section


theorem subsidy_two_short_eight_three_levels
    (w : Fin 4 → Finset (Fin 8) → ℝ)
    (bounds : ∀ i x y, w i {x} ≤ w i {y} + 2)
    (levels : ∀ i B, ∃ k : ℤ, w i B = k)
    (hw : ∀ i x y, x ≠ y → w i {x,y} ≤ w i {x}) :
    ∃ σ : Fin 8 → Fin 5,
      (∀ j, (bundle_of σ j).card = if j.val < 2 then 1 else 2) ∧
      ∀ (a b : Fin 5), a.val < 2 → 2 ≤ b.val →
      ∀ π : Fin 4 → Fin 5, Function.Injective π → (∀ i, π i ≠ a) →
      ∃ ρ : Fin 4 → Fin 5, Function.Injective ρ ∧ (∀ i, ρ i ≠ b) ∧
        (∑ i, w i (bundle_of σ (π i))) ≤ ∑ i, w i (bundle_of σ (ρ i)) := by
  classical
  obtain ⟨σ,hσ,h⟩ := subsidy_two_short_eight_half_range w bounds hw
  have integral (π : Fin 4 → Fin 5) :
      ∃ n : ℤ, (∑ i, w i (bundle_of σ (π i))) = (n : ℝ) := by
    have val (i : Fin 4) : ∃ n : ℤ, w i (bundle_of σ (π i)) = (n : ℝ) := by
      exact levels i _
    choose n hn using val
    exact ⟨∑ i, n i,by simp only [hn,Int.cast_sum]⟩
  refine ⟨σ,hσ,?_⟩
  intro a b ha hb π hp skip
  obtain ⟨ρ,hr,sr,lt⟩ := h a b ha hb π hp skip
  refine ⟨ρ,hr,sr,?_⟩
  obtain ⟨m,hm⟩ := integral π
  obtain ⟨n,hn⟩ := integral ρ
  rw [hm,hn] at lt ⊢
  have k : m < n + 1 := by exact_mod_cast lt
  exact_mod_cast (show m ≤ n by omega)
end
set_option maxHeartbeats 1800000
open Finset

theorem monotone_goods_one_dollar_subsidy_eight_three_levels
    (v : Fin 5 → Finset (Fin 8) → ℝ)
    (w : Fin 4 → Finset (Fin 8) → ℝ)
    (t : Fin 4 → ℝ) (δ : ℝ) (hd : 0 ≤ δ) (hu : 2 * δ ≤ 1)
    (levels : ∀ i B, w i B = 0 ∨ w i B = 1 ∨ w i B = 2)
    (hw : ∀ i x y, x ≠ y → w i {x,y} ≤ w i {x})
    (base : ∀ i : Fin 4, ∀ B : Finset (Fin 8), B.card = 1 ∨ B.card = 2 →
      v i.succ B = t i + δ * w i B + if B.card = 2 then 1 else 0) :
    ∃ (τ : Fin 8 → Fin 5) (p : Fin 5 → ℝ), is_envy_free_with_subsidy v τ p ∧
      ∀ i, p i ≤ 1 := by
  classical
  have bounds : ∀ i x y, w i {x} ≤ w i {y} + 2 := by
    intro i x y
    rcases levels i {x} with a|a|a <;> rcases levels i {y} with b|b|b <;> linarith only [a,b]
  have whole : ∀ i B, ∃ k : ℤ, w i B = k := by
    intro i B
    rcases levels i B with g|g|g
    · exact ⟨0,by simpa using g⟩
    · exact ⟨1,by simpa using g⟩
    · exact ⟨2,by simpa using g⟩
  obtain ⟨σ,size,pass⟩ := subsidy_two_short_eight_three_levels w bounds whole hw
  let l := fun j : Fin 5 => if j.val < 2 then (0 : ℝ) else 1
  have value (i : Fin 4) (j : Fin 5) :
      v i.succ (bundle_of σ j) = t i + δ * w i (bundle_of σ j) + l j := by
    have s := size j
    by_cases h : j.val < 2
    · rw [if_pos h] at s
      rw [base i _ (.inl s)]
      simp [l,s,h] <;> omega
    · rw [if_neg h] at s
      rw [base i _ (.inr s)]
      simp [l,s,h] <;> omega
  let A := fun π : Equiv.Perm (Fin 5) => ∑ i : Fin 4, v i.succ (bundle_of σ (π i.succ))
  let W := fun π : Equiv.Perm (Fin 5) => ∑ i : Fin 4, w i (bundle_of σ (π i.succ))
  have eq (π : Equiv.Perm (Fin 5)) :
      A π + l (π 0) = (∑ i, t i) + δ * W π + ∑ j, l j := by
    have z := Equiv.sum_comp π l
    rw [Fin.sum_univ_succ (fun i => l (π i))] at z
    unfold A W
    simp only [value,sum_add_distrib,← mul_sum]
    linarith only [z]
  have easy (π : Equiv.Perm (Fin 5)) (b : Fin 5) (hle : l b ≤ l (π 0)) :
      ∃ ρ : Equiv.Perm (Fin 5), ρ 0 = b ∧ A π ≤ A ρ + 1 := by
    let ρ := π.trans (Equiv.swap (π 0) b)
    have hρ : ρ 0 = b := Equiv.swap_apply_left _ _
    refine ⟨ρ,hρ,?_⟩
    let fee := fun j : Fin 5 => if j = b then (1:ℝ) else 0
    have s : (∑ i : Fin 4, fee (π i.succ)) ≤ 1 := by
      have total := Equiv.sum_comp π fee
      rw [Fin.sum_univ_succ (fun i => fee (π i))] at total
      have z : (∑ j, fee j) = 1 := by simp [fee]
      have pos : 0 ≤ fee (π 0) := by unfold fee; split <;> norm_num
      linarith only [total,z,pos]
    apply le_trans _ (add_le_add_right s (A ρ))
    unfold A
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases u : π i.succ = b
    · have r : ρ i.succ = π 0 := by simp [ρ,u]
      rw [value,value,u,r,show fee b = 1 by simp [fee]]
      have k : w i (bundle_of σ b) - w i (bundle_of σ (π 0)) ≤ 2 := by
        rcases levels i (bundle_of σ b) with g|g|g <;>
          rcases levels i (bundle_of σ (π 0)) with j|j|j <;> linarith only [g,j]
      linarith only [mul_le_mul_of_nonneg_left k hd,hu,hle]
    · have r : ρ i.succ = π i.succ := Equiv.swap_apply_of_ne_of_ne
        (fun h => Fin.succ_ne_zero _ (π.injective h)) u
      simp [r,fee,u]
  apply subsidy_of_fixed_row_deletions v σ 0 1
  intro a b π hπ
  have reduce (τ : Equiv.Perm (Fin 5)) :
      (∑ i, if i = 0 then 0 else v i (bundle_of σ (τ i))) = A τ := by
    rw [Fin.sum_univ_succ]
    simp [A]
  suffices g : ∃ ρ : Equiv.Perm (Fin 5), ρ 0 = b ∧ A π ≤ A ρ + 1 by
    obtain ⟨ρ,hρ,k⟩ := g
    exact ⟨ρ,hρ,by rw [reduce,reduce]; exact k⟩
  by_cases ha : a.val < 2
  case neg =>
    exact easy π b (by rw [hπ]; unfold l; rw [if_neg ha]; split <;> norm_num)
  by_cases hb : b.val < 2
  · exact easy π b (by simp only [hπ,l,if_pos ha,if_pos hb,le_refl])
  obtain ⟨g,inj,avoid,good⟩ := pass a b ha (by omega) (fun i => π i.succ)
    (π.injective.comp (Fin.succ_injective _))
    (fun i e => Fin.succ_ne_zero i (π.injective (e.trans hπ.symm)))
  let f : Fin 5 → Fin 5 := Fin.cases b g
  have fi : Function.Injective f := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · exact fun h => (avoid _ h.symm).elim
    · exact fun h => (avoid _ h).elim
    · exact fun h => congrArg Fin.succ (inj h)
  let ρ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  have hρ : ρ 0 = b := rfl
  refine ⟨ρ,hρ,?_⟩
  have good' : W π ≤ W ρ := good
  have lp : l (π 0) = 0 := by simp only [l,hπ,if_pos ha]
  have lr : l (ρ 0) = 1 := by simp only [l,hρ,if_neg hb]
  linarith only [eq π,eq ρ,lp,lr,mul_le_mul_of_nonneg_left good' hd]
