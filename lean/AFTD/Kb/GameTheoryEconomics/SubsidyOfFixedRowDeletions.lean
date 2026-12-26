import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyIffDuplicateWelfare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEnvyFreeWithSubsidy

/-!
# subsidy_of_fixed_row_deletions

Topic: fair_division   Node: 0ca3f6b18208

Provenance: helper lemma. OP-4525, IN-2862. Secretive assignment reduction for arbitrary valuations.

Fix a complete assignment σ, a distinguished agent z and a real cap B. Suppose that the optimal welfare of matching all agents other than z to the bundles other than a, as a ranges over the bundle labels, has spread at most B. The sums are taken over permutations assigning z to the excluded bundle and ignoring the value to z. Then there is a complete allocation with nonnegative envy-eliminating payments at most B. No valuation assumptions are needed.
-/

set_option maxHeartbeats 1500000
namespace SubsidyOmit
open Finset
variable {n : ℕ}
lemma balance (d : Fin n → Fin n) (a b z : Fin n) (g : Equiv.Perm (Fin n)) (hg : g z = b)
    (hd : ∀ r : Fin n → ℝ, (∑ i, r (d i)) + r a = (∑ i, r i) + r b) (r : Fin n → ℝ) :
    (∑ i, (r (d i) + r (Function.update g z a i))) = (∑ i, r i) + ∑ i, r i := by
  have edit : (∑ i, r (Function.update g z a i)) + r b = (∑ i, r (g i)) + r a := by
    rw [← sum_erase_add _ _ (mem_univ z),
      ← sum_erase_add univ (fun i => r (g i)) (mem_univ z)]
    have eq : (∑ i ∈ univ.erase z, r (Function.update g z a i)) =
        ∑ i ∈ univ.erase z, r (g i) := by
      exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [eq,Function.update_self,hg]
    ring
  rw [Equiv.sum_comp g r] at edit
  rw [sum_add_distrib]
  linarith only [edit,hd r]

lemma color (d e : Fin n → Fin n) (z : Fin n)
    (h : ∀ r : Fin n → ℝ, (∑ i, (r (d i) + r (e i))) = (∑ i, r i) + ∑ i, r i) :
    ∃ π ρ : Equiv.Perm (Fin n), π z = d z ∧ ρ z = e z ∧
      ∀ w : Fin n → Fin n → ℝ, (∑ i, w i (π i)) + (∑ i, w i (ρ i)) =
        (∑ i, w i (d i)) + ∑ i, w i (e i) := by
  classical
  let t := fun i => if i = z then ({d i} : Finset (Fin n)) else {d i, e i}
  have hall (s : Finset (Fin n)) : s.card ≤ (s.biUnion t).card := by
    let R := s.biUnion t
    let r := fun i => if i ∈ R then (1:ℝ) else 0
    have hsum : (∑ i, r i) = (R.card : ℝ) := by simp [r]
    have nonneg (i) : 0 ≤ r i := by unfold r; split <;> norm_num
    have low : (∑ i, (if i ∈ s then (2:ℝ) else 0)) ≤
        ∑ i, ((r (d i) + r (e i)) + if i = z then 1 else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ s
      · have f : d i ∈ R := mem_biUnion.mpr ⟨i,hi,by unfold t; split <;> simp⟩
        by_cases hiz : i = z
        · rw [if_pos hi,if_pos hiz,show r (d i) = 1 by simp [r,f]]
          linarith only [nonneg (e i)]
        · have g : e i ∈ R := mem_biUnion.mpr ⟨i,hi,by simp [t,hiz]⟩
          norm_num [hi,r,f,g,hiz]
      · rw [if_neg hi]
        exact add_nonneg (add_nonneg (nonneg _) (nonneg _)) (by split <;> norm_num)
    rw [sum_add_distrib,h r,hsum] at low
    have low' : 2 * (s.card : ℝ) ≤ (R.card : ℝ) + R.card + 1 := by
      simpa [mul_comm] using low
    have q : 2 * s.card ≤ R.card + R.card + 1 := by exact_mod_cast low'
    change s.card ≤ R.card
    omega
  obtain ⟨m,hm,ht⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  let π := Equiv.ofBijective m (Finite.injective_iff_bijective.mp hm)
  have mz : m z = d z := by simpa [t] using ht z
  let l := fun i => if m i = d i then e i else d i
  have decomp (w : Fin n → Fin n → ℝ) :
      (∑ i, w i (π i)) + (∑ i, w i (l i)) = (∑ i, w i (d i)) + ∑ i, w i (e i) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change w i (m i) + w i (l i) = _
    by_cases hi : m i = d i
    · simp [l,hi]
    · have iz : i ≠ z := by rintro rfl; exact hi mz
      have ei : m i = e i := by simpa [t,iz,hi] using ht i
      unfold l
      rw [if_neg hi,ei,add_comm]
  have onto : Function.Surjective l := by
    intro j
    by_contra! he
    let r := fun i => if i = j then (1:ℝ) else 0
    have hd := decomp (fun _ i => r i)
    have hh := h r
    rw [sum_add_distrib] at hh
    rw [Equiv.sum_comp π r,hh] at hd
    simp [r,he] at hd
  exact ⟨π,Equiv.ofBijective l (Finite.surjective_iff_bijective.mp onto),
    mz,show l z = e z by simp [l,mz],decomp⟩
end SubsidyOmit

theorem subsidy_of_fixed_row_deletions {m n : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (σ : Fin m → Fin n) (z : Fin n) (B : ℝ)
    (h : ∀ (a b : Fin n) (π : Equiv.Perm (Fin n)), π z = a →
      ∃ ρ : Equiv.Perm (Fin n), ρ z = b ∧
        (∑ i, if i = z then 0 else v i (bundle_of σ (π i))) ≤
        (∑ i, if i = z then 0 else v i (bundle_of σ (ρ i))) + B) :
    ∃ (τ : Fin m → Fin n) (p : Fin n → ℝ), is_envy_free_with_subsidy v τ p ∧ ∀ i, p i ≤ B := by
  classical
  let w := fun i j => v i (bundle_of σ j)
  let M := fun d : Fin n → Fin n => ∑ i, w i (d i)
  let W := fun d : Fin n → Fin n => ∑ i, if i = z then 0 else w i (d i)
  have eq (d : Fin n → Fin n) : M d = W d + w z (d z) := by
    unfold M W
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z),
        ← Finset.sum_erase_add Finset.univ (fun i => if i = z then 0 else w i (d i)) (Finset.mem_univ z)]
    rw [if_pos rfl,add_zero]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.mem_erase.mp hi).1]
  have test (a b : Fin n) (d : Fin n → Fin n)
      (hd : ∀ r : Fin n → ℝ, (∑ i, r (d i)) + r a = (∑ i, r i) + r b) :
      ∃ π : Equiv.Perm (Fin n), M d ≤ M π + B := by
    let S := Finset.univ.filter fun ρ : Equiv.Perm (Fin n) => ρ z = b
    obtain ⟨g,hg,ho⟩ := Finset.exists_max_image S (fun ρ => W ρ)
      ⟨Equiv.swap z b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Equiv.swap_apply_left _ _⟩⟩
    let e := Function.update g z a
    obtain ⟨π,ρ,hπ,hρ,split⟩ := SubsidyOmit.color d e z
      (SubsidyOmit.balance d a b z g (Finset.mem_filter.mp hg).2 hd)
    have hc : W π + W ρ = W d + W e :=
      split (fun i j => if i = z then 0 else w i j)
    have he : W e = W g := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = z
      · simp [hi]
      · simp [e,hi]
    obtain ⟨τ,hτ,hle⟩ := h a b ρ (hρ.trans (Function.update_self _ _ _))
    change W ρ ≤ W τ + B at hle
    have hm : W τ ≤ W g := ho τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hτ⟩)
    refine ⟨π,?_⟩
    rw [eq,eq,hπ]
    linarith only [hm,he,hc,hle]
  obtain ⟨π,p,hp,he⟩ := (subsidy_iff_duplicate_welfare w B).2 test
  have fiber (i : Fin n) : bundle_of (fun e => π.symm (σ e)) i = bundle_of σ (π i) := by
    ext e
    simp [bundle_of, Equiv.symm_apply_eq]
  refine ⟨fun e => π.symm (σ e),p,⟨fun i => (hp i).1,?_⟩,fun i => (hp i).2⟩
  intro i j
  rw [fiber,fiber]
  exact he i j
