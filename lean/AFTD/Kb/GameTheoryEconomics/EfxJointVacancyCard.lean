import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents

/-!
# efx_joint_vacancy_card

Topic: fair_division   Node: c7bb342a6042

Provenance: helper lemma. OP-7, first conditions stage for n ≥ 5. Top goods test for the high pair in arXiv:2612.45371 §3.

If no complete EFX allocation exists under strictly positive valuations, every jointly vacant pair for agent r uses at most m−n+2 goods (written without subtraction). At equality, r strictly prefers some deletion from one of its bundles to the other entire bundle.
-/

set_option maxHeartbeats 800000
namespace EfxCapacity
open Finset
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {σ : Fin m → Fin n}
lemma nonneg (hu : ∀ i g, 0 < u i g) (i) (S : Finset (Fin m)) :
    0 ≤ additive_valuation (u i) S :=
  sum_nonneg fun g _ => (hu i g).le

lemma occupied (hu : ∀ i g, 0 < u i g) (hno : ¬ ∃ σ, is_efx_goods u σ)
    (i) (hi : efx_seated u σ i) : 1 ≤ (bundle_of σ i).card := by
  by_contra! h
  have he : bundle_of σ i = ∅ := card_eq_zero.mp (by omega)
  have trivial (j) (g) (hg : g ∈ bundle_of σ j) : (bundle_of σ j).erase g = ∅ := by
    by_cases hj : i = j
    · subst j; simp [he]
    by_contra hn
    have h0 := hi j hj g hg
    rw [he] at h0
    simp only [additive_valuation,sum_empty] at h0
    exact (not_lt_of_ge h0) (sum_pos (fun k _ => hu i k) (nonempty_iff_ne_empty.mpr hn))
  apply hno
  refine ⟨σ,fun a b _ g hg => ?_⟩
  rw [trivial b g hg]
  simpa [additive_valuation] using nonneg hu a (bundle_of σ a)

lemma contested (hu : ∀ i g, 0 < u i g) (hno : ¬ ∃ σ, is_efx_goods u σ)
    (r b : Fin n) (_hb : b ≠ r)
    (hs : ∀ i, i ≠ r → i ≠ b → efx_seated u σ i)
    (ht : ∀ i, i ≠ r → i ≠ b → (bundle_of σ i).card ≤ 1) :
    (∃ g ∈ bundle_of σ r, additive_valuation (u r) (bundle_of σ b) <
      additive_valuation (u r) ((bundle_of σ r).erase g)) ∨
    (∃ g ∈ bundle_of σ b, additive_valuation (u r) (bundle_of σ r) <
      additive_valuation (u r) ((bundle_of σ b).erase g)) := by
  by_contra! hn
  have safe (i j k : Fin n) (hj : j ≠ r) (hj' : j ≠ b) (g) (hg : g ∈ bundle_of σ j) :
      additive_valuation (u i) ((bundle_of σ j).erase g) ≤
      additive_valuation (u i) (bundle_of σ k) := by
    have e : (bundle_of σ j).erase g = ∅ := by
      apply card_eq_zero.mp
      rw [card_erase_of_mem hg]
      exact Nat.sub_eq_zero_of_le (ht j hj hj')
    rw [e]
    simpa [additive_valuation] using nonneg hu i (bundle_of σ k)
  have drop (j) (g) (hg : g ∈ bundle_of σ j) :
      additive_valuation (u b) ((bundle_of σ j).erase g) ≤
      additive_valuation (u b) (bundle_of σ j) := by
    rw [additive_valuation_erase_of_mem _ _ _ hg]
    exact sub_le_self _ (hu b g).le
  apply hno
  rcases le_total (additive_valuation (u b) (bundle_of σ r))
      (additive_valuation (u b) (bundle_of σ b)) with le|le
  · refine ⟨σ,?_⟩
    intro i j hij g hg
    by_cases ir : i = r
    · subst i
      by_cases jb : j = b
      · subst j; exact hn.2 g hg
      exact safe r j r (Ne.symm hij) jb g hg
    by_cases ib : i = b
    · subst i
      by_cases jr : j = r
      · subst j; exact (drop r g hg).trans le
      exact safe b j b jr (Ne.symm hij) g hg
    exact hs i ir ib j hij g hg
  let p := Equiv.swap r b
  refine ⟨fun g => p.symm (σ g),?_⟩
  intro i j hij g hg
  simp only [bundle_of_permute_agents] at hg ⊢
  have ne := p.injective.ne hij
  by_cases ir : i = r
  · subst i
    simp only [p,Equiv.swap_apply_left] at ne ⊢
    by_cases jr : p j = r
    · rw [jr] at hg
      change additive_valuation (u r) ((bundle_of σ (p j)).erase g) ≤ _
      rw [jr]
      exact hn.1 g hg
    exact safe r (p j) b jr (Ne.symm ne) g hg
  by_cases ib : i = b
  · subst i
    simp only [p,Equiv.swap_apply_right] at ne ⊢
    by_cases jb : p j = b
    · rw [jb] at hg
      change additive_valuation (u b) ((bundle_of σ (p j)).erase g) ≤ _
      rw [jb]
      exact (drop b g hg).trans le
    exact safe b (p j) r (Ne.symm ne) jb g hg
  have e : p i = i := Equiv.swap_apply_of_ne_of_ne ir ib
  rw [e] at ne ⊢
  exact hs i ir ib (p j) ne g hg
end EfxCapacity
open Finset

theorem efx_joint_vacancy_card {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (hno : ¬ ∃ σ, is_efx_goods u σ) (r : Fin n)
    {A B} (h : efx_joint_vacancy u r A B) :
    A.card + B.card + n ≤ m + 2 ∧
    (A.card + B.card + n = m + 2 →
      (∃ g ∈ A, additive_valuation (u r) B < additive_valuation (u r) (A.erase g)) ∨
      (∃ g ∈ B, additive_valuation (u r) A < additive_valuation (u r) (B.erase g))) := by
  obtain ⟨σ,b,hb,rfl,rfl,hs⟩ := h
  let R := (univ.erase r).erase b
  have br : b ∈ univ.erase r := mem_erase.mpr ⟨hb,mem_univ _⟩
  have sum : (∑ i ∈ R, (bundle_of σ i).card) + (bundle_of σ b).card +
      (bundle_of σ r).card = m := by
    unfold R
    rw [sum_erase_add _ _ br,sum_erase_add _ _ (mem_univ r)]
    have h := card_eq_sum_card_fiberwise (f := σ) (s := univ) (t := univ)
      (by intro x _; exact mem_univ _)
    simpa [bundle_of] using h.symm
  have num : R.card = n - 1 - 1 := by
    unfold R
    rw [card_erase_of_mem br,card_erase_of_mem (mem_univ r),card_univ,Fintype.card_fin]
  have one (i) (hi : i ∈ R) : 1 ≤ (bundle_of σ i).card :=
    EfxCapacity.occupied hu hno i (hs i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1)
  have count : (∑ _i ∈ R, 1 : ℕ) = R.card := by simp
  have hle := sum_le_sum one
  refine ⟨by omega,fun he => EfxCapacity.contested hu hno r b hb hs ?_⟩
  intro i ir ib
  by_contra! big
  have hlt : (∑ _i ∈ R, 1 : ℕ) < ∑ i ∈ R, (bundle_of σ i).card :=
    sum_lt_sum one ⟨i,mem_erase.mpr ⟨ib,mem_erase.mpr ⟨ir,mem_univ _⟩⟩,big⟩
  omega
