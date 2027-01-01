import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxGoodsIffBundleTotals
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationBundleSumIte
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_common_dominant_extension

Topic: fair_division   Node: ac0474e1752f

Provenance: helper lemma. OP-7, IN-3824. Helper for efx_exists_of_nonsingleton_holder_slack. Add one common dominant good per agent to keep all old deletion comparisons exactly, including ties for the holder.

Take m old goods with nonnegative additive values for n agents. Add n goods, each worth M(i) to agent i, strictly more than her total value of all old goods. An allocation on the combined set is EFX if and only if the owners of the additional goods form a bijection to the agents and the assignment on the old goods is EFX.
-/

set_option maxHeartbeats 700000
namespace EfxCommonLayer
open Finset
variable {m n : ℕ}

def val (u : Fin n → Fin m → ℝ) (M : Fin n → ℝ) (i : Fin n) : Fin (m+n) → ℝ :=
  Fin.addCases (u i) (fun _ => M i)
def old (σ : Fin (m+n) → Fin n) (x : Fin m) := σ (x.castAdd n)
def layer (σ : Fin (m+n) → Fin n) (x : Fin n) := σ (x.natAdd m)

variable {u : Fin n → Fin m → ℝ} {M : Fin n → ℝ} {σ : Fin (m+n) → Fin n}

lemma total (h : Function.Bijective (layer σ)) (i j : Fin n) :
    additive_valuation (val u M i) (bundle_of σ j) =
      additive_valuation (u i) (bundle_of (old σ) j) + M i := by
  rw [additive_valuation_bundle_sum_ite, Fin.sum_univ_add, additive_valuation_bundle_sum_ite]
  simp only [val,Fin.addCases_left,Fin.addCases_right]
  congr 1
  change (∑ x, if layer σ x = j then M i else 0) = M i
  rw [h.sum_comp (fun y => if y = j then M i else 0)]
  simp

lemma bound (hu : ∀ i x, 0 ≤ u i x) (hM : ∀ i, (∑ x, u i x) < M i)
    (ρ : Fin m → Fin n) (i j : Fin n) :
    additive_valuation (u i) (bundle_of ρ j) < M i :=
  lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hu i x)) (hM i)

lemma forced (hu : ∀ i x, 0 ≤ u i x) (hM : ∀ i, (∑ x, u i x) < M i)
    (hσ : is_efx_goods (val u M) σ) : Function.Bijective (layer σ) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_,rfl⟩
  intro i
  by_contra none
  have miss : ∀ x, layer σ x ≠ i := fun x hx => none ⟨x,hx⟩
  have lo : additive_valuation (val u M i) (bundle_of σ i) < M i := by
    rw [additive_valuation_bundle_sum_ite, Fin.sum_univ_add]
    have hx := bound hu hM (old σ) i i
    rw [additive_valuation_bundle_sum_ite] at hx
    simp only [val,Fin.addCases_left,Fin.addCases_right]
    change (∑ x, if old σ x = i then u i x else 0) + (∑ y, if layer σ y = i then M i else 0) < M i
    simp only [if_neg (miss _),sum_const_zero,add_zero]
    exact hx
  have notInj : ¬ Function.Injective (layer σ) :=
    fun hf => none ((Finite.injective_iff_surjective.mp hf) i)
  unfold Function.Injective at notInj
  push Not at notInj
  obtain ⟨x,y,he,ne⟩ := notInj
  have mem (z : Fin n) : z.natAdd m ∈ bundle_of σ (layer σ z) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hy : y.natAdd m ∈ (bundle_of σ (layer σ x)).erase (x.natAdd m) := by
    rw [he]
    exact mem_erase.mpr ⟨by intro h; apply ne; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega, mem y⟩
  have nonneg (z : Fin (m+n)) : 0 ≤ val u M i z := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) z
    · simpa [val] using hu i j
    · simpa [val] using (sum_nonneg (s := univ) (fun x _ => hu i x)).trans (hM i).le
  have big := single_le_sum (f := val u M i) (fun z _ => nonneg z) hy
  have bad := lt_of_le_of_lt (big.trans (hσ i _ (miss x).symm _ (mem x))) lo
  simp [val] at bad

end EfxCommonLayer

open EfxCommonLayer

theorem efx_common_dominant_extension {m n : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (M : Fin n → ℝ) (hM : ∀ i, (∑ x, u i x) < M i)
    (σ : Fin (m+n) → Fin n) :
    is_efx_goods (fun i => Fin.addCases (u i) (fun _ => M i)) σ ↔
      Function.Bijective (fun x : Fin n => σ (x.natAdd m)) ∧
      is_efx_goods u (fun x : Fin m => σ (x.castAdd n)) := by
  change is_efx_goods (val u M) σ ↔ Function.Bijective (layer σ) ∧ is_efx_goods u (old σ)
  constructor
  · intro h
    have hf := forced hu hM h
    refine ⟨hf,(is_efx_goods_iff_bundle_totals _ _).2 ?_⟩
    intro i j hij x hx
    have a := (is_efx_goods_iff_bundle_totals _ _).1 h i j hij (x.castAdd n) hx
    rw [total hf,total hf] at a
    simp only [val,Fin.addCases_left] at a
    linarith
  · rintro ⟨hf,h⟩
    apply (is_efx_goods_iff_bundle_totals _ _).2
    intro i j hij x hx
    rw [total hf,total hf]
    refine Fin.addCases (motive := fun z => σ z = j →
      additive_valuation (u i) (bundle_of (old σ) j) + M i ≤
        additive_valuation (u i) (bundle_of (old σ) i) + M i + val u M i z)
          (fun y hy => ?_) (fun y _ => ?_) x hx
    · have a := (is_efx_goods_iff_bundle_totals _ _).1 h i j hij y hy
      simp only [val,Fin.addCases_left]
      linarith
    · have a := bound hu hM (old σ) i j
      have b : 0 ≤ additive_valuation (u i) (bundle_of (old σ) i) :=
        Finset.sum_nonneg fun y _ => hu i y
      simp only [val,Fin.addCases_right]
      linarith
