import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxFailureMinimalIntegerGrid
import AFTD.Kb.GameTheoryEconomics.EfxIntegerFailureActivation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_failure_zero_in_every_row

Topic: fair_division   Node: 909eb8adb5ce

Provenance: helper lemma. OP-7, IN-3744. Application of efx_integer_failure_activation at a cheapest positive entry of a row in efx_failure_minimal_integer_grid.

For any positive number of goods, a nonnegative additive failure of complete EFX implies one with the same dimensions on a nonnegative integer table that minimizes the number of positive entries among real failures. Its every positive entry is critical under decreasing it by one unit, and each row has a zero.
-/

set_option maxHeartbeats 700000
namespace EfxMinimalZeros
open Finset EfxIntegerGrid
variable {m n : ℕ}

lemma unit (v : Fin n → Fin m → ℕ)
    (minimize : ∀ z : Fin n → Fin m → ℕ, supp (NatRow z) ⊆ supp (NatRow v) →
        total z < total v → ∃ σ, is_efx_goods (NatRow z) σ)
    (i : Fin n) (g : Fin m) (hg : 0 < v i g) :
    ∃ σ, is_efx_goods
      (fun r y => ((if r = i ∧ y = g then v r y - 1 else v r y : ℕ) : ℝ)) σ := by
  let z (r : Fin n) (y : Fin m) := if r = i ∧ y = g then v r y - 1 else v r y
  have le (r y) : z r y ≤ v r y := by
    unfold z; split_ifs <;> omega
  apply minimize z
  · rintro ⟨r,y⟩ h
    have pos : 0 < NatRow z r y := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,pos.trans_le (Nat.cast_le.mpr (le r y))⟩
  · have hl : z i g < v i g := by simp [z]; omega
    exact sum_lt_sum (fun r _ => sum_le_sum (fun y _ => le r y))
      ⟨i,mem_univ _,sum_lt_sum (fun y _ => le i y) ⟨g,mem_univ _,hl⟩⟩
end EfxMinimalZeros

theorem efx_failure_zero_in_every_row {n m : ℕ} (hm : 0 < m) (u : Fin n → Fin m → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (no : ¬ ∃ σ, is_efx_goods u σ) :
    let cast := fun (v : Fin n → Fin m → ℕ) i x => (v i x : ℝ)
    let S := fun (v : Fin n → Fin m → ℝ) => Finset.univ.filter
      (fun a : Fin n × Fin m => 0 < v a.1 a.2)
    ∃ v : Fin n → Fin m → ℕ,
      (¬ ∃ σ, is_efx_goods (cast v) σ) ∧
      (∀ w : Fin n → Fin m → ℝ, (∀ i x, 0 ≤ w i x) →
        (S w).card < (S (cast v)).card → ∃ σ, is_efx_goods w σ) ∧
      (∀ i g, 0 < v i g → ∃ σ, is_efx_goods
        (fun r y => ((if r = i ∧ y = g then v r y - 1 else v r y : ℕ) : ℝ)) σ) ∧
      ∀ i, ∃ g, v i g = 0 := by
  obtain ⟨v,f,minimize,low⟩ := efx_failure_minimal_integer_grid u hu no
  have dec := EfxMinimalZeros.unit v low
  refine ⟨v,f,minimize,dec,?_⟩
  intro i
  by_contra! pos
  obtain ⟨g,hg,s⟩ := Finset.univ.exists_min_image (v i)
    ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  obtain ⟨σ,_,_,_,_,last⟩ := efx_integer_failure_activation v f dec i g (Nat.pos_of_ne_zero (pos _))
  obtain ⟨x,_,hx⟩ := last fun y _ => s y (Finset.mem_univ _)
  exact pos x hx
