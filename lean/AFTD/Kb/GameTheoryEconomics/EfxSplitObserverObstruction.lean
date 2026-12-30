import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.IsEfxGoodsNatCastIff
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_split_observer_obstruction

Topic: fair_division   Node: cf9d0498b0c1

Provenance: original. Related work: OP-7. Limit of efx_insert_two_except_one, the two-good insertion theorem with one common exception to the boundary on new goods. Compare the common boundary in https://hexagonmath.org/2612.11073v1 .

Five agents have strictly positive additive values for ten old goods and two new goods. Each of the new goods is worth at most any old good to four of the five agents, with different agents excepted. There is an EFX assignment of the old goods for which no permutation of the old bundles followed by distributing the two new goods attains EFX, even with no utility floors.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 3800
namespace EfxSplit
open Finset
def v : Fin 5 → Fin 12 → ℕ :=
  ![![121, 1, 91, 1, 115, 1, 103, 1, 121, 1, 10, 1],
   ![115, 1, 121, 1, 112, 1, 106, 1, 121, 1, 1, 13],
   ![85, 19, 121, 19, 103, 19, 91, 19, 121, 19, 16, 10],
   ![121, 19, 109, 19, 115, 19, 103, 19, 121, 19, 10, 16],
   ![4, 4, 4, 4, 4, 4, 4, 4, 241, 241, 4, 4]]
def start : Fin 10 → Fin 5 := ![0,0,1,1,2,2,3,3,4,4]
def slot (c t : Fin 5) : Fin 12 → Fin 5 :=
  Fin.lastCases t (Fin.lastCases c start)
def rows : Fin 5 → Fin 5 → Finset (Fin 5) :=
  ![![{0,1}, {1,2,4}, {0,1,3,4}, {0,3,4}, {1,4}],
   ![{0,1,3}, {1,2}, {0,1,2,3,4}, {1,2,4}, {1,4}],
   ![{0,1,3,4}, {1,2,4}, {0,1}, {0,1,2,4}, {1,4}],
   ![{0,1,3}, {1,2,4}, {0,1,3,4}, {0,1,2,3,4}, {1,4}],
   ![{0,4}, {0,4}, {0,4}, {0,4}, {0,1}]]
def cols : Fin 5 → Fin 5 → Finset (Fin 5) :=
  ![![{0}, {1,4}, {0,2,4}, {0,4}, {4}],
   ![{0,4}, {1}, {0,1,2,4}, {1,4}, {4}],
   ![{0,2,4}, {1,4}, {2}, {1,2,4}, {4}],
   ![{0,4}, {1,4}, {0,2,4}, {0,1,3,4}, {4}],
   ![{4}, {4}, {4}, {4}, {4}]]
def value (c t i j : Fin 5) := ∑ g ∈ bundle_of (slot c t) j, v i g
lemma sizes : ∀ c t, (cols c t).card < (rows c t).card := by decide
lemma cert : ∀ c t, ∀ i ∈ rows c t, ∀ j : Fin 5, j ∉ cols c t →
    ∃ g : Fin 12, value c t i j + v i g < value c t i (slot c t g) := by
  intro c
  fin_cases c <;> decide
lemma fail (p : Equiv.Perm (Fin 5)) (c t : Fin 5) :
    ¬ is_efx_goods (fun i g => (v i g : ℝ)) (fun g => p.symm (slot c t g)) := by
  rw [is_efx_goods_nat_cast_iff]
  intro h
  have sub : (rows c t).image p ⊆ cols c t := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    by_contra missing
    obtain ⟨g,hg⟩ := cert c t i hi (p i) missing
    have ne : i ≠ p.symm (slot c t g) := by
      intro e
      have he : p i = slot c t g := by rw [e,p.apply_symm_apply]
      rw [← he] at hg
      exact (not_lt_of_ge (Nat.le_add_right _ _)) hg
    have he := h i _ ne g (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    rw [bundle_of_permute_agents,bundle_of_permute_agents,p.apply_symm_apply] at he
    exact (not_lt_of_ge he) hg
  have hc := card_le_card sub
  rw [card_image_of_injective _ p.injective] at hc
  exact (not_lt_of_ge hc) (sizes c t)
end EfxSplit
open EfxSplit

theorem efx_split_observer_obstruction :
    ∃ (u : Fin 5 → Fin 12 → ℝ) (σ : Fin 10 → Fin 5),
      (∀ i g, 0 < u i g) ∧
      (∀ i, i ≠ 0 → ∀ g : Fin 10, u i (Fin.last 10).castSucc ≤ u i g.castSucc.castSucc) ∧
      (∀ i, i ≠ 1 → ∀ g : Fin 10, u i (Fin.last 11) ≤ u i g.castSucc.castSucc) ∧
      is_efx_goods (fun i g => u i g.castSucc.castSucc) σ ∧
      ∀ (p : Equiv.Perm (Fin 5)) (r s : Fin 5),
        ¬ is_efx_goods u (Fin.lastCases s (Fin.lastCases r (fun g => p.symm (σ g)))) := by
  refine ⟨fun i g => v i g,start,?_,?_,?_,?_,?_⟩
  · simp only [Nat.cast_pos]
    decide
  · simp only [Nat.cast_le]
    decide
  · simp only [Nat.cast_le]
    decide
  · rw [is_efx_goods_nat_cast_iff]
    decide
  intro p r s
  have he : (Fin.lastCases s (Fin.lastCases r (fun g => p.symm (start g)))) =
      (fun g => p.symm (slot (p r) (p s) g)) := by
    funext g
    refine Fin.lastCases ?_ (fun k => ?_) g
    · simp only [slot,Fin.lastCases_last,Equiv.symm_apply_apply]
    simp only [slot, Fin.lastCases_castSucc]
    refine Fin.lastCases ?_ (fun j => ?_) k <;> simp only [Fin.lastCases_last,Fin.lastCases_castSucc,Equiv.symm_apply_apply]
  rw [he]
  exact EfxSplit.fail p (p r) (p s)
