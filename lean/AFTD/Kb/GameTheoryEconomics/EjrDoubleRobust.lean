import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromLayers
import AFTD.Kb.GameTheoryEconomics.NotEjrCampPairFunding
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_double_robust

Topic: social_choice   Node: 48cc6226908c

Provenance: original. Related work: IN-3681, OP-22. Compare arXiv:2007.01795 §7.1 Q2 and arXiv:2302.01989 Proposition 8. Experiments 96377 and 96433 tested the cycle and its neighbours. Use ejr_ranking_four_sizes on the unrestricted columns. The resulting guarantee permits arbitrary additional approvals on those columns, even when they split the old ballot types.

For every m at most 16 and every injection e of the 14 original candidates into m candidates, let A be any profile of the 97 voters on these m candidates. Suppose for each voter and each original candidate in fixedCols, namely candidates 0 through 12, that voter approves the image candidate exactly when they approve the original candidate in EJRDouble.profile. There exists a permutation σ of Fin m assigning positions, such that for every natural k from zero through m the candidates c with position σ(c) less than k form an EJR committee at size k for A.
-/

namespace EJRDouble
open Finset
def fixedCols : Finset C := univ.erase 13
def ringVoters : Finset V := univ.filter fun i => (tag i).val < 7
def oneLayer : Finset C := {0,3,5,8}
def twoLayers : Finset C := {0,1,3,4,5,6,8,9}
def pack (r : ℕ) : Finset C := if r = 0 then ∅ else if r = 1 then oneLayer else twoLayers

lemma subset12 : oneLayer ⊆ twoLayers := by decide
lemma inCols : twoLayers ⊆ fixedCols := by decide
lemma rising : Monotone pack := by
  intro i j h
  unfold pack
  split_ifs <;> first | exact empty_subset _ | exact Subset.rfl | exact subset12 | omega

lemma hits (r : ℕ) (hr : r ≤ 2) :
    (pack r).card ≤ r*4 ∧ ∀ i ∈ ringVoters, r ≤ (profile i ∩ pack r).card := by
  have numeric : ∀ s : Fin 3, (pack s.val).card ≤ s.val*4 ∧
      ∀ t : T, t.val < 7 → s.val ≤ (votes t ∩ pack s.val).card := by decide +kernel
  obtain ⟨c,v⟩ := numeric ⟨r,by omega⟩
  exact ⟨c,fun i hi => v (tag i) (mem_filter.mp hi).2⟩

lemma smallCols : ∀ c ∈ fixedCols, (EJRLayer.voters profile c).card ≤ 14 ∧
    (EJRLayer.voters profile c \ ringVoters).card ≤ 2 := by decide +kernel

end EJRDouble

open EJRDouble Finset

theorem ejr_double_robust {m : ℕ} (hm : m ≤ 16) (e : C → Fin m) (inj : Function.Injective e)
    (A : V → Finset (Fin m)) (keep : ∀ i, ∀ c ∈ fixedCols, e c ∈ A i ↔ c ∈ profile i) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k) := by
  let D : Finset (Fin m) := univ \ fixedCols.image e
  have sz : D.card = m-13 := by
    unfold D
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_image_of_injective _ inj,show fixedCols.card = 13 by decide]
  have lo := Fintype.card_le_of_injective e inj
  simp only [C,Fintype.card_fin] at lo
  let X (r : ℕ) := (pack r).image e
  refine ejr_ranking_from_layers (L:=2) (b:=4) A D ringVoters X (by decide)
    (by omega) (by omega) (by decide) (fun i j h => image_mono e (rising h)) ?_ ?_
  · intro r hr
    obtain ⟨cost,hit⟩ := hits r hr
    refine ⟨card_image_le.trans cost,?_⟩
    intro i hi
    have sub : pack r ⊆ fixedCols := (rising hr).trans inCols
    apply (hit i hi).trans
    rw [← card_image_of_injective _ inj]
    apply card_le_card
    intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    obtain ⟨av,ap⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨(keep i a (sub ap)).mpr av,mem_image.mpr ⟨a,ap,rfl⟩⟩
  intro c out
  have inside : c ∈ fixedCols.image e := by
    by_contra h
    exact out (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp inside
  have same : EJRLayer.voters A (e a) = EJRLayer.voters profile a := by
    ext i
    simp only [EJRLayer.voters,mem_filter,keep i a ha]
  rw [same]
  obtain ⟨cap,left⟩ := smallCols a ha
  have t := Nat.mul_le_mul cap (show D.card + 4 - 1 ≤ 6 by omega)
  have u := Nat.mul_le_mul cap (show m-1 ≤ 15 by omega)
  have v := Nat.mul_le_mul left (show m-1 ≤ 15 by omega)
  exact ⟨t.trans_lt (by decide),u.trans_lt (by decide),v.trans_lt (by decide)⟩
