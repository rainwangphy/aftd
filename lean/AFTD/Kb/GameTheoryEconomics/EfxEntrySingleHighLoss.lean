import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOneDeletionInstability
import AFTD.Kb.GameTheoryEconomics.EfxEntrySimultaneousLoss
import AFTD.Kb.GameTheoryEconomics.EfxEntryWelfare
import AFTD.Kb.GameTheoryEconomics.EfxEntryCeiling
import AFTD.Kb.GameTheoryEconomics.EfxHallFinishMass
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_entry_single_high_loss

Topic: fair_division   Node: f0931a9613df

Provenance: helper lemma. OP-7, IN-4063. Experiment 103890, strengthening the obstruction of efx_one_deletion_instability by isolating one high occupied seat. Compare arXiv:2302.09633 §5 and efx_release_price_peak. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For natural n,t, distinct e and r in Fin n, h in EfxEntry.group e r and t at least 1, let Y be any disjoint partial allocation of EfxBarrier.Good n among the n agents. Suppose Y is EFX under the modified profile EfxEntry.v e r h t, in the sense of EfxTwin.Pass on all pairs of distinct agents. Then every i in EfxEntry.group e r values Y i at most EfxEntry.price n t. In these formulas a table is a function from Fin n to EfxBarrier.Seat n. At profile w = EfxEntry.v e r h t write EfxTwin.V (w i) B for agent i's value of bundle B, passing the individual row (w i) as the first argument. EFX on a table Y means ∀ i j, i ≠ j → EfxTwin.Pass (w i) (Y i) (Y j), also using the single valuation (w i).
-/

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxBarrier
namespace EfxEntry
variable {n t : ℕ} {e r h i : Fin n} {B : Seat n} {Y : Fin n → Seat n}

noncomputable def v (e r h : Fin n) (t : ℕ) (i : Fin n) (g : Good n) : ℝ :=
  if i = e ∧ g ∈ keys e r ∧ g ≠ high h then 1
  else if i ∈ group e r ∧ g = high h then price n t - 1
  else u e r t i g

lemma vpositive (hh : h ∈ group e r) (ht : 1 ≤ t) (i : Fin n) (g : Good n) :
    0 < v e r h t i g := by
  unfold v
  split
  · norm_num
  split
  · linarith [price_eq n t,scale_ge n,bonus_ge n ht]
  exact positive e r ht i g

lemma v_le_u (hh : h ∈ group e r) (ht : 1 ≤ t) (i : Fin n) (g : Good n) :
    v e r h t i g ≤ u e r t i g := by
  unfold v
  split
  · rename_i a
    obtain ⟨ie,kg,_⟩ := a
    rw [u,if_pos ie,if_pos kg]
    linarith [scale_ge n,bonus_ge n ht]
  split
  · rename_i a
    obtain ⟨hi,rfl⟩ := a
    have kh := key_high.mpr (group_iff.mp hh)
    rw [u,if_neg (group_iff.mp hi).1,if_neg (group_iff.mp hi).2,if_pos kh]
    linarith
  exact le_rfl

lemma v_sum_le (hh : h ∈ group e r) (ht : 1 ≤ t) (i : Fin n) (B : Seat n) :
    EfxTwin.V (v e r h t i) B ≤ EfxTwin.V (u e r t i) B :=
  sum_le_sum fun g _ => v_le_u hh ht i g

lemma v_r (ne : e ≠ r) : v e r h t r = u e r t r := by
  funext g
  simp [v,ne.symm]

lemma v_key_pay (hi : i ∈ group e r) {k : Good n} (kk : k ∈ keys e r) :
    EfxTwin.V (v e r h t i) {k} = if k = high h then price n t - 1 else price n t := by
  obtain ⟨ie,ir⟩ := group_iff.mp hi
  simp [EfxTwin.V,additive_valuation,v,u,ie,ir,kk]

lemma v_no_key (hh : h ∈ group e r) (hi : i ∈ group e r) (ht : 1 ≤ t)
    (dis : Disjoint B (keys e r)) : EfxTwin.V (u e r t i) B < price n t - 1 := by
  have nh : high h ∉ B := fun hb => disjoint_left.mp dis hb (key_high.mpr (group_iff.mp hh))
  have size : (B.card : ℝ) + 1 < scale n := by
    simpa [card_insert_of_notMem nh] using scale_strict (insert (high h) B)
  have le : EfxTwin.V (u e r t i) B ≤ ∑ g ∈ B, ((if g = low i then 10 * bonus n t else 0) + 1) := by
    refine sum_le_sum ?_
    intro g hg
    have ng := disjoint_left.mp dis hg
    rw [u,if_neg (group_iff.mp hi).1,if_neg (group_iff.mp hi).2,if_neg ng]
    split <;> linarith
  simp only [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,mul_one] at le
  rw [price_eq]
  split at le <;> linarith [scale_ge n,bonus_ge n ht]

lemma v_holder (hh : h ∈ group e r) (ht : 1 ≤ t) (dis : is_partial_allocation Y)
    (pay : ∀ j ∈ group e r, price n t ≤ EfxTwin.V (u e r t j) (Y j)) :
    ∃ j ∈ group e r, high h ∈ Y j := by
  classical
  have aux (a : ↥(group e r)) := findKey a.property ht (pay _ a.property)
  choose f hk hy using aux
  have inj : Function.Injective f := by
    intro a b ab
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (dis a b ne) (hy a) (ab.symm ▸ hy b)
  have eq : univ.image f = keys e r := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun a _ => hk a) ?_
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact card_image_le
  have key : high h ∈ keys e r := key_high.mpr (group_iff.mp hh)
  rw [←eq] at key
  obtain ⟨a,_,ha⟩ := mem_image.mp key
  refine ⟨a,a.property,?_⟩
  rw [←ha]
  exact hy a

lemma v_exposed (hh : h ∈ group e r) (ht : 1 ≤ t) (dis : is_partial_allocation Y)
    (pay : ∀ j ∈ group e r, price n t ≤ EfxTwin.V (u e r t j) (Y j))
    (full : ∀ j ∈ group e r, price n t ≤ EfxTwin.V (v e r h t j) (Y j)) :
    ∃ j ∈ group e r, ∃ g ∈ Y j, high h ∈ (Y j).erase g := by
  obtain ⟨j,hj,hjkey⟩ := v_holder hh ht dis pay
  refine ⟨j,hj,?_⟩
  by_contra no
  have eq : Y j = {high h} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr hjkey)
    intro a ay
    rw [mem_singleton]
    by_contra ne
    exact no ⟨a,ay,mem_erase.mpr ⟨Ne.symm ne,hjkey⟩⟩
  have le := full j hj
  have key : high h ∈ keys e r := key_high.mpr (group_iff.mp hh)
  rw [eq,v_key_pay hj key,if_pos rfl] at le
  linarith

lemma v_triple (ne : e ≠ r) (hh : h ∈ group e r) (ht : 1 ≤ t) (dis : is_partial_allocation Y)
    (pay : ∀ j ∈ group e r, price n t ≤ EfxTwin.V (u e r t j) (Y j))
    (exposed : ∃ j ∈ group e r, ∃ g ∈ Y j, high h ∈ (Y j).erase g)
    (ce : ∀ j ∈ group e r, Pass (v e r h t e) (Y e) (Y j)) :
    high e ∈ Y e ∧ low e ∈ Y e ∧ low r ∈ Y e := by
  obtain ⟨j,hj,g,gg,kg⟩ := exposed
  have le := (EfxTwin.sm (vpositive hh ht e)).monotone (singleton_subset_iff.mpr kg)
  apply outsiderCost (t:=t) ne ht (placeKeys dis ht pay).1
  refine le_trans ?_ ((le.trans (ce j hj g gg)).trans (v_sum_le hh ht e (Y e)))
  simp [EfxTwin.V,additive_valuation,v,u,(group_iff.mp hh).1,(group_iff.mp hh).2]

lemma vdemand (ne : e ≠ r) (hh : h ∈ group e r) (ht : 1 ≤ t) (dis : is_partial_allocation Y)
    (pay : ∀ j ∈ group e r, price n t < EfxTwin.V (v e r h t j) (Y j))
    (ce : ∀ j ∈ group e r, Pass (v e r h t e) (Y e) (Y j)) :
    high e ∈ Y e ∧ low e ∈ Y e ∧ low r ∈ Y e := by
  have upay (j : Fin n) (hj : j ∈ group e r) : price n t ≤ EfxTwin.V (u e r t j) (Y j) :=
    (pay j hj).le.trans (v_sum_le hh ht j (Y j))
  exact v_triple ne hh ht dis upay (v_exposed hh ht dis upay fun j hj => (pay j hj).le) ce

lemma v_forced (ne : e ≠ r) (hh : h ∈ group e r) (ht : 1 ≤ t) (dis : is_partial_allocation Y)
    (ef : ∀ a b, a ≠ b → Pass (v e r h t a) (Y a) (Y b))
    (hi : i ∈ group e r) (excess : price n t < EfxTwin.V (v e r h t i) (Y i)) :
    high e ∈ Y e ∧ low e ∈ Y e ∧ low r ∈ Y e := by
  obtain ⟨k,kk,g,gg,kg⟩ := beyondKey hi ht (excess.trans_le (v_sum_le hh ht i (Y i)))
  have floor (j : Fin n) (hj : j ∈ group e r) :
      (if k = high h then price n t - 1 else price n t) ≤ EfxTwin.V (v e r h t j) (Y j) := by
    by_cases ji : j = i
    · subst j
      split <;> linarith
    have le := (EfxTwin.sm (vpositive hh ht j)).monotone (singleton_subset_iff.mpr kg)
    rw [v_key_pay hj kk] at le
    exact le.trans (ef j i ji g gg)
  have pay (j : Fin n) (hj : j ∈ group e r) : price n t ≤ EfxTwin.V (u e r t j) (Y j) := by
    have le := (floor j hj).trans (v_sum_le hh ht j (Y j))
    by_contra! small
    have dj : Disjoint (Y j) (keys e r) := by
      apply disjoint_left.mpr
      intro a ay ak
      exact small.not_ge (projectKey hj ak ay ht)
    have bound := v_no_key hh hj ht dj
    split at le <;> linarith
  refine v_triple ne hh ht dis pay ?_ (fun j hj => ef e j (group_iff.mp hj).1.symm)
  by_cases kh : k = high h
  · subst k
    exact ⟨i,hi,g,gg,kg⟩
  apply v_exposed hh ht dis pay
  intro j hj
  simpa only [if_neg kh] using floor j hj

end EfxEntry

open EfxEntry

theorem efx_entry_single_high_loss {n t : ℕ} {e r h i : Fin n} {Y : Fin n → Seat n}
    (ne : e ≠ r) (hh : h ∈ group e r) (ht : 1 ≤ t) (dis : is_partial_allocation Y)
    (ef : ∀ a b, a ≠ b → Pass (EfxEntry.v e r h t a) (Y a) (Y b))
    (hi : i ∈ group e r) : EfxTwin.V (EfxEntry.v e r h t i) (Y i) ≤ price n t := by
  by_contra! excess
  obtain ⟨a,b,c⟩ := v_forced ne hh ht dis ef hi excess
  have sub : ({high e,low e} : Seat n) ⊆ (Y e).erase (low r) := by
    intro x hx
    rcases mem_insert.mp hx with eq|eq
    · subst x
      exact mem_erase.mpr ⟨distinct _ _,a⟩
    rw [mem_singleton.mp eq]
    exact mem_erase.mpr ⟨by simp [ne],b⟩
  have test := ef r e ne.symm _ c
  rw [v_r ne] at test
  have ge := ((EfxTwin.sm (positive e r ht r)).monotone sub).trans test
  have ltr := (rCost (B:=Y r) (t:=t) ne ht (disjoint_left.mp (dis e r ne) a)
    (disjoint_left.mp (dis e r ne) b)).1
  have pair : EfxTwin.V (EfxEntry.u e r t r) {high e,low e} = 4 * bonus n t := by
    simp [EfxTwin.V,additive_valuation,EfxEntry.u,ne,ne.symm] <;> ring
  rw [pair] at ge
  exact ltr.not_ge ge
