import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxHallFinishMass
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_entry_ceiling

Topic: fair_division   Node: 2288749ccf7a

Provenance: helper lemma. OP-7, IN-4063. Experiments 103781 and 103789, refined in 103857 and 103859. Compare efx_envy_free_exact_half_loss and arXiv:1902.04319 §3 on key goods, arXiv:2302.09633 and arXiv:2601.12849 on welfare, AAMAS 2023 p2688 on resilience. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For the family EfxEntry.u e r t with distinct agents e and r in Fin n and positive natural t, the conclusion is a conjunction of three claims. First, for every agent i and good g the value EfxEntry.u e r t i g is strictly positive. Second, the group of rows other than e and r has cardinality n−2, in the sense that adding two gives n. In every partial EFX assignment, even with goods left unused, each member of this group gets at most EfxEntry.price n t. In these formulas a table is a function from Fin n to EfxBarrier.Seat n. At profile w = EfxEntry.u e r t write EfxTwin.V (w i) B for agent i's value of bundle B, passing the individual row (w i) as the first argument. EFX on a table Y means ∀ i j, i ≠ j → EfxTwin.Pass (w i) (Y i) (Y j), also using the single valuation (w i).
-/

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxBarrier
namespace EfxEntry
variable {n : ℕ}
def group (e r : Fin n) := (univ.erase e).erase r
def keys (e r : Fin n) := (group e r).image high
noncomputable def scale (n : ℕ) : ℝ := 2 * (n:ℝ) + 1
noncomputable def price (n t : ℕ) : ℝ := (10*(t:ℝ)+1) * scale n
noncomputable def bonus (n t : ℕ) : ℝ := (t:ℝ) * scale n
noncomputable def u (e r : Fin n) (t : ℕ) (i : Fin n) (g : Good n) : ℝ :=
  if i = e then
    if g ∈ keys e r then 10 * bonus n t
    else if g = high e ∨ g = low e then 4 * bonus n t
    else if g = low r then 3 * bonus n t else 1
  else if i = r then
    if g = high r then 4 * bonus n t - scale n
    else if g = high e ∨ g = low e then 2 * bonus n t else 1
  else
    if g ∈ keys e r then price n t
    else if g = low i then 10 * bonus n t else 1

def before (e r : Fin n) (i : Fin n) : Seat n :=
  if i = e then ∅ else if i = r then {high e, low e, high r, low r} else {high i, low i}
def after (e r : Fin n) (i : Fin n) : Seat n :=
  if i = e then small n else if i = r then {high e, high r} else {high i}
def start (e r : Fin n) (i : Fin n) : Seat n :=
  if i = e then {high e, low e, low r} else if i = r then {high r} else {high i, low i}

variable {e r i j : Fin n} {t : ℕ}
@[simp] lemma group_iff : i ∈ group e r ↔ i ≠ e ∧ i ≠ r := by simp [group,and_comm]
@[simp] lemma key_high : high i ∈ keys e r ↔ i ≠ e ∧ i ≠ r := by
  simp [keys,high_inj.eq_iff]
@[simp] lemma key_low : low i ∉ keys e r := by simp [keys]
@[simp] lemma high_eq : high i = high j ↔ i = j := high_inj.eq_iff
@[simp] lemma low_eq : low i = low j ↔ i = j := low_inj.eq_iff
@[simp] lemma low_ne_high : low i ≠ high j := (distinct j i).symm
lemma scale_ge (n : ℕ) : 1 ≤ scale n := by unfold scale; linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma bonus_ge (n : ℕ) (ht : 1 ≤ t) : scale n ≤ bonus n t := by
  have hs := scale_ge n
  exact le_mul_of_one_le_left (by linarith) (by exact_mod_cast ht)
lemma price_eq (n t : ℕ) : price n t = 10 * bonus n t + scale n := by
  unfold price bonus; ring
lemma positive (e r : Fin n) (ht : 1 ≤ t) (i : Fin n) (g : Good n) : 0 < u e r t i g := by
  have := scale_ge n
  have := bonus_ge n ht
  have hp := price_eq n t
  unfold u
  split_ifs <;> linarith [scale_ge n]
end EfxEntry

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxBarrier
namespace EfxEntry
variable {n t : ℕ} {e r i : Fin n} {B : Seat n}

lemma scale_strict (B : Seat n) : (B.card:ℝ) < scale n := by
  have le : B.card ≤ n+n := by simpa using card_le_univ B
  have b : (B.card:ℝ) ≤ n+n := by exact_mod_cast le
  unfold scale;linarith

lemma noKey (hi : i ∈ group e r) (ht : 1 ≤ t) (dis : Disjoint B (keys e r)) :
    EfxTwin.V (u e r t i) B < price n t := by
  have le : EfxTwin.V (u e r t i) B ≤ ∑ g ∈ B, ((if g = low i then 10 * bonus n t else 0) + 1) := by
    refine sum_le_sum ?_
    intro g hg
    have ng := disjoint_left.mp dis hg
    rw [u,if_neg (group_iff.mp hi).1,if_neg (group_iff.mp hi).2,if_neg ng]
    split <;> linarith
  simp only [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,mul_one] at le
  rw [price_eq]
  split at le <;> linarith [scale_strict B,scale_ge n,bonus_ge n ht]

lemma outsiderCost (ne : e ≠ r) (ht : 1 ≤ t) (dis : Disjoint B (keys e r))
    (big : 10 * bonus n t ≤ EfxTwin.V (u e r t e) B) :
    high e ∈ B ∧ low e ∈ B ∧ low r ∈ B := by
  have le : EfxTwin.V (u e r t e) B ≤ ∑ g ∈ B, ((if g = high e then 4 * bonus n t else 0) +
      (if g = low e then 4 * bonus n t else 0) + (if g = low r then 3 * bonus n t else 0) + 1) := by
    refine sum_le_sum ?_
    intro g hg
    have ng := disjoint_left.mp dis hg
    rw [u,if_pos rfl,if_neg ng]
    by_cases h : g = high e
    · subst g; simp
    by_cases l : g = low e
    · subst g; simp [ne]
    rw [if_neg (not_or.mpr ⟨h,l⟩),if_neg h,if_neg l]
    split <;> norm_num
  simp only [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,mul_one] at le
  split_ifs at le <;> first | exact ⟨by assumption,by assumption,by assumption⟩ | linarith [scale_strict B,scale_ge n,bonus_ge n ht]

lemma rCost (ne : e ≠ r) (ht : 1 ≤ t) (p : high e ∉ B) (q : low e ∉ B) :
    EfxTwin.V (u e r t r) B < 4 * bonus n t ∧ (4 * bonus n t - scale n ≤ EfxTwin.V (u e r t r) B → high r ∈ B) := by
  have le : EfxTwin.V (u e r t r) B ≤ ∑ g ∈ B, ((if g = high r then 4 * bonus n t - scale n else 0) + 1) := by
    refine sum_le_sum ?_
    intro g hg
    have npq : ¬ (g = high e ∨ g = low e) := by
      rintro (rfl|rfl)
      · exact p hg
      exact q hg
    rw [u,if_neg ne.symm,if_pos rfl,if_neg npq]
    split <;> norm_num
  simp only [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,mul_one] at le
  by_cases a : high r ∈ B
  · rw [if_pos a] at le
    exact ⟨by linarith [scale_strict B],fun _ => a⟩
  rw [if_neg a] at le
  constructor
  · linarith [scale_strict B,scale_ge n,bonus_ge n ht]
  intro big
  linarith [scale_strict B,scale_ge n,bonus_ge n ht]
end EfxEntry

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxBarrier
namespace EfxEntry
variable {n t : ℕ} {e r i : Fin n} {B : Seat n} {Y : Fin n → Seat n}

lemma findKey (hi : i ∈ group e r) (ht : 1 ≤ t)
    (pa : price n t ≤ EfxTwin.V (u e r t i) B) :
    ∃ k ∈ keys e r, k ∈ B := by
  by_contra! no
  exact (noKey hi ht (disjoint_left.mpr fun k kb kk => no k kk kb)).not_ge pa

lemma placeKeys (dis : is_partial_allocation Y) (ht : 1 ≤ t)
    (hpay : ∀ i ∈ group e r, price n t ≤ EfxTwin.V (u e r t i) (Y i)) :
    Disjoint (Y e) (keys e r) ∧
      ∀ i ∈ group e r, ∃ k ∈ Y i, k ∈ keys e r ∧ Disjoint ((Y i).erase k) (keys e r) := by
  classical
  have h (a : ↥(group e r)) := findKey a.property ht (hpay _ a.property)
  choose f hk hy using h
  have inj : Function.Injective f := by
    intro a b ab
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (dis a b ne) (hy a) (ab.symm ▸ hy b)
  have eq : univ.image f = keys e r := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun a _ => hk a) ?_
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact card_image_le
  have who (a : Fin n) (k : Good n) (ka : k ∈ Y a) (key : k ∈ keys e r) :
      ∃ b : ↥(group e r), b.val = a ∧ f b = k := by
    rw [←eq] at key
    obtain ⟨b,_,rfl⟩ := mem_image.mp key
    refine ⟨b,?_,rfl⟩
    by_contra ne
    exact disjoint_left.mp (dis _ _ ne) (hy b) ka
  constructor
  · refine disjoint_left.mpr ?_
    intro k ke kk
    obtain ⟨b,be,_⟩ := who e k ke kk
    exact (group_iff.mp b.property).1 be
  intro j hj
  let a : ↥(group e r) := ⟨j,hj⟩
  refine ⟨f a,hy a,hk a,disjoint_left.mpr ?_⟩
  intro k km kk
  obtain ⟨ne,ky⟩ := mem_erase.mp km
  obtain ⟨b,bj,fk⟩ := who j k ky kk
  have ba : b = a := Subtype.ext bj
  exact ne (fk.symm.trans (congrArg f ba))

lemma beyondKey (hi : i ∈ group e r) (ht : 1 ≤ t)
    (pa : price n t < EfxTwin.V (u e r t i) B) :
    ∃ k ∈ keys e r, ∃ g ∈ B, k ∈ B.erase g := by
  obtain ⟨k,kk,kb⟩ := findKey hi ht pa.le
  by_contra h
  have eq : B = {k} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr kb)
    intro g gb
    rw [mem_singleton]
    by_contra ne
    exact h ⟨k,kk,g,gb,mem_erase.mpr ⟨Ne.symm ne,kb⟩⟩
  rw [eq] at pa
  simp [EfxTwin.V,additive_valuation,u,(group_iff.mp hi).1,(group_iff.mp hi).2,kk] at pa

lemma projectKey (hi : i ∈ group e r) {k : Good n} (key : k ∈ keys e r)
    (mem : k ∈ B) (ht : 1 ≤ t) : price n t ≤ EfxTwin.V (u e r t i) B := by
  have le := (EfxTwin.sm (positive e r ht i)).monotone (singleton_subset_iff.mpr mem)
  simpa [EfxTwin.V,additive_valuation,u,(group_iff.mp hi).1,(group_iff.mp hi).2,key] using le
end EfxEntry

open Finset EfxTwin EfxBarrier
namespace EfxEntry
variable {n t : ℕ} {e r i : Fin n} {B : Seat n} {Y : Fin n → Seat n}

lemma demand (ne : e ≠ r) (ht : 1 ≤ t) (dis : is_partial_allocation Y)
    (hpay : ∀ j ∈ group e r, price n t ≤ EfxTwin.V (u e r t j) (Y j))
    (hi : i ∈ group e r) (excess : price n t < EfxTwin.V (u e r t i) (Y i))
    (ce : Pass (u e r t e) (Y e) (Y i)) : high e ∈ Y e ∧ low e ∈ Y e ∧ low r ∈ Y e := by
  obtain ⟨k,kk,g,gg,kg⟩ := beyondKey hi ht excess
  apply outsiderCost (t:=t) ne ht (placeKeys dis ht hpay).1
  have le := (EfxTwin.sm (positive e r ht e)).monotone (singleton_subset_iff.mpr kg)
  refine le_trans ?_ (le.trans (ce g gg))
  simp [EfxTwin.V,additive_valuation,u,kk]

lemma caploss (ne : e ≠ r) (ht : 1 ≤ t) (dis : is_partial_allocation Y)
    (ef : ∀ a b, a ≠ b → Pass (u e r t a) (Y a) (Y b)) (hi : i ∈ group e r) :
    EfxTwin.V (u e r t i) (Y i) ≤ price n t := by
  by_contra! excess
  have pay (j) (hj : j ∈ group e r) : price n t ≤ EfxTwin.V (u e r t j) (Y j) := by
    by_cases ji : j = i
    · subst j;exact excess.le
    obtain ⟨k,kk,g,gg,kg⟩ := beyondKey hi ht excess
    exact (projectKey hj kk kg ht).trans (ef j i ji g gg)
  obtain ⟨a,b,c⟩ := demand ne ht dis pay hi excess (ef e i (group_iff.mp hi).1.symm)
  have sub : ({high e, low e} : Seat n) ⊆ (Y e).erase (low r) := by
    intro g hg
    rcases mem_insert.mp hg with h|h
    · subst g; exact mem_erase.mpr ⟨distinct _ _,a⟩
    rw [mem_singleton.mp h]
    exact mem_erase.mpr ⟨by simp [ne],b⟩
  have ge := ((EfxTwin.sm (positive e r ht r)).monotone sub).trans (ef r e ne.symm _ c)
  have ltr := (rCost (B:=Y r) (t:=t) ne ht (disjoint_left.mp (dis e r ne) a)
    (disjoint_left.mp (dis e r ne) b)).1
  have pair : EfxTwin.V (u e r t r) {high e, low e} = 4 * bonus n t := by
    simp [EfxTwin.V,additive_valuation,u,ne,ne.symm]
    <;> ring
  rw [pair] at ge
  exact ltr.not_ge ge
end EfxEntry

open EfxEntry

theorem efx_entry_ceiling {n t : ℕ} {e r : Fin n} (ne : e ≠ r) (ht : 1 ≤ t) :
    (∀ i g, 0 < EfxEntry.u e r t i g) ∧ (group e r).card + 2 = n ∧
    ∀ Y : Fin n → Seat n, is_partial_allocation Y →
      (∀ a b, a ≠ b → Pass (EfxEntry.u e r t a) (Y a) (Y b)) →
      ∀ i ∈ group e r, EfxTwin.V (EfxEntry.u e r t i) (Y i) ≤ price n t := by
  refine ⟨positive e r ht,?_,fun _ dis fair _ hi => caploss ne ht dis fair hi⟩
  have h : r ∈ univ.erase e := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have le := card_pos.mpr (show (univ.erase e).Nonempty from ⟨r,h⟩)
  unfold group
  rw [card_erase_of_mem h]
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le ⊢
  omega
