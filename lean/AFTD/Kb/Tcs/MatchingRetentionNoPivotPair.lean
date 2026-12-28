import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges

/-!
# matching_retention_no_pivot_pair

Topic: combinatorics   Node: 72270e8653f5

Provenance: helper lemma. OP-4566. Experiments 86791, 86793, 86799, 86800. This obstructs seeding the extension with all traces through a single other point and relying only on their pair conflicts. It does not refute matching_retention_pivot_budget.

A saturated rank-two hypergraph on nine points with minimum edge size at least three defeats the common-point method at every pivot. For any pivot v, let C be the independent sets that acquire an edge upon adjoining v. For every other vertex w, fewer than half the sets in C have a disjoint partner in C containing w and leaving an old edge outside both partners and v.
-/

namespace Retain.Nine
open Finset

set_option maxRecDepth 6000
set_option maxHeartbeats 3200000
abbrev Pt := Fin 9

def data : List ℕ :=
  [7,19,26,35,38,44,69,70,73,76,82,112,134,137,138,145,148,168,194,259,266,268,
    276,280,289,321,352,386,388,29,53,57,106,165,178,216,225,228,306,432,456,464]

def decode (x : ℕ) : Finset Pt := univ.filter fun i => x.testBit i.val
def F := data.toFinset.image decode
def small (x : ℕ) := x < 2^9
def bit (v : Pt) := (2:ℕ)^v.val
def opp (x : ℕ) := (2^9-1) ^^^ x

lemma mem_d {v : Pt} {x : ℕ} : v ∈ decode x ↔ x.testBit v.val = true := by simp [decode]

lemma hi {x i : ℕ} (h : small x) (hi : 9 ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

lemma lim {x : ℕ} (h : ∀ i, 9 ≤ i → x.testBit i = false) : small x := by
  by_contra! hh
  unfold small at hh
  obtain ⟨i,hi,hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (le_of_not_gt hh)
  simp [h i hi] at hb

lemma opp_small {x : ℕ} (h : small x) : small (opp x) := by
  apply lim
  intro i hi'
  rw [opp,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hi h hi']
  simp [not_lt.mpr hi']

lemma opp_d (x : ℕ) : decode (opp x) = (decode x)ᶜ := by
  ext i
  rw [mem_d,mem_compl,mem_d,opp,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  simp [i.isLt]

lemma add_small {x : ℕ} (v : Pt) (h : small x) : small (x ||| bit v) := by
  apply lim
  intro i hi'
  have hv : v.val ≠ i := by omega
  simp [bit,Nat.testBit_or,hi h hi',hv]

lemma add_d (v : Pt) (x : ℕ) : decode (x ||| bit v) = insert v (decode x) := by
  ext i
  rw [mem_d,mem_insert,mem_d,bit,Nat.testBit_or,Nat.testBit_two_pow]
  simp only [Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj]
  exact or_comm.trans (or_congr eq_comm Iff.rfl)

lemma decode_surj (X : Finset Pt) : ∃ x, small x ∧ decode x = X := by
  induction X using Finset.induction_on with
  | empty => exact ⟨0, by unfold small; decide, by ext; simp [mem_d]⟩
  | @insert v X _ ih =>
    obtain ⟨x,hx,rfl⟩ := ih
    exact ⟨_,add_small v hx,add_d v x⟩

lemma decode_inj {x y : ℕ} (hx : small x) (hy : small y) (he : decode x = decode y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 9
  · change x.testBit (⟨i,h⟩ : Pt).val = y.testBit (⟨i,h⟩ : Pt).val
    exact Bool.eq_iff_iff.mpr (by rw [← mem_d,← mem_d,he])
  · rw [hi hx (by omega),hi hy (by omega)]

lemma sub_d {a : ℕ} (ha : small a) (x : ℕ) :
    a &&& x = a ↔ decode a ⊆ decode x := by
  constructor
  · intro he i hi'
    have h := congrArg (fun t : ℕ => t.testBit i.val) he
    simp [mem_d.mp hi'] at h
    exact mem_d.mpr h
  · intro hs
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases h : a.testBit i with
    | false => rfl
    | true =>
      have hl : i < 9 := by
        by_contra! hn
        rw [hi ha hn] at h
        contradiction
      have hx : (⟨i,hl⟩ : Pt) ∈ decode a := mem_d.mpr h
      exact mem_d.mp (hs hx)

lemma rem_d {a x : ℕ} (h : decode a ⊆ decode x) :
    decode (x ^^^ a) = decode x \ decode a := by
  ext i
  by_cases ha : i ∈ decode a
  · simp [mem_d,Nat.testBit_xor,mem_d.mp ha,mem_d.mp (h ha)]
  · have hh : a.testBit i.val = false := by simpa [mem_d] using ha
    simp [mem_d,Nat.testBit_xor,hh]

lemma all_small (a : ℕ) (ha : a ∈ data) : small a := by
  exact (show ∀ a ∈ data, a < 512 by decide +kernel) a ha

lemma card_min (e : Finset Pt) (he : e ∈ F) : 3 ≤ e.card := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  exact (show ∀ a ∈ data, 3 ≤ (decode a).card by decide +kernel) a (List.mem_toFinset.mp ha)

lemma pos (e : Finset Pt) (he : e ∈ F) : e.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (card_min e he))

def single (x : ℕ) : Bool :=
  (0xfffffffffffffffefffffffefffefefcfffffffffffefeeafffefeeafff8fc88fffffffefffefeecfffeffe8fefaeec0fffffee8feecfae0fee8f8c8ec888080:ℕ).testBit x

lemma single_iff {x : ℕ} (h : small x) : single x = true ↔ Pack F (decode x) 1 := by
  have table : ∀ i : Fin 512, single i.val = data.any fun a => a &&& i.val == a := by
    decide +kernel
  rw [show single x = data.any fun a => a &&& x == a from table ⟨x,h⟩, List.any_eq_true]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨a,ha,hs⟩
    have he : decode a ∈ F := mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩
    exact extend he (pos _ he) ((sub_d (all_small a ha) x).mp hs) pack_zero
  · intro h1
    obtain ⟨e,he,hs,_⟩ := pick h1
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    have h' := List.mem_toFinset.mp ha
    exact ⟨a,h',(sub_d (all_small a h') x).mpr hs⟩


def witness (x a : ℕ) : Bool :=
  (a &&& (opp x) == a) && single (opp x ^^^ a)

lemma witness_iff {x a : ℕ} (hx : small x) (ha : a ∈ data) :
    witness x a = true ↔
      decode a ⊆ (decode x)ᶜ ∧ Pack F ((decode x)ᶜ \ decode a) 1 := by
  have hm : small (opp x ^^^ a) := by
    apply lim
    intro i hi'
    simp [Nat.testBit_xor,hi (opp_small hx) hi',hi (all_small a ha) hi']
  rw [witness,Bool.and_eq_true,beq_iff_eq,sub_d (all_small a ha),single_iff hm,← opp_d]
  by_cases hs : decode a ⊆ decode (opp x)
  · rw [rem_d hs]
  · simp [hs]

lemma neg_flag (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

lemma saturate (X : Finset Pt) : ¬Pack F X 1 ↔ Pack F Xᶜ 2 := by
  have tab : ∀ i : Fin 512, (!single i.val) = data.any (witness i.val) := by
    decide +kernel
  obtain ⟨x,hx,rfl⟩ := decode_surj X
  rw [← single_iff hx,← neg_flag,show (!single x) = data.any (witness x)
    from tab ⟨x,hx⟩,List.any_eq_true]
  constructor
  · rintro ⟨a,ha,hw⟩
    have he : decode a ∈ F := mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩
    obtain ⟨hs,hp⟩ := (witness_iff hx ha).mp hw
    exact extend he (pos _ he) hs hp
  · intro hp
    obtain ⟨e,he,hs,hr⟩ := pick hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    have h' := List.mem_toFinset.mp ha
    exact ⟨a,h',(witness_iff hx h').mpr ⟨hs,hr⟩⟩

lemma cap : ¬ Pack F univ 3 := by
  intro hp
  obtain ⟨e,he,hs,hr⟩ := pick hp
  rw [← Finset.compl_eq_univ_sdiff] at hr
  exact (saturate e).mpr hr (extend he (pos _ he) (Subset.refl _) pack_zero)

def charged (v : Pt) (x : ℕ) : Bool :=
  !single x && single (x ||| bit v)

def paid (v w : Pt) (x : ℕ) : Bool :=
  charged v x && !x.testBit w.val &&
    data.any fun a => !a.testBit v.val && !a.testBit w.val && witness x a

lemma charged_iff {x : ℕ} (hx : small x) (v : Pt) :
    charged v x = true ↔ ¬ Pack F (decode x) 1 ∧ Pack F (insert v (decode x)) 1 := by
  simp only [charged,Bool.and_eq_true,neg_flag,single_iff hx,
    single_iff (add_small v hx),add_d]

lemma paid_of {x : ℕ} (hx : small x) (v w : Pt) (hc : charged v x = true)
    (Y : Finset Pt) (hy : Pack F (insert v Y) 1) (hw : w ∈ Y)
    (hd : Disjoint (decode x) Y) (hp : Pack F (insert v (decode x ∪ Y))ᶜ 1) :
    paid v w x = true := by
  obtain ⟨e,he,hs,_⟩ := pick hp
  have hve : v ∉ e := fun h => (mem_compl.mp (hs h)) (mem_insert_self _ _)
  have hwe : w ∉ e := fun h => (mem_compl.mp (hs h))
    (mem_insert_of_mem (mem_union_right _ hw))
  have hxe : e ⊆ (decode x)ᶜ :=
    fun i hi => mem_compl.mpr fun h => (mem_compl.mp (hs hi))
      (mem_insert_of_mem (mem_union_left _ h))
  have hv : v ∉ decode x := by
    obtain ⟨hn,hp⟩ := (charged_iff hx v).mp hc
    intro hv
    rw [insert_eq_of_mem hv] at hp
    exact hn hp
  have hr : Pack F ((decode x)ᶜ \ e) 1 := by
    apply grow hy
    intro i hi
    apply mem_sdiff.mpr
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨mem_compl.mpr hv,hve⟩
    · exact ⟨mem_compl.mpr (disjoint_right.mp hd hi),fun h =>
        mem_compl.mp (hs h) (mem_insert_of_mem (mem_union_right _ hi))⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  have ha' := List.mem_toFinset.mp ha
  have hwa : w ∉ decode x := disjoint_right.mp hd hw
  simp only [paid,Bool.and_eq_true,neg_flag,List.any_eq_true]
  exact ⟨⟨hc,fun h => hwa (mem_d.mpr h)⟩,a,ha',⟨fun h => hve (mem_d.mpr h),
    fun h => hwe (mem_d.mpr h)⟩,(witness_iff hx ha').mpr ⟨hxe,hr⟩⟩


def tally (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + (if f n then 1 else 0)

lemma tally_eq (f : ℕ → Bool) (n : ℕ) :
    tally f n = ((range n).filter fun i => f i).card := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih,card_filter,card_filter,Finset.sum_range_succ]

def represented (f : ℕ → Bool) :=
  ((range 512).filter fun x => f x).image decode

lemma represented_card (f : ℕ → Bool) : (represented f).card = tally f 512 := by
  rw [represented,tally_eq,card_image_of_injOn]
  intro x hx y hy he
  exact decode_inj (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1) he

lemma represented_mem {x : ℕ} {f : ℕ → Bool} (hx : small x) :
    decode x ∈ represented f ↔ f x = true := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    obtain ⟨hr,hf⟩ := mem_filter.mp ha
    rw [← decode_inj (mem_range.mp hr) hx he]
    exact hf
  · intro h
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr hx,h⟩,rfl⟩

def works (v : Pt) : Prop := ∀ w : Pt, v ≠ w →
  2 * tally (paid v w) 512 < tally (charged v) 512
instance (v : Pt) : Decidable (works v) := by unfold works; infer_instance

lemma row0 : works 0 := by decide +kernel
lemma row1 : works 1 := by decide +kernel
lemma row2 : works 2 := by decide +kernel
lemma row3 : works 3 := by decide +kernel
lemma row4 : works 4 := by decide +kernel
lemma row5 : works 5 := by decide +kernel
lemma row6 : works 6 := by decide +kernel
lemma row7 : works 7 := by decide +kernel
lemma row8 : works 8 := by decide +kernel

lemma rows (v : Pt) : works v := by
  fin_cases v
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8

end Retain.Nine

open Finset Retain Retain.Nine in
theorem matching_retention_no_pivot_pair :
    ∃ H : Finset (Finset (Fin 9)), (∀ e ∈ H, 3 ≤ e.card) ∧ ¬ Pack H univ 3 ∧
      (∀ X, ¬ Pack H X 1 → Pack H Xᶜ 2) ∧
      ∀ v w : Fin 9, v ≠ w →
        let C := (univ : Finset (Finset (Fin 9))).filter fun X =>
          ¬ Pack H X 1 ∧ Pack H (insert v X) 1
        2 * (C.filter fun X => ∃ Y ∈ C, w ∈ Y ∧ Disjoint X Y ∧
          Pack H (insert v (X ∪ Y))ᶜ 1).card < C.card := by
  refine ⟨F,card_min,cap,fun X => (saturate X).mp,?_⟩
  intro v w hne
  let C := (univ : Finset (Finset (Fin 9))).filter fun X =>
    ¬ Pack F X 1 ∧ Pack F (insert v X) 1
  have hc : C = represented (charged v) := by
    ext X
    obtain ⟨x,hx,rfl⟩ := decode_surj X
    simp only [C,mem_filter,mem_univ,true_and,represented_mem hx,charged_iff hx]
  have hl := rows v w hne
  rw [← represented_card,← represented_card,← hc] at hl
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (card_le_card ?_)) hl
  intro X hX
  obtain ⟨x,hx,rfl⟩ := decode_surj X
  obtain ⟨h₁,Y,hy,hw,hd,hp⟩ := mem_filter.mp hX
  change decode x ∈ C at h₁
  rw [hc,represented_mem hx] at h₁
  exact (represented_mem hx).mpr (paid_of hx v w h₁ Y (mem_filter.mp hy).2.2 hw hd hp)
