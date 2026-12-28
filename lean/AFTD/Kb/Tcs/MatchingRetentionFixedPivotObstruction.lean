import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges

/-!
# matching_retention_fixed_pivot_obstruction

Topic: combinatorics   Node: 9a0ea3a54ab3

Provenance: helper lemma. OP-4566. Experiments 87496, 87504 and 87543. This is a counterexample only to prescribing the pivot in matching_retention_pivot_budget.

There exists a saturated rank-two family on nine vertices with minimum edge size three and a vertex v for which the half budget fails. When v is deleted, any addition of eligible traces that preserves the matching bound and gives a two-matching outside each omitted trace must add strictly more than half of them.
-/

namespace Retain.Fixed
open Finset

set_option maxRecDepth 6000
set_option maxHeartbeats 3200000
abbrev Pt := Fin 9

def data : List ℕ :=
  [7, 11, 26, 38, 41, 42, 49, 50, 67, 73, 81, 84, 88, 98, 100, 131, 133, 137, 138, 146, 148, 161, 208, 224, 259, 268, 304, 448, 29, 60, 78, 172, 184, 198, 204, 277, 278, 281, 293, 325, 326, 330, 338, 353, 360, 390, 401, 408, 418, 420, 424]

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
  (0xfffffffffffffffffffffffefffefee8fffffffefffefee8fffffee8fee8f888fffffffffffffee8fffefeeafefceea8fffefefcfffaea88feeeeec0ec808880:ℕ).testBit x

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

def R : Finset Pt := univ.erase 8
def flags : List ℕ := [3, 12, 13, 14, 19, 21, 22, 25, 28, 35, 37, 44, 48, 52, 56, 69, 70, 74, 76, 82, 97, 104, 112, 134, 140, 145, 152, 162, 164, 168, 176, 192, 193, 194, 196, 200]
def links : List ℕ := [3,12,48,192]
def remainder : List ℕ := [67,7,204,208,49,60]
def C := flags.toFinset.image decode
def L := links.toFinset.image decode

lemma C_eq : (R.powerset.filter fun X => ¬ Pack F X 1 ∧ Pack F (insert 8 X) 1) = C := by
  have htab : ∀ i : Fin 512, (i.val ∈ flags ↔
      (¬ i.val.testBit 8 = true) ∧ (¬single i.val = true) ∧ single (i.val ||| 256) = true) := by
    decide +kernel
  ext X
  obtain ⟨x,hx,rfl⟩ := decode_surj X
  have rm : decode x ⊆ R ↔ ¬ x.testBit 8 = true := by
    change decode x ⊆ univ.erase (8 : Pt) ↔ ¬ x.testBit (8 : Pt).val = true
    rw [← mem_d]
    simp only [subset_erase,subset_univ,true_and]
  rw [mem_filter,mem_powerset,rm,← single_iff hx,← add_d,← single_iff (add_small 8 hx)]
  change ((¬ x.testBit 8 = true) ∧ (¬single x = true) ∧ single (x ||| 256) = true) ↔ _
  have ht : x ∈ flags ↔ (¬ x.testBit 8 = true) ∧ (¬single x = true) ∧
      single (x ||| 256) = true := htab ⟨x,hx⟩
  rw [← ht]
  constructor
  · intro h
    exact mem_image.mpr ⟨x,List.mem_toFinset.mpr h,rfl⟩
  · intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    have hy' := List.mem_toFinset.mp hy
    have hs : y < 512 := (show ∀ i ∈ flags, i < 512 by decide +kernel) _ hy'
    rw [← decode_inj hs hx he]
    exact hy'

lemma card_C : C.card ≤ 36 :=
  card_image_le.trans (show flags.toFinset.card ≤ 36 by decide +kernel)

lemma sizes (X : Finset Pt) (hx : X ∈ C) : 3 ≤ X.card ∨ (X ∈ L ∧ X.card = 2) := by
  have hh : ∀ i ∈ flags, 3 ≤ (decode i).card ∨ (i ∈ links ∧ (decode i).card = 2) := by
    decide +kernel
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rcases hh i (List.mem_toFinset.mp hi) with h | ⟨h,h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨mem_image.mpr ⟨_,List.mem_toFinset.mpr h,rfl⟩,h'⟩

lemma conflict (a b : Finset Pt) (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) :
    a ⊆ R ∧ b ⊆ R \ a ∧ Pack F ((R \ a) \ b) 1 := by
  have ht : ∀ i ∈ links, ∀ j ∈ links, i ≠ j →
      decode i ⊆ R ∧ decode j ⊆ R \ decode i ∧
      ∃ t ∈ remainder, decode t ⊆ (R \ decode i) \ decode j := by decide +kernel
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨h₁,h₂,t,ht',h₃⟩ := ht _ (List.mem_toFinset.mp hi) _ (List.mem_toFinset.mp hj)
    (fun h => hne (congrArg decode h))
  have hd : t ∈ data := (show ∀ i ∈ remainder, i ∈ data by decide +kernel) _ ht'
  have he : decode t ∈ F := mem_image.mpr ⟨_,List.mem_toFinset.mpr hd,rfl⟩
  exact ⟨h₁,h₂,extend he (pos _ he) h₃ pack_zero⟩

def forced (i : ℕ) := flags.toFinset.filter fun x => x ∉ links ∧ x &&& i ≠ 0

lemma mass (i : ℕ) (hi : i ∈ links) : 18 ≤ ((forced i).image decode).card := by
  rw [card_image_of_injOn]
  · exact (show ∀ i ∈ links, 18 ≤ (forced i).card by decide +kernel) _ hi
  · have hs : ∀ x ∈ forced i, small x := by
      intro x hx
      exact (show ∀ x ∈ flags, x < 512 by decide +kernel) _
        (List.mem_toFinset.mp (mem_filter.mp hx).1)
    intro x hx y hy
    exact decode_inj (hs _ hx) (hs _ hy)

lemma block (i : ℕ) (hi : i ∈ links) (x : ℕ) (hx : x ∈ forced i) :
    decode x ∈ C ∧ 3 ≤ (decode x).card ∧ ¬ Disjoint (decode i) (decode x) := by
  have ht : ∀ i ∈ links, ∀ x ∈ flags, x ∉ links → x &&& i ≠ 0 →
      3 ≤ (decode x).card ∧ ¬ Disjoint (decode i) (decode x) := by decide +kernel
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hx
  exact ⟨mem_image.mpr ⟨_,h₁,rfl⟩, ht _ hi _ (List.mem_toFinset.mp h₁) h₂ h₃⟩

lemma needs (U : Finset (Finset Pt)) (hu : U ⊆ C)
    (X : Finset Pt) (hx : X ∈ C) (hs : 3 ≤ X.card) (hp : Pack (F ∪ U) (R \ X) 2) :
    ∃ a ∈ U, a ∈ L ∧ a.card = 2 ∧ Disjoint a X := by
  have hX : X ⊆ R := by
    rw [← C_eq] at hx
    exact mem_powerset.mp (mem_filter.mp hx).1
  have hsize : (R \ X).card ≤ 5 := by
    rw [card_sdiff_of_subset hX,show R.card = 8 by decide]
    omega
  obtain ⟨a,ha,ha',hp'⟩ := pick hp
  obtain ⟨b,hb,hb',_⟩ := pick hp'
  have hbig := card_le_card hb'
  rw [card_sdiff_of_subset ha'] at hbig
  have hh : ∃ c ∈ F ∪ U, c ⊆ R \ X ∧ c.card < 3 := by
    by_cases h : a.card < 3
    · exact ⟨a,ha,ha',h⟩
    · exact ⟨b,hb,hb'.trans sdiff_subset,by omega⟩
  obtain ⟨c,hc,hc',hc''⟩ := hh
  have hcu := (mem_union.mp hc).resolve_left (fun h => hc''.not_ge (card_min c h))
  obtain ⟨hcl,hcs⟩ := (sizes c (hu hcu)).resolve_left hc''.not_ge
  exact ⟨c,hcu,hcl,hcs,(subset_sdiff.mp hc').2⟩

lemma too_many (U : Finset (Finset Pt)) (hu : U ⊆ C) (hp : ¬Pack (F ∪ U) R 3)
    (ht : ∀ X ∈ C, X ∉ U → Pack (F ∪ U) (R \ X) 2) : C.card < 2 * U.card := by
  by_contra! h
  have h0 := card_C
  have hbound : U.card ≤ 18 := by omega
  have hm : 19 ≤ ((forced 12).image decode).card := by
    rw [card_image_of_injOn]
    · decide +kernel
    · intro x hx y hy
      have hs : ∀ z ∈ forced 12, small z := by
        intro z hz
        exact (show ∀ z ∈ flags, z < 512 by decide +kernel) _
          (List.mem_toFinset.mp (mem_filter.mp hz).1)
      exact decode_inj (hs _ hx) (hs _ hy)
  obtain ⟨X,hX,hn⟩ := not_subset.mp
    (show ¬ (forced 12).image decode ⊆ U from fun he => by
      have := card_le_card he
      omega)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
  obtain ⟨hc,hs,_⟩ := block 12 (by decide) x hx
  obtain ⟨a,ha,hl,h₂,_⟩ := needs U hu _ hc hs (ht _ hc hn)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
  have hig := List.mem_toFinset.mp hi
  have sub : (forced i).image decode ⊆ U.erase (decode i) := by
    intro Y hY
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
    obtain ⟨hcy,hsy,hdy⟩ := block _ hig y hy
    refine mem_erase.mpr ⟨fun he => by rw [he] at hsy; omega,?_⟩
    by_contra hny
    obtain ⟨b,hb,hbl,hb₂,hbd⟩ := needs U hu _ hcy hsy (ht _ hcy hny)
    have hne : decode i ≠ b := fun he => hdy (he.symm ▸ hbd)
    obtain ⟨hi',hb',hrest⟩ := conflict _ _ (mem_image.mpr ⟨i,hi,rfl⟩) hbl hne
    apply hp
    apply extend (mem_union_right F ha) (card_pos.mp (by omega)) hi'
    apply extend (mem_union_right F hb) (card_pos.mp (by omega)) hb'
    exact change_edges hrest fun _ h _ => mem_union_left _ h
  have hle := (mass _ hig).trans (card_le_card sub)
  have := card_erase_add_one ha
  omega

end Retain.Fixed

open Finset Retain Retain.Fixed in
theorem matching_retention_fixed_pivot_obstruction :
    ∃ H : Finset (Finset (Fin 9)), (∀ e ∈ H, 3 ≤ e.card) ∧ ¬ Pack H univ 3 ∧
      (∀ X, ¬ Pack H X 1 → Pack H Xᶜ 2) ∧
      ∃ v : Fin 9,
        let T := (univ : Finset (Fin 9)).erase v
        let A := T.powerset.filter fun X => ¬ Pack H X 1 ∧ Pack H (insert v X) 1
        ∀ U ⊆ A, ¬Pack (H ∪ U) T 3 →
          (∀ X ∈ A, X ∉ U → Pack (H ∪ U) (T \ X) 2) → A.card < 2 * U.card := by
  refine ⟨F,card_min,cap,fun X => (saturate X).mp,8,?_⟩
  dsimp only
  rw [show (univ : Finset (Fin 9)).erase 8 = R from rfl,C_eq]
  exact too_many
