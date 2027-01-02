import AFTD.Prelude
import AFTD.Kb.Tcs.IntervalOrderCmOfDeletionDirections
import AFTD.Kb.Tcs.LatticeInvolutionSupport
import AFTD.Kb.Tcs.LatticeInvolutionSupportMem
import AFTD.Kb.Tcs.IsUnconditionalLattice
import AFTD.Kb.Tcs.IntervalOrderCohenMacaulay

/-!
# not_unconditional_cm_all_nonempty_supports

Topic: combinatorics   Node: 16a0df3d9be8

Provenance: original. Related work: Refutation of OP-4707, arXiv:2612.45590 Question 7.2. The rank conditions are those of Definition 1.3 and homology is imposed on the ambient lattice alone.

It is false that for every natural d at least one, every finite bounded lattice L in Type with a natural grading, every family s of order automorphisms indexed by Fin d satisfying is_unconditional_lattice s, every field K in Type and every injective labeling o of L by natural numbers satisfying interval_order_cohen_macaulay K o, each nonempty finite subset J of Fin d is lattice_involution_support s x for some x in L.
-/

namespace SupportExtension

abbrev Ix := Fin 4
def core : Finset Ix := Finset.univ.erase 3

structure Base (B : Type) [Fintype B] [SemilatticeInf B] [OrderBot B] where
  r : B → ℕ
  rb : r ⊥ = 0
  bound : ∀ x, r x ≤ 3
  mono : StrictMono r
  mids : ∀ x y, x < y → r x + 1 < r y →
    ∃ a, x < a ∧ a < y ∧ ∀ z, x < z → z < y → r z + 1 < r y →
      ∃ w, z ≤ w ∧ a ≤ w ∧ w < y
  act : Ix → B → B
  ordered : ∀ i x y, x ≤ y → act i x ≤ act i y
  inv : ∀ i, Function.Involutive (act i)
  comm : ∀ i j, Function.Commute (act i) (act j)
  preserve : ∀ i x, r (act i x) = r x
  supp : B → Finset Ix
  moved : ∀ i x, i ∈ supp x ↔ act i x ≠ x
  noall : ∀ x, supp x ≠ core
  free : ∀ l : List Ix, l.Nodup → ∀ x, l.foldr act x = x → ∀ i ∈ l, act i x = x
  sr : Finset Ix → B → ℕ
  sb : ∀ J, sr J ⊥ = 0
  sbound : ∀ J x, supp x ⊆ J → sr J x ≤ (J.erase 3).card
  sinc : ∀ J x y, supp x ⊆ J → supp y ⊆ J → x < y →
      sr J x < sr J y ∧ (sr J x + 1 < sr J y →
        ∃ z, supp z ⊆ J ∧ x < z ∧ z < y)
  sext : ∀ J x, supp x ⊆ J → sr J x < (J.erase 3).card →
      ∃ z, supp z ⊆ J ∧ x < z

end SupportExtension

namespace SupportExtension

/-- A bottom and six components, each with two minimal elements, a common
middle element, and two maximal elements. The three layers are numbered
0 and 1, then 2, then 3 and 4. -/
inductive B where
  | zero
  | branch (j : Fin 3) (sign : Bool) (a : Fin 5)
  deriving Fintype, DecidableEq

namespace B
def rk : B → ℕ
  | zero => 0
  | branch _ _ a => if a.val < 2 then 1 else if a.val = 2 then 2 else 3

def cmp : B → B → Bool
  | zero, _ => true
  | _, zero => false
  | x@(branch j e a), y@(branch k f b) => j == k && e == f && (a == b || rk x < rk y)
def meet (x y : B) : B :=
  if cmp x y then x else if cmp y x then y else
  match x, y with
  | branch j e a, branch k f b =>
    if j == k && e == f && 2 < a.val && 2 < b.val then branch j e 2 else zero
  | _, _ => zero

instance : LE B := ⟨fun x y => cmp x y = true⟩
instance instLe (x y : B) : Decidable (x ≤ y) := inferInstanceAs (Decidable (cmp x y = true))

set_option maxHeartbeats 2500000

instance : SemilatticeInf B where
  le_refl := by decide +kernel
  le_trans := by decide +kernel
  le_antisymm := by decide +kernel
  inf := meet
  inf_le_left := by decide +kernel
  inf_le_right := by decide +kernel
  le_inf := by decide +kernel

instance : OrderBot B where
  bot := zero
  bot_le _ := rfl

instance instLt (x y : B) : Decidable (x < y) := decidable_of_iff _ lt_iff_le_not_ge.symm

def ax (j : Fin 3) : Ix := j.castSucc
def before (j : Fin 3) : Ix := ax (j+2)
def after (j : Fin 3) : Ix := ax (j+1)
def alt (j : Fin 3) (a : Fin 5) : Ix := if a.val < 2 then before j else after j
def swap (a : Fin 5) : Fin 5 := ![1,0,2,4,3] a

def flipAt (i : Ix) : B → B
  | zero => zero
  | branch j e a => branch j (if i = ax j then !e else e)
    (if i = alt j a then swap a else a)
def bit (i : Ix) : B → Bool
  | zero => false
  | branch j e a => if i = ax j then e else (i == alt j a && (a == 1 || a == 4))

lemma disjointBit : ∀ i j : Ix, ∀ x : B, i ≠ j → bit i (flipAt j x) = bit i x := by
  decide +kernel
lemma detects : ∀ i : Ix, ∀ x : B, bit i (flipAt i x) = bit i x → flipAt i x = x := by
  decide +kernel

lemma foldBit (i : Ix) (l : List Ix) (hi : i ∉ l) (x : B) :
    bit i (l.foldr flipAt x) = bit i x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [List.foldr_cons, disjointBit i j _ hi.1, ih hi.2]

lemma free (l : List Ix) (hl : l.Nodup) (x : B) (h : l.foldr flipAt x = x) :
    ∀ i ∈ l, flipAt i x = x := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp hl
    rw [List.foldr_cons] at h
    have fixed := detects j (l.foldr flipAt x) (by rw [h, foldBit j l hj x])
    have hx := fixed.symm.trans h
    rw [hx] at h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h
    exact ih hn hx _ hi

def support : B → Finset Ix
  | zero => ∅
  | branch j _ a => if a.val = 2 then {ax j} else {ax j,alt j a}

def lev (J : Finset Ix) : B → ℕ
  | zero => 0
  | branch j _ a =>
    if a.val < 2 then 1 else
    (if before j ∈ J then 2 else 1) + (if a.val = 2 then 0 else 1)

end B
open B

def model : Base B where
  r := rk
  rb := rfl
  bound := by decide +kernel
  mono := by
    have h : ∀ x y : B, x < y → rk x < rk y := by decide +kernel
    exact fun {x y} => h x y
  mids := by
    set_option synthInstance.maxSize 512 in
      decide +kernel
  act := flipAt
  ordered := by decide +kernel
  inv := by
    have h : ∀ i : Ix, ∀ x : B, flipAt i (flipAt i x) = x := by decide +kernel
    exact h
  comm := by
    have h : ∀ i j : Ix, ∀ x : B, flipAt i (flipAt j x) = flipAt j (flipAt i x) := by decide +kernel
    exact h
  preserve := by decide +kernel
  supp := support
  moved := by decide +kernel
  noall := by decide +kernel
  free := B.free
  sr := lev
  sb := fun _ => rfl
  sbound := by decide +kernel
  sinc := by decide +kernel
  sext := by decide +kernel

end SupportExtension

namespace SupportExtension

def SlotChoice {E : Type} [SemilatticeInf E] (r : E → ℕ) (x a : E) (bad : E → Prop) : Prop :=
  x < a ∧ r a = r x + 1 ∧ ¬ bad a ∧
  (∀ z w, x ≤ z → z ≤ w → bad z → bad w) ∧
  (∀ z, x ≤ z → bad z → ∃ w, x ≤ w ∧ w < z ∧ r w + 1 = r z ∧ ¬ bad w ∧
    ∀ t, x ≤ t → t ≤ z → ¬ bad t → t ≤ w) ∧
  (∀ z, x ≤ z → ¬ bad z → ∃ w, z ≤ w ∧ a ≤ w ∧ r w ≤ r z + 1 ∧ ¬ bad w ∧
    ∀ t, z ≤ t → a ≤ t → w ≤ t)

structure Colors (E : Type) [Fintype E] [SemilatticeInf E] [OrderBot E] where
  r : E → ℕ
  rb : r ⊥ = 0
  mono : StrictMono r
  fresh : ∀ x, r x < 4 → ∃ a bad, SlotChoice r x a bad
  toward : ∀ x y, x < y → ∃ a bad, SlotChoice r x a bad ∧ a ≤ y ∧ ¬ bad y
  act : Fin 4 → E → E
  ordered : ∀ i x y, x ≤ y → act i x ≤ act i y
  inv : ∀ i, Function.Involutive (act i)
  comm : ∀ i j, Function.Commute (act i) (act j)
  preserve : ∀ i x, r (act i x) = r x
  supp : E → Finset (Fin 4)
  moved : ∀ i x, i ∈ supp x ↔ act i x ≠ x
  free : ∀ l : List (Fin 4), l.Nodup → ∀ x, l.foldr act x = x → ∀ i ∈ l, act i x = x
  small : ∀ (J : Finset (Fin 4)) x, J ≠ Finset.univ → supp x ⊆ J →
    r x ≤ (if 3 ∈ J then 1 else 0)
  axis : ∃ x, r x = 1 ∧ supp x = {3}

end SupportExtension

namespace SupportExtension
namespace Slots

/-- A slot is empty or filled with a vector of four signs. The zero slot
uses only the last reflection. Any other filled slot gives full support. -/
structure Slot where
  val : Option (Fin 4 → Bool)
  deriving DecidableEq, Fintype

instance : Bot Slot := ⟨⟨none⟩⟩

instance : PartialOrder Slot where
  le x y := x = ⊥ ∨ x = y
  le_refl x := .inr rfl
  le_trans x y z h k := h.elim Or.inl (fun e => e.symm ▸ k)
  le_antisymm x y h k := by
    change x = ⊥ ∨ x = y at h
    change y = ⊥ ∨ y = x at k
    grind

instance : OrderBot Slot where
  bot_le _ := .inl rfl

lemma slot_le (x y : Slot) : x ≤ y ↔ x = ⊥ ∨ x = y := Iff.rfl

instance : SemilatticeInf Slot where
  inf x y := if x = y then x else ⊥
  inf_le_left x y := by split <;> simp
  inf_le_right x y := by split <;> simp_all
  le_inf x y z h k := by
    rw [slot_le] at h k ⊢
    split <;> grind

def flipBit (i : Fin 4) (f : Fin 4 → Bool) (j : Fin 4) : Bool :=
  if j = i then !f j else f j

def actSlot (i : Fin 4) (t : Fin 5) (s : Slot) : Slot :=
  if t = 0 ∧ i ≠ 3 then s else ⟨s.val.map (flipBit i)⟩

lemma flip_inv (i : Fin 4) (f : Fin 4 → Bool) : flipBit i (flipBit i f) = f := by
  funext j
  by_cases h : j = i <;> simp [flipBit,h]

lemma flip_comm (i j : Fin 4) (f : Fin 4 → Bool) :
    flipBit i (flipBit j f) = flipBit j (flipBit i f) := by
  funext k
  by_cases h : k = i <;> by_cases g : k = j <;> simp [flipBit,h,g] <;> grind

lemma act_bot (i : Fin 4) (t : Fin 5) : actSlot i t ⊥ = ⊥ := by
  unfold actSlot
  split <;> rfl

lemma act_inv (i : Fin 4) (t : Fin 5) (s : Slot) : actSlot i t (actSlot i t s) = s := by
  unfold actSlot
  split
  · rfl
  · rcases s with ⟨_|f⟩
    · rfl
    · simp [flip_inv]

lemma act_comm (i j : Fin 4) (t : Fin 5) (s : Slot) :
    actSlot i t (actSlot j t s) = actSlot j t (actSlot i t s) := by
  by_cases h : t = 0 ∧ i ≠ 3
  · simp [actSlot,h]
  by_cases g : t = 0 ∧ j ≠ 3
  · simp [actSlot,g]
  rcases s with ⟨_|f⟩
  · simp [actSlot,h,g]
  · simp [actSlot,h,g,flip_comm i j]

abbrev Bag := Fin 5 → Slot
def act (i : Fin 4) (x : Bag) (t : Fin 5) : Slot := actSlot i t (x t)

def occ (x : Bag) : Finset (Fin 5) := Finset.univ.filter (fun t => x t ≠ ⊥)
def rank (x : Bag) : ℕ := (occ x).card

@[simp] lemma mem_occ {x : Bag} {t : Fin 5} : t ∈ occ x ↔ x t ≠ ⊥ := by simp [occ]

lemma keep {x y : Bag} (h : x ≤ y) {t : Fin 5} (e : x t ≠ ⊥) : x t = y t :=
  ((slot_le _ _).mp (h t)).resolve_left e

lemma occ_le {x y : Bag} (h : x ≤ y) : occ x ⊆ occ y := by
  intro t ht
  have e := mem_occ.mp ht
  exact mem_occ.mpr (keep h e ▸ e : y t ≠ ⊥)

lemma rank_mono : StrictMono rank := by
  intro x y h
  apply Finset.card_lt_card
  refine ⟨occ_le h.le,fun rev => h.not_ge ?_⟩
  intro t
  by_cases e : y t = ⊥
  · exact (slot_le _ _).mpr (.inl e)
  exact (keep h.le (mem_occ.mp (rev (mem_occ.mpr e)))).symm.le

lemma rank_act (i : Fin 4) (x : Bag) : rank (act i x) = rank x := by
  have e : occ (act i x) = occ x := by
    ext t
    simp only [mem_occ, act]
    have q : actSlot i t (x t) = ⊥ ↔ x t = ⊥ := by
      refine ⟨fun h => ?_,fun h => h.symm ▸ act_bot i t⟩
      rw [← act_inv i t (x t),h,act_bot]
    exact not_congr q
  exact congrArg Finset.card e


open Function

lemma set_le {x y : Bag} {t : Fin 5} {v : Slot} (h : x ≤ y) (h' : v ≤ y t) :
    update x t v ≤ y := by
  intro u
  by_cases e : u = t
  · subst u
    simpa using h'
  simpa [e] using h u

lemma le_set {x y : Bag} {t : Fin 5} {v : Slot} (h : x ≤ y) (h' : x t ≤ v) :
    x ≤ update y t v := by
  intro u
  by_cases e : u = t
  · subst u
    simpa using h'
  simpa [e] using h u

lemma rank_set {x : Bag} {t : Fin 5} {v : Slot} (h : x t = ⊥) (hv : v ≠ ⊥) :
    rank (update x t v) = rank x + 1 := by
  have e : occ (update x t v) = insert t (occ x) := by
    ext u
    by_cases hu : u = t <;> simp [hu,hv]
  unfold rank
  rw [e, Finset.card_insert_of_notMem]
  simp [h]

lemma rank_unset {x : Bag} {t : Fin 5} (h : x t ≠ ⊥) :
    rank (update x t ⊥) + 1 = rank x := by
  have e := rank_set (x := update x t ⊥) (t := t) (by simp) h
  simpa using e.symm

def clash (t : Fin 5) (v : Slot) (z : Bag) : Prop := ¬ z t ≤ v

lemma choice {x : Bag} {t : Fin 5} {v : Slot} (hx : x t = ⊥) (hv : v ≠ ⊥) :
    SlotChoice rank x (update x t v) (clash t v) := by
  have le : x ≤ update x t v := le_set le_rfl (by simp [hx])
  have lt : x < update x t v := by
    apply lt_of_le_of_ne le
    intro e
    have := congrFun e t
    simp [hx,Ne.symm hv] at this
  refine ⟨lt,rank_set hx hv,by simp [clash],?_,?_,?_⟩
  · exact fun _ _ _ h bad good => bad ((h t).trans good)
  · intro z xz bad
    have ne : z t ≠ ⊥ := fun e => bad (by simp [e])
    refine ⟨update z t ⊥,le_set xz (by simp [hx]),?_,rank_unset ne,by simp [clash],?_⟩
    · apply lt_of_le_of_ne (set_le le_rfl bot_le)
      intro e
      exact ne (by simpa using congrFun e.symm t)
    intro u _ uz good
    apply le_set uz
    by_contra ne
    have hnt : u t ≠ ⊥ := fun eq => ne eq.le
    apply bad
    rw [← keep uz hnt]
    exact not_not.mp good
  intro z xz good
  have g : z t ≤ v := not_not.mp good
  refine ⟨update z t v,le_set le_rfl g,?_,?_,by simp [clash],?_⟩
  · exact set_le (xz.trans (le_set le_rfl g)) (by simp)
  · rcases (slot_le _ _).mp g with e|e
    · exact (rank_set e hv).le
    · rw [← e, update_eq_self]
      omega
  intro u zu au
  exact set_le zu (by simpa using au t)

def sign : Slot := ⟨some fun _ => false⟩

lemma sign_ne : sign ≠ ⊥ := by
  intro h
  have e : some (fun _ : Fin 4 => false) = none := congrArg Slot.val h
  contradiction

lemma fresh (x : Bag) (h : rank x < 4) : ∃ a bad, SlotChoice rank x a bad := by
  have hc : (occ x).card < (Finset.univ : Finset (Fin 5)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact h.trans (by decide)
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp at ht
  exact ⟨_,_,choice ht sign_ne⟩

lemma toward (x y : Bag) (h : x < y) :
    ∃ a bad, SlotChoice rank x a bad ∧ a ≤ y ∧ ¬ bad y := by
  obtain ⟨t,ht,he⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (occ x).card < (occ y).card from rank_mono h)
  simp at he
  exact ⟨_,_,choice he (mem_occ.mp ht),set_le h.le le_rfl,by simp [clash]⟩

def supp (x : Bag) : Finset (Fin 4) :=
  Finset.univ.filter fun i => ∃ t : Fin 5, x t ≠ ⊥ ∧ ¬ (t = 0 ∧ i ≠ 3)

@[simp] lemma mem_supp {x : Bag} {i : Fin 4} :
    i ∈ supp x ↔ ∃ t : Fin 5, x t ≠ ⊥ ∧ ¬ (t = 0 ∧ i ≠ 3) := by
  simp only [supp, Finset.mem_filter,Finset.mem_univ,true_and]

def bit (i : Fin 4) (s : Slot) : Option Bool := s.val.map (fun f => f i)

lemma bit_other (i j : Fin 4) (h : i ≠ j) (t : Fin 5) (x : Bag) :
    bit i (act j x t) = bit i (x t) := by
  unfold act actSlot
  split
  · rfl
  rcases x t with ⟨_|f⟩
  · rfl
  simp [bit, flipBit, h]

lemma bit_distinct (i : Fin 4) (x : Bag) (t : Fin 5)
    (hx : x t ≠ ⊥) (hi : ¬ (t = 0 ∧ i ≠ 3)) :
    bit i (act i x t) ≠ bit i (x t) := by
  unfold act actSlot
  rw [if_neg hi]
  generalize x t = s at hx ⊢
  rcases s with ⟨_|f⟩
  · exact (hx rfl).elim
  simp [bit,flipBit]

lemma moved (i : Fin 4) (x : Bag) : i ∈ supp x ↔ act i x ≠ x := by
  rw [mem_supp]
  constructor
  · rintro ⟨t,ht,hi⟩ eq
    exact bit_distinct i x t ht hi (congrArg (bit i) (congrFun eq t))
  intro e
  by_contra h
  apply e
  funext t
  by_cases ht : x t = ⊥
  · rw [act,ht,act_bot]
  have yes : t = 0 ∧ i ≠ 3 := by
    by_contra no
    exact h ⟨t,ht,no⟩
  exact if_pos yes

lemma bit_fold (i : Fin 4) (t : Fin 5) (x : Bag) (l : List (Fin 4)) (nd : l.Nodup) :
    bit i (l.foldr act x t) = if i ∈ l then bit i (act i x t) else bit i (x t) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp nd
    by_cases ne : i = j
    · subst j
      rw [List.foldr_cons,if_pos (List.mem_cons_self)]
      have eq := ih tail
      rw [if_neg notin] at eq
      by_cases h : t = 0 ∧ i ≠ 3
      · simpa [act,actSlot,h] using eq
      have toggle (y : Bag) : bit i (act i y t) = (bit i (y t)).map Bool.not := by
        unfold act actSlot
        rw [if_neg h]
        rcases y t with ⟨_|f⟩
        · rfl
        simp [bit,flipBit]
      rw [toggle,eq,toggle]
    simp only [List.foldr_cons,List.mem_cons,ne,false_or,bit_other i j ne,ih tail]

lemma free (l : List (Fin 4)) (nd : l.Nodup) (x : Bag) (h : l.foldr act x = x) :
    ∀ i ∈ l, act i x = x := by
  intro i hi
  by_contra ne
  obtain ⟨t,ht,g⟩ := mem_supp.mp ((moved i x).mpr ne)
  have e := bit_fold i t x l nd
  rw [h,if_pos hi] at e
  exact bit_distinct i x t ht g e.symm

lemma small (J : Finset (Fin 4)) (x : Bag) (h : J ≠ Finset.univ) (hx : supp x ⊆ J) :
    rank x ≤ (if 3 ∈ J then 1 else 0) := by
  have uniq (t) (ht : t ∈ occ x) : t = 0 := by
    by_contra ne
    apply h
    apply Finset.eq_univ_of_forall
    intro i
    exact hx (mem_supp.mpr ⟨t,mem_occ.mp ht,fun k => ne k.1⟩)
  rw [rank]
  split
  · have sub : occ x ⊆ {0} := fun t ht => Finset.mem_singleton.mpr (uniq t ht)
    simpa using Finset.card_le_card sub
  · rename_i no
    have e : occ x = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro t ht
      exact no (hx (mem_supp.mpr ⟨t,mem_occ.mp ht,fun k => k.2 rfl⟩))
    simp [e]

lemma axis : ∃ x, rank x = 1 ∧ supp x = {3} := by
  refine ⟨update (⊥ : Bag) 0 sign,?_,?_⟩
  · rw [rank_set (by rfl) sign_ne]
    simp [rank, occ]
  ext i
  rw [mem_supp, Finset.mem_singleton]
  constructor
  · rintro ⟨t,ht,h⟩
    by_cases e : t = 0
    · exact Classical.byContradiction fun ne => h ⟨e,ne⟩
    simp [e] at ht
  rintro rfl
  exact ⟨0,by simp [sign_ne],fun h => h.2 rfl⟩

end Slots
abbrev E := Slots.Bag

open Slots in
def colors : Colors E where
  r := Slots.rank
  rb := by simp [Slots.rank, occ]
  mono := rank_mono
  fresh := fresh
  toward := toward
  act := act
  ordered := by
    intro i x y h t
    rcases (slot_le _ _).mp (h t) with e|e
    · simp [act,e,act_bot]
    · simp [act,e]
  inv i x := funext fun t => act_inv i t (x t)
  comm i j x := funext fun t => act_comm i j t (x t)
  preserve := rank_act
  supp := supp
  moved := moved
  free := free
  small := small
  axis := axis

end SupportExtension

namespace SupportExtension
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000

@[instance_reducible] def cappedLattice (A : Type) [Fintype A] [SemilatticeInf A] [OrderTop A] : Lattice A where
  sup x y := (Finset.univ.filter (fun w => x ≤ w ∧ y ≤ w)).inf id
  le_sup_left _ _ := Finset.le_inf fun _ h => (Finset.mem_filter.mp h).2.1
  le_sup_right _ _ := Finset.le_inf fun _ h => (Finset.mem_filter.mp h).2.2
  sup_le _ _ z xz yz := Finset.inf_le (f := id) (b := z)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,xz,yz⟩)

variable {P E : Type} [Fintype P] [SemilatticeInf P] [OrderBot P]
    [Fintype E] [SemilatticeInf E] [OrderBot E]
variable (b : Base P) (c : Colors E)

/-- Truncate the product after rank four. All meets survive, and adjoining
a new maximum supplies the remaining joins. -/
abbrev Raw := {p : P × E // b.r p.1 + c.r p.2 ≤ 4}
abbrev Space := WithTop (Raw b c)

instance rawInf : SemilatticeInf (Raw b c) where
  inf x y := ⟨x.val ⊓ y.val, (Nat.add_le_add (b.mono.monotone (inf_le_left (a := x.val.1) (b := y.val.1)))
    (c.mono.monotone (inf_le_left (a := x.val.2) (b := y.val.2)))).trans x.property⟩
  inf_le_left x y := (inf_le_left : x.val ⊓ y.val ≤ x.val)
  inf_le_right x y := (inf_le_right : x.val ⊓ y.val ≤ y.val)
  le_inf x y z h k := (le_inf h k : x.val ≤ y.val ⊓ z.val)

instance rawBot : OrderBot (Raw b c) where
  bot := ⟨(⊥,⊥), by change b.r ⊥ + c.r ⊥ ≤ 4; rw [b.rb,c.rb]; decide⟩
  bot_le x := (bot_le : (⊥ : P × E) ≤ x.val)

instance spaceLat : Lattice (Space b c) := cappedLattice _
def hgt : Space b c → ℕ := WithTop.recTopCoe 5 (fun x => b.r x.val.1 + c.r x.val.2)

variable {b c}
lemma in_le {x y : Raw b c} : (x : Space b c) ≤ y ↔ x.val.1 ≤ y.val.1 ∧ x.val.2 ≤ y.val.2 :=
  WithTop.coe_le_coe
lemma hmono (b : Base P) (c : Colors E) : StrictMono (hgt b c) := by
  intro x y xy
  induction x using WithTop.recTopCoe with
  | top => exact (not_lt_of_ge le_top xy).elim
  | coe x =>
    induction y using WithTop.recTopCoe with
    | top => exact Nat.lt_succ_of_le x.property
    | coe y =>
      obtain ⟨p,e⟩ := in_le.mp xy.le
      rcases p.eq_or_lt with eq|lt
      · have lt : x.val.2 < y.val.2 := lt_of_le_of_ne e fun h =>
          xy.ne (congrArg WithTop.some (Subtype.ext (Prod.ext eq h)))
        exact Nat.add_lt_add_of_le_of_lt (b.mono.monotone p) (c.mono lt)
      exact Nat.add_lt_add_of_lt_of_le (b.mono lt) (c.mono.monotone e)

lemma hcoe (x : Raw b c) : hgt b c x = b.r x.val.1 + c.r x.val.2 := rfl
lemma htop (b : Base P) (c : Colors E) : hgt b c ⊤ = 5 := rfl

lemma raw_lt_of_le (x y : Raw b c) (hp : x.val.1 ≤ y.val.1) (he : x.val.2 ≤ y.val.2)
    (lt : hgt b c x < hgt b c y) : (x : Space b c) < y :=
  lt_of_le_of_ne (in_le.mpr ⟨hp,he⟩) fun eq => lt.ne (congrArg _ eq)

/-- Choose a slot above the lower endpoint. A conflicting filling is
exceptional. Erasing it gives the maximum nonexceptional predecessor. -/
lemma viaSlot (x : Raw b c) (y : Space b c) (xy : (x : Space b c) < y)
    (gap : hgt b c x + 1 < hgt b c y)
    (p : E) (bad : E → Prop) (sel : SlotChoice c.r x.val.2 p bad)
    (ub : ∀ t : Raw b c, y = t → p ≤ t.val.2) : Direction (hgt b c) x y := by
  obtain ⟨xp,pr,pb,up,erase,extend⟩ := sel
  have y5 : hgt b c y ≤ 5 := (hmono b c).monotone (show y ≤ ⊤ from le_top)
  rw [hcoe] at gap
  let a : Raw b c := ⟨(x.val.1,p),by change b.r x.val.1 + c.r p ≤ 4; omega⟩
  have xa : (x : Space b c) < a := raw_lt_of_le _ _ le_rfl xp.le (by
    change b.r x.val.1 + c.r x.val.2 < b.r x.val.1 + c.r p; omega)
  have ay : (a : Space b c) < y := by
    refine lt_of_le_of_ne ?_ ?_
    · induction y using WithTop.recTopCoe with
      | top => exact le_top
      | coe t => exact in_le.mpr ⟨(in_le.mp xy.le).1,ub t rfl⟩
    · intro e
      rw [← e] at gap
      change _ < b.r x.val.1 + c.r p at gap
      omega
  let D : Space b c → Prop := WithTop.recTopCoe False (fun z => bad z.val.2)
  refine ⟨a,D,xa,ay,pb,?_,?_,?_⟩
  · intro z w xz zw wy bz
    lift z to Raw b c using (lt_of_le_of_lt zw wy).ne_top
    lift w to Raw b c using wy.ne_top
    exact up _ _ (in_le.mp xz.le).2 (in_le.mp zw).2 bz
  · intro z xz zy bz sz
    lift z to Raw b c using zy.ne_top
    obtain ⟨leP,leE⟩ := in_le.mp xz.le
    obtain ⟨v,xv,vz,vr,bv,hi⟩ := erase _ leE bz
    have zp := z.property
    let w : Raw b c := ⟨(z.val.1,v),by change b.r z.val.1 + c.r v ≤ 4; omega⟩
    have rw' : hgt b c w + 1 = hgt b c z := by
      change b.r z.val.1 + c.r v + 1 = b.r z.val.1 + c.r z.val.2; omega
    refine ⟨w,raw_lt_of_le _ _ leP xv (by omega),raw_lt_of_le _ _ le_rfl vz.le (by omega),bv,?_⟩
    intro t xt tz nt
    lift t to Raw b c using tz.ne_top
    exact in_le.mpr ⟨(in_le.mp tz.le).1, hi _ (in_le.mp xt.le).2 (in_le.mp tz.le).2 nt⟩
  · intro z xz zy nz _ sz
    lift z to Raw b c using zy.ne_top
    obtain ⟨leP,leE⟩ := in_le.mp xz.le
    obtain ⟨v,zv,pv,vr,bv,least⟩ := extend _ leE nz
    rw [hcoe] at sz
    let w : Raw b c := ⟨(z.val.1,v),by change b.r z.val.1 + c.r v ≤ 4; omega⟩
    have eq : (z : Space b c) ⊔ (a : Space b c) = w := by
      refine le_antisymm (sup_le ?_ ?_) ?_
      · exact in_le.mpr ⟨le_rfl,zv⟩
      · exact in_le.mpr ⟨leP,pv⟩
      suffices ∀ t : Space b c, (z : Space b c) ≤ t → (a : Space b c) ≤ t → (w : Space b c) ≤ t from
        this _ le_sup_left le_sup_right
      intro t zt at'
      induction t using WithTop.recTopCoe with
      | top => exact le_top
      | coe t => exact in_le.mpr ⟨(in_le.mp zt).1,least _ (in_le.mp zt).2 (in_le.mp at').2⟩
    rw [eq]
    refine ⟨lt_of_le_of_ne (eq ▸ sup_le zy.le ay.le) ?_,bv⟩
    intro e
    rw [← e] at sz
    change _ < b.r z.val.1 + c.r v at sz
    omega

lemma viaBase (x y : Raw b c) (xy : (x : Space b c) < y)
    (gap : hgt b c x + 1 < hgt b c y) (ec : x.val.2 = y.val.2) :
    Direction (hgt b c) x y := by
  obtain ⟨pl,el⟩ := in_le.mp xy.le
  have ply : x.val.1 < y.val.1 := lt_of_le_of_ne pl (fun h =>
    xy.ne (congrArg WithTop.some (Subtype.ext (Prod.ext h ec))))
  rw [hcoe,hcoe,ec] at gap
  obtain ⟨p,xp,py,mid⟩ := b.mids _ _ ply (by omega)
  have yb := y.property
  have pr := b.mono py
  let a : Raw b c := ⟨(p,y.val.2),by change b.r p + c.r y.val.2 ≤ 4; omega⟩
  have xa : (x : Space b c) < a := raw_lt_of_le _ _ xp.le el
    (Nat.add_lt_add_of_lt_of_le (b.mono xp) (c.mono.monotone el))
  have ay : (a : Space b c) < y := raw_lt_of_le _ _ py.le le_rfl (Nat.add_lt_add_right pr _)
  refine ⟨a,fun _ => False,xa,ay,id,fun _ _ _ _ _ h => h,fun _ _ _ h => h.elim,?_⟩
  intro z xz zy _ _ sz
  lift z to Raw b c using zy.ne_top
  obtain ⟨u,v⟩ := in_le.mp xz.le
  obtain ⟨w,t⟩ := in_le.mp zy.le
  have ez := le_antisymm t (ec ▸ v : y.val.2 ≤ z.val.2)
  have xzp : x.val.1 < z.val.1 := lt_of_le_of_ne u (fun e =>
    xz.ne (congrArg WithTop.some (Subtype.ext (Prod.ext e (ec.trans ez.symm)))))
  have zyp : z.val.1 < y.val.1 := lt_of_le_of_ne w (fun e =>
    zy.ne (congrArg WithTop.some (Subtype.ext (Prod.ext e ez))))
  rw [hcoe,hcoe,ez] at sz
  obtain ⟨f,zf,pf,fy⟩ := mid _ xzp zyp (by omega)
  have hf := b.mono fy
  let m : Raw b c := ⟨(f,y.val.2),by change b.r f + c.r y.val.2 ≤ 4; omega⟩
  have my : (m : Space b c) < y := raw_lt_of_le _ _ fy.le le_rfl (Nat.add_lt_add_right hf _)
  refine ⟨lt_of_le_of_lt (sup_le ?_ ?_) my,id⟩
  · exact in_le.mpr ⟨zf,t⟩
  · exact in_le.mpr ⟨pf,le_rfl⟩

lemma dirs (b : Base P) (c : Colors E) (x y : Space b c) (xy : x < y)
    (gap : hgt b c x + 1 < hgt b c y) : Direction (hgt b c) x y := by
  lift x to Raw b c using xy.ne_top
  induction y using WithTop.recTopCoe with
  | top =>
    rw [hcoe,htop] at gap
    obtain ⟨p,d,sel⟩ := c.fresh x.val.2 (by omega)
    exact viaSlot x ⊤ xy gap p d sel (fun t e => (WithTop.coe_ne_top e.symm).elim)
  | coe y =>
    rcases (in_le.mp xy.le).2.eq_or_lt with h|h
    · exact viaBase x y xy gap h
    obtain ⟨p,d,sel,py,_⟩ := c.toward _ _ h
    exact viaSlot x y xy gap p d sel (by intro t e; rwa [← WithTop.coe_eq_coe.mp e])

@[instance_reducible] def grading (b : Base P) (c : Colors E) : GradeOrder ℕ (Space b c) where
  grade := hgt b c
  grade_strictMono := hmono b c
  covBy_grade := by
    intro x y xy
    refine ⟨hmono b c xy.1,?_⟩
    intro i xi iy
    obtain ⟨a,_,xa,ay,_⟩ := dirs b c x y xy.1 (by omega)
    exact xy.2 xa ay

variable (b c)
def flipRaw (i : Ix) (x : Raw b c) : Raw b c :=
  ⟨(b.act i x.val.1,c.act i x.val.2),by
    change b.r (b.act i x.val.1) + c.r (c.act i x.val.2) ≤ 4
    rw [b.preserve,c.preserve]
    exact x.property⟩

def turn (i : Ix) : Space b c → Space b c :=
  WithTop.recTopCoe ⊤ (fun x => (flipRaw b c i x : Space b c))

lemma turnInv (i : Ix) : Function.Involutive (turn b c i) := by
  intro x
  induction x using WithTop.recTopCoe with
  | top => rfl
  | coe x =>
    change (flipRaw b c i (flipRaw b c i x) : Space b c) = x
    apply WithTop.coe_eq_coe.mpr
    exact Subtype.ext (Prod.ext (b.inv i x.val.1) (c.inv i x.val.2))

lemma turnLe (i : Ix) : Monotone (turn b c i) := by
  intro x y le
  induction y using WithTop.recTopCoe with
  | top => exact le_top
  | coe y =>
    lift x to Raw b c using (lt_of_le_of_lt le (WithTop.coe_lt_top _)).ne_top
    obtain ⟨u,v⟩ := in_le.mp le
    exact (in_le (x := flipRaw b c i x) (y := flipRaw b c i y)).mpr
      ⟨b.ordered _ _ _ u,c.ordered _ _ _ v⟩

def action (i : Ix) : Space b c ≃o Space b c where
  toEquiv := Function.Involutive.toPerm _ (turnInv b c i)
  map_rel_iff' := by
    intro x y
    change turn b c i x ≤ turn b c i y ↔ x ≤ y
    refine ⟨fun h => ?_,fun h => turnLe b c i h⟩
    have hh := turnLe b c i h
    rwa [turnInv b c i x, turnInv b c i y] at hh

lemma turnComm (i j : Ix) : Function.Commute (action b c i) (action b c j) := by
  intro x
  induction x using WithTop.recTopCoe with
  | top => rfl
  | coe x =>
    change (flipRaw b c i (flipRaw b c j x) : Space b c) =
      (flipRaw b c j (flipRaw b c i x) : Space b c)
    exact WithTop.coe_eq_coe.mpr (Subtype.ext (Prod.ext
      (b.comm i j x.val.1) (c.comm i j x.val.2)))

lemma applyRaw (i : Ix) (x : Raw b c) :
    action b c i x = (flipRaw b c i x : Space b c) := rfl

lemma composeRaw (l : List Ix) (x : Raw b c) :
    ∃ z : Raw b c, l.foldr (fun i y => action b c i y) (x : Space b c) = (z : Space b c) ∧
      z.val = (l.foldr b.act x.val.1,l.foldr c.act x.val.2) := by
  induction l with
  | nil => exact ⟨x,rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨z,e,h⟩ := ih
    refine ⟨flipRaw b c i z,by rw [List.foldr_cons,e,applyRaw],?_⟩
    change (b.act i z.val.1,c.act i z.val.2) = _
    rw [h]; rfl

lemma freeAction (l : List Ix) (nd : l.Nodup) (x : Space b c) :
    l.foldr (fun i y => action b c i y) x = x ↔ ∀ i ∈ l, action b c i x = x := by
  constructor
  · intro h i hi
    induction x using WithTop.recTopCoe with
    | top => rfl
    | coe x =>
      obtain ⟨z,e,f⟩ := composeRaw b c l x
      have g := WithTop.coe_eq_coe.mp (e.symm.trans h)
      subst z
      rw [applyRaw]
      exact WithTop.coe_eq_coe.mpr (Subtype.ext (Prod.ext
        (b.free l nd _ (congrArg Prod.fst f.symm) i hi)
        (c.free l nd _ (congrArg Prod.snd f.symm) i hi)))
  · intro h
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldr_cons, ih (List.nodup_cons.mp nd).2
        (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      exact h i (List.mem_cons_self ..)

lemma rawSupp (x : Raw b c) :
    lattice_involution_support (action b c) x = b.supp x.val.1 ∪ c.supp x.val.2 := by
  ext i
  rw [lattice_involution_support_mem, Finset.mem_union,b.moved,c.moved,applyRaw]
  have eq : (flipRaw b c i x : Space b c) = x ↔
      b.act i x.val.1 = x.val.1 ∧ c.act i x.val.2 = x.val.2 := by
    rw [WithTop.coe_eq_coe, Subtype.ext_iff,Prod.ext_iff]; rfl
  simp only [ne_eq,eq,not_and_or]

lemma emptyCol (x : E) (h : c.r x = 0) : x = ⊥ := by
  by_contra ne
  have p := c.mono (bot_lt_iff_ne_bot.mpr ne)
  rw [c.rb,h] at p
  exact (lt_irrefl _ p)

lemma missingCore (x : Space b c) : lattice_involution_support (action b c) x ≠ core := by
  intro he
  induction x using WithTop.recTopCoe with
  | top =>
    have h : (0 : Ix) ∈ lattice_involution_support (action b c) ⊤ := he.symm ▸ (by decide : (0 : Ix) ∈ core)
    exact (lattice_involution_support_mem _ _ _).mp h (map_top _)
  | coe x =>
    rw [rawSupp] at he
    have sub := c.small core x.val.2 (by decide) (by rw [← he]; exact Finset.subset_union_right)
    rw [if_neg (by decide : (3 : Ix) ∉ core)] at sub
    have zero := emptyCol c x.val.2 (by omega)
    have no : c.supp x.val.2 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      apply (c.moved _ _).mp hi
      apply Eq.trans _ zero.symm
      exact emptyCol c _ ((c.preserve i _).trans (by omega))
    rw [no,Finset.union_empty] at he
    exact b.noall _ he

/-- On a proper coordinate section only the zero slot can be occupied. -/
def fixedRank (J : Finset Ix) : Space b c → ℕ :=
  WithTop.recTopCoe (J.card + 1) (fun x => b.sr J x.val.1 + c.r x.val.2)

lemma cBound {J : Finset Ix} (hj : J ≠ Finset.univ) (x : E) (xe : c.supp x ⊆ J) :
    c.r x ≤ 1 := by
  have := c.small _ _ hj xe
  split at this <;> omega

lemma coordBound (J : Finset Ix) : (J.erase 3).card + (if (3 : Ix) ∈ J then 1 else 0) = J.card := by
  by_cases h : (3 : Ix) ∈ J
  · rw [if_pos h,Finset.card_erase_add_one h]
  · rw [if_neg h,Finset.erase_eq_of_notMem h,Nat.add_zero]

variable {b c}
lemma fcoe (J : Finset Ix) (x : Raw b c) :
    fixedRank b c J x = b.sr J x.val.1 + c.r x.val.2 := rfl

lemma fixTop {J : Finset Ix} (hj : J ≠ Finset.univ) (x : Raw b c)
    (sub : lattice_involution_support (action b c) x ⊆ J) :
    fixedRank b c J x < fixedRank b c J ⊤ ∧
    (fixedRank b c J x + 1 < fixedRank b c J ⊤ →
      ∃ z, lattice_involution_support (action b c) z ⊆ J ∧ (x : Space b c) < z ∧ z < ⊤) := by
  rw [rawSupp,Finset.union_subset_iff] at sub
  obtain ⟨p,e⟩ := sub
  have bnd := b.sbound J _ p
  have sb := c.small _ _ hj e
  have sum := coordBound J
  change b.sr J x.val.1 + c.r x.val.2 < J.card + 1 ∧
    (b.sr J x.val.1 + c.r x.val.2 + 1 < J.card + 1 → _)
  refine ⟨by omega,?_⟩
  intro gap
  by_cases h : b.sr J x.val.1 < (J.erase 3).card
  · obtain ⟨u,su,xu⟩ := b.sext _ _ p h
    have bound := b.bound u
    have ec := cBound c hj _ e
    let z : Raw b c := ⟨(u,x.val.2),by change b.r u + c.r x.val.2 ≤ 4; omega⟩
    refine ⟨z,?_,raw_lt_of_le _ _ xu.le le_rfl (Nat.add_lt_add_right (b.mono xu) _),WithTop.coe_lt_top _⟩
    rw [rawSupp]
    exact Finset.union_subset su e
  have ax : (3 : Ix) ∈ J := by
    by_contra a
    rw [if_neg a] at sum
    omega
  rw [if_pos ax] at sum
  obtain ⟨u,ru,su⟩ := c.axis
  have eq := emptyCol c x.val.2 (by omega)
  have le : x.val.2 ≤ u := by rw [eq]; exact bot_le
  have bound := b.bound x.val.1
  let z : Raw b c := ⟨(x.val.1,u),by change b.r x.val.1 + c.r u ≤ 4; omega⟩
  refine ⟨z,?_,raw_lt_of_le _ _ le_rfl le ?_,WithTop.coe_lt_top _⟩
  · rw [rawSupp]
    exact Finset.union_subset p (show c.supp u ⊆ J by rwa [su,Finset.singleton_subset_iff])
  · change b.r x.val.1 + c.r x.val.2 < b.r x.val.1 + c.r u; omega

lemma fixBelow {J : Finset Ix} (hj : J ≠ Finset.univ) (x y : Raw b c)
    (sx : lattice_involution_support (action b c) x ⊆ J)
    (sy : lattice_involution_support (action b c) y ⊆ J)
    (xy : (x : Space b c) < y) :
    fixedRank b c J x < fixedRank b c J y ∧
    (fixedRank b c J x + 1 < fixedRank b c J y →
      ∃ z, lattice_involution_support (action b c) z ⊆ J ∧ (x : Space b c) < z ∧ z < y) := by
  rw [rawSupp,Finset.union_subset_iff] at sx sy
  rw [fcoe,fcoe]
  have ec := cBound c hj _ sy.2
  obtain ⟨p,e⟩ := in_le.mp xy.le
  have el := c.mono.monotone e
  rcases p.eq_or_lt with eq|lt
  · have t : x.val.2 < y.val.2 := lt_of_le_of_ne e fun h =>
      xy.ne (congrArg WithTop.some (Subtype.ext (Prod.ext eq h)))
    have v := c.mono t
    rw [eq]
    exact ⟨by omega,fun h => by omega⟩
  obtain ⟨sl,mid⟩ := b.sinc J _ _ sx.1 sy.1 lt
  refine ⟨by omega,?_⟩
  intro gap
  rcases e.eq_or_lt with eq|lt'
  · rw [eq] at gap
    obtain ⟨u,su,xu,uy⟩ := mid (by omega)
    have bound := b.bound u
    let z : Raw b c := ⟨(u,y.val.2),by change b.r u + c.r y.val.2 ≤ 4; omega⟩
    refine ⟨z,?_,raw_lt_of_le _ _ xu.le e (Nat.add_lt_add_of_lt_of_le (b.mono xu) el),
      raw_lt_of_le _ _ uy.le le_rfl (Nat.add_lt_add_right (b.mono uy) _)⟩
    rw [rawSupp]
    exact Finset.union_subset su sy.2
  · have bound := b.bound x.val.1
    let z : Raw b c := ⟨(x.val.1,y.val.2),by change b.r x.val.1 + c.r y.val.2 ≤ 4; omega⟩
    refine ⟨z,?_,raw_lt_of_le _ _ le_rfl e (Nat.add_lt_add_of_le_of_lt le_rfl (c.mono lt')),
      raw_lt_of_le _ _ lt.le le_rfl (Nat.add_lt_add_right (b.mono lt) _)⟩
    rw [rawSupp]
    exact Finset.union_subset sx.1 sy.2

lemma unc (b : Base P) (c : Colors E) : is_unconditional_lattice (action b c) := by
  refine ⟨turnInv b c,turnComm b c,freeAction b c,?_⟩
  intro J
  by_cases h : J = Finset.univ
  · subst J
    refine ⟨hgt b c,?_,?_,?_⟩
    · change b.r ⊥ + c.r ⊥ = 0
      rw [b.rb,c.rb]
    · rw [htop,Finset.card_univ,Fintype.card_fin]
    · intro x y _ _ xy
      refine ⟨hmono b c xy,?_⟩
      intro gap
      obtain ⟨a,_,xa,ay,_⟩ := dirs b c x y xy gap
      exact ⟨a, Finset.subset_univ _,xa,ay⟩
  refine ⟨fixedRank b c J,?_,rfl,?_⟩
  · change b.sr J ⊥ + c.r ⊥ = 0
    rw [b.sb,c.rb]
  intro x y sx sy xy
  lift x to Raw b c using xy.ne_top
  induction y using WithTop.recTopCoe with
  | top => exact fixTop h x sx
  | coe y => exact fixBelow h x y sx sy xy

end
end SupportExtension

theorem not_unconditional_cm_all_nonempty_supports :
    ¬ (∀ (d : ℕ), 1 ≤ d → ∀ (L : Type) [Fintype L] [Lattice L] [BoundedOrder L]
      [GradeOrder ℕ L] (s : Fin d → L ≃o L), is_unconditional_lattice s →
      ∀ (K : Type) [Field K] (o : L ↪ ℕ), interval_order_cohen_macaulay K o →
        ∀ J : Finset (Fin d), J.Nonempty → ∃ x : L, lattice_involution_support s x = J) := by
  classical
  intro all
  let b := SupportExtension.model
  let c := SupportExtension.colors
  let L := SupportExtension.Space b c
  letI : GradeOrder ℕ L := SupportExtension.grading b c
  let o : L ↪ ℕ := (Fintype.equivFin L).toEmbedding.trans Fin.valEmbedding
  have cm : interval_order_cohen_macaulay ℚ o :=
    interval_order_cm_of_deletion_directions (SupportExtension.hgt b c)
      (SupportExtension.hmono b c) (fun _ => rfl) (SupportExtension.dirs b c) ℚ o
  obtain ⟨x,hx⟩ := all 4 (by decide) L (SupportExtension.action b c)
    (SupportExtension.unc b c) ℚ o cm SupportExtension.core ⟨0,by decide⟩
  exact SupportExtension.missingCore b c x hx
