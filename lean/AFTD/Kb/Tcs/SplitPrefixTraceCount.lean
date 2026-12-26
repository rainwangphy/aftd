import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# split_prefix_trace_count

Topic: combinatorics   Node: a5f6dd57401b

Provenance: helper lemma. OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. Experiments 79391, 79403, 79424, 79432, 79434 and 79440 explored the local trace constraints. The argument replaces these searches by the chain bound and a single square.

Let R be a finite subset of a linearly ordered type with m ≥ 3 elements. Suppose two families I,W of subsets satisfy SplitPrefix.Valid, meaning the interval and balanced trace exclusions on ordered quadruples and the mixed exclusions on five and six points. Twice the sum of their sizes, plus 4 for m=3, 2 for m=4 or 5 and 0 otherwise, is at most 3m²+m+6.
-/

namespace SplitPrefix
open Finset SplitPuncture
variable {α : Type} [LinearOrder α] {U I W : Finset (Finset α)} {R : Finset α}
  {a b c d : α}

def bit (A : Finset α) (i : α) := decide (i ∈ A)
@[simp] lemma bit_true (A : Finset α) (i : α) : bit A i = true ↔ i ∈ A := by simp [bit]
@[simp] lemma bit_false (A : Finset α) (i : α) : bit A i = false ↔ i ∉ A := by simp [bit]

/-- The only allowed companion of a nested balanced trace, among traces
which change at the first and last gaps, is the identical trace. -/
def rule (a b c d e f g h : Bool) :=
  a ≠ b → c ≠ d → a = d → e ≠ f → g ≠ h → a = e ∧ e = h

def clean (R : Finset α) (W : Finset (Finset α)) :=
  ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R, a < b → b < c → c < d →
    ∀ A ∈ W, ∀ B ∈ W, rule (bit A a) (bit A b) (bit A c) (bit A d)
      (bit B a) (bit B b) (bit B c) (bit B d)

def legal (u v w i j k : Bool) :=
  (v ≠ w → j ≠ k → u = v → i = j ∧ v = j) ∧
  (v ≠ w → j ≠ k → i = j → u = v ∧ v = j)

/-- The condition left after taking the derivative at the first position. -/
def rows (R : Finset α) (D : Finset (Finset α)) :=
  ∀ i ∈ R, ∀ j ∈ R, ∀ k ∈ R, i < j → j < k →
  ∀ A ∈ D, ∀ B ∈ D, legal (bit A i) (bit A j) (bit A k) (bit B i) (bit B j) (bit B k)

lemma free_bit {A : Finset α} (h : A ∈ face W a) (e : Bool) :
    ∃ B ∈ W, bit B a = e ∧ ∀ i, i ≠ a → bit B i = bit A i := by
  obtain ⟨u,v,w⟩ := mem_face.mp h
  cases e
  · exact ⟨A,u,by simp [v],fun _ _ => rfl⟩
  · exact ⟨insert a A,w,by simp,fun i hi => by simp [bit,hi]⟩

lemma rows_face (hc : clean R W) (ha : a ∈ R) (lo : ∀ i ∈ R, a ≤ i) :
    rows (R.erase a) (face W a) := by
  intro i hi j hj k hk ij jk A hA B hB
  obtain ⟨ia,iu⟩ := mem_erase.mp hi
  obtain ⟨ja,ju⟩ := mem_erase.mp hj
  obtain ⟨ka,ku⟩ := mem_erase.mp hk
  obtain ⟨C,hC,h₀,h₁⟩ := free_bit hA (!bit A i)
  obtain ⟨E,hE,h₂,h₃⟩ := free_bit hB (!bit B i)
  have p := hc a ha i iu j ju k ku (lt_of_le_of_ne (lo i iu) ia.symm) ij jk C hC E hE
  have q := hc a ha i iu j ju k ku (lt_of_le_of_ne (lo i iu) ia.symm) ij jk E hE C hC
  rw [h₀,h₂,h₁ i ia,h₁ j ja,h₁ k ka,h₃ i ia,h₃ j ja,h₃ k ka] at p q
  unfold rule at p q
  unfold legal
  grind

set_option synthInstance.maxSize 2048 in
lemma tails_aux {A B : Finset α} {i j : α} (hs : rows R U)
    (hb : b ∈ R) (hc : c ∈ R) (hi : i ∈ R) (hj : j ∈ R)
    (bc : b < c) (ci : c < i) (ij : i < j) (ha : A ∈ U) (hd : B ∈ U)
    (ai : bit A i ≠ bit A j) (bi : bit B i ≠ bit B j) :
    bit A i = bit B i ∧ bit A b = bit B b ∧ bit A c = bit B c := by
  have p := hs b hb i hi j hj (bc.trans ci) ij A ha B hd
  have q := hs c hc i hi j hj ci ij A ha B hd
  have r := hs b hb c hc i hi bc ci A ha B hd
  have t : ∀ (a b c d e f g h : Bool), c ≠ d → g ≠ h → legal a c d e g h →
      legal b c d f g h → legal a b c e f g → c = g ∧ a = e ∧ b = f := by
    unfold legal
    decide +kernel
  exact t _ _ _ _ _ _ _ _ ai bi p q r

structure Head (R : Finset α) (b c : α) (T : Finset α) : Prop where
  sub : T ⊆ R
  hb : b ∈ R
  hc : c ∈ R
  bc : b < c
  low : ∀ i ∈ T, c < i
  cover : ∀ i ∈ R, i = b ∨ i = c ∨ i ∈ T
  pos : T.Nonempty

variable {T : Finset α}

lemma tails {A B : Finset α} {i j : α} (hs : rows R U) (h : Head R b c T)
    (hi : i ∈ T) (hj : j ∈ T) (ha : A ∈ U) (hd : B ∈ U)
    (ai : bit A i ≠ bit A j) (bi : bit B i ≠ bit B j) :
    bit A i = bit B i ∧ bit A b = bit B b ∧ bit A c = bit B c := by
  rcases lt_trichotomy i j with l|l|l
  · exact tails_aux hs h.hb h.hc (h.sub hi) (h.sub hj) h.bc (h.low i hi) l ha hd ai bi
  · exact False.elim (ai (congrArg _ l))
  · have z := tails_aux hs h.hb h.hc (h.sub hj) (h.sub hi) h.bc (h.low j hj) l ha hd ai.symm bi.symm
    have zt : ∀ i j k : Bool, i ≠ k → j ≠ k → i = j := by decide
    exact ⟨zt _ _ _ ai (by rw [z.1]; exact bi),z.2⟩

def flat (T A : Finset α) := ∀ i ∈ T, ∀ j ∈ T, bit A i = bit A j

lemma separated {A : Finset α} (h : ¬flat T A) :
    ∃ i ∈ T, ∃ j ∈ T, bit A i ≠ bit A j := by
  unfold flat at h
  push Not at h
  exact h

lemma row_size {A : Finset α} (h : ¬flat T A) :
    (A ∩ T).card ∈ Ico 1 T.card := by
  obtain ⟨i,hi,j,hj,e⟩ := separated h
  have u (x y : α) (xt : x ∈ T) (yt : y ∈ T) (xa : x ∈ A) (ya : y ∉ A) :
      (A ∩ T).card ∈ Ico 1 T.card := by
    exact mem_Ico.mpr ⟨card_pos.mpr ⟨x,mem_inter.mpr ⟨xa,xt⟩⟩,
      card_lt_card ⟨inter_subset_right,fun g => ya (mem_inter.mp (g yt)).1⟩⟩
  by_cases a : i ∈ A
  · exact u i j hi hj a (by intro b; simp [bit,a,b] at e)
  · exact u j i hj hi (by by_contra b; simp [bit,a,b] at e) a

open scoped Classical
lemma row_inj (hs : rows R U) (sub : ∀ A ∈ U, A ⊆ R) (h : Head R b c T) :
    Set.InjOn (fun A => (A ∩ T).card) ↑(U.filter (fun A => ¬flat T A)) := by
  intro A ha B hb e
  obtain ⟨ha,fa⟩ := mem_filter.mp ha
  obtain ⟨hb,_⟩ := mem_filter.mp hb
  have cmp : A ∩ T ⊆ B ∩ T ∨ B ∩ T ⊆ A ∩ T := by
    by_contra! z
    obtain ⟨i,hi,xi⟩ := not_subset.mp z.1
    obtain ⟨j,hj,xj⟩ := not_subset.mp z.2
    obtain ⟨ai,it⟩ := mem_inter.mp hi
    obtain ⟨bj,jt⟩ := mem_inter.mp hj
    have bi : i ∉ B := fun w => xi (mem_inter.mpr ⟨w,it⟩)
    have aj : j ∉ A := fun w => xj (mem_inter.mpr ⟨w,jt⟩)
    have p := tails hs h it jt ha hb (by simp [bit,ai,aj]) (by simp [bit,bi,bj])
    simp [bit,ai,bi] at p
  have he : A ∩ T = B ∩ T := cmp.elim
    (fun f => eq_of_subset_of_card_le f (le_of_eq e.symm))
    (fun f => (eq_of_subset_of_card_le f (le_of_eq e)).symm)
  have eq (x) (hx : x ∈ T) : bit A x = bit B x := by
    have hh := Finset.ext_iff.mp he x
    simp [hx] at hh
    simp [bit,hh]
  obtain ⟨i,hi,j,hj,diff⟩ := separated fa
  have p := tails hs h hi hj ha hb diff (by rw [←eq i hi,←eq j hj]; exact diff)
  ext x
  by_cases hx : x ∈ R
  · rw [←bit_true,←bit_true]
    rcases h.cover x hx with rfl|rfl|u
    · rw [p.2.1]
    · rw [p.2.2]
    · rw [eq x u]
  · exact iff_of_false (fun a => hx (sub A ha a)) (fun b => hx (sub B hb b))

end SplitPrefix

namespace SplitPrefix
open Finset SplitPuncture
open scoped Classical

variable {α : Type} [LinearOrder α] {R T : Finset α} {D W : Finset (Finset α)}
  {a b c : α}

abbrev Mark := Bool × Bool × Bool

def mark (b c t : α) (A : Finset α) : Mark := (bit A b, bit A c, bit A t)

def plain : Finset Mark :=
  univ.filter fun z => z.1 = z.2.1 → z.2.1 = z.2.2

def possible (z : Mark) : Finset Mark :=
  univ.filter fun w => decide (w.2.1 = w.2.2 ∨ (w.1 = w.2.1 ∧ z.2.1 = w.2.1))

lemma sizes : plain.card = 6 ∧ ∀ z, (possible z).card = 5 := by decide

lemma control (hs : rows R D) (h : Head R b c T) {t : α} (ht : t ∈ T)
    (E : Finset (Finset α)) (he : E ⊆ D) :
    (E.image (mark b c t)).card ≤ 5 ∨ E.image (mark b c t) ⊆ plain := by
  by_cases u : E.image (mark b c t) ⊆ plain
  · exact Or.inr u
  obtain ⟨z,hz,ne⟩ := not_subset.mp u
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hz
  simp [plain,mark] at ne
  left
  rw [← sizes.2 (mark b c t A)]
  apply card_le_card
  intro w hw
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hw
  have p := hs b h.hb c h.hc t (h.sub ht) h.bc (h.low t ht) A (he ha) B (he hb)
  simp only [possible,mark]
  unfold legal at p
  grind

lemma mark_inj (sub : ∀ A ∈ D, A ⊆ R) (h : Head R b c T) {t : α} (ht : t ∈ T) :
    Set.InjOn (mark b c t) ↑(D.filter (flat T)) := by
  intro A ha B hb e
  obtain ⟨ha,fa⟩ := mem_filter.mp ha
  obtain ⟨hb,fb⟩ := mem_filter.mp hb
  simp [mark] at e
  ext x
  by_cases hx : x ∈ R
  · rw [←bit_true,←bit_true]
    rcases h.cover x hx with rfl|rfl|u
    · rw [e.1]
    · rw [e.2.1]
    · rw [fa x u t ht,fb x u t ht,e.2.2]
  · exact iff_of_false (fun a => hx (sub A ha a)) (fun b => hx (sub B hb b))

lemma estimate (hs : rows R D) (sub : ∀ A ∈ D, A ⊆ R) (h : Head R b c T) :
    D.card ≤ T.card + 5 ∧ (D.card = T.card + 5 →
      ∀ t ∈ T, (D.filter (flat T)).image (mark b c t) = plain) := by
  obtain ⟨k,hk⟩ := h.pos
  have pos := card_pos.mpr h.pos
  have q : (D.filter (fun A => ¬flat T A)).card ≤ T.card - 1 := by
    rw [←Nat.card_Ico]
    apply card_le_card_of_injOn (fun A => (A ∩ T).card)
    · intro A ha
      exact row_size (mem_filter.mp ha).2
    · exact row_inj hs sub h
  have p := card_filter_add_card_filter_not (s := D) (flat T)
  constructor
  · have z := card_image_of_injOn (mark_inj sub h hk)
    rcases control hs h hk _ (filter_subset (flat T) D) with r|r
    · omega
    · have := card_le_card r
      have := sizes.1
      omega
  intro hd t ht
  have z := card_image_of_injOn (mark_inj sub h ht)
  rcases control hs h ht _ (filter_subset (flat T) D) with r|r
  · omega
  · exact eq_of_subset_of_card_le r (by rw [sizes.1]; omega)

end SplitPrefix

namespace SplitPrefix
open Finset SplitPuncture
variable {α : Type} [LinearOrder α]

def reads (F : Finset (Finset α)) (L : List α) (P : List Bool) : Prop :=
  ∃ A ∈ F, L.map (bit A) = P

def solid (R : Finset α) (I : Finset (Finset α)) :=
  ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R, a < b → b < c → c < d →
    ∀ A ∈ I, a ∈ A → d ∈ A → (b ∈ A ↔ c ∈ A)

structure Valid (R : Finset α) (I W : Finset (Finset α)) : Prop where
  si : ∀ A ∈ I, A ⊆ R
  sw : ∀ A ∈ W, A ⊆ R
  holes : solid R I
  pairs : clean R W
  five : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R, ∀ e ∈ R,
    a < b → b < c → c < d → d < e →
    reads I [a,b,c,d,e] [false,true,true,true,false] → ∀ v : Bool,
    reads W [a,b,c,d,e] [v,!v,v,!v,!v] →
    reads W [a,b,c,d,e] [!v,v,!v,v,!v] →
    reads W [a,b,c,d,e] [!v,!v,v,!v,v] → False
  six : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R, ∀ e ∈ R, ∀ f ∈ R,
    a < b → b < c → c < d → d < e → e < f →
    reads I [a,b,c,d,e,f] [false,true,true,true,false,false] →
    reads I [a,b,c,d,e,f] [false,false,true,true,true,false] → ∀ v : Bool,
    reads W [a,b,c,d,e,f] [v,v,!v,!v,v,!v] →
    reads W [a,b,c,d,e,f] [!v,v,!v,!v,v,v] → False

def starts (R : Finset α) (F : Finset (Finset α)) :=
  ∀ i ∈ R, (R.filter (fun j => j ≤ i)) ∈ F ∧ (R.filter (fun j => i ≤ j)) ∈ F

end SplitPrefix

namespace SplitPrefix
open Finset SplitPuncture

variable {α : Type} [LinearOrder α] {R : Finset α} {I : Finset (Finset α)} {a : α}

lemma solid_rev (hs : solid R I) : @solid (OrderDual α) _ R I := by
  intro i hi j hj k hk l hl ij jk kl A hA ia la
  exact (hs l hl k hk j hj i hi kl jk ij A hA la ia).symm

/-- A deletion base with at least two labels has no gap before its last one. -/
lemma interval_prefix (hs : solid R I) (si : ∀ A ∈ I, A ⊆ R)
    (ha : a ∈ R) (lo : ∀ i ∈ R, a ≤ i) {B : Finset α} (hb : B ∈ face I a)
    (sz : 1 < B.card) :
    ∃ k ∈ R.erase a, (R.erase a).filter (fun i => i ≤ k) = B := by
  obtain ⟨hB,ab,hA⟩ := mem_face.mp hb
  have pos : B.Nonempty := card_pos.mp (by omega)
  let k := B.max' pos
  have kb : k ∈ B := max'_mem _ _
  have below (i : α) (hi : i ∈ B) : i ≤ k := le_max' _ _ hi
  have ne (i : α) (hi : i ∈ B) : i ≠ a := by rintro rfl; contradiction
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp sz
  have aux : ∃ j ∈ B, j < k := by
    by_cases h : u = k
    · exact ⟨v,hv,lt_of_le_of_ne (below _ hv) (h ▸ uv.symm)⟩
    · exact ⟨u,hu,lt_of_le_of_ne (below _ hu) h⟩
  obtain ⟨j,hj,jk⟩ := aux
  have jr := si B hB hj
  have kr := si B hB kb
  have aj := lt_of_le_of_ne (lo j jr) (ne j hj).symm
  refine ⟨k,mem_erase.mpr ⟨ne _ kb,kr⟩,?_⟩
  ext i
  constructor
  · intro h
    obtain ⟨ir,ik⟩ := mem_filter.mp h
    obtain ⟨ia,ir⟩ := mem_erase.mp ir
    have ai := lt_of_le_of_ne (lo i ir) ia.symm
    rcases ik.eq_or_lt with eq|lt
    · exact eq.symm ▸ kb
    have inside : i ∈ insert a B := by
      rcases lt_trichotomy i j with ij|ij|ij
      · exact (hs a ha i ir j jr k kr ai ij jk _ hA (mem_insert_self _ _)
          (mem_insert_of_mem kb)).mpr (mem_insert_of_mem hj)
      · exact mem_insert_of_mem (ij.symm ▸ hj)
      · exact (hs a ha j jr i ir k kr aj ij lt _ hA (mem_insert_self _ _)
          (mem_insert_of_mem kb)).mp (mem_insert_of_mem hj)
    exact (mem_insert.mp inside).resolve_left ia
  · intro h
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne _ h,si B hB h⟩,below i h⟩

lemma interval_end (hs : solid R I) (si : ∀ A ∈ I, A ⊆ R)
    (ha : a ∈ R) (lo : ∀ i ∈ R, a ≤ i) (size : 3 ≤ R.card) :
    (face I a).card ≤ 2*R.card-2 ∧
    ((face I a).card = 2*R.card-2 →
      ∀ k ∈ R, a < k → ((R.erase a).filter (fun i => i ≤ k)) ∈ I) := by
  let T := R.erase a
  have tsize : T.card = R.card - 1 := card_erase_of_mem ha
  have tp : T.Nonempty := card_pos.mp (by omega)
  let m := T.min' tp
  have mt : m ∈ T := min'_mem _ _
  let P := T.image fun k => T.filter (fun i => i ≤ k)
  let Q := (T.erase m).image fun i => ({i} : Finset α)
  let L := insert ∅ (P ∪ Q)
  have sub : face I a ⊆ L := by
    intro B hB
    apply mem_insert.mpr
    by_cases e : B = ∅
    · exact Or.inl e
    right
    apply mem_union.mpr
    by_cases z : 1 < B.card
    · exact Or.inl (mem_image.mpr (interval_prefix hs si ha lo hB z))
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
    obtain ⟨hI,ai,_⟩ := mem_face.mp hB
    have it : i ∈ T := mem_erase.mpr
      ⟨by rintro rfl; exact ai (mem_singleton_self _),si _ hI (mem_singleton_self _)⟩
    by_cases eq : i = m
    · left
      refine mem_image.mpr ⟨i,it,?_⟩
      ext j
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨jt,ji⟩
        have mj : m ≤ j := min'_le T j jt
        exact le_antisymm ji (eq.symm ▸ mj)
      · rintro rfl
        exact ⟨it,le_rfl⟩
    · exact Or.inr (mem_image.mpr ⟨i,mem_erase.mpr ⟨eq,it⟩,rfl⟩)
  have bound : L.card ≤ 2*R.card-2 := by
    have p : P.card ≤ T.card := card_image_le
    have q : Q.card ≤ (T.erase m).card := card_image_le
    have r : L.card ≤ (P ∪ Q).card + 1 := card_insert_le _ _
    have s := card_union_le P Q
    rw [card_erase_of_mem mt] at q
    omega
  refine ⟨(card_le_card sub).trans bound,?_⟩
  intro h k hk ak
  have eq := eq_of_subset_of_card_le sub (bound.trans h.ge)
  have tk : k ∈ T := mem_erase.mpr ⟨ak.ne',hk⟩
  have mem : T.filter (fun i => i ≤ k) ∈ face I a := by
    rw [eq]
    exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_image.mpr ⟨k,tk,rfl⟩))))
  exact (mem_face.mp mem).1

end SplitPrefix

namespace SplitPrefix
open Finset SplitPuncture
open scoped Classical
variable {α : Type} [LinearOrder α] {R T : Finset α} {I W : Finset (Finset α)}
  {a b c : α}

lemma clean_rev (hs : clean R W) : @clean (OrderDual α) _ R W := by
  intro i hi j hj k hk l hl ij jk kl A hA B hB
  have p := hs l hl k hk j hj i hi kl jk ij A hA B hB
  intro u v w s t
  have g := p v.symm u.symm w.symm t.symm s.symm
  exact ⟨w.trans (g.1.trans g.2),g.2.symm⟩

lemma clean_del (h : clean R W) (x : α) : clean (R.erase x) (del W x) := by
  intro i hi j hj k hk l hl ij jk kl A hA B hB
  obtain ⟨A,pa,rfl⟩ := mem_image.mp hA
  obtain ⟨B,pb,rfl⟩ := mem_image.mp hB
  obtain ⟨ix,ir⟩ := mem_erase.mp hi
  obtain ⟨jx,jr⟩ := mem_erase.mp hj
  obtain ⟨kx,kr⟩ := mem_erase.mp hk
  obtain ⟨lx,lr⟩ := mem_erase.mp hl
  simpa [bit,ix,jx,kx,lx] using h i ir j jr k kr l lr ij jk kl A pa B pb

lemma sub_del (s : ∀ A ∈ W, A ⊆ R) (x : α) : ∀ A ∈ del W x, A ⊆ R.erase x := by
  intro A hA
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hA
  exact erase_subset_erase _ (s _ hb)

lemma bits_del {L : List α} {P : List Bool} {x : α} (hx : x ∉ L) (h : reads (del W x) L P) :
    reads W L P := by
  obtain ⟨A,hA,he⟩ := h
  obtain ⟨A,pa,rfl⟩ := mem_image.mp hA
  refine ⟨A,pa,Eq.trans ?_ he⟩
  apply List.map_congr_left
  intro i hi
  have : i ≠ x := by rintro rfl; contradiction
  simp [bit,this]

lemma valid_del (h : Valid R I W) (x : α) : Valid (R.erase x) (del I x) (del W x) := by
  refine ⟨sub_del h.si _,sub_del h.sw _,?_,clean_del h.pairs x,?_,?_⟩
  · intro i hi j hj k hk l hl ij jk kl A hA
    obtain ⟨A,pa,rfl⟩ := mem_image.mp hA
    obtain ⟨ix,ir⟩ := mem_erase.mp hi
    obtain ⟨jx,jr⟩ := mem_erase.mp hj
    obtain ⟨kx,kr⟩ := mem_erase.mp hk
    obtain ⟨lx,lr⟩ := mem_erase.mp hl
    simpa [ix,jx,kx,lx] using h.holes i ir j jr k kr l lr ij jk kl A pa
  · intro a ha b hb c hc d hd e he ab bc cd de t v u w z
    have hx : x ∉ [a,b,c,d,e] := by
      simp only [mem_erase] at ha hb hc hd he
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      grind
    exact h.five a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
      d (mem_of_mem_erase hd) e (mem_of_mem_erase he) ab bc cd de
      (bits_del hx t) v (bits_del hx u) (bits_del hx w) (bits_del hx z)
  · intro a ha b hb c hc d hd e he f hf ab bc cd de ef t u v w z
    have hx : x ∉ [a,b,c,d,e,f] := by
      simp only [mem_erase] at ha hb hc hd he hf
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      grind
    exact h.six a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
      d (mem_of_mem_erase hd) e (mem_of_mem_erase he) f (mem_of_mem_erase hf) ab bc cd de ef
      (bits_del hx t) (bits_del hx u) v (bits_del hx w) (bits_del hx z)

structure FirstThree (R : Finset α) (a b c : α) : Prop where
  ha : a ∈ R
  hb : b ∈ R
  hc : c ∈ R
  ab : a < b
  bc : b < c
  other : ∀ x ∈ R, x ≠ a → x ≠ b → x ≠ c → c < x

lemma first_three (h : 3 ≤ R.card) : ∃ a b c, FirstThree R a b c := by
  let a := R.min' (card_pos.mp (by omega))
  have ar : a ∈ R := min'_mem _ _
  have u := card_erase_add_one ar
  let b := (R.erase a).min' (card_pos.mp (by omega))
  have br : b ∈ R.erase a := min'_mem _ _
  have v := card_erase_add_one br
  let c := ((R.erase a).erase b).min' (card_pos.mp (by omega))
  have cr : c ∈ (R.erase a).erase b := min'_mem _ _
  refine ⟨a,b,c,ar,mem_of_mem_erase br,mem_of_mem_erase (mem_of_mem_erase cr),
    lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase br)) (mem_erase.mp br).1.symm,
    lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase cr)) (mem_erase.mp cr).1.symm,?_⟩
  intro x hx xa xb xc
  exact lt_of_le_of_ne (min'_le _ _ (mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xa,hx⟩⟩)) xc.symm

lemma FirstThree.lo (h : FirstThree R a b c) (x) (hx : x ∈ R) : a ≤ x := by
  by_cases xa : x = a
  · exact le_of_eq xa.symm
  by_cases xb : x = b
  · exact xb.symm ▸ h.ab.le
  by_cases xc : x = c
  · exact xc.symm ▸ (h.ab.trans h.bc).le
  exact (h.ab.trans (h.bc.trans (h.other x hx xa xb xc))).le

def corner (R : Finset α) (W : Finset (Finset α)) (a b c : α) :=
  ∀ v : Bool, ∃ A ∈ W, bit A a = v ∧ bit A b = (!v) ∧ bit A c = v ∧
    ∀ i ∈ R, c < i → bit A i = (!v)

lemma face_estimate (hs : clean R W) (sw : ∀ A ∈ W, A ⊆ R) (hh : FirstThree R a b c)
    (sz : 4 ≤ R.card) :
    (face W a).card ≤ R.card+2 ∧ ((face W a).card = R.card+2 → corner R W a b c) := by
  let T := ((R.erase a).erase b).erase c
  have br : b ∈ R.erase a := mem_erase.mpr ⟨hh.ab.ne',hh.hb⟩
  have cr : c ∈ (R.erase a).erase b :=
    mem_erase.mpr ⟨hh.bc.ne',mem_erase.mpr ⟨(hh.ab.trans hh.bc).ne',hh.hc⟩⟩
  have tc : T.card + 3 = R.card := by
    unfold T
    have h₁ := card_erase_add_one cr
    have h₂ := card_erase_add_one br
    have h₃ := card_erase_add_one hh.ha
    omega
  have ht : Head (R.erase a) b c T := by
    refine ⟨(erase_subset _ _).trans (erase_subset _ _),br,mem_of_mem_erase cr,hh.bc,?_,?_,
      card_pos.mp (by omega)⟩
    · intro i hi
      simp only [T,mem_erase] at hi
      exact hh.other i hi.2.2.2 hi.2.2.1 hi.2.1 hi.1
    · intro i hi
      simp only [T,mem_erase] at hi ⊢
      tauto
  have sub (A) (hA : A ∈ face W a) : A ⊆ R.erase a := by
    intro i hi
    exact mem_erase.mpr ⟨by rintro rfl; exact (mem_face.mp hA).2.1 hi,
      sw A (mem_face.mp hA).1 hi⟩
  obtain ⟨ub,eq⟩ := estimate (rows_face hs hh.ha hh.lo) sub ht
  refine ⟨by omega,?_⟩
  intro e v
  obtain ⟨t,tm⟩ := ht.pos
  have p : ((!v),v,(!v)) ∈ (Finset.filter (flat T) (face W a)).image (mark b c t) := by
    rw [eq (by omega) t tm]
    cases v <;> decide
  obtain ⟨A,hA,f⟩ := mem_image.mp p
  obtain ⟨hA,fl⟩ := mem_filter.mp hA
  simp only [mark,Prod.mk.injEq] at f
  obtain ⟨B,hB,g,z⟩ := free_bit hA v
  refine ⟨B,hB,g,(z _ hh.ab.ne').trans f.1,(z _ (hh.ab.trans hh.bc).ne').trans f.2.1,?_⟩
  intro i hi ci
  have it : i ∈ T := mem_erase.mpr ⟨ci.ne',mem_erase.mpr ⟨(hh.bc.trans ci).ne',
    mem_erase.mpr ⟨(hh.ab.trans (hh.bc.trans ci)).ne',hi⟩⟩⟩
  exact (z _ (hh.ab.trans (hh.bc.trans ci)).ne').trans ((fl i it t tm).trans f.2.2)

end SplitPrefix

namespace SplitPrefix
open Finset SplitPuncture
variable {α : Type} [LinearOrder α] {R : Finset α} {I W : Finset (Finset α)}
  {a b c d e f : α} {A : Finset α}

def square (W : Finset (Finset α)) (a f : α) (A : Finset α) :=
  ∀ v w : Bool, ∃ B ∈ W, bit B a = v ∧ bit B f = w ∧
    ∀ i, i ≠ a → i ≠ f → bit B i = bit A i

lemma square_rev (h : square W a f A) : square W f a A := by
  intro v w
  obtain ⟨B,hB,p,q,t⟩ := h w v
  exact ⟨B,hB,q,p,fun i u z => t i z u⟩

lemma full_square (hs : clean R W) (sw : ∀ B ∈ W, B ⊆ R) (l : FirstThree R a b c)
    (hf : f ∈ R) (cf : c < f) (sz : 5 ≤ R.card) (h : (face W a).card = R.card+2) :
    ∃ B, square W a f B := by
  have af := l.ab.trans (l.bc.trans cf)
  have s : FirstThree (R.erase f) a b c := by
    exact ⟨mem_erase.mpr ⟨af.ne,l.ha⟩,mem_erase.mpr ⟨(l.bc.trans cf).ne,l.hb⟩,
      mem_erase.mpr ⟨cf.ne,l.hc⟩,l.ab,l.bc,fun i hi => l.other i (mem_of_mem_erase hi)⟩
  have p := card_erase_add_one hf
  have q := (face_estimate (clean_del hs f) (sub_del sw f) s (by omega)).1
  have r := card_le_card (commute W af.ne')
  have z := partition (face W a) f
  obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (face (face W a) f).card by omega)
  refine ⟨B,?_⟩
  intro v w
  obtain ⟨C,hC,t,u⟩ := free_bit hB w
  obtain ⟨E,hE,t',u'⟩ := free_bit hC v
  exact ⟨E,hE,t',(u' _ af.ne').trans t,fun i ia iff' => (u' _ ia).trans (u _ iff')⟩

lemma must_change (hs : clean R W) (l : FirstThree R a b c)
    (hf : f ∈ R) (cf : c < f) (s : square W a f A) (t : corner R W a b c) :
    bit A b ≠ bit A c := by
  intro eq
  obtain ⟨B,hB,ba,bf,q⟩ := s (!bit A b) (!bit A b)
  obtain ⟨C,hC,ca,cb,cc,r⟩ := t true
  have g := hs a l.ha b l.hb c l.hc f hf l.ab l.bc cf B hB C hC
  rw [ba,bf,q _ l.ab.ne' (l.bc.trans cf).ne,q _ (l.ab.trans l.bc).ne' cf.ne,
      ca,cb,cc,r f hf cf,eq] at g
  unfold rule at g
  cases h : bit A c <;> simp [h] at g

def filled (R : Finset α) (I : Finset (Finset α)) (a : α) :=
  ∀ k ∈ R, a < k → ((R.erase a).filter (fun i => i ≤ k)) ∈ I

lemma five_block (h : Valid R I W) (l : FirstThree R a b c)
    (r : @FirstThree (OrderDual α) _ R f e c)
    (il : filled R I a) (cl : corner R W a b c)
    (cr : @corner (OrderDual α) _ R W f e c)
    (s : square W a f A) (u : bit A b ≠ bit A c) (v : bit A e ≠ bit A c) : False := by
  have ab := l.ab
  have bc := l.bc
  have ce : c < e := r.bc
  have ef : e < f := r.ab
  have ac := ab.trans bc
  have ae := ac.trans ce
  have af := ae.trans ef
  have bf := bc.trans (ce.trans ef)
  have cf := ce.trans ef
  let z := !bit A c
  obtain ⟨B,hB,g₁,g₂,g₃,g⟩ := cl z
  obtain ⟨C,hC,k₁,k₂,k₃,k⟩ := cr z
  obtain ⟨D,hD,i₁,i₂,i⟩ := s (!z) (!z)
  have eq : ∀ x y : Bool, x ≠ y → x = !y := by decide
  refine h.five a l.ha b l.hb c l.hc e r.hb f r.ha ab bc ce ef ?_ z ?_ ?_ ?_
  · exact ⟨_,il e r.hb ae,by simp [ab.ne',ac.ne',ae.ne',af.ne',l.hb,l.hc,(show e ∈ R from r.hb),
      (bc.trans ce).le,ce.le,ef.not_ge]⟩
  · exact ⟨B,hB,by simp [g₁,g₂,g₃,g e r.hb ce,g f r.ha cf]⟩
  · exact ⟨D,hD,by simp [i₁,i₂,i b ab.ne' bf.ne,i c ac.ne' cf.ne,i e ae.ne' ef.ne,
      eq _ _ u,eq _ _ v,z]⟩
  · refine ⟨C,hC,?_⟩
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
    exact ⟨k a l.ha ac,k b l.hb bc,k₃,k₂,k₁⟩

lemma six_block (h : Valid R I W) (ha : a ∈ R) (hb : b ∈ R)
    (hc : c ∈ R) (hd : d ∈ R) (he : e ∈ R) (hf : f ∈ R)
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (il : filled R I a) (ir : @filled (OrderDual α) _ R I f)
    (s : square W a f A)
    (x : bit A b = bit A e) (y : bit A c = bit A d) (z : bit A b ≠ bit A c) : False := by
  have ac := ab.trans bc
  have ad := ac.trans cd
  have ae := ad.trans de
  have af := ae.trans ef
  have df := de.trans ef
  have cf := cd.trans df
  have bf := bc.trans cf
  let u := bit A b
  have p : bit A c = !u := (by decide : ∀ x y : Bool, x ≠ y → y = !x) _ _ z
  have q : bit A d = !u := y.symm.trans p
  have w : bit A e = u := x.symm
  obtain ⟨B,hB,ba,bf',g⟩ := s u (!u)
  obtain ⟨C,hC,ca,cf',k⟩ := s (!u) u
  refine h.six a ha b hb c hc d hd e he f hf ab bc cd de ef ?_ ?_ u ?_ ?_
  · exact ⟨_,il d hd ad,by simp [ab.ne',ac.ne',ad.ne',ae.ne',af.ne',hb,hc,hd,
      (bc.trans cd).le,cd.le,de.not_ge,df.not_ge]⟩
  · have l : ((R.erase f).filter (fun i => c ≤ i)) ∈ I := ir c hc cf
    exact ⟨_,l,by simp [af.ne,bf.ne,cf.ne,df.ne,ef.ne,hc,hd,he,
      cd.le,(cd.trans de).le,ac.not_ge,bc.not_ge]⟩
  · exact ⟨B,hB,by simp [ba,bf',g b ab.ne' bf.ne,g c ac.ne' cf.ne,g d ad.ne' df.ne,
      g e ae.ne' ef.ne,p,q,w,u]⟩
  · exact ⟨C,hC,by simp [ca,cf',k b ab.ne' bf.ne,k c ac.ne' cf.ne,k d ad.ne' df.ne,
      k e ae.ne' ef.ne,p,q,w,u]⟩

lemma middle_block {i : α} (h : Valid R I W) (ha : a ∈ R) (hb : b ∈ R)
    (hc : c ∈ R) (hi : i ∈ R) (hd : d ∈ R) (he : e ∈ R) (hf : f ∈ R)
    (ab : a < b) (bc : b < c) (ci : c < i) (id' : i < d) (de : d < e) (ef : e < f)
    (il : filled R I a) (ir : @filled (OrderDual α) _ R I f)
    (s : square W a f A)
    (u : bit A b ≠ bit A c) (v : bit A e ≠ bit A d) : False := by
  have z : ∀ b c j d e : Bool, b ≠ c → e ≠ d →
      b = e ∧ c = d ∨ b = d ∧ c = j ∨ c = e ∧ j = d := by decide
  rcases z _ _ (bit A i) _ _ u v with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact six_block h ha hb hc hd he hf ab bc (ci.trans id') de ef il ir s x y u
  · exact six_block h ha hb hc hi hd hf ab bc ci id' (de.trans ef) il ir s x y u
  · exact six_block h ha hc hi hd he hf (ab.trans bc) ci id' de ef il ir s x y
      (by rw [x,y]; exact v)

end SplitPrefix

namespace SplitPrefix
open Finset SplitPuncture
variable {α : Type} [LinearOrder α] {R : Finset α} {I W : Finset (Finset α)}
  {a b c d e f : α}

def cost (I W : Finset (Finset α)) (a : α) :=
  (face I a).card + (face W a).card

lemma endpoint (h : solid R I) (g : clean R W)
    (si : ∀ B ∈ I, B ⊆ R) (sw : ∀ B ∈ W, B ⊆ R)
    (l : FirstThree R a b c) (sz : 4 ≤ R.card) :
    cost I W a ≤ 3*R.card ∧ (3*R.card ≤ cost I W a →
      filled R I a ∧ corner R W a b c ∧ (face W a).card = R.card + 2) := by
  obtain ⟨u,p⟩ := interval_end h si l.ha l.lo (by omega)
  obtain ⟨v,q⟩ := face_estimate g sw l sz
  unfold cost
  exact ⟨by omega,fun _ => ⟨p (by omega),q (by omega),by omega⟩⟩

lemma meet (l : FirstThree R a b c) (r : @FirstThree (OrderDual α) _ R f e d)
    (sz : 5 ≤ R.card) : c ≤ d := by
  have g : ({a,b,e,f} : Finset α).card ≤ 4 := card_le_four
  obtain ⟨i,hi,ne⟩ := exists_mem_notMem_of_card_lt_card (show
    ({a,b,e,f} : Finset α).card < R.card by omega)
  simp at ne
  have x : c ≤ i := by
    by_cases ic : i = c
    · exact ic.ge
    exact (l.other i hi ne.1 ne.2.1 ic).le
  have y : i ≤ d := by
    by_cases id : i = d
    · exact id.le
    exact le_of_lt (r.other i hi ne.2.2.2 ne.2.2.1 id)
  exact x.trans y

lemma gap (l : FirstThree R a b c) (r : @FirstThree (OrderDual α) _ R f e d)
    (cd : c < d) (sz : R.card ≠ 6) : ∃ i ∈ R, c < i ∧ i < d := by
  let F : Finset α := {a,b,c,d,e,f}
  have ab := l.ab
  have bc := l.bc
  have de : d < e := r.bc
  have ef : e < f := r.ab
  have cf : F.card = 6 := by
    have aa : a ∉ ({b,c,d,e,f} : Finset α) := by simp; grind
    have bb : b ∉ ({c,d,e,f} : Finset α) := by simp; grind
    have cc : c ∉ ({d,e,f} : Finset α) := by simp; grind
    have dd : d ∉ ({e,f} : Finset α) := by simp; grind
    simp only [F,card_insert_of_notMem aa,card_insert_of_notMem bb,card_insert_of_notMem cc,
      card_insert_of_notMem dd,card_pair ef.ne]
  have sr : F ⊆ R := by
    simp only [F,insert_subset_iff,singleton_subset_iff]
    exact ⟨l.ha,l.hb,l.hc,r.hc,r.hb,r.ha⟩
  have := card_le_card sr
  obtain ⟨i,hi,ne⟩ := exists_mem_notMem_of_card_lt_card (show F.card < R.card by omega)
  simp [F] at ne
  exact ⟨i,hi,l.other i hi ne.1 ne.2.1 ne.2.2.1,
    r.other i hi ne.2.2.2.2.2 ne.2.2.2.2.1 ne.2.2.2.1⟩

lemma cannot_both (h : Valid R I W) (l : FirstThree R a b c)
    (r : @FirstThree (OrderDual α) _ R f e d) (sz : 5 ≤ R.card) (z : R.card ≠ 6)
    (left : 3*R.card ≤ cost I W a) (right : 3*R.card ≤ cost I W f) : False := by
  obtain ⟨il,cl,eq⟩ := (endpoint h.holes h.pairs h.si h.sw l (by omega)).2 left
  obtain ⟨ir,cr,_⟩ := (endpoint (solid_rev h.holes) (clean_rev h.pairs)
    h.si h.sw r (show 4 ≤ R.card by omega)).2 right
  have cd := meet l r sz
  have cf := lt_of_le_of_lt cd (show d < f from r.ab.trans r.bc)
  have ad := lt_of_lt_of_le (l.ab.trans l.bc) cd
  obtain ⟨A,s⟩ := full_square h.pairs h.sw l r.ha cf sz eq
  have u := must_change h.pairs l r.ha cf s cl
  have v := must_change (clean_rev h.pairs) r l.ha ad (square_rev s) cr
  rcases cd.eq_or_lt with e'|lt
  · subst d
    exact five_block h l r il cl cr s u v
  obtain ⟨i,hi,ci,id'⟩ := gap l r lt z
  exact middle_block h l.ha l.hb l.hc hi r.hc r.hb r.ha l.ab l.bc ci id' r.bc r.ab il ir s u v

end SplitPrefix

namespace SplitPrefix
open Finset SplitPuncture
variable {α : Type} [LinearOrder α] {R : Finset α} {I W : Finset (Finset α)}

lemma side_cost (h : Valid R I W) (sz : 4 ≤ R.card) :
    ∃ a ∈ R, cost I W a ≤ 3*R.card ∧
      (5 ≤ R.card → R.card ≠ 6 → cost I W a < 3*R.card) := by
  obtain ⟨a,b,c,l⟩ := first_three (show 3 ≤ R.card by omega)
  obtain ⟨f,e,d,r⟩ := @first_three (OrderDual α) _ R (show 3 ≤ R.card by omega)
  have le := (endpoint h.holes h.pairs h.si h.sw l sz).1
  by_cases x : cost I W f < 3*R.card
  · exact ⟨f,r.ha,x.le,fun _ _ => x⟩
  exact ⟨a,l.ha,le,fun s t => lt_of_not_ge fun u => cannot_both h l r s t u (le_of_not_gt x)⟩

def credit (m : ℕ) := if m = 3 then 4 else if m ≤ 5 then 2 else 0

lemma count (h : Valid R I W) (sz : 3 ≤ R.card) :
    2*(I.card + W.card) + credit R.card ≤ 3*R.card^2 + R.card + 6 := by
  induction R using Finset.strongInductionOn generalizing I W with
  | _ R ih =>
    rcases sz.eq_or_lt with e|lt
    · have p : I ⊆ R.powerset := fun A ha => mem_powerset.mpr (h.si A ha)
      have q : W ⊆ R.powerset := fun A ha => mem_powerset.mpr (h.sw A ha)
      have u := card_le_card p
      have v := card_le_card q
      rw [card_powerset,←e] at u v
      rw [←e,show credit 3 = 4 by decide]
      omega
    obtain ⟨a,ha,p,q⟩ := side_cost h lt
    have ca := card_erase_add_one ha
    have z := ih _ (erase_ssubset ha) (valid_del h a) (by omega)
    have i := partition I a
    have w := partition W a
    have rec' : 3*R.card^2 + R.card + 6 + 2 =
        (3*(R.erase a).card^2 + (R.erase a).card + 6) + 6*R.card := by
      rw [← ca]
      ring
    unfold credit at *
    unfold cost at p q
    split_ifs at * <;> omega
end SplitPrefix

theorem split_prefix_trace_count {α : Type} [LinearOrder α]
    (R : Finset α) (I W : Finset (Finset α)) (h : SplitPrefix.Valid R I W) (sz : 3 ≤ R.card) :
    2*(I.card + W.card) + SplitPrefix.credit R.card ≤ 3*R.card^2 + R.card + 6 := by
  exact SplitPrefix.count h sz
