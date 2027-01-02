import AFTD.Prelude
import AFTD.Kb.Tcs.UlamAnchorGapCoupling
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamOrderedGapSupport
import AFTD.Kb.Tcs.UlamMarkerEmbedding

/-!
# ulam_central_slot_layout

Topic: combinatorics   Node: 9a131f845c01

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/deterministic-3959.md and cells-3959.md.

For any two-color partition into opposite orders and buffer size h there is a fixed layout on rows 0 through m−1. Each row has edges to itself and to its successor if present. An anchor occupies an interior edge with a distinct rational tie. The row and column orders with ties agree with the first and reflected second orders. A slot consists of an edge and any interval cut out by the ordered ties. Its positions give well-defined first and original second gaps, and every pair in UGapBlock.support occurs in some slot.
-/

set_option maxHeartbeats 1600000
namespace UCentral
open UBound UGap Finset
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b : Word n} {r : Fin n → ℕ}

abbrev Slot (n m : ℕ) := {z : Fin m × Fin 2 × Gap n // z.1.val + z.2.1.val < m}

def order (s : Fin n → ℕ) (u : Fin n → ℚ) (x : Fin n) : ℚ := (s x:ℚ) + u x
def follows (s : Fin n → ℕ) (u : Fin n → ℚ) (x : Fin n) (i : ℕ) (j : Gap n) :=
  s x < i ∨ (s x = i ∧ (univ.filter fun y => u y < u x).card < j.val)
def afterL (s : Fin n → ℕ) (u : Fin n → ℚ) (z : Slot n m) (x : Fin n) :=
  follows s u x z.val.1.val z.val.2.2
def afterR (s : Fin n → ℕ) (u : Fin n → ℚ) (z : Slot n m) (x : Fin n) :=
  follows s u x (z.val.1.val + z.val.2.1.val) z.val.2.2

def Layout (a b : Word n) (r : Fin n → ℕ) (h : ℕ)
    (s e : Fin n → ℕ) (u : Fin n → ℚ) (P : Slot n m → Gap n × Gap n) :=
  let t := fun x => s x + e x
  2*h+2 ≤ m ∧
  (∀ x, h ≤ s x ∧ t x + h < m ∧ e x ≤ 1 ∧ 0 < u x ∧ u x < 1) ∧
  Function.Injective u ∧
  (∀ x y, pos a x < pos a y ↔ order s u x < order s u y) ∧
  (∀ x y, pos b x < pos b y ↔ order t u y < order t u x) ∧
  (∀ z x, pos a x < (P z).1.val ↔ afterL s u z x) ∧
  (∀ z x, pos b x < (P z).2.val ↔ ¬afterR t u z x) ∧
  ∀ i j c, UGapBlock.support a b r 2 i j c → ∃ z, P z = (i,j)

lemma cut (a : Word n) (P : Fin n → Prop)
    (dn : ∀ x y, pos a x < pos a y → P y → P x) :
    ∃ i : Gap n, ∀ x, pos a x < i.val ↔ P x := by
  classical
  let s := Finset.univ.filter P
  have mem (x : Fin n) : x ∈ s ↔ P x := by simp [s]
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := s.exists_max_image (pos a) hs
    refine ⟨⟨pos a m + 1, Nat.succ_lt_succ (a.symm m).isLt⟩, ?_⟩
    intro x
    change pos a x < pos a m + 1 ↔ P x
    rw [Nat.lt_succ_iff]
    constructor
    · intro h
      rcases lt_or_eq_of_le h with lt | eq
      · exact dn x m lt ((mem m).mp hm)
      · have e : x = m := a.symm.injective (Fin.ext eq)
        exact e.symm ▸ (mem m).mp hm
    · exact fun hx => hmax x ((mem x).mpr hx)
  · refine ⟨0, fun x => ?_⟩
    exact iff_of_false (Nat.not_lt_zero _) (fun hx => hs ⟨x, (mem x).mpr hx⟩)

lemma gapExt (a : Word n) {i j : Gap n}
    (eq : ∀ x, pos a x < i.val ↔ pos a x < j.val) : i = j := by
  have mono (u v : Gap n) (h : ∀ x, pos a x < u.val → pos a x < v.val) :
      u.val ≤ v.val := by
    apply le_of_not_gt
    intro lt
    let k : Fin n := ⟨v.val, lt_of_lt_of_le lt (Nat.le_of_lt_succ u.isLt)⟩
    have hk : pos a (a k) = v.val := by simp [pos, k]
    have bad := h (a k) (hk.symm ▸ lt)
    exact (ne_of_lt bad) hk
  exact Fin.ext (le_antisymm (mono i j fun x => (eq x).mp)
    (mono j i fun x => (eq x).mpr))


private lemma compare_units {k l : ℕ} {p q : ℚ}
    (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) :
    (k : ℚ) + p < (l : ℚ) + q ↔ k < l ∨ (k = l ∧ p < q) := by
  rcases lt_trichotomy k l with h | h | h
  · have h' : (k : ℚ) + 1 ≤ (l : ℚ) := by
      exact_mod_cast (show k + 1 ≤ l from h)
    exact iff_of_true (by linarith only [h', hp.2, hq.1]) (Or.inl h)
  · subst l
    simp
  · have h' : (l : ℚ) + 1 ≤ (k : ℚ) := by
      exact_mod_cast (show l + 1 ≤ k from h)
    refine iff_of_false (by linarith only [h', hp.1, hq.2]) ?_
    rintro (hkl | ⟨hkl, _⟩)
    · exact h.asymm hkl
    · exact h.ne hkl.symm

private lemma compare_rank (u : Fin n → ℚ) {v w : ℚ} (h : v ≤ w) :
    (univ.filter fun z => u z < v) ⊆ (univ.filter fun z => u z < w) := by
  intro z hz
  obtain ⟨hz, hlt⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz, hlt.trans_le h⟩

lemma follows_down {s : Fin n → ℕ} {u : Fin n → ℚ}
    (hu : ∀ x, 0 < u x ∧ u x < 1) {x y : Fin n} {i : ℕ} {j : Gap n}
    (lt : order s u x < order s u y) (h : follows s u y i j) : follows s u x i j := by
  unfold order at lt
  rw [compare_units (hu x) (hu y)] at lt
  rcases lt with hxy | ⟨hxy, huv⟩
  · rcases h with hi | ⟨hi, _⟩
    · exact Or.inl (hxy.trans hi)
    · exact Or.inl (hxy.trans_le hi.le)
  · rcases h with hi | ⟨hi, hc⟩
    · exact Or.inl (lt_of_eq_of_lt hxy hi)
    · exact Or.inr ⟨hxy.trans hi, lt_of_le_of_lt (card_le_card (compare_rank u huv.le)) hc⟩

def tieGap (u : Fin n → ℚ) (v : ℚ) : Gap n :=
  ⟨(univ.filter fun y => u y < v).card, by
    apply Nat.lt_succ_of_le
    simpa only [card_univ, Fintype.card_fin] using
      card_le_card (subset_univ (univ.filter fun y => u y < v))⟩

lemma marker_cut (s : Fin n → ℕ) (u : Fin n → ℚ)
    (hu : ∀ x, 0 < u x ∧ u x < 1) (i : ℕ) (v : ℚ) (hv : 0 < v ∧ v < 1) :
    ∀ x, follows s u x i (tieGap u v) ↔ order s u x < (i : ℚ) + v := by
  intro x
  have rank : (univ.filter fun y => u y < u x).card < (tieGap u v).val ↔ u x < v := by
    change (univ.filter fun y => u y < u x).card <
      (univ.filter fun y => u y < v).card ↔ u x < v
    constructor
    · intro h
      by_contra hn
      exact (not_le.mpr h) (card_le_card (compare_rank u (le_of_not_gt hn)))
    · intro h
      apply card_lt_card
      apply (ssubset_iff_of_subset (compare_rank u h.le)).mpr
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩,
        fun hx => (lt_irrefl (u x)) (mem_filter.mp hx).2⟩
  rw [follows, rank, order, compare_units (hu x) hv]


lemma locate (s t : Fin n → ℕ) (u : Fin n → ℚ) (hu : ∀ x, 0 < u x ∧ u x < 1)
    (ha : ∀ x y, pos a x < pos a y ↔ order s u x < order s u y)
    (hb : ∀ x y, pos b x < pos b y ↔ order t u y < order t u x) (m : ℕ) :
    ∃ P : Slot n m → Gap n × Gap n,
      (∀ z x, pos a x < (P z).1.val ↔ afterL s u z x) ∧
      (∀ z x, pos b x < (P z).2.val ↔ ¬afterR t u z x) := by
  have l (z : Slot n m) : ∃ i : Gap n, ∀ x, pos a x < i.val ↔ afterL s u z x := by
    apply cut a (afterL s u z)
    intro x y h hy
    exact follows_down hu ((ha x y).mp h) hy
  have rgt (z : Slot n m) : ∃ j : Gap n, ∀ x, pos b x < j.val ↔ ¬afterR t u z x := by
    apply cut b (fun x => ¬afterR t u z x)
    intro x y h hy hx
    exact hy (follows_down hu ((hb x y).mp h) hx)
  exact ⟨fun z => ((l z).choose, (rgt z).choose),
    fun z => (l z).choose_spec, fun z => (rgt z).choose_spec⟩


lemma separate {i j : ℕ} {u v : ℚ} (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1)
    (ne : u ≠ v) : (i:ℚ) + u ≠ (j:ℚ) + v := by
  intro h
  rcases lt_trichotomy i j with l|eq|g
  · have t : (i:ℚ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j from l)
    linarith
  · subst i
    exact ne (add_left_cancel h)
  have t : (j:ℚ) + 1 ≤ i := by exact_mod_cast (show j+1 ≤ i from g)
  linarith

end
end UCentral
open UCentral UInsert UGap UBound
open scoped Classical

theorem ulam_central_slot_layout {n : ℕ} {a b : UBound.Word n} {r : Fin n → ℕ}
    (hr : UGap.Ranked a b 2 r) (h : ℕ) :
    ∃ (m : ℕ) (s e : Fin n → ℕ) (u : Fin n → ℚ) (P : UCentral.Slot n m → UGap.Gap n × UGap.Gap n),
      UCentral.Layout a b r h s e u P := by
  obtain ⟨S,E,U,hS,hU,orderAB,markerAB⟩ := ulam_marker_embedding hr
  let s (x : Fin n) := h + S (.inl x)
  let e (x : Fin n) := E (.inl x)
  let t (x : Fin n) := s x + e x
  let u (x : Fin n) := U (.inl x)
  let m := 2*h+2+Fintype.card (UInsert.Letters a b r 2)
  have hu (x) : 0 < u x ∧ u x < 1 := (hS (.inl x)).2.2
  have ha (x y) : UBound.pos a x < UBound.pos a y ↔
      UCentral.order s u x < UCentral.order s u y := by
    rw [(orderAB x y).1]
    simp only [UCentral.order,s,u,Nat.cast_add,add_assoc,add_lt_add_iff_left]
  have hb (x y) : UBound.pos b x < UBound.pos b y ↔
      UCentral.order t u y < UCentral.order t u x := by
    rw [(orderAB x y).2]
    simp only [UCentral.order,t,s,e,u,Nat.cast_add,add_assoc,add_lt_add_iff_left]
  obtain ⟨P,L,R⟩ := UCentral.locate s t u hu ha hb m
  refine ⟨m,s,e,u,P,Nat.le_add_right _ _,?_,hU.comp Sum.inl_injective,ha,hb,L,R,?_⟩
  · intro x
    have H := hS (.inl x)
    refine ⟨Nat.le_add_right _ _,?_,H.2⟩
    simp only [s,e,m]
    omega
  intro i j c hc
  let w : UInsert.Marker a b r 2 := ⟨(i,j,⟨c,hc.1⟩),hc⟩
  let v := U (.inr w)
  have hw := hS (.inr w)
  let I := h + S (.inr w)
  let J := I + E (.inr w)
  have hi : I < m := by unfold I m; omega
  have hj : J < m := by unfold J I m; omega
  let z : UCentral.Slot n m :=
    ⟨(⟨I,hi⟩, ⟨E (.inr w),Nat.lt_succ_of_le hw.2.1⟩, UCentral.tieGap u v), hj⟩
  refine ⟨z,Prod.ext (UCentral.gapExt a ?_) (UCentral.gapExt b ?_)⟩
  · intro x
    rw [L]
    change UCentral.follows s u x I (UCentral.tieGap u v) ↔ UBound.pos a x < w.val.1.val
    rw [UCentral.marker_cut s u hu I v hw.2.2, (markerAB x w).1]
    simp only [UCentral.order,s,u,I,v,Nat.cast_add,add_assoc,add_lt_add_iff_left]
  intro x
  rw [R]
  change (¬UCentral.follows t u x J (UCentral.tieGap u v)) ↔ UBound.pos b x < w.val.2.1.val
  have diff : u x ≠ v := hU.ne Sum.inl_ne_inr
  have sep : UCentral.order t u x ≠ (J:ℚ)+v := UCentral.separate (hu x) hw.2.2 diff
  rw [UCentral.marker_cut t u hu J v hw.2.2,not_lt,le_iff_lt_or_eq,or_iff_left sep.symm,
    (markerAB x w).2]
  simp only [UCentral.order,t,s,e,u,J,I,v,Nat.cast_add,add_assoc,add_lt_add_iff_left]
