import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_relabeling_anticode

Topic: combinatorics   Node: d0e6ade2e9e0

Provenance: helper lemma. IN-3717, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Use the single-deletion major-index checksum (compare arXiv:1202.0932, Section IV on single translocations). The coupling across all remaining labels is the new step.

For any n and d and fixed set A of n−d labels, suppose any two rows of F still share a common subsequence of length n−d after any relabeling of the second row fixing A pointwise. Then F has size at most n falling d. In particular this gives the sharp upper bound for Ulam anticodes invariant under arbitrary permutations of the other d labels. There is no lower threshold on n.
-/

namespace UBound
open Finset
variable {n : ℕ}

-- Rank comparison also works when only the earlier argument is in the set.
private lemma gapRank_lt (a : Word n) (S : Pool n) {x y : Fin n} (hx : x ∈ S) :
    rk a S x < rk a S y ↔ pos a x < pos a y := by
  constructor
  · intro h
    by_contra! e
    exact h.not_ge (card_le_card (fun i hi => mem_filter.mpr
      ⟨(mem_filter.mp hi).1,lt_of_lt_of_le (mem_filter.mp hi).2 e⟩))
  intro h
  have sub : (S.filter fun z => pos a z < pos a x) ⊆
      (S.filter fun z => pos a z < pos a y) :=
    fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_trans (mem_filter.mp hi).2 h⟩
  exact card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨x, mem_filter.mpr ⟨hx,h⟩,by simp⟩)

private lemma gapRank_inj (a : Word n) (S : Pool n) :
    Set.InjOn (rk a S) (S : Set (Fin n)) := by
  intro x hx y hy he
  rcases lt_trichotomy (pos a x) (pos a y) with h|h|h
  · exact (((rk_lt (a := a) hx hy).mpr h).ne he).elim
  · exact pos_inj a h
  exact (((rk_lt (a := a) hy hx).mpr h).ne he.symm).elim

private lemma gapRank_image (a : Word n) (S : Pool n) :
    S.image (rk a S) = range S.card := by
  apply eq_of_subset_of_card_le
  · refine image_subset_iff.mpr fun x hx => mem_range.mpr ?_
    have sub := filter_subset (fun z => pos a z < pos a x) S
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨x,hx,by simp⟩)
  rw [card_range,card_image_of_injOn (gapRank_inj a S)]

lemma reverse_gap_extend (a b : Word n) (A : Pool n) (r : Fin n → Fin n)
    (anchors : ∀ x ∈ A, ∀ y ∈ A, r x = r y →
      (pos a x < pos a y ↔ pos b y < pos b x))
    (cuts : ∀ x ∉ A,
      (A.filter fun y => r y = r x ∧ pos a y < pos a x).card =
      (A.filter fun y => r y = r x ∧ pos b x < pos b y).card) :
    ∃ e : Word n, (∀ x ∈ A, e x = x) ∧
      ∀ x y, r x = r y → (pos a x < pos a y ↔ pos (b.trans e) y < pos (b.trans e) x) := by
  classical
  let c : Word n := Fin.revPerm.trans b
  have rev (x y : Fin n) : pos c x < pos c y ↔ pos b y < pos b x := by
    change (b.symm x).rev < (b.symm y).rev ↔ b.symm y < b.symm x
    exact Fin.rev_lt_rev
  let C (i : Fin n) := univ.filter fun z => r z = i
  let D (i : Fin n) := A.filter fun z => r z = i
  have memC (x : Fin n) : x ∈ C (r x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have eqD (x : Fin n) : rk a (D (r x)) x = rk c (D (r x)) x := by
    by_cases hx : x ∈ A
    · unfold rk
      apply congrArg card
      refine filter_congr fun y hy => ?_
      obtain ⟨hya,hry⟩ := mem_filter.mp hy
      exact (anchors y hya x hx hry).trans (rev y x).symm
    simpa only [rk,D,filter_filter,rev] using cuts x hx
  -- All the letters of that color lie on the same side of a given anchor
  -- in both orders. Hence the full ranks of the anchor agree too.
  have eqC (x : Fin n) (hx : x ∈ A) : rk a (C (r x)) x = rk c (C (r x)) x := by
    unfold rk
    apply congrArg card
    refine filter_congr fun y hy => ?_
    have hr : r y = r x := (mem_filter.mp hy).2
    have xd : x ∈ D (r x) := mem_filter.mpr ⟨hx,rfl⟩
    have e := eqD y
    rw [hr] at e
    have same : pos a x < pos a y ↔ pos c x < pos c y := by
      rw [← gapRank_lt a _ xd, ← gapRank_lt c _ xd, eqD x, e]
    by_cases xy : x = y
    · subst y
      simp
    have na : pos a x ≠ pos a y := fun h => xy (pos_inj a h)
    have nc : pos c x ≠ pos c y := fun h => xy (pos_inj c h)
    omega
  -- Match positions with the same rank within each color.
  have findMate (x : Fin n) :
      ∃ y ∈ C (r x), rk c (C (r x)) y = rk a (C (r x)) x := by
    suffices h : rk a (C (r x)) x ∈ (C (r x)).image (rk c (C (r x))) from mem_image.mp h
    rw [gapRank_image, ← gapRank_image a]
    exact mem_image_of_mem _ (memC x)
  choose f hf hpos using findMate
  have color (x : Fin n) : r (f x) = r x := (mem_filter.mp (hf x)).2
  have inject : Function.Injective f := by
    intro x y h
    have hr : r y = r x := (color y).symm.trans ((congrArg r h.symm).trans (color x))
    have hy := hpos y
    rw [hr,← h] at hy
    exact gapRank_inj a (C (r x)) (memC x) (mem_filter.mpr ⟨mem_univ _,hr⟩)
      ((hpos x).symm.trans hy)
  let u : Word n := Equiv.ofBijective f ⟨inject,Finite.injective_iff_surjective.mp inject⟩
  refine ⟨u.symm,fun x hx => ?_,fun x y hr => ?_⟩
  · apply u.injective
    rw [u.apply_symm_apply]
    exact gapRank_inj c (C (r x)) (memC x) (hf x) ((eqC x hx).symm.trans (hpos x).symm)
  change pos a x < pos a y ↔ pos b (f y) < pos b (f x)
  have ym : y ∈ C (r x) := mem_filter.mpr ⟨mem_univ _,hr.symm⟩
  have fym := hf y
  have hy := hpos y
  rw [← hr] at fym hy
  rw [← rev (f x) (f y), ← rk_lt (memC x) ym, ← rk_lt (hf x) fym, hpos x,hy]

end UBound

namespace UMajor

def step (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: _ => if b < a then 1 else 0

def desc : List ℕ → ℕ
  | [] => 0
  | a :: l => step a l + desc l

-- Summing the numbers of descents over all suffixes counts each descent
-- as many times as its one-based position.
def major : List ℕ → ℕ
  | [] => 0
  | a :: l => desc (a :: l) + major l

lemma major_cons (a : ℕ) (l : List ℕ) :
    major (a :: l) = desc (a :: l) + major l := rfl

lemma desc_cons (a : ℕ) (l : List ℕ) :
    desc (a :: l) = step a l + desc l := rfl

lemma step_le (a : ℕ) (l : List ℕ) : step a l ≤ 1 := by
  cases l with
  | nil => simp [step]
  | cons b l => simp only [step]; split <;> omega

lemma desc_bound (a : ℕ) (l : List ℕ) : desc (a :: l) ≤ l.length := by
  induction l generalizing a with
  | nil => simp [desc, step]
  | cons b l ih =>
    have h := ih b
    have h' := step_le a (b :: l)
    rw [desc_cons, List.length_cons]
    omega

lemma step_triangle (a x : ℕ) (s : List ℕ) :
    step a s ≤ step a (x :: s) + step x s ∧
    step a (x :: s) + step x s ≤ step a s + 1 := by
  cases s <;> simp only [step] <;> split_ifs <;> omega

lemma erase_other {a x : ℕ} (ha : a ≠ x) (l : List ℕ) :
    (a :: l).erase x = a :: l.erase x :=
  List.erase_cons_tail (by simpa using ha)

-- An insertion raises the index by a number between zero and the old
-- length. It creates an extra descent exactly above the old descent count.
def Band (s l : List ℕ) : Prop :=
  major s ≤ major l ∧ major l ≤ major s + s.length ∧
    ((desc l = desc s ∧ major l ≤ major s + desc s) ∨
     (desc l = desc s + 1 ∧ major s + desc s < major l))

lemma head_band (a : ℕ) (s : List ℕ) : Band s (a :: s) := by
  have hs := step_le a s
  have hb := desc_bound a s
  have he := desc_cons a s
  unfold Band
  rw [major_cons]
  omega

lemma second_band (a x : ℕ) (s : List ℕ) : Band (a :: s) (a :: x :: s) := by
  have ht := step_triangle a x s
  have hs := step_le a (x :: s)
  have hb := desc_bound x s
  have he := desc_cons a s
  have hf := desc_cons a (x :: s)
  have hg := desc_cons x s
  unfold Band
  simp only [major_cons, List.length_cons]
  omega

lemma later_band (a : ℕ) {s l : List ℕ} (b : Band s l)
    (h : step a s = step a l) : Band (a :: s) (a :: l) := by
  have ha := step_le a s
  unfold Band at b ⊢
  simp only [major_cons, desc_cons, List.length_cons]
  omega

lemma deletion_band {x : ℕ} {l : List ℕ} (hx : x ∈ l) : Band (l.erase x) l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases ha : a = x
    · subst a
      rw [List.erase_cons_head]
      exact head_band _ _
    rw [erase_other ha]
    have hl := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm ha))
    cases l with
    | nil => simp at hx; exact (ha hx.symm).elim
    | cons b s =>
      by_cases hb : b = x
      · subst b
        rw [List.erase_cons_head]
        exact second_band _ _ _
      apply later_band a hl
      rw [erase_other hb]
      rfl

lemma same_desc {s l r : List ℕ} (hl : Band s l) (hr : Band s r)
    (h : major l = major r) : desc l = desc r := by
  unfold Band at hl hr
  omega

-- If inserting x ties insertion at the front, removing the first symbol
-- leaves a smaller instance of the same tie. Adjacent distinct symbols
-- cannot satisfy the required two descent comparisons in opposite orders.
lemma front_unique {x : ℕ} {l : List ℕ} (hx : x ∈ l)
    (hm : major l = major (x :: l.erase x)) : l = x :: l.erase x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases ha : a = x
    · subst a
      rw [List.erase_cons_head]
    have hx' := (List.mem_cons.mp hx).resolve_left (Ne.symm ha)
    have hw := deletion_band hx
    rw [erase_other ha] at hm hw ⊢
    have hd := same_desc hw (head_band x _) hm
    rw [major_cons, major_cons x, hd] at hm
    have m := Nat.add_left_cancel hm
    have d := same_desc (deletion_band hx') (head_band a _) m
    rw [desc_cons, desc_cons x, d] at hd
    have hstep := Nat.add_right_cancel hd
    have no : l ≠ x :: l.erase x := by
      intro eq
      have e := congrArg (step a) eq
      rw [e] at hstep
      simp only [step] at hstep
      split_ifs at hstep <;> omega
    have hs : step x (l.erase x) = step a (l.erase x) := by
      cases l with
      | nil => rfl
      | cons b s =>
        by_cases hb : b = x
        · subst b
          simp at no
        rw [erase_other hb]
        simp only [step] at hstep ⊢
        split_ifs at hstep ⊢ <;> omega
    have me : major l = major (x :: l.erase x) := by
      rw [m, major_cons, major_cons x, desc_cons, desc_cons x, hs]
    exact (no (ih hx' me)).elim

lemma unique_exact {l r : List ℕ} {x : ℕ} (xl : x ∈ l) (xr : x ∈ r)
    (del : l.erase x = r.erase x) (hm : major l = major r) : l = r := by
  induction l generalizing r with
  | nil => simp at xl
  | cons a l ih =>
    cases r with
    | nil => simp at xr
    | cons b r =>
      by_cases ha : a = x
      · subst a
        rw [List.erase_cons_head] at del
        rw [del] at hm ⊢
        exact (front_unique xr hm.symm).symm
      by_cases hb : b = x
      · subst b
        rw [List.erase_cons_head] at del
        rw [← del] at hm ⊢
        exact front_unique xl hm
      have bl := deletion_band xl
      rw [del] at bl
      have eq := same_desc bl (deletion_band xr) hm
      rw [major_cons, major_cons b r, eq] at hm
      rw [erase_other ha, erase_other hb] at del
      obtain ⟨ab, rest⟩ := List.cons.inj del
      exact congrArg₂ List.cons ab (ih ((List.mem_cons.mp xl).resolve_left (Ne.symm ha))
        ((List.mem_cons.mp xr).resolve_left (Ne.symm hb)) rest (Nat.add_left_cancel hm))

theorem unique {l r : List ℕ} {x : ℕ} (_hl : l.Nodup) (_hr : r.Nodup)
    (xl : x ∈ l) (xr : x ∈ r) (len : l.length = r.length)
    (del : l.erase x = r.erase x)
    (modEq : major l % l.length = major r % r.length) : l = r := by
  have bl := deletion_band xl
  rw [del] at bl
  have br := deletion_band xr
  have pos := List.length_pos_of_mem xr
  have size := List.length_erase_of_mem xr
  have L := bl.2.1
  have R := br.2.1
  have dl : major l - major (r.erase x) < r.length := by omega
  have dr : major r - major (r.erase x) < r.length := by omega
  have lowL := bl.1
  have lowR := br.1
  have h : Nat.ModEq r.length
      (major (r.erase x) + (major l - major (r.erase x)))
      (major (r.erase x) + (major r - major (r.erase x))) := by
    rw [Nat.add_sub_of_le lowL, Nat.add_sub_of_le lowR]
    rw [len] at modEq
    exact modEq
  have he := (Nat.ModEq.add_left_cancel' _ h).eq_of_lt_of_lt dl dr
  exact unique_exact xl xr del (by omega)

end UMajor

namespace UMajor

-- Appending a single symbol can only flip the final comparison.
private lemma tw_prefix (U : List ℕ) (x y : ℕ) (h : x ≤ y) :
    desc (U ++ [y]) ≤ desc (U ++ [x]) ∧
    desc (U ++ [x]) ≤ desc (U ++ [y]) + 1 ∧
    major (U ++ [y]) ≤ major (U ++ [x]) ∧
    major (U ++ [x]) ≤ major (U ++ [y]) + U.length := by
  induction U with
  | nil => simp [major, desc, step]
  | cons v U ih =>
    simp only [List.cons_append, List.length_cons, major, desc]
    cases U with
    | nil =>
      simp only [List.nil_append, desc, step] at *
      split_ifs <;> omega
    | cons w W =>
      have hs : step v ((w :: W) ++ [x]) = step v ((w :: W) ++ [y]) := by rfl
      omega

private lemma tw_split (U : List ℕ) (x : ℕ) (V : List ℕ) :
    desc (U ++ (x :: V)) = desc (U ++ [x]) + desc (x :: V) ∧
    major (U ++ (x :: V)) =
      major (U ++ [x]) + U.length * desc (x :: V) + major (x :: V) := by
  induction U with
  | nil => simp [major, desc, step]
  | cons v U ih =>
    have hs : step v (U ++ (x :: V)) = step v (U ++ [x]) := by cases U <;> rfl
    have hd : desc (v :: (U ++ (x :: V))) = desc (v :: (U ++ [x])) + desc (x :: V) := by
      change step v (U ++ (x :: V)) + desc (U ++ (x :: V)) =
        step v (U ++ [x]) + desc (U ++ [x]) + desc (x :: V)
      rw [hs, ih.1, Nat.add_assoc]
    refine ⟨hd,?_⟩
    change desc (v :: (U ++ (x :: V))) + major (U ++ (x :: V)) =
      desc (v :: (U ++ [x])) + major (U ++ [x]) +
        (U.length + 1) * desc (x :: V) + major (x :: V)
    rw [hd, ih.2]
    ring

private lemma tw_four (U V : List ℕ) (x y z w : ℕ) :
    major (U ++ (x :: y :: z :: w :: V)) =
      major (U ++ [x]) +
      (U.length + 1) * step x (y :: z :: w :: V) +
      (U.length + 2) * step y (z :: w :: V) +
      (U.length + 3) * step z (w :: V) +
      (U.length + 4) * step w V +
      (U.length + 4) * desc V + major V := by
  rw [(tw_split U x _).2]
  simp only [major, desc]
  ring

private lemma tw_weight (k x y : ℕ) (V : List ℕ) :
    k * step x (y :: V) = if y < x then k else 0 := by
  simp [step, mul_ite]

private lemma tw_right (V : List ℕ) (k x y : ℕ) (h : x ≤ y) :
    k * step y V = k * step x V ∨ k * step y V = k * step x V + k := by
  cases V with
  | nil => simp [step]
  | cons v W =>
    simp only [tw_weight]
    split_ifs <;> omega

private lemma tw_gap {n x y : ℕ} (h : Nat.ModEq n x y) :
    x = y ∨ x + n ≤ y ∨ y + n ≤ x := by
  rcases lt_trichotomy x y with a|a|a
  · exact Or.inr (Or.inl (h.add_le_of_lt a))
  · exact Or.inl a
  · exact Or.inr (Or.inr (h.symm.add_le_of_lt a))

-- If the two internal comparisons disagree, the first proposed collision
-- would require a nonzero difference strictly smaller than the modulus.
private lemma tw_turn (U V : List ℕ) (z a b : ℕ) (ha : 0 < a)
    (turn : (a < z ∧ ¬ b < a) ∨ (¬ a < z ∧ b < a))
    (same : Nat.ModEq (U.length + 4 + V.length)
      (major (U ++ (0 :: z :: a :: b :: V)))
      (major (U ++ (a :: 0 :: b :: z :: V)))) : False := by
  have left := (tw_prefix U 0 a ha.le).2.2
  rw [tw_four, tw_four] at same
  have gap := tw_gap same
  simp only [tw_weight, Nat.not_lt_zero, if_false, if_pos ha] at gap
  by_cases c : z < b
  · have right := tw_right V (U.length + 4) z b c.le
    rcases turn with ⟨h,k⟩|⟨h,k⟩
    · simp only [if_pos h, if_neg k, if_pos c] at gap
      omega
    · simp only [if_neg h, if_pos k, if_pos c] at gap
      omega
  · have right := tw_right V (U.length + 4) b z (le_of_not_gt c)
    rcases turn with ⟨h,k⟩|⟨h,k⟩
    · simp only [if_pos h, if_neg k, if_neg c] at gap
      omega
    · simp only [if_neg h, if_pos k, if_neg c] at gap
      omega

-- On a monotone triple the second collision fails instead.
private lemma tw_straight (U V : List ℕ) (z a b : ℕ)
    (hz : 0 < z) (ha : 0 < a) (hzb : z ≠ b)
    (straight : (a < z ∧ b < a) ∨ (¬ a < z ∧ ¬ b < a))
    (same : Nat.ModEq (U.length + 4 + V.length)
      (major (U ++ (z :: a :: 0 :: b :: V)))
      (major (U ++ (a :: b :: z :: 0 :: V)))) : False := by
  have right := tw_right V (U.length + 4) 0 b (Nat.zero_le _)
  rw [tw_four, tw_four] at same
  have gap := tw_gap same
  simp only [tw_weight, Nat.not_lt_zero, if_false, if_pos ha, if_pos hz] at gap
  rcases straight with ⟨h,k⟩|⟨h,k⟩
  · have c : ¬ z < b := by omega
    have left := (tw_prefix U a z h.le).2.2
    simp only [if_pos h, if_pos k, if_neg c] at gap
    omega
  · have c : z < b := by omega
    have left := (tw_prefix U z a (le_of_not_gt h)).2.2
    simp only [if_neg h, if_neg k, if_pos c] at gap
    omega

lemma two_no_collision (U V : List ℕ) (z a b : ℕ)
    (hz : 0 < z) (ha : 0 < a) (hzb : z ≠ b)
    (first : Nat.ModEq (U.length + 4 + V.length)
      (major (U ++ (0 :: z :: a :: b :: V)))
      (major (U ++ (a :: 0 :: b :: z :: V))))
    (second : Nat.ModEq (U.length + 4 + V.length)
      (major (U ++ (z :: a :: 0 :: b :: V)))
      (major (U ++ (a :: b :: z :: 0 :: V)))) : False := by
  by_cases h : a < z <;> by_cases k : b < a
  · exact tw_straight U V z a b hz ha hzb (Or.inl ⟨h,k⟩) second
  · exact tw_turn U V z a b ha (Or.inl ⟨h,k⟩) first
  · exact tw_turn U V z a b ha (Or.inr ⟨h,k⟩) first
  · exact tw_straight U V z a b hz ha hzb (Or.inr ⟨h,k⟩) second

end UMajor

namespace UPoint
open Finset UBound
variable {n : ℕ} {i j : Word n} {S T : Pool n}
def read (i : Word n) (S : Pool n) := ((S.image i.symm).sort).map i
@[simp] lemma read_mem {x : Fin n} : x ∈ read i S ↔ x ∈ S := by
  simp [read, List.mem_map]
@[simp] lemma read_length : (read i S).length = S.card := by
  simp [read,card_image_of_injective _ i.symm.injective]
lemma read_nd : (read i S).Nodup := by
  exact List.Nodup.map i.injective (sort_nodup _ _)
lemma read_pw : (read i S).Pairwise (fun x y => pos i x < pos i y) := by
  unfold read
  rw [List.pairwise_map]
  simp only [UBound.pos,Equiv.symm_apply_apply]
  exact (sortedLT_sort _).pairwise
lemma read_ext {l : List (Fin n)} (h : ∀ x, x ∈ l ↔ x ∈ S)
    (pw : l.Pairwise fun x y => pos i x < pos i y) : read i S = l := by
  have nd := pw.imp (S := (· ≠ ·)) (fun lt he => (ne_of_lt lt) (congrArg _ he))
  have perm := (List.perm_ext_iff_of_nodup read_nd nd).mpr
    (fun x => (read_mem (i:=i) (S:=S)).trans (h x).symm)
  exact perm.eq_of_pairwise (fun _ _ _ _ lt gt => (lt_asymm lt gt).elim) read_pw pw
lemma read_same (h : Same i j S) : read i S = read j S := by
  refine read_ext (fun x => read_mem) (read_pw.imp_of_mem ?_)
  exact fun hx hy lt => (h _ (read_mem.mp hx) _ (read_mem.mp hy)).mpr lt
lemma read_erase (x : Fin n) : read i (S.erase x) = (read i S).erase x := by
  refine read_ext (fun y => ?_) (read_pw.sublist List.erase_sublist)
  rw [read_nd.mem_erase_iff, read_mem, mem_erase]
lemma read_append (h : ∀ x ∈ S, ∀ y ∈ T, pos i x < pos i y) :
    read i (S ∪ T) = read i S ++ read i T := by
  refine read_ext (by simp) (List.pairwise_append.mpr ⟨read_pw,read_pw,?_⟩)
  exact fun x hx y hy => h x (read_mem.mp hx) y (read_mem.mp hy)
end UPoint

namespace UPoint
open Finset UBound
variable {n : ℕ} {i j : Word n} {S : Pool n}
lemma same_read (h : read i S = read j S) : Same i j S := by
  have a := read_pw (i:=i) (S:=S)
  have b := read_pw (i:=j) (S:=S)
  rw [← h] at b
  intro x hx y hy
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp ((read_mem (i:=i)).mpr hx)
  obtain ⟨m,hm,rfl⟩ := List.mem_iff_getElem.mp ((read_mem (i:=i)).mpr hy)
  rcases lt_trichotomy k m with l|l|l
  · exact iff_of_true (List.pairwise_iff_getElem.mp a k m hk hm l)
      (List.pairwise_iff_getElem.mp b k m hk hm l)
  · subst m; simp
  · exact iff_of_false (lt_asymm (List.pairwise_iff_getElem.mp a m k hm hk l))
      (lt_asymm (List.pairwise_iff_getElem.mp b m k hm hk l))
end UPoint

namespace UPoint
open Finset UBound
variable {n : ℕ} {i j : Word n} {S T : Pool n} {x y : Fin n}
def label (x y : Fin n) : ℕ := if y = x then 0 else y.val+1
lemma label_inj (x : Fin n) : Function.Injective (label x) := by
  intro u v h
  unfold label at h
  split_ifs at h <;> exact Fin.ext (by omega)
def stamp (i : Word n) (S : Pool n) (x : Fin n) := (read i S).map (label x)
def tag (i : Word n) (S : Pool n) (x : Fin n) :=
  let l := stamp i (insert x S) x
  UMajor.major l % l.length
@[simp] lemma stamp_len : (stamp i S x).length = S.card := by simp [stamp]
lemma tag_lt (hx : x ∉ S) : tag i S x < S.card+1 := by
  unfold tag
  dsimp only
  rw [stamp_len,card_insert_of_notMem hx]
  exact Nat.mod_lt _ (by omega)
lemma tag_restore (_hx : x ∉ S) (hy : y ∈ insert x S)
    (h : Same i j ((insert x S).erase y)) (e : tag i S x = tag j S x) :
    Same i j (insert x S) := by
  have mem (a : Word n) : label x y ∈ stamp a (insert x S) x :=
    List.mem_map_of_mem (read_mem.mpr hy)
  have eq : (stamp i (insert x S) x).erase (label x y) =
      (stamp j (insert x S) x).erase (label x y) := by
    have eq := read_same h
    rw [read_erase,read_erase] at eq
    unfold stamp
    rw [← List.map_erase (label_inj x),← List.map_erase (label_inj x),eq]
  have answer := UMajor.unique (read_nd.map (label_inj x)) (read_nd.map (label_inj x))
    (mem i) (mem j) (by simp) eq e
  exact same_read ((List.map_injective_iff.mpr (label_inj x)) answer)
end UPoint

namespace UPoint
open Finset UBound
variable {n : ℕ} {i j : Word n} {S T : Pool n} {x y z h k : Fin n}
def Side (i j : Word n) (x y : Fin n) :=
  (pos i x < pos i y ↔ pos j x < pos j y)
lemma sd_sym (s : Side i j x y) : Side i j y x := by
  by_cases eq : x = y
  · subst y; exact s
  have ei : pos i x ≠ pos i y := fun a => eq (pos_inj i a)
  have ej : pos j x ≠ pos j y := fun a => eq (pos_inj j a)
  unfold Side at *
  omega
lemma npos (u : Word n) (hx : x ∉ S) (hy : y ∈ S) : pos u x ≠ pos u y :=
  fun e => hx ((pos_inj u e).symm ▸ hy)
lemma ins (e : Same i j S) (s : ∀ y ∈ S, Side i j x y) : Same i j (insert x S) := by
  intro u hu v hv
  rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hv with rfl|b
  · simp
  · exact s _ b
  · exact sd_sym (s _ a)
  · exact e _ a _ b
def Cross (i j : Word n) (z h : Fin n) :=
  pos i z < pos i h ∧ pos j h < pos j z
lemma Cross.ne (e : Cross i j z h) : z ≠ h := by
  intro h; subst_vars; exact lt_irrefl _ e.1
lemma Cross.flip (e : Cross i j z h) : ¬ Side i j z h :=
  fun s => lt_asymm (s.mp e.1) e.2
lemma cross_other (e : Cross i j z h) (eq : Same i j (S.erase z)) (hs : h ∈ S)
    (hy : y ∈ S) (ny : y ≠ z) (no : ¬ Cross i j z y) : Side i j z y := by
  have a := eq h (mem_erase.mpr ⟨e.ne.symm,hs⟩) y (mem_erase.mpr ⟨ny,hy⟩)
  have bi : pos i z ≠ pos i y := fun a => ny (pos_inj i a).symm
  have bj : pos j z ≠ pos j y := fun a => ny (pos_inj j a).symm
  unfold Side; unfold Cross at *
  omega
def Bad (i j : Word n) (S : Pool n) (h x : Fin n) :=
  x ∉ S ∧ (∀ y ∈ S, y ≠ h → Side i j x y) ∧ ¬ Side i j x h
lemma tag_gap (e : Same i j (S.erase z)) (sz : z ∈ S) (fail : ¬ Same i j S)
    (hx : x ∉ S) (t : tag i S x = tag j S x) :
    ∃ h ∈ S, h ≠ z ∧ ¬ Side i j x h := by
  by_contra! all
  have r := ins (x:=x) e (fun y hy => all y (mem_erase.mp hy).2 (mem_erase.mp hy).1)
  have xz : z ≠ x := fun e => hx (e ▸ sz)
  rw [← erase_insert_of_ne xz.symm] at r
  exact fail ((tag_restore hx (mem_insert_of_mem sz) r t).mono (subset_insert _ _))
lemma unique_cross (sz : z ∈ S) (sh : h ∈ S) (e : Same i j (S.erase z))
    (a : Cross i j z h)
    (one : ∀ y ∈ S, Cross i j z y → y = h) : Same i j (S.erase h) := by
  have r : Same i j ((S.erase h).erase z) :=
    e.mono (erase_subset_erase _ (erase_subset _ _))
  have w := ins (x:=z) r (by
    intro y hy
    obtain ⟨nz,m⟩ := mem_erase.mp hy
    obtain ⟨nh,s⟩ := mem_erase.mp m
    exact cross_other a e sh s nz (fun c => nh (one y s c)))
  rw [insert_erase (mem_erase.mpr ⟨a.ne,sz⟩)] at w
  exact w
end UPoint

namespace UPoint
open Finset UBound
variable {n : ℕ} {i j : Word n} {S U V : Pool n} {x y z h k : Fin n}
lemma cross_rank (sz : z ∈ S) (sh : h ∈ S) (a : Cross i j z h)
    (bad : Bad i j S h x) :
    (pos i x < pos i z ∧ pos j h < pos j x ∧ pos j x < pos j z) ∨
    (pos i z < pos i x ∧ pos i x < pos i h ∧ pos j z < pos j x) := by
  have e := bad.2.1 z sz a.ne
  have f := bad.2.2
  have n1 := npos i bad.1 sh
  have n2 := npos j bad.1 sh
  have n3 := npos i bad.1 sz
  have n4 := npos j bad.1 sz
  unfold Cross at a
  unfold Side at *
  omega
lemma rank_sep (sz : z ∈ S) (sh : h ∈ S) (sk : k ∈ S) (a : Cross i j z h)
    (b : Cross i j z k) (u : Bad i j S h x) (v : Bad i j S k y) (ne : k ≠ h) :
    pos i x < pos i z ↔ ¬ pos i y < pos i z := by
  have t := cross_rank sz sh a u
  have w := cross_rank sz sk b v
  have s := u.2.1 k sk ne
  have r := v.2.1 h sh ne.symm
  unfold Cross at a b
  unfold Side at s r
  omega
lemma four {a b c d : Fin n} (m : ∀ y, y ∈ S ↔
      y ∈ U ∨ y = a ∨ y = b ∨ y = c ∨ y = d ∨ y ∈ V)
    (e : ∀ y ∈ U, pos i y < pos i a)
    (f : pos i a < pos i b) (g : pos i b < pos i c) (h : pos i c < pos i d)
    (k : ∀ y ∈ V, pos i d < pos i y) :
    read i S = read i U ++ a :: b :: c :: d :: read i V := by
  refine read_ext (by intro y; simp [m]) ?_
  rw [List.pairwise_append]
  refine ⟨read_pw,?_,?_⟩
  · simp only [List.pairwise_cons, List.mem_cons, read_mem, read_pw, and_true]
    grind
  intro y hy x hx
  have r := e y (read_mem.mp hy)
  simp only [List.mem_cons,read_mem] at hx
  grind
def band (i : Word n) (S : Pool n) : List ℕ := (read i S).map fun x => x.val+1
lemma stamp_four {a b c d : Fin n} (m : read i S = read i U ++ a :: b :: c :: d :: read i V)
    (u : x ∉ U) (v : x ∉ V) :
    stamp i S x = band i U ++ label x a :: label x b :: label x c :: label x d :: band i V := by
  have aux (T : Pool n) (hn : x ∉ T) : (read i T).map (label x) = band i T := by
    apply List.map_congr_left
    intro y hy
    have e : y ≠ x := fun a => hn (a ▸ read_mem.mp hy)
    simp [label,e]
  simp only [stamp,m,List.map_append,List.map_cons,aux U u,aux V v]
end UPoint

namespace UPoint
open Finset UBound
variable {n : ℕ} {i j : Word n} {S U V : Pool n} {x y z h k : Fin n}

lemma two_cross (sz : z ∈ S) (sh : h ∈ S) (sk : k ∈ S) (e : Same i j (S.erase z))
    (a : Cross i j z h) (b : Cross i j z k) (ne : k ≠ h)
    (u : Bad i j S h x) (v : Bad i j S k y)
    (fst : pos i x < pos i z)
    (all : ∀ w ∈ S, Cross i j z w → w = h ∨ w = k)
    (tx : tag i S x = tag j S x) (ty : tag i S y = tag j S y) : False := by
  let U := S.filter fun w => pos i w < pos i z
  let V := S.filter fun w => pos j z < pos j w
  have xe := cross_rank sz sh a u
  have ye := cross_rank sz sk b v
  have last := (rank_sep sz sh sk a b u v ne).mp fst
  have cx := u.2.1 k sk ne
  have cy := v.2.1 h sh ne.symm
  have xk := npos j u.1 sk
  have yh := npos i v.1 sh
  have ah := a.1
  have ak := b.1
  have bh := a.2
  have bk := b.2
  unfold Side at cx cy
  have before : pos i h < pos i y ∧ pos j x < pos j k := by omega
  have rel (w : Fin n) (sw : w ∈ S) (nz : w ≠ z) (nh : w ≠ h) (nk : w ≠ k) :
      Side i j z w ∧ Side i j x w ∧ Side i j y w ∧ Side i j h w ∧ Side i j k w := by
    have mz := mem_erase.mpr ⟨nz,sw⟩
    exact ⟨cross_other a e sh sw nz (fun c => (all _ sw c).elim nh nk), u.2.1 _ sw nh,
      v.2.1 _ sw nk,e h (mem_erase.mpr ⟨a.ne.symm,sh⟩) _ mz,
      e k (mem_erase.mpr ⟨b.ne.symm,sk⟩) _ mz⟩
  have left (w : Fin n) (hw : w ∈ U) :
      pos i w < pos i x ∧ pos j w < pos j h := by
    obtain ⟨sw,l⟩ := mem_filter.mp hw
    have g := rel w sw (by intro r; subst w; omega) (by intro r; subst w; omega)
      (by intro r; subst w; omega)
    have xi := npos i u.1 sw
    have hj : pos j w ≠ pos j h := by
      intro r; have := pos_inj j r; subst w; omega
    simp only [Side] at g
    omega
  have right (w : Fin n) (hw : w ∈ V) :
      pos i k < pos i w ∧ pos j y < pos j w := by
    obtain ⟨sw,l⟩ := mem_filter.mp hw
    have g := rel w sw (by intro r; subst w; omega) (by intro r; subst w; omega)
      (by intro r; subst w; omega)
    have ki : pos i w ≠ pos i k := by
      intro r; have := pos_inj i r; subst w; omega
    simp only [Side] at g
    omega
  have shape (w : Fin n) : w ∈ S ↔ w ∈ U ∨ w = z ∨ w = h ∨ w = k ∨ w ∈ V := by
    simp only [U,V,mem_filter]
    constructor
    · intro sw
      by_cases wz : w = z
      · exact .inr (.inl wz)
      have wi : pos i w ≠ pos i z := fun a => wz (pos_inj i a)
      have wj : pos j w ≠ pos j z := fun a => wz (pos_inj j a)
      by_cases c : Cross i j z w
      · exact (all w sw c).elim (fun h => .inr (.inr (.inl h)))
          (fun h => .inr (.inr (.inr (.inl h))))
      unfold Cross at c
      grind
    rintro (p|rfl|rfl|rfl|p)
    · exact p.1
    · exact sz
    · exact sh
    · exact sk
    exact p.1
  have xu : x ∉ U := fun m => u.1 (mem_filter.mp m).1
  have xv : x ∉ V := fun m => u.1 (mem_filter.mp m).1
  have yu : y ∉ U := fun m => v.1 (mem_filter.mp m).1
  have yv : y ∉ V := fun m => v.1 (mem_filter.mp m).1
  have pre : band j U = band i U := by
    unfold band
    rw [read_same (e.mono (T:=U) (fun w hw => mem_erase.mpr
      ⟨fun r => by subst w; exact lt_irrefl _ (mem_filter.mp hw).2,(mem_filter.mp hw).1⟩))]
  have post : band j V = band i V := by
    unfold band
    rw [read_same (e.mono (T:=V) (fun w hw => mem_erase.mpr
      ⟨fun r => by subst w; exact lt_irrefl _ (mem_filter.mp hw).2,(mem_filter.mp hw).1⟩))]
  have ix : read i (insert x S) = read i U ++ x :: z :: h :: k :: read i V :=
    four (by intro w; simp only [mem_insert,shape, or_left_comm])
      (fun w hw => (left w hw).1) fst ah (by omega) (fun w hw => (right w hw).1)
  have jx : read j (insert x S) = read j U ++ h :: x :: k :: z :: read j V :=
    four (by intro w; simp only [mem_insert,shape, or_left_comm])
      (fun w hw => (left w hw).2) (by omega) (by omega) bk (fun w hw => (mem_filter.mp hw).2)
  have iy : read i (insert y S) = read i U ++ z :: h :: y :: k :: read i V :=
    four (by intro w; simp only [mem_insert,shape, or_left_comm])
      (fun w hw => (mem_filter.mp hw).2) ah (by omega) (by omega) (fun w hw => (right w hw).1)
  have jy : read j (insert y S) = read j U ++ h :: k :: z :: y :: read j V :=
    four (by intro w; simp only [mem_insert,shape, or_left_comm])
      (fun w hw => (left w hw).2) (by omega) bk (by omega) (fun w hw => (right w hw).2)
  have zkb : z.val+1 ≠ k.val+1 := fun f => b.ne (Fin.ext (Nat.succ.inj f))
  have zx : z ≠ x := fun a => u.1 (a ▸ sz)
  have hx : h ≠ x := fun a => u.1 (a ▸ sh)
  have kx : k ≠ x := fun a => u.1 (a ▸ sk)
  have zy : z ≠ y := fun a => v.1 (a ▸ sz)
  have hy : h ≠ y := fun a => v.1 (a ▸ sh)
  have ky : k ≠ y := fun a => v.1 (a ▸ sk)
  simp only [tag,stamp_four ix xu xv,stamp_four jx xu xv,stamp_four iy yu yv,stamp_four jy yu yv,
    pre,post,label,zx,hx,kx,zy,hy,ky,↓reduceIte,List.length_append,List.length_cons] at tx ty
  apply UMajor.two_no_collision (band i U) (band i V) _ (h.val+1) _
    (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) zkb
  · rw [show (band i U).length + 4 + (band i V).length =
        (band i U).length + ((band i V).length + 1 + 1 + 1 + 1) by omega]
    exact tx
  · rw [show (band i U).length + 4 + (band i V).length =
        (band i U).length + ((band i V).length + 1 + 1 + 1 + 1) by omega]
    exact ty

end UPoint

namespace UPoint
open Finset UBound
variable {n : ℕ} {i j : Word n} {S : Pool n} {x y z h k : Fin n}
lemma clean_cross (sz : z ∈ S) (e : Same i j (S.erase z))
    (sh : h ∈ S) (a : Cross i j z h)
    (tags : ∀ x ∉ S, tag i S x = tag j S x) :
    ∃ u ∈ S, Cross i j z u ∧ ∀ x, ¬ Bad i j S u x := by
  have fail : ¬ Same i j S := fun H => a.flip (H _ sz _ sh)
  by_contra! bad
  obtain ⟨x,hx⟩ := bad h sh a
  by_cases one : ∀ y ∈ S, Cross i j z y → y = h
  · obtain ⟨t,st,th,ht⟩ := tag_gap (unique_cross sz sh e a one) sh fail hx.1 (tags _ hx.1)
    exact ht (hx.2.1 _ st th)
  push Not at one
  obtain ⟨k,sk,b,ne⟩ := one
  obtain ⟨y,hy⟩ := bad k sk b
  have sides := rank_sep sz sh sk a b hx hy ne
  have all (w : Fin n) (sw : w ∈ S) (c : Cross i j z w) : w = h ∨ w = k := by
    by_contra! no
    obtain ⟨r,hr⟩ := bad w sw c
    have xw := rank_sep sz sh sw a c hx hr no.1
    have yw := rank_sep sz sk sw b c hy hr no.2
    omega
  by_cases left : pos i x < pos i z
  · exact two_cross sz sh sk e a b ne hx hy left all (tags _ hx.1) (tags _ hy.1)
  · exact two_cross sz sk sh e b a ne.symm hy hx (by omega)
      (fun w sw c => (all w sw c).symm) (tags _ hy.1) (tags _ hx.1)
end UPoint

namespace UPoint
open Finset UBound
variable {n : ℕ} {i j : Word n} {S : Pool n} {x y z h k : Fin n}

def Safe (i j : Word n) (S : Pool n) :=
  ∀ e : Word n, (∀ x ∈ S, e x = x) → S.card ≤ ulam_lcs n i (j.trans e)

lemma large {u v : Word n} (cnt : S.card ≤ ulam_lcs n u v) :
    ∃ T : Pool n, S.card ≤ T.card ∧ Same u v T := by
  classical
  let Q := (univ : Finset (Pool n)).filter (Same u v)
  have ne : Q.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Same]⟩⟩
  obtain ⟨T,m,t⟩ := Q.exists_max_image card ne
  have eq : ulam_lcs n u v = Q.sup card := by
    unfold ulam_lcs
    apply congrArg (fun W : Finset (Pool n) => W.sup Finset.card)
    ext A
    simp only [Q,mem_filter,Same,pos,Fin.lt_def]
  rw [eq] at cnt
  exact ⟨T,cnt.trans (Finset.sup_le t),(mem_filter.mp m).2⟩

lemma unique_color {u v : Word n} {T : Pool n} (r : Fin n → Fin n) (e : Same u v T)
    (c : ∀ x y, r x = r y → (pos u x < pos u y ↔ pos v y < pos v x)) :
    Set.InjOn r (T : Set (Fin n)) := by
  intro x hx y hy eq
  apply pos_inj u
  have s := e _ hx _ hy
  have d := e _ hy _ hx
  have w := c _ _ eq
  omega

lemma forbidden (safe : Safe i j S)
    (sz : z ∈ S) (e : Same i j (S.erase z)) (sh : h ∈ S) (a : Cross i j z h)
    (tags : ∀ x ∉ S, tag i S x = tag j S x) : False := by
  classical
  have fail : ¬ Same i j S := fun H => a.flip (H _ sz _ sh)
  obtain ⟨k,sk,b,clean⟩ := clean_cross sz e sh a tags
  have choices (x : Fin n) : ∃ t ∈ S.erase z, (x ∈ S → t = if x = z then k else x) ∧
      (x ∉ S → ¬Side i j x t ∧ (t = k → ¬Side i j x z)) := by
    by_cases u : x ∈ S
    · by_cases eq : x = z
      · exact ⟨k,mem_erase.mpr ⟨b.ne.symm,sk⟩,by simp [eq],fun q => (q u).elim⟩
      exact ⟨x,mem_erase.mpr ⟨eq,u⟩,by simp [eq],fun q => (q u).elim⟩
    by_cases f : ∀ y ∈ S, y ≠ k → Side i j x y
    · exact (clean x ⟨u,f,fun s => by
        obtain ⟨y,sy,_,p⟩ := tag_gap e sz fail u (tags _ u)
        exact p (if q : y = k then q.symm ▸ s else f _ sy q)⟩).elim
    push Not at f
    obtain ⟨y,sy,ne,t⟩ := f
    by_cases yz : y = z
    · obtain ⟨l,sl,lz,off⟩ := tag_gap e sz fail u (tags _ u)
      exact ⟨l,mem_erase.mpr ⟨lz,sl⟩,fun q => (u q).elim,fun _ =>
        ⟨off,fun _ => yz ▸ t⟩⟩
    exact ⟨y,mem_erase.mpr ⟨yz,sy⟩,fun q => (u q).elim,fun _ => ⟨t,fun q => (ne q).elim⟩⟩
  choose r hr old new using choices
  have anch (x) (xs : x ∈ S) (y) (ys : y ∈ S) (eq : r x = r y) :
      pos i x < pos i y ↔ pos j y < pos j x := by
    have hk := b.1
    have kh := b.2
    rw [old _ xs,old _ ys] at eq
    split_ifs at eq <;> subst_vars <;> omega
  have cuts (x) (hx : x ∉ S) :
      (S.filter fun y => r y = r x ∧ pos i y < pos i x).card =
      (S.filter fun y => r y = r x ∧ pos j x < pos j y).card := by
    apply congrArg card
    refine filter_congr fun y hy => and_congr_right fun ry => ?_
    have ne : ¬ Side i j x y := by
      rw [old _ hy] at ry
      split at ry
      · exact (by subst y; exact (new x hx).2 ry.symm)
      exact ry.symm ▸ (new x hx).1
    have ni := npos i hx hy
    unfold Side at ne
    omega
  obtain ⟨p,fix,rev⟩ := reverse_gap_extend i j S r anch cuts
  obtain ⟨T,cardT,agree⟩ := large (safe p fix)
  have lt := card_lt_card (erase_ssubset sz)
  have ct : T.card ≤ (S.erase z).card :=
    card_le_card_of_injOn r (fun x _ => hr x) (unique_color r agree rev)
  omega
end UPoint

namespace UPoint
open Finset UBound
variable {n : ℕ} {i j : Word n} {S : Pool n} {x y z h k : Fin n}

lemma puncture (safe : Safe i j S) (fail : ¬Same i j S) :
    ∃ z ∈ S, Same i j (S.erase z) := by
  classical
  have ex : ∃ x : Fin n, x ∉ S := by
    by_contra! all
    obtain ⟨T,ct,h⟩ := large (safe (Equiv.refl _) (by simp))
    have sub : T ⊆ S := fun x _ => all x
    rw [eq_of_subset_of_card_le sub ct] at h
    exact fail h
  obtain ⟨x,hx⟩ := ex
  let r (a : Fin n) := if a ∈ S then a else x
  have anchors (a) (ha : a ∈ S) (b) (hb : b ∈ S) (eq : r a = r b) :
      pos i a < pos i b ↔ pos j b < pos j a := by
    simp only [r,if_pos ha,if_pos hb] at eq
    simp [eq]
  have cuts (a) (ha : a ∉ S) :
      (S.filter fun y => r y = r a ∧ pos i y < pos i a).card =
      (S.filter fun y => r y = r a ∧ pos j a < pos j y).card := by
    apply congrArg card
    refine filter_congr fun y hy => ?_
    have ne : y ≠ x := fun f => hx (f ▸ hy)
    simp [r,ha,hy,ne]
  obtain ⟨p,fix,rev⟩ := reverse_gap_extend i j S r anchors cuts
  obtain ⟨T,ct,ord⟩ := large (safe p fix)
  have un := unique_color r ord rev
  have one : (T \ S).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => un (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 ?_
    simp [r,(mem_sdiff.mp ha).2,(mem_sdiff.mp hb).2]
  have ss : Same i j (S ∩ T) := by
    have posJ (a) (ha : a ∈ S) : pos (j.trans p) a = pos j a := by
      have eq : p.symm a = a := by apply p.injective; rw [p.apply_symm_apply,fix a ha]
      simp [pos,eq]
    intro a ha b hb
    simpa only [posJ a (mem_inter.mp ha).1,posJ b (mem_inter.mp hb).1] using
      ord a (mem_inter.mp ha).2 b (mem_inter.mp hb).2
  have left : (S \ T).card ≤ 1 := by
    have L := card_sdiff_add_card_inter S T
    have R := card_sdiff_add_card_inter T S
    rw [inter_comm] at R
    omega
  have diff : ¬ S ⊆ T := fun sub => fail (ss.mono (subset_inter (Subset.refl _) sub))
  obtain ⟨z,hz,nz⟩ := not_subset.mp diff
  refine ⟨z,hz,ss.mono (fun w hw => ?_)⟩
  obtain ⟨ne,sw⟩ := mem_erase.mp hw
  refine mem_inter.mpr ⟨sw,?_⟩
  by_contra notin
  exact ne (card_le_one.mp left w (mem_sdiff.mpr ⟨sw,notin⟩) z (mem_sdiff.mpr ⟨hz,nz⟩))

lemma recover (s : Safe i j S) (r : Safe j i S)
    (tags : ∀ x ∉ S, tag i S x = tag j S x) : Same i j S := by
  by_contra fail
  obtain ⟨z,sz,e⟩ := puncture s fail
  have diff : ∃ h ∈ S.erase z, ¬ Side i j z h := by
    by_contra! all
    have g := ins e all
    rw [insert_erase sz] at g
    exact fail g
  obtain ⟨h,hh,no⟩ := diff
  obtain ⟨ne,sh⟩ := mem_erase.mp hh
  have ni : pos i z ≠ pos i h := fun m => ne (pos_inj i m).symm
  have nj : pos j z ≠ pos j h := fun m => ne (pos_inj j m).symm
  unfold Side at no
  by_cases f : pos i z < pos i h
  · exact forbidden s sz e sh ⟨f,by omega⟩ tags
  exact forbidden r sz e.symm sh ⟨by omega,by omega⟩ (fun x hx => (tags _ hx).symm)

end UPoint

namespace UPoint
open Finset UBound
variable {n : ℕ} {i j : Word n} {S : Pool n} {x y : Fin n}

lemma equal_slot (hx : x ∉ S) (hy : y ∉ S) (e : ∀ z ∈ S, pos i z < pos i x ↔ pos i z < pos i y) :
    tag i S x = tag i S y := by
  let L := S.filter fun z => pos i z < pos i x
  let R := S \ L
  have desc (w : Fin n) (hw : w ∉ S) (f : ∀ z ∈ S, pos i z < pos i x ↔ pos i z < pos i w) :
      stamp i (insert w S) w = band i L ++ 0 :: band i R := by
    have l (z) (hz : z ∈ L) : pos i z < pos i w :=
      (f _ (mem_filter.mp hz).1).mp (mem_filter.mp hz).2
    have r (z) (hz : z ∈ R) : pos i w < pos i z := by
      obtain ⟨zs,nl⟩ := mem_sdiff.mp hz
      exact lt_of_le_of_ne (not_lt.mp (fun a => nl (mem_filter.mpr ⟨zs,(f z zs).mpr a⟩)))
        (npos i hw zs)
    have shape : read i (insert w S) = read i L ++ w :: read i R := by
      refine read_ext (by intro z; simp only [List.mem_append,List.mem_cons,read_mem,mem_insert,
        R,L,mem_sdiff,mem_filter]; tauto) ?_
      rw [List.pairwise_append,List.pairwise_cons]
      refine ⟨read_pw,⟨fun z hz => r z (read_mem.mp hz),read_pw⟩,?_⟩
      intro a ha b hb
      have la := l a (read_mem.mp ha)
      rcases List.mem_cons.mp hb with rfl|rb
      · exact la
      exact la.trans (r _ (read_mem.mp rb))
    have aux (T : Pool n) (ht : T ⊆ S) : (read i T).map (label w) = band i T := by
      apply List.map_congr_left
      intro z hz
      have ne : z ≠ w := fun a => hw (a ▸ ht (read_mem.mp hz))
      simp [label,ne]
    unfold stamp
    rw [shape,List.map_append,List.map_cons,aux L (filter_subset _ _),aux R sdiff_subset]
    simp [label]
  unfold tag
  rw [desc _ hx (fun _ _ => Iff.rfl),desc _ hy e]

lemma position_order (s : Same i j S) (tags : ∀ x ∉ S, tag i S x = tag j S x)
    (tie : ∀ x ∉ S, ∀ y ∉ S, tag i S x = tag i S y →
       (pos i x < pos i y ↔ pos j x < pos j y)) : i = j := by
  have with_one (x) (hx : x ∉ S) : Same i j (insert x S) := by
    apply tag_restore hx (mem_insert_self _ _) _ (tags _ hx)
    rw [erase_insert hx]
    exact s
  have ord : Same i j univ := by
    intro x _ y _
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · exact s _ hx _ hy
      exact with_one y hy _ (mem_insert_of_mem hx) _ (mem_insert_self _ _)
    by_cases hy : y ∈ S
    · exact with_one x hx _ (mem_insert_self _ _) _ (mem_insert_of_mem hy)
    by_cases e : ∀ z ∈ S, pos i z < pos i x ↔ pos i z < pos i y
    · exact tie _ hx _ hy (equal_slot hx hy e)
    push Not at e
    obtain ⟨z,zs,bad⟩ := e
    have a := with_one x hx z (mem_insert_of_mem zs) x (mem_insert_self _ _)
    have b := with_one y hy z (mem_insert_of_mem zs) y (mem_insert_self _ _)
    omega
  exact fill i j ∅ (by simpa using ord) (by simp)
end UPoint

namespace UPoint
open Finset UBound
variable {n : ℕ} {i j : Word n} {S : Pool n} {x y : Fin n}

def prior (i : Word n) (S : Pool n) (x y : Fin n) : Prop :=
  tag i S x < tag i S y ∨ (tag i S x = tag i S y ∧ pos i x < pos i y)
instance (i : Word n) (S : Pool n) (x y : Fin n) : Decidable (prior i S x y) := by
  unfold prior
  infer_instance
def front (i : Word n) (S : Pool n) (x : Fin n) : Pool n :=
  (univ \ S).filter fun y => prior i S y x
def addr (i : Word n) (S : Pool n) (x : Fin n) := tag i S x + (front i S x).card
lemma addr_lt (hx : x ∉ S) : addr i S x < n := by
  have cnt : (univ \ S).card + S.card = n := by
    rw [card_sdiff_add_card_eq_card (subset_univ S),card_univ,Fintype.card_fin]
  have lt : (front i S x).card < (univ \ S).card := by
    refine card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩,?_⟩)
    intro m; have l := (mem_filter.mp m).2; unfold prior at l; omega
  have := tag_lt (i:=i) hx
  unfold addr
  omega
lemma addr_order (hx : x ∉ S) (hy : y ∉ S) :
    addr i S x < addr i S y ↔ prior i S x y := by
  have mono (u v : Fin n) (hu : u ∉ S) (e : prior i S u v) : addr i S u < addr i S v := by
    have sub : front i S u ⊆ front i S v := by
      intro z hz
      obtain ⟨m,b⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨m,by unfold prior at *; omega⟩
    have lt : (front i S u).card < (front i S v).card := by
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨u,mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _,hu⟩,e⟩,by intro m; have l := (mem_filter.mp m).2; unfold prior at l; omega⟩)
    unfold addr
    unfold prior at e
    omega
  refine ⟨fun a => ?_,mono _ _ hx⟩
  have ne : pos i x ≠ pos i y := fun m => a.ne (congrArg _ (pos_inj i m))
  have no : ¬ prior i S y x := fun e => a.asymm (mono _ _ hy e)
  unfold prior at *
  omega
def pack (i : Word n) (S : Pool n) : ↥(univ \ S) ↪ Fin n where
  toFun u := ⟨addr i S u.val,addr_lt (mem_sdiff.mp u.property).2⟩
  inj' := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    have h : addr i S x = addr i S y := congrArg Fin.val e
    have u := (mem_sdiff.mp hx).2
    have v := (mem_sdiff.mp hy).2
    have a := addr_order (i:=i) u v
    have b := addr_order (i:=i) v u
    have eq : pos i x = pos i y := by unfold prior at a b; omega
    exact Subtype.ext (pos_inj i eq)

lemma pack_inj (s : Safe i j S) (r : Safe j i S) (eq : pack i S = pack j S) : i = j := by
  have val (x : Fin n) (hx : x ∉ S) : addr i S x = addr j S x := by
    let w : ↥(univ \ S) := ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩
    change ((pack i S) w).val = ((pack j S) w).val
    rw [eq]
  have ord (x) (hx : x ∉ S) (y) (hy : y ∉ S) :
      prior i S x y ↔ prior j S x y := by
    rw [← addr_order hx hy, ← addr_order hx hy,val _ hx,val _ hy]
  have tags (x) (hx : x ∉ S) : tag i S x = tag j S x := by
    have f : front i S x = front j S x :=
      filter_congr fun y hy => ord y (mem_sdiff.mp hy).2 x hx
    have h := val x hx
    unfold addr at h
    rw [f] at h
    omega
  apply position_order (recover s r tags) tags
  intro x hx y hy t
  have a := ord x hx y hy
  have xx := tags x hx
  have := tags y hy
  unfold prior at a
  omega
end UPoint

theorem ulam_relabeling_anticode {n d : ℕ} (F : Finset (Equiv.Perm (Fin n)))
    (A : Finset (Fin n)) (ha : A.card + d = n)
    (cross : ∀ i ∈ F, ∀ j ∈ F, ∀ e : Equiv.Perm (Fin n),
      (∀ x ∈ A, e x = x) → n - d ≤ ulam_lcs n i (j.trans e)) :
    F.card ≤ n.descFactorial d := by
  classical
  have sz : (Finset.univ \ A).card = d := by
    have t := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ,Fintype.card_fin] at t
    omega
  have safe (i) (hi : i ∈ F) (j) (hj : j ∈ F) : UPoint.Safe i j A := by
    intro e h
    rw [show A.card = n-d by omega]
    exact cross i hi j hj e h
  have inj : Set.InjOn (fun i => UPoint.pack i A) (F : Set (Equiv.Perm (Fin n))) :=
    fun i hi j hj => UPoint.pack_inj (safe _ hi _ hj) (safe _ hj _ hi)
  have bound := Finset.card_le_univ (F.image fun i => UPoint.pack i A)
  rw [Finset.card_image_of_injOn inj,Fintype.card_embedding_eq,Fintype.card_fin,
    Fintype.card_coe,sz] at bound
  exact bound
