import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeObservers
import AFTD.Kb.GameTheoryEconomics.Ef1FourCompatibleMajorities
import AFTD.Kb.GameTheoryEconomics.Ef1FourNestedReservations
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_balanced_observers

Topic: fair_division   Node: 6fc7b76a2e20

Provenance: original. Related work: Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Strengthening the three-observer route to OP-4560. Compare the balanced two-deletion theorem https://arxiv.org/abs/2612.29275 and the three-slot result https://arxiv.org/abs/2608.09437. The size bounds have slack and one of four slots remains unassigned.

For every natural m and three arbitrary real valuations on subsets of Fin m there exists a four-slot board p with all of the following properties. First, p is complete. Second, p has the three-cut form EfCap.Shape, meaning it extends an alternating board on m+7 positions after restricting to the first m. The outer cut switches the low binary digit for the row. Each row cut switches the second digit for the slot. Holes may be filled arbitrarily. Third, for every slot a the cardinality of bag p a is at least (m−5)/4 and at most (m+1)/4+2, using truncated subtraction and integer division. Fourth, there exists an injection f of the three observers into the four slots. For every observer i and every slot j the value of bag p (f i) is at least the value of bag p j, or some item of the union can be erased from both bundles to give this inequality.
-/

namespace EfAlt
open EfBox Finset
open EfWalk (Board Active LeftRow Hole rename avoid pt_clear Face Extends Complete
  pending mem_pending turn_faces)
open EfTag (ghost end_rows)

variable {m : ℕ}
set_option maxHeartbeats 1500000

/-- Within each row the second binary digit sets the initial slot.
Only the item at the moving cut crosses to the other slot. -/
abbrev FirstCut (i n : ℕ) : Prop :=
  (n < i ∧ (n / 2) % 2 = 1) ∨ (¬ n < i ∧ (n / 2) % 2 = 0)

def place (x : Tick) (n : ℕ) (a b : Col) : Option Col :=
  if Hole x n then none else some (if FirstCut x.1 n then a else b)

def board (m : ℕ) (u v w : Tick) : Board m := fun g =>
  if Hole u g.val then none
  else if LeftRow u.1 g.val then place v g.val 0 1 else place w g.val 2 3

def paint (L : Board m → Col) : Paint := fun u v w => L (board m u v w)

lemma place_point (i n : ℕ) (a b : Col) :
    place (pt i) n a b = some (if FirstCut i n then a else b) := by
  rw [place, if_neg (pt_clear i n)] <;> rfl

lemma place_map (σ : Col → Col) (x : Tick) (n : ℕ) (a b : Col) :
    (place x n a b).map σ = place x n (σ a) (σ b) := by
  unfold place
  split_ifs <;> rfl

lemma board_outer (m : ℕ) (v w : Tick) :
    board m (pt m) v w = rename outer (board m (pt 0) w v) := by
  funext g
  have bound := g.isLt
  have rev : LeftRow m g.val ↔ ¬ LeftRow 0 g.val := by unfold LeftRow; omega
  simp only [board, rename, pt_clear, if_false]
  change (if LeftRow m g.val then place v g.val 0 1 else place w g.val 2 3) =
    (if LeftRow 0 g.val then place w g.val 0 1 else place v g.val 2 3).map outer
  by_cases e : LeftRow 0 g.val
  · have no := mt rev.mp (not_not.mpr e)
    rw [if_neg no, if_pos e, place_map] <;> rfl
  rw [if_pos (rev.mpr e), if_neg e, place_map] <;> rfl

lemma reverse_cut {n : ℕ} (hn : n < m) : FirstCut m n ↔ ¬ FirstCut 0 n := by
  unfold FirstCut
  omega

lemma board_first (m : ℕ) (u w : Tick) :
    board m u (pt m) w = rename first (board m u (pt 0) w) := by
  funext g
  unfold rename board
  by_cases h : Hole u g.val
  · simp only [if_pos h] <;> rfl
  simp only [if_neg h]
  by_cases e : LeftRow u.1 g.val
  · simp only [if_pos e, place_point]
    by_cases c : FirstCut 0 g.val
    · rw [if_neg (mt (reverse_cut g.isLt).mp (not_not.mpr c)), if_pos c] <;> rfl
    rw [if_pos ((reverse_cut g.isLt).mpr c), if_neg c] <;> rfl
  simp only [if_neg e, place_map] <;> rfl

lemma board_second (m : ℕ) (u v : Tick) :
    board m u v (pt m) = rename second (board m u v (pt 0)) := by
  funext g
  unfold rename board
  by_cases h : Hole u g.val
  · simp only [if_pos h] <;> rfl
  simp only [if_neg h]
  by_cases e : LeftRow u.1 g.val
  · simp only [if_pos e, place_map] <;> rfl
  simp only [if_neg e, place_point]
  by_cases c : FirstCut 0 g.val
  · rw [if_neg (mt (reverse_cut g.isLt).mp (not_not.mpr c)), if_pos c] <;> rfl
  rw [if_pos ((reverse_cut g.isLt).mpr c), if_neg c] <;> rfl

lemma face_place {x y : Tick} {n : ℕ} {a b s : Col}
    (h : Face x y) (e : place y n a b = some s) :
    place x n a b = some s := by
  have ny : ¬ Hole y n := by
    intro d
    rw [place, if_pos d] at e
    cases e
  obtain ⟨nx,cmp⟩ := h.keep ny
  simpa only [place, if_neg nx, if_neg ny, FirstCut, cmp] using e

lemma board_extends {u v w u' v' w' : Tick}
    (hu : Face u u') (hv : Face v v') (hw : Face w w') :
    Extends (board m u v w) (board m u' v' w') := by
  intro g s e
  have nu : ¬ Hole u' g.val := by
    intro d
    rw [board, if_pos d] at e
    cases e
  obtain ⟨nx,cmp⟩ := hu.keep nu
  have eq : LeftRow u.1 g.val ↔ LeftRow u'.1 g.val := by simp only [LeftRow, cmp]
  rw [board, if_neg nx]
  rw [board, if_neg nu] at e
  by_cases y : LeftRow u'.1 g.val
  · rw [if_pos (eq.mpr y)]
    rw [if_pos y] at e
    exact face_place hv e
  rw [if_neg (mt eq.mp y)]
  rw [if_neg y] at e
  exact face_place hw e

lemma complete_pt (m i j k : ℕ) : Complete (board m (pt i) (pt j) (pt k)) := by
  intro g
  rw [board, if_neg (pt_clear i _)]
  split
  · exact ⟨_, place_point _ _ _ _⟩
  exact ⟨_, place_point _ _ _ _⟩

lemma pending_index {u v w : Tick} {g : Fin m} (h : board m u v w g = none) :
    g.val = u.1 ∨ g.val = v.1 ∨ g.val = w.1 := by
  by_contra! ne
  have nu : ¬Hole u g.val := fun e => ne.1 e.2.symm
  have nv : ¬Hole v g.val := fun e => ne.2.1 e.2.symm
  have nw : ¬Hole w g.val := fun e => ne.2.2 e.2.symm
  simp only [board, if_neg nu, place, if_neg nv, if_neg nw] at h
  split at h <;> cases h

lemma pending_bound (m : ℕ) (u v w : Tick) : (pending (board m u v w)).card ≤ 3 := by
  have sub : (pending (board m u v w)).image Fin.val ⊆ ({u.1,v.1,w.1} : Finset ℕ) := by
    intro n hn
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hn
    simpa only [mem_insert, mem_singleton] using pending_index (mem_pending.mp hg)
  have e := card_le_card sub
  rw [card_image_of_injective _ Fin.val_injective] at e
  exact e.trans card_le_three

lemma chain (m : ℕ) {i j k : ℕ} {a b c x y z r s t : Tick}
    (ha : Turn i a b c) (hx : Turn j x y z) (hr : Turn k r s t) :
    Complete (board m a x r) ∧
    Extends (board m a x r) (board m b y s) ∧
    Extends (board m b y s) (board m c z t) ∧
    Extends (board m c z t) (board m (bar i) (bar j) (bar k)) ∧
    (pending (board m (bar i) (bar j) (bar k))).card ≤ 3 ∧
    (∀ g : Fin m, board m (bar i) (bar j) (bar k) g = none →
      g.val = i ∨ g.val = j ∨ g.val = k) := by
  obtain ⟨a₁,a₂,a₃⟩ := turn_faces ha
  obtain ⟨x₁,x₂,x₃⟩ := turn_faces hx
  obtain ⟨r₁,r₂,r₃⟩ := turn_faces hr
  refine ⟨?_,board_extends a₁ x₁ r₁,board_extends a₂ x₂ r₂,board_extends a₃ x₃ r₃,
    pending_bound _ _ _ _,fun _ e => pending_index e⟩
  rcases ha.1 with e|e <;> rcases hx.1 with d|d <;> rcases hr.1 with f|f <;>
    rw [e,d,f] <;> exact complete_pt _ _ _ _

lemma active (u v w : Tick) : Active (ghost (board (m+7) u v w)) := by
  obtain ⟨l,r⟩ := end_rows m u.1
  obtain ⟨g,gu,gv,gm,gl⟩ :=
    avoid (P := fun n => m ≤ n ∧ LeftRow u.1 n) v.1 l
  obtain ⟨h,hu,hw,hm,hr⟩ :=
    avoid (P := fun n => m ≤ n ∧ ¬LeftRow u.1 n) w.1 r
  have ng : ¬Hole u g.val := fun e => gu e.2.symm
  have nv : ¬Hole v g.val := fun e => gv e.2.symm
  have nh : ¬Hole u h.val := fun e => hu e.2.symm
  have nw : ¬Hole w h.val := fun e => hw e.2.symm
  refine ⟨g,h,(if FirstCut v.1 g.val then 0 else 1),(if FirstCut w.1 h.val then 2 else 3),?_,?_,?_,?_⟩
  · simp only [ghost,if_neg (not_lt_of_ge gm),board,if_neg ng,if_pos gl,place,if_neg nv]
  · simp only [ghost,if_neg (not_lt_of_ge hm),board,if_neg nh,if_neg hr,place,if_neg nw]
  · split <;> decide
  split <;> decide

end EfAlt

namespace EfCap
open EfBox Finset
open EfWalk (Board LeftRow Hole unpad bag mem_bag pending mem_pending)
open EfAlt (FirstCut)

set_option maxHeartbeats 1500000
variable {m : ℕ}

def cap (m : ℕ) := (m+1)/4 + 2

namespace Upper

/-- Include the inner hole of the slot's own row along with the slot.
The pair containing the inner cut may have either parity. -/
def Good (u t : Tick) (a : Col) (n : ℕ) : Prop :=
  ¬ Hole u n ∧ (LeftRow u.1 n ↔ a.val < 2) ∧
    (t.1 = n ∨ (FirstCut t.1 n ↔ a.val % 2 = 0))

def Legal (a : Col) (j b : ℕ) : Prop :=
  b = j ∨ (b < j ∧ b % 2 ≠ a.val % 2) ∨ (j < b ∧ b % 2 = a.val % 2)

lemma legal {u t : Tick} {a : Col} {n : ℕ} (h : Good u t a n) :
    Legal a (t.1/2) (n/2) := by
  rcases h.2.2 with e|e
  · exact .inl (congrArg (fun x : ℕ => x/2) e.symm)
  unfold Legal
  by_cases c : a.val % 2 = 0
  · have s := e.mpr c
    unfold FirstCut at s
    omega
  have s := mt e.mp c
  unfold FirstCut at s
  omega

/-- Pair numbers are odd then even for the first slot, and even then
odd for the second. Round up only in the latter suffix. -/
def digit (a : Col) (j b : ℕ) : ℕ :=
  if a.val % 2 = 0 ∨ b < j then b/2 else (b+1)/2

lemma digit_lt {a : Col} {j b c : ℕ} (hb : Legal a j b) (hc : Legal a j c)
    (e : b < c) : digit a j b < digit a j c := by
  unfold Legal at hb hc
  unfold digit
  split_ifs <;> omega

/-- Only a cut without a hole can put both members of a pair in the
same row. Reserve one extra rank for the suffix in that case. -/
def quota (u : Tick) : ℕ := if u.2 = true then 0 else 1
def extra (u : Tick) (n : ℕ) : ℕ := if n < u.1 then 0 else quota u

lemma extra_lt {u t : Tick} {a : Col} {x y : ℕ}
    (hx : Good u t a x) (hy : Good u t a y) (lt : x < y) (eq : x/2 = y/2) :
    extra u x < extra u y := by
  have same := hx.2.1.trans hy.2.1.symm
  have cross : x < u.1 ∧ u.1 = y := by
    by_cases h : LeftRow u.1 x
    · have h' := same.mp h
      unfold LeftRow at h h'
      omega
    have h' := mt same.mpr h
    unfold LeftRow at h h'
    omega
  have off : u.2 ≠ true := fun h => hy.1 ⟨h,cross.2⟩
  simp only [extra,if_pos cross.1,if_neg (show ¬y < u.1 by omega),quota,if_neg off] <;> decide

def number (u t : Tick) (a : Col) (n : ℕ) : ℕ :=
  digit a (t.1/2) (n/2) + extra u n

lemma number_lt {u t : Tick} {a : Col} {x y : ℕ}
    (hx : Good u t a x) (hy : Good u t a y) (lt : x < y) :
    number u t a x < number u t a y := by
  unfold number
  rcases lt_or_eq_of_le (show x/2 ≤ y/2 by omega) with h|h
  · have one := digit_lt (legal hx) (legal hy) h
    have two : extra u x ≤ extra u y := by unfold extra; split_ifs <;> omega
    exact Nat.add_lt_add_of_lt_of_le one two
  rw [h]
  exact Nat.add_lt_add_left (extra_lt hx hy lt h) _

lemma good_count (u t : Tick) (a : Col) (S : Finset ℕ)
    (h : ∀ n ∈ S, n < m ∧ Good u t a n) :
    S.card ≤ (m+1)/4 + quota u + 1 := by
  have inj : Set.InjOn (number u t a) S := by
    intro x hx y hy e
    rcases lt_trichotomy x y with l|l|l
    · exact ((number_lt (h x hx).2 (h y hy).2 l).ne e).elim
    · exact l
    exact ((number_lt (h y hy).2 (h x hx).2 l).ne e.symm).elim
  have sub : S.image (number u t a) ⊆ range ((m+1)/4 + quota u + 1) := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    have lt := (h n hn).1
    apply mem_range.mpr
    unfold number digit extra
    split_ifs <;> omega
  have upper := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at upper
  exact upper

/-- The remaining pending items are at the other inner cut and
possibly at the outer cut, which then needs no extra rank. -/
def exceptions (u r : Tick) : Finset ℕ :=
  if u.2 = true then {u.1,r.1} else {r.1}

lemma exc_count (u r : Tick) : (exceptions u r).card + quota u ≤ 2 := by
  by_cases h : u.2 = true
  · rw [exceptions,if_pos h,quota,if_pos h,Nat.add_zero]
    exact card_le_two
  rw [exceptions,if_neg h,quota,if_neg h,card_singleton] <;> decide

lemma inner_exc {u r : Tick} {n : ℕ} (e : r.1 = n) : n ∈ exceptions u r := by
  subst n
  unfold exceptions
  split <;> simp

def own (v w : Tick) (a : Col) := if a.val < 2 then v else w
def other (v w : Tick) (a : Col) := if a.val < 2 then w else v

lemma hit {u v w : Tick} {a : Col} {g : Fin m}
    (h : g ∈ bag (unpad (EfAlt.board (m+7) u v w)) a) :
    Good u (own v w a) a g.val := by
  have e := mem_bag.mp h
  change (if Hole u g.val then none else if LeftRow u.1 g.val then
    EfAlt.place v g.val 0 1 else EfAlt.place w g.val 2 3) = some a at e
  have no : ¬Hole u g.val := by
    intro hole
    rw [if_pos hole] at e
    cases e
  refine ⟨no,?_⟩
  rw [if_neg no] at e
  by_cases row : LeftRow u.1 g.val
  · rw [if_pos row,EfAlt.place] at e
    by_cases hole : Hole v g.val
    · rw [if_pos hole] at e
      cases e
    rw [if_neg hole] at e
    by_cases f : FirstCut v.1 g.val
    · rw [if_pos f] at e
      rw [← Option.some.inj e]
      exact ⟨iff_of_true row (by decide),.inr (iff_of_true f (by decide))⟩
    rw [if_neg f] at e
    rw [← Option.some.inj e]
    exact ⟨iff_of_true row (by decide),.inr (iff_of_false f (by decide))⟩
  rw [if_neg row,EfAlt.place] at e
  by_cases hole : Hole w g.val
  · rw [if_pos hole] at e
    cases e
  rw [if_neg hole] at e
  by_cases f : FirstCut w.1 g.val
  · rw [if_pos f] at e
    rw [← Option.some.inj e]
    exact ⟨iff_of_false row (by decide),.inr (iff_of_true f (by decide))⟩
  rw [if_neg f] at e
  rw [← Option.some.inj e]
  exact ⟨iff_of_false row (by decide),.inr (iff_of_false f (by decide))⟩

lemma place_none {t : Tick} {n : ℕ} {x y : Col} (h : EfAlt.place t n x y = none) :
    t.1 = n := by
  by_cases e : Hole t n
  · exact e.2
  rw [EfAlt.place,if_neg e] at h
  cases h

lemma gap {u v w : Tick} (a : Col) {g : Fin m}
    (h : g ∈ pending (unpad (EfAlt.board (m+7) u v w))) :
    Good u (own v w a) a g.val ∨ g.val ∈ exceptions u (other v w a) := by
  have e := mem_pending.mp h
  change (if Hole u g.val then none else if LeftRow u.1 g.val then
    EfAlt.place v g.val 0 1 else EfAlt.place w g.val 2 3) = none at e
  by_cases hole : Hole u g.val
  · right
    rw [exceptions,if_pos hole.1,← hole.2]
    exact mem_insert_self _ _
  rw [if_neg hole] at e
  by_cases row : LeftRow u.1 g.val
  · rw [if_pos row] at e
    by_cases ha : a.val < 2
    · rw [own,if_pos ha]
      exact .inl ⟨hole,iff_of_true row ha,.inl (place_none e)⟩
    rw [other,if_neg ha]
    exact .inr (inner_exc (place_none e))
  rw [if_neg row] at e
  by_cases ha : a.val < 2
  · rw [other,if_pos ha]
    exact .inr (inner_exc (place_none e))
  rw [own,if_neg ha]
  exact .inl ⟨hole,iff_of_false row ha,.inl (place_none e)⟩

end Upper

open Upper in
lemma upper {m : ℕ} (u v w : Tick) :
    let p := unpad (EfAlt.board (m+7) u v w)
    ∀ a, (bag p a).card + ((pending p).card - 1) ≤ cap m := by
  classical
  intro p a
  let S := (range m).filter (Good u (own v w a) a)
  let E := exceptions u (other v w a)
  have size : S.card ≤ (m+1)/4 + quota u + 1 := by
    apply good_count u (own v w a) a
    intro n hn
    exact ⟨mem_range.mp (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
  have exc : E.card + quota u ≤ 2 := exc_count _ _
  have quota_le : quota u ≤ 1 := by unfold quota; split <;> decide
  have sub : (bag p a).image Fin.val ⊆ S := by
    intro n hn
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr g.isLt,hit (u:=u) (v:=v) (w:=w) hg⟩
  have wide : (bag p a ∪ pending p).image Fin.val ⊆ S ∪ E := by
    intro n hn
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hn
    apply mem_union.mpr
    rcases mem_union.mp hg with b|b
    · exact .inl (sub (mem_image.mpr ⟨g,b,rfl⟩))
    rcases gap (u:=u) (v:=v) (w:=w) a b with c|c
    · exact .inl (mem_filter.mpr ⟨mem_range.mpr g.isLt,c⟩)
    exact .inr c
  have dis : Disjoint (bag p a) (pending p) := by
    apply disjoint_left.mpr
    intro g hg h
    have e := (mem_bag.mp hg).symm.trans (mem_pending.mp h)
    cases e
  have one := card_le_card sub
  have two := (card_le_card wide).trans (card_union_le _ _)
  rw [card_image_of_injective _ Fin.val_injective] at one
  rw [card_image_of_injective _ Fin.val_injective,card_union_of_disjoint dis] at two
  unfold cap
  omega

end EfCap

namespace EfCap
open EfBox Finset
open EfWalk (Board LeftRow Hole unpad bag mem_bag)
open EfAlt (FirstCut)

set_option maxHeartbeats 1500000
variable {m : ℕ}

/-- Each good block contributes at least one distinct item to the slot. -/
lemma block_count (p : Board m) (a : Col) (k : ℕ) (bad : Finset ℕ)
    (h : ∀ q : ℕ, q < k → q ∉ bad → ∃ g ∈ bag p a, g.val / 4 = q) :
    k ≤ (bag p a).card + bad.card := by
  let f (g : Fin m) := g.val / 4
  have sub : range k ⊆ (bag p a).image f ∪ bad := by
    intro q hq
    apply mem_union.mpr
    by_cases b : q ∈ bad
    · exact .inr b
    exact .inl (mem_image.mpr (h q (mem_range.mp hq) b))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at le
  exact le.trans (Nat.add_le_add_right card_image_le _)

/-- Slot zero can miss the blocks of both cuts. Count the partial last
block too. If neither cut is there or later, its first item suffices. -/
lemma hit_zero (m i j q : ℕ) (hq : q < (m+3)/4)
    (hi : q ≠ min (i/4) ((m-1)/4)) (hj : q ≠ min (j/4) ((m-1)/4)) :
    ∃ n : ℕ, n < m ∧ n/4 = q ∧ n ≠ i ∧ n ≠ j ∧ LeftRow i n ∧ FirstCut j n := by
  have ci : i < 4*q ∨ (4*q+3 < i ∧ 4*q+3 < m) := by omega
  have cj : j < 4*q ∨ (4*q+3 < j ∧ 4*q+3 < m) := by omega
  rcases ci with c|c <;> rcases cj with d|d
  · exact ⟨4*q, by unfold LeftRow FirstCut; omega⟩
  · exact ⟨4*q+2, by unfold LeftRow FirstCut; omega⟩
  · exact ⟨4*q+1, by unfold LeftRow FirstCut; omega⟩
  exact ⟨4*q+3, by unfold LeftRow FirstCut; omega⟩

/-- Slot one gets a witness in every full block outside the outer cut. -/
lemma hit_one (m i j q : ℕ) (hq : q < m/4) (hi : q ≠ i/4) :
    ∃ n : ℕ, n < m ∧ n/4 = q ∧ n ≠ i ∧ n ≠ j ∧ LeftRow i n ∧ ¬ FirstCut j n := by
  by_cases c : i < 4*q
  · by_cases d : 4*q < j
    · exact ⟨4*q, by unfold LeftRow FirstCut; omega⟩
    exact ⟨4*q+2, by unfold LeftRow FirstCut; omega⟩
  by_cases d : 4*q+1 < j
  · exact ⟨4*q+1, by unfold LeftRow FirstCut; omega⟩
  exact ⟨4*q+3, by unfold LeftRow FirstCut; omega⟩

/-- Each pair of consecutive positions starting at an even index
has a right-row witness. Skip only the block of the inner cut. -/
lemma hit_two (m i j q : ℕ) (hq : q < m/4) (hj : q ≠ j/4) :
    ∃ n : ℕ, n < m ∧ n/4 = q ∧ n ≠ i ∧ n ≠ j ∧ ¬ LeftRow i n ∧ FirstCut j n := by
  by_cases d : j < 4*q
  · by_cases c : 4*q < i
    · exact ⟨4*q, by unfold LeftRow FirstCut; omega⟩
    exact ⟨4*q+1, by unfold LeftRow FirstCut; omega⟩
  by_cases c : 4*q+2 < i
  · exact ⟨4*q+2, by unfold LeftRow FirstCut; omega⟩
  exact ⟨4*q+3, by unfold LeftRow FirstCut; omega⟩

lemma hit_three (m i j q : ℕ) (hq : q < m/4) (hj : q ≠ j/4) :
    ∃ n : ℕ, n < m ∧ n/4 = q ∧ n ≠ i ∧ n ≠ j ∧ ¬ LeftRow i n ∧ ¬ FirstCut j n := by
  by_cases d : j < 4*q
  · by_cases c : 4*q+2 < i
    · exact ⟨4*q+2, by unfold LeftRow FirstCut; omega⟩
    exact ⟨4*q+3, by unfold LeftRow FirstCut; omega⟩
  by_cases c : 4*q < i
  · exact ⟨4*q, by unfold LeftRow FirstCut; omega⟩
  exact ⟨4*q+1, by unfold LeftRow FirstCut; omega⟩

lemma lower {m : ℕ} (u v w : Tick) :
    let p := unpad (EfAlt.board (m+7) u v w)
    ∀ a, (m - 5)/4 ≤ (bag p a).card := by
  intro p a
  have read (n : ℕ) (hn : n < m) (nu : n ≠ u.1) :
      p ⟨n,hn⟩ = if LeftRow u.1 n then EfAlt.place v n 0 1 else EfAlt.place w n 2 3 := by
    have hu : ¬ Hole u n := fun h => nu h.2.symm
    exact if_neg hu
  have small (a : Col) (x : ℕ)
      (h : ∀ q : ℕ, q < m/4 → q ≠ x → ∃ g ∈ bag p a, g.val / 4 = q) :
      (m-5)/4 ≤ (bag p a).card := by
    have count := block_count p a (m/4) {x}
      (fun q hq ne => h q hq (fun e => ne (mem_singleton.mpr e)))
    rw [card_singleton] at count
    omega
  have colors : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 :=
    (show ∀ c : Col, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by decide) a
  rcases colors with rfl|rfl|rfl|rfl
  · let bad : Finset ℕ := {min (u.1/4) ((m-1)/4), min (v.1/4) ((m-1)/4)}
    have count : (m+3)/4 ≤ (bag p 0).card + bad.card := by
      apply block_count
      intro q hq ne
      simp only [bad,mem_insert,mem_singleton,not_or] at ne
      obtain ⟨n,hn,b,nu,nv,l,c⟩ := hit_zero m u.1 v.1 q hq ne.1 ne.2
      have hv : ¬ Hole v n := fun h => nv h.2.symm
      refine ⟨⟨n,hn⟩,mem_bag.mpr ?_,b⟩
      rw [read n hn nu,if_pos l,EfAlt.place,if_neg hv,if_pos c]
    have pair : bad.card ≤ 2 := card_le_two
    omega
  · apply small 1 (u.1/4)
    intro q hq ne
    obtain ⟨n,hn,b,nu,nv,l,c⟩ := hit_one m u.1 v.1 q hq ne
    have hv : ¬ Hole v n := fun h => nv h.2.symm
    refine ⟨⟨n,hn⟩,mem_bag.mpr ?_,b⟩
    rw [read n hn nu,if_pos l,EfAlt.place,if_neg hv,if_neg c]
  · apply small 2 (w.1/4)
    intro q hq ne
    obtain ⟨n,hn,b,nu,nw,r,c⟩ := hit_two m u.1 w.1 q hq ne
    have hw : ¬ Hole w n := fun h => nw h.2.symm
    refine ⟨⟨n,hn⟩,mem_bag.mpr ?_,b⟩
    rw [read n hn nu,if_neg r,EfAlt.place,if_neg hw,if_pos c]
  apply small 3 (w.1/4)
  intro q hq ne
  obtain ⟨n,hn,b,nu,nw,r,c⟩ := hit_three m u.1 w.1 q hq ne
  have hw : ¬ Hole w n := fun h => nw h.2.symm
  refine ⟨⟨n,hn⟩,mem_bag.mpr ?_,b⟩
  rw [read n hn nu,if_neg r,EfAlt.place,if_neg hw,if_neg c]

end EfCap

namespace EfCap
open EfWalk EfBox Finset
open EfPoll (put put_here put_there put_bag)
set_option maxHeartbeats 1200000

variable {m : ℕ}

/-- A board obtained by filling in some or all of the cuts. -/
def Shape (p : Board m) : Prop :=
  ∃ u v w : Tick, Extends p (unpad (EfAlt.board (m+7) u v w))

def Room (p : Board m) (n : ℕ) : Prop :=
  Shape p ∧ ∀ a, (bag p a).card + n ≤ cap m

lemma geometry {m : ℕ} (u v w : Tick) :
    let p := unpad (EfAlt.board (m+7) u v w)
    Room p ((pending p).card - 1) :=
  ⟨⟨u,v,w,fun _ _ h => h⟩,upper u v w⟩

lemma Shape.fill {p : Board m} {g : Fin m} (r : Shape p) (hg : p g = none) (a : Col) :
    Shape (put p g a) := by
  obtain ⟨u,v,w,t⟩ := r
  refine ⟨u,v,w,?_⟩
  intro x b h
  have e := t x b h
  by_cases xg : x = g
  · subst x
    rw [hg] at e
    cases e
  exact (put_there xg).trans e

lemma fill_card {p : Board m} {g : Fin m} (hg : p g = none) (a : Col) :
    (bag (put p g a) a).card = (bag p a).card + 1 := by
  have fresh : g ∉ bag p a := by simp [mem_bag,hg]
  have eq : bag (put p g a) a = insert g (bag p a) := by
    ext x
    by_cases hx : x = g
    · subst x
      simp [mem_bag,put]
    simp [mem_bag,put,hx]
  rw [eq,card_insert_of_notMem fresh]

lemma Room.fill {p : Board m} {g : Fin m} {n : ℕ} {a : Col}
    (r : Room p n) (hg : p g = none) (free : (bag p a).card + n < cap m) :
    Room (put p g a) n := by
  refine ⟨r.1.fill hg a,?_⟩
  intro c
  by_cases e : c = a
  · subst c
    rw [fill_card hg]
    omega
  rw [put_bag hg e]
  exact r.2 c

lemma Room.one {p : Board m} {g : Fin m} {n : ℕ} (r : Room p (n+1)) (hg : p g = none)
    (a : Col) : Room (put p g a) n := by
  have less : Room p n := by
    refine ⟨r.1,?_⟩
    intro c
    have := r.2 c
    omega
  apply less.fill hg
  have := r.2 a
  omega

lemma Room.two {p : Board m} {g h : Fin m} {a b : Col}
    (r : Room p 1) (hg : p g = none) (hh : put p g a h = none) (ab : a ≠ b) :
    Room (put (put p g a) h b) 0 := by
  have first : Room (put p g a) 0 := r.one (n := 0) hg a
  apply first.fill hh
  rw [put_bag hg ab.symm]
  have := r.2 b
  omega

lemma free_slot (p : Board m) : ∃ a, (bag p a).card < cap m := by
  have dis (i j : Col) (ij : i ≠ j) : Disjoint (bag p i) (bag p j) := by
    apply disjoint_left.mpr
    intro x h0 h1
    exact ij (Option.some.inj ((mem_bag.mp h0).symm.trans (mem_bag.mp h1)))
  have cross : Disjoint (bag p 0 ∪ bag p 1) (bag p 2 ∪ bag p 3) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨dis _ _ (by decide),dis _ _ (by decide)⟩,dis _ _ (by decide),dis _ _ (by decide)⟩
  have total := card_le_univ ((bag p 0 ∪ bag p 1) ∪ (bag p 2 ∪ bag p 3))
  rw [card_union_of_disjoint cross,card_union_of_disjoint (dis 0 1 (by decide)),
    card_union_of_disjoint (dis 2 3 (by decide)),Fintype.card_fin] at total
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  unfold cap at *
  omega

lemma Room.finish {p : Board m} {g : Fin m} (r : Room p 0) (hg : p g = none) :
    ∃ a, Room (put p g a) 0 := by
  obtain ⟨a,ha⟩ := free_slot p
  exact ⟨a,r.fill hg (by simpa using ha)⟩

end EfCap

namespace EfCap
open EfWalk EfBox Finset
open EfPoll (Accept Pop put put_here put_there swap put_bag put_erase put_pending put_size complete approve away weak_two unused fourth)
open EfSeats (Many)
set_option maxHeartbeats 1100000
variable {m : ℕ} {α : Type} [LinearOrder α]

def Lost (v : Values m) : Prop :=
  ∀ p : Board m, Complete p → Room p 0 →
    ¬ ∃ s : Fin 3 → Col, Function.Injective s ∧ ∀ i, Accept v p i (s i)

structure Rule (m : ℕ) (α : Type) [LinearOrder α] where
  v : Values m
  rate : Board m → Fin 3 → Col → α
  inj : ∀ p i, Function.Injective (rate p i)
  localize : ∀ {p q i s}, bag p s = bag q s → rate p i s = rate q i s
  weak : ∀ {p i s t}, rate p i s ≤ rate p i t → v i (bag p s) ≤ v i (bag p t)
  lost : Lost v

def Top (e : Rule m α) (p : Board m) (i : Fin 3) (a : Col) :=
  ∀ b, e.rate p i b ≤ e.rate p i a

def Win (e : Rule m α) (p : Board m) (a : Col) := Many (fun i => Top e p i a)

variable {e : Rule m α} {p q : Board m} {i : Fin 3} {a b c : Col} {g h : Fin m}

lemma put_rate (e : Rule m α) (i : Fin 3) (hg : p g = none) (d : b ≠ a) :
    e.rate (put p g a) i b = e.rate p i b := e.localize (put_bag hg d)

lemma top_exists (e : Rule m α) (p : Board m) (i : Fin 3) : ∃ a, Top e p i a := by
  obtain ⟨a,_,h⟩ := exists_max_image univ (e.rate p i) univ_nonempty
  exact ⟨a,fun b => h b (mem_univ _)⟩

lemma Top.lt (t : Top e p i a) (ne : b ≠ a) : e.rate p i b < e.rate p i a :=
  lt_of_le_of_ne (t b) (fun h => ne (e.inj p i h))

lemma Top.unique (t : Top e p i a) (u : Top e p i b) : a = b :=
  e.inj p i (le_antisymm (u _) (t _))

lemma Win.unique (t : Win e p a) (u : Win e p b) : a = b := by
  obtain ⟨_,h,k⟩ := Many.meet t u
  exact h.unique k

lemma Top.accept (t : Top e p i a) : Accept e.v p i a :=
  fun b => .inl (e.weak (t b))

lemma Win.pop (w : Win e p a) : Pop e.v p a :=
  Many.mono w fun _ h => h.accept

lemma Top.one (t : Top e p i a) (hg : p g = none) (d : Col) :
    Accept e.v (put p g d) i a := fun b => approve hg d _ _ _ _ (e.weak (t b))

lemma Win.one (w : Win e p a) (hg : p g = none) (d : Col) :
    Pop e.v (put p g d) a := Many.mono w fun _ t => t.one hg d

lemma Top.two (t : Top e p i a) (hg : p g = none) (hh : p h = none) (d : g ≠ h)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Accept e.v (put (put p g b) h c) i a :=
  weak_two (fun s => e.weak (t s)) hg hh d ab ac bc

lemma Win.two (w : Win e p a) (hg : p g = none) (hh : p h = none) (d : g ≠ h)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Pop e.v (put (put p g b) h c) a :=
  Many.mono w fun _ t => t.two hg hh d ab ac bc

lemma block {v : Values m} (lost : Lost v) (cp : Complete p) (room : Room p 0) (ab : a ≠ b)
    (wa : Pop v p a) (wb : Pop v p b) (t : Accept v p i c) : c = a ∨ c = b := by
  have alive (i : Fin 3) : ∃ a, Accept v p i a := by
    obtain ⟨s,_,hs⟩ := exists_max_image univ (fun a => v i (bag p a)) univ_nonempty
    exact ⟨s,fun b => .inl (hs b (mem_univ _))⟩
  exact EfSeats.squeeze _ alive (lost p cp room) ab wa wb i c t

lemma two_only {v : Values m} (lost : Lost v) (cp : Complete p) (room : Room p 0) (ab : a ≠ b)
    (wa : Pop v p a) (wb : Pop v p b) (wc : Pop v p c) : c = a ∨ c = b := by
  obtain ⟨_,_,_,t,_⟩ := wc
  exact block lost cp room ab wa wb t

lemma Win.fixed (ha : Win e p a) (hb : Win e q b)
    (ea : bag p a = bag q a) (eb : bag p b = bag q b) : a = b := by
  obtain ⟨i,x,y⟩ := Many.meet ha hb
  exact e.inj p i (le_antisymm (by rw [e.localize ea,e.localize eb]; exact y a) (x b))

lemma Win.step (w : Win e p a) (w' : Win e (put p g c) b) (hg : p g = none)
    (ac : a ≠ c) : b = a ∨ b = c := by
  by_cases bc : b = c
  · exact .inr bc
  exact .inl (w'.fixed w (put_bag hg bc) (put_bag hg ac))

lemma Win.dest (w : Win e p a) (w' : Win e (put p g c) b) (hg : p g = none)
    (ab : a ≠ b) : c = a ∨ c = b := by
  by_cases ac : a = c
  · exact .inl ac.symm
  exact .inr ((w.step w' hg ac).resolve_left ab.symm).symm

lemma inject_if_none (no : ¬ ∃ a, Win e p a) (f : Fin 3 → Col)
    (hf : ∀ i, Top e p i (f i)) : Function.Injective f := by
  intro i j h
  by_contra ne
  exact no ⟨_,i,j,ne,hf i,h.symm ▸ hf j⟩

lemma win_zero (e : Rule m α) (hp : Complete p) (room : Room p 0) : ∃ a, Win e p a := by
  by_contra no
  choose f hf using top_exists e p
  exact e.lost p hp room ⟨f,inject_if_none no f hf,fun i => (hf i).accept⟩

lemma win_one (e : Rule m α) (hp : (pending p).card = 1) (room : Room p 0) : ∃ a, Win e p a := by
  by_contra no
  choose f hf using top_exists e p
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (pending p).card by omega)
  have g := mem_pending.mp hx
  obtain ⟨a,ra⟩ := room.finish g
  exact e.lost (put p x a) (complete (by rw [put_size g,hp])) ra ⟨f,inject_if_none no f hf,
    fun i => (hf i).one g a⟩

lemma win_two (e : Rule m α) (hp : (pending p).card = 2) (room : Room p 1) : ∃ a, Win e p a := by
  by_contra no
  choose f hf using top_exists e p
  have inj := inject_if_none no f hf
  obtain ⟨d,hd⟩ := unused f
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (pending p).card by omega)
  have gx := mem_pending.mp hx
  let r := put p x d
  have hr : (pending r).card = 1 := by simp [r,put_size gx,hp]
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (pending r).card by omega)
  rw [show r = put p x d from rfl,put_pending,mem_erase] at hy
  have gy := mem_pending.mp hy.2
  have cp (b : Col) : Complete (put r y b) :=
    complete (by simp [r,put_size (away gx hy.1 d gy),put_size gx,hp])
  let F := put r y (f 0)
  have h1 : Accept e.v F 1 (f 1) :=
    (hf 1).two gx gy hy.1.symm (hd 1) (inj.ne (by decide)) (hd 0).symm
  have h2 : Accept e.v F 2 (f 2) :=
    (hf 2).two gx gy hy.1.symm (hd 2) (inj.ne (by decide)) (hd 0).symm
  have a0 : Accept e.v F 0 (f 0) ∨ Accept e.v F 0 d := by
    by_cases hv : e.v 0 (bag F d) ≤ e.v 0 (bag p (f 0))
    · left
      intro s
      by_cases sd : s = d
      · subst s
        right
        refine ⟨y,mem_union_left _ (mem_bag.mpr put_here),?_⟩
        have hy' := away gx hy.1 d gy
        change e.v 0 ((bag (put (put p x d) y (f 0)) d).erase y) ≤ _
        rw [put_erase hy',put_erase hy',put_bag gx (hd 0)]
        simpa [F,r,put_bag hy' (hd 0).symm] using hv
      apply approve (away gx hy.1 d gy)
      rw [put_bag gx sd,put_bag gx (hd 0)]
      exact e.weak (hf 0 s)
    right
    intro s
    by_cases sd : s = d
    · subst s; exact .inl le_rfl
    apply approve (away gx hy.1 d gy)
    rw [put_bag gx sd]
    have h : e.v 0 (bag p (f 0)) ≤ e.v 0 (bag (put p x d) d) := by
      simpa [F,r,put_bag (away gx hy.1 d gy) (hd 0).symm] using le_of_not_ge hv
    exact (e.weak (hf 0 s)).trans h
  have safe : Room F 0 := room.two gx (away gx hy.1 d gy) (hd 0).symm
  rcases a0 with a0|a0
  · exact e.lost F (cp _) safe (EfSeats.seat (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2)
      (by decide) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) a0 h1 h2)
  exact e.lost F (cp _) safe (EfSeats.seat (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2)
    (by decide) (hd 1).symm (hd 2) (inj.ne (by decide)) a0 h1 h2)

end EfCap

namespace EfCap
open EfWalk EfBox Finset
open EfPoll (Accept Pop put put_here put_there swap put_bag put_erase put_pending put_size complete approve away weak_two unused fourth)
open EfSeats (Many)
set_option maxHeartbeats 1500000
variable {m : ℕ} {α : Type} [LinearOrder α]

structure Trio (p : Board m) (x y z : Fin m) : Prop where
  hp : (pending p).card = 3
  hx : p x = none
  hy : p y = none
  hz : p z = none
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  room : Room p 2

variable {e : Rule m α} {p : Board m} {x y z : Fin m} {s t a b c d : Col}

lemma Trio.yxz (r : Trio p x y z) : Trio p y x z :=
  ⟨r.hp,r.hy,r.hx,r.hz,r.xy.symm,r.yz,r.xz,r.room⟩

lemma Trio.xzy (r : Trio p x y z) : Trio p x z y :=
  ⟨r.hp,r.hx,r.hz,r.hy,r.xz,r.xy,r.yz.symm,r.room⟩

lemma Trio.zyx (r : Trio p x y z) : Trio p z y x := r.yxz.xzy.yxz

lemma Trio.ymiss (r : Trio p x y z) (s : Col) : put p x s y = none :=
  away r.hx r.xy.symm s r.hy

lemma Trio.zmiss (r : Trio p x y z) (s t : Col) : put (put p x s) y t z = none :=
  away (r.ymiss s) r.yz.symm t (r.xzy.ymiss s)

lemma Trio.q (r : Trio p x y z) (e : Rule m α) (s : Col) :
    ∃ a, Win e (put p x s) a := win_two e (by rw [put_size r.hx,r.hp]) (r.room.one r.hx s)

lemma Trio.pair (r : Trio p x y z) (e : Rule m α) (s t : Col) :
    ∃ a, Win e (put (put p x s) y t) a :=
  win_one e (by rw [put_size (r.ymiss _),put_size r.hx,r.hp]) ((r.room.one r.hx s).one (r.ymiss s) t)

lemma Trio.safe (r : Trio p x y z) (s : Col) {t u : Col} (tu : t ≠ u) :
    Room (put (put (put p x s) y t) z u) 0 :=
  (r.room.one r.hx s).two (r.ymiss s) (r.zmiss s t) tu

lemma Trio.done (r : Trio p x y z) (s t u : Col) :
    Complete (put (put (put p x s) y t) z u) :=
  complete (by rw [put_size (r.zmiss _ _),put_size (r.ymiss _),put_size r.hx,r.hp])

/-- If the placements of two items change two distinct majorities
to a third, one cannot be a promotion while the other is a demotion. -/
lemma mixed (r : Trio p x y z) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u : Win e (put p x c) a) (v : Win e (put p y a) b)
    (w : Win e (put (put p x c) y a) c) : False := by
  obtain ⟨d,ad,bd,cd⟩ := fourth a b c
  obtain ⟨l,wl⟩ := r.xzy.pair e c d
  have bl : Pop e.v (put (put (put p x c) y a) z d) b := by
    rw [swap p r.xy]
    exact v.two (r.yxz.ymiss _) (r.yxz.xzy.ymiss _) r.xz bc bd cd
  have cl := w.one (r.zmiss _ _) d
  have ll : Pop e.v (put (put (put p x c) y a) z d) l := by
    rw [swap _ r.yz]
    exact wl.one (r.xzy.zmiss _ _) a
  have h := two_only e.lost (r.done c a d) (r.safe c ad) bc bl cl ll
  rcases u.step wl (r.xzy.ymiss _) ad with h'|h' <;>
    subst l <;> first | exact (ac (h.resolve_left ab)).elim | exact (cd.symm (h.resolve_left bd.symm)).elim

structure Cross (e : Rule m α) (p : Board m) (x y : Fin m) (a b c : Col) : Prop where
  u : Win e (put p x b) a
  v : Win e (put p y a) b
  w : Win e (put (put p x b) y a) c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

variable {r : Trio p x y z}

lemma Cross.rev (h : Cross e p x y a b c) (xy : x ≠ y) : Cross e p y x b a c := by
  refine ⟨h.v,h.u,?_,h.ab.symm,h.bc,h.ac⟩
  rw [swap p xy.symm]
  exact h.w

/-- Putting the last item on either remaining slot must promote it.
The argument treats the two slots in turn. -/
lemma Cross.lastD (h : Cross e p x y a b c) (r : Trio p x y z)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) : Win e (put p z d) d := by
  obtain ⟨i,hi⟩ := r.xzy.pair e b d
  obtain ⟨j,hj⟩ := r.yxz.xzy.pair e a d
  have pi : Pop e.v (put (put (put p x b) y a) z d) i := by
    rw [swap _ r.yz]
    exact hi.one (r.xzy.zmiss _ _) _
  have pj : Pop e.v (put (put (put p x b) y a) z d) j := by
    rw [swap p r.xy,swap _ r.xz]
    exact hj.one (r.yxz.xzy.zmiss _ _) _
  have pc := h.w.one (r.zmiss _ _) d
  have ii := h.u.step hi (r.xzy.ymiss _) ad
  have jj := h.v.step hj (r.yxz.xzy.ymiss _) bd
  have ic : i ≠ c := by rcases ii with e'|e' <;> subst i; exact h.ac; exact cd.symm
  have ji := (two_only e.lost (r.done b a d) (r.safe b ad) ic pi pc pj).resolve_right
    (by rcases jj with e'|e' <;> subst j; exact h.bc; exact cd.symm)
  subst j
  have id : i = d := by
    rcases ii with f|f
    · subst i; exact jj.resolve_left h.ab
    exact f
  subst i
  obtain ⟨k,hk⟩ := r.zyx.q e d
  rw [swap p r.xz] at hi
  rw [swap p r.yz] at hj
  by_cases kb : k = b
  · subst k
    have l := hk.step hj (r.zyx.ymiss _) h.ab.symm
    exact (ad.symm (l.resolve_left bd.symm)).elim
  rw [← (hk.step hi (r.zyx.xzy.ymiss _) kb).resolve_right bd.symm] at hk
  exact hk

lemma Cross.forceC (h : Cross e p x y a b c) (r : Trio p x y z)
    (w : Win e (put (put p x b) z c) c) : Win e (put p z c) c := by
  obtain ⟨t,ht⟩ := r.zyx.q e c
  have tb : t ≠ b := by
    intro u
    subst t
    exact mixed r.zyx.xzy h.ab.symm h.bc h.ac ht h.u (by rw [swap p r.xz.symm]; exact w)
  rw [swap p r.xz] at w
  have ct := (ht.step w (r.zyx.xzy.ymiss _) tb).resolve_right h.bc.symm
  rw [← ct] at ht
  exact ht

lemma Cross.lastC (h : Cross e p x y a b c) (r : Trio p x y z) :
    Win e (put p z c) c := by
  obtain ⟨i,hi⟩ := r.xzy.pair e b c
  obtain ⟨j,hj⟩ := r.yxz.xzy.pair e a c
  rcases h.u.step hi (r.xzy.ymiss _) h.ac with u|u
  · subst i
    rcases h.v.step hj (r.yxz.xzy.ymiss _) h.bc with v|v
    · subst j
      have pa : Pop e.v (put (put (put p x b) y a) z c) a := by
        rw [swap _ r.yz]
        exact hi.one (r.xzy.zmiss _ _) _
      have pb : Pop e.v (put (put (put p x b) y a) z c) b := by
        rw [swap p r.xy,swap _ r.xz]
        exact hj.one (r.yxz.xzy.zmiss _ _) _
      have bad := two_only e.lost (r.done b a c) (r.safe b h.ac) h.ab pa pb (h.w.one (r.zmiss _ _) c)
      exact (h.bc.symm (bad.resolve_left h.ac.symm)).elim
    subst j
    exact (h.rev r.xy).forceC r.yxz hj
  subst i
  exact h.forceC r hi

/-- The observer common to both majorities can keep the preferred
of the two modified slots when the other receives the third item. -/
lemma Cross.move (h : Cross e p x y a b c) (r : Trio p x y z)
    (i : Fin 3) (ua : Top e (put p x b) i a)
    (pref : e.v i (bag (put p x b) b) ≤ e.v i (bag (put p y a) a)) :
    Cross e p z y a b c := by
  let F := put (put (put p x b) y a) z b
  have aa : Accept e.v F i a := by
    intro k
    by_cases kb : k = b
    · subst k
      apply approve (r.zmiss _ _)
      rw [put_bag (r.ymiss b) h.ab.symm,swap p r.xy,put_bag (r.yxz.ymiss a) h.ab]
      exact pref
    unfold F
    rw [swap _ r.yz]
    apply approve (r.xzy.zmiss _ _)
    rw [put_bag (r.xzy.ymiss b) kb,put_bag (r.xzy.ymiss b) h.ab]
    exact e.weak (ua k)
  obtain ⟨k,hk⟩ := r.yxz.xzy.pair e a b
  have kb : k ≠ b := by
    intro hit
    subst k
    have pb : Pop e.v F b := by
      unfold F
      rw [swap p r.xy,swap _ r.xz]
      exact hk.one (r.yxz.xzy.zmiss _ _) b
    have bad := block e.lost (r.done b a b) (r.safe b h.ab) h.bc pb (h.w.one (r.zmiss _ _) b) aa
    exact h.ac (bad.resolve_left h.ab)
  have kc : k = c := by
    have ww := h.w
    rw [swap p r.xy] at ww
    exact hk.fixed ww
      ((put_bag (r.yxz.xzy.ymiss _) kb).trans (put_bag (r.yxz.ymiss _) kb).symm)
      ((put_bag (r.yxz.xzy.ymiss _) h.bc.symm).trans (put_bag (r.yxz.ymiss _) h.bc.symm).symm)
  subst k
  rw [swap p r.yz] at hk
  obtain ⟨q,hq⟩ := r.zyx.q e b
  have qa : q = a := by
    by_contra qa
    have cq := (hq.step hk (r.zyx.ymiss _) qa).resolve_right h.ac.symm
    subst q
    exact h.ac (h.u.fixed hq
      ((put_bag r.hx h.ab).trans (put_bag r.hz h.ab).symm)
      ((put_bag r.hx h.bc.symm).trans (put_bag r.hz h.bc.symm).symm))
  subst q
  exact ⟨hq,h.v,hk,h.ab,h.ac,h.bc⟩

lemma Cross.impossibleAux (h : Cross e p x y a b c) (r : Trio p x y z)
    (k : Cross e p z y a b c) : False := by
  obtain ⟨d,ad,bd,cd⟩ := fourth a b c
  have qc := k.lastC r.zyx
  have qd := h.lastD r ad bd cd
  have pc := qc.two (r.ymiss _) (r.xzy.ymiss _) r.yz h.ac.symm cd ad
  have pb : Pop e.v (put (put (put p x c) y a) z d) b := by
    rw [swap p r.xy]
    exact h.v.two (r.yxz.ymiss _) (r.yxz.xzy.ymiss _) r.xz h.bc bd cd
  have pd : Pop e.v (put (put (put p x c) y a) z d) d := by
    rw [swap _ r.yz,swap p r.xz]
    exact qd.two (r.zyx.xzy.ymiss _) (r.zyx.ymiss _) r.xy cd.symm ad.symm h.ac.symm
  have bad := two_only e.lost (r.done c a d) (r.safe c ad) h.bc pb pc pd
  exact cd.symm (bad.resolve_left bd.symm)

lemma Cross.impossible (h : Cross e p x y a b c) (r : Trio p x y z) : False := by
  obtain ⟨i,u,v⟩ := Many.meet h.u h.v
  rcases le_total (e.v i (bag (put p x b) b)) (e.v i (bag (put p y a) a)) with l|l
  · exact h.impossibleAux r (h.move r i u l)
  have k := h.rev r.xy
  exact k.impossibleAux r.yxz (k.move r.yxz i v l)

lemma trio_exists (hp : (pending p).card = 3) (room : Room p 2) (hx : p x = none) (hy : p y = none)
    (xy : x ≠ y) : ∃ z, Trio p x y z := by
  have lt : ({x,y} : Finset (Fin m)).card < (pending p).card := by
    rw [hp]
    exact lt_of_le_of_lt card_le_two (by decide)
  obtain ⟨z,hz,ne⟩ := exists_mem_notMem_of_card_lt_card lt
  simp at ne
  exact ⟨z,hp,hx,hy,mem_pending.mp hz,xy,Ne.symm ne.1,Ne.symm ne.2,room⟩

lemma compatible
    {e : Rule m α} {p : Board m} {x y : Fin m} {s t a b c : Col}
    (hp : (pending p).card = 3) (room : Room p 2) (hx : p x = none) (hy : p y = none)
    (xy : x ≠ y) (wx : Win e (put p x s) a) (wy : Win e (put p y t) b)
    (w : Win e (put (put p x s) y t) c) (ab : a ≠ b) : c = a ∨ c = b := by
  by_contra no
  have ⟨ca,cb⟩ : c ≠ a ∧ c ≠ b := not_or.mp no
  obtain ⟨z,r⟩ := trio_exists hp room hx hy xy
  have w' := w
  rw [swap p xy] at w'
  rcases wx.dest w (r.ymiss _) (Ne.symm ca) with d|d <;> subst t <;>
    rcases wy.dest w' (r.yxz.ymiss _) (Ne.symm cb) with l|l <;> subst s
  · exact (Cross.mk wx wy w ab (Ne.symm ca) (Ne.symm cb)).impossible r
  · exact mixed r ab (Ne.symm ca) (Ne.symm cb) wx wy w
  · exact mixed r.yxz ab.symm (Ne.symm cb) (Ne.symm ca) wy wx w'
  exact ab (wx.fixed wy ((put_bag hx (Ne.symm ca)).trans (put_bag hy (Ne.symm ca)).symm)
    ((put_bag hx (Ne.symm cb)).trans (put_bag hy (Ne.symm cb)).symm))

end EfCap

namespace EfCap
open EfWalk EfBox Finset
open EfPoll (Accept Pop put put_here put_there swap put_bag put_erase put_pending put_size complete approve away weak_two unused fourth)
set_option maxHeartbeats 1500000
variable {m : ℕ} {α : Type} [LinearOrder α]
namespace ThreeMoves
variable {e : Rule m α} {p : Board m} {x y z : Fin m} {a b c d u : Col}

/-- A voter who changes favorites must leave or enter the changed slot. -/
lemma retain {i : Fin 3} (hx : p x = none) (t : Top e p i a)
    (r : Top e (put p x b) i c) (ab : a ≠ b) (cb : c ≠ b) : a = c := by
  apply e.inj p i
  refine le_antisymm ?_ (t c)
  rw [← put_rate e i hx ab, ← put_rate e i hx cb]
  exact r a

/-- Under distinct initial votes, adding to the unused slot makes it
the majority choice. Adding elsewhere cannot make it the majority. -/
lemma starts (hp : (pending p).card = 3) (room : Room p 2) (hx : p x = none)
    {f : Fin 3 → Col} (inj : Function.Injective f) (hf : ∀ i, Top e p i (f i))
    (hd : ∀ i, f i ≠ d) (ad : a ≠ d) :
    Win e (put p x d) d ∧ ∃ u, Win e (put p x a) u ∧ u ≠ d := by
  have win (s : Col) : ∃ t, Win e (put p x s) t :=
    win_two e (by rw [put_size hx, hp]) (room.one hx s)
  constructor
  · obtain ⟨s,hs⟩ := win d
    by_cases sd : s = d
    · subst s
      exact hs
    obtain ⟨i,j,ij,hi,hj⟩ := hs
    have ei := retain hx (hf i) hi (hd i) sd
    have ej := retain hx (hf j) hj (hd j) sd
    exact (ij (inj (ei.trans ej.symm))).elim
  obtain ⟨s,hs⟩ := win a
  refine ⟨s,hs,?_⟩
  intro sd
  subst s
  obtain ⟨i,j,ij,hi,hj⟩ := hs
  by_cases ia : f i = a
  · have ja : f j ≠ a := fun ja => ij (inj (ia.trans ja.symm))
    exact hd j (retain hx (hf j) hj ja ad.symm)
  exact hd i (retain hx (hf i) hi ia ad.symm)

/-- When all three other slots get one item, each rival may have its
own new item erased separately. -/
lemma untouched {i : Fin 3} (t : Top e p i c)
    (hx : p x = none) (hy : p y = none) (hz : p z = none)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Accept e.v (put (put (put p x a) y b) z d) i c := by
  intro s
  by_cases sa : s = a
  · subst s
    rw [swap p xy a b, swap (put p y b) xz a d]
    apply approve (away (away hy yz.symm b hz) xz d (away hy xy b hx))
    rw [put_bag (away hy yz.symm b hz) ad, put_bag (away hy yz.symm b hz) cd,
      put_bag hy ab, put_bag hy bc.symm]
    exact e.weak (t a)
  by_cases sb : s = b
  · subst s
    rw [swap (put p x a) yz b d]
    apply approve (away (away hx xz.symm a hz) yz d (away hx xy.symm a hy))
    rw [put_bag (away hx xz.symm a hz) bd, put_bag (away hx xz.symm a hz) cd,
      put_bag hx ab.symm, put_bag hx ac.symm]
    exact e.weak (t b)
  apply approve (away (away hx xy.symm a hy) yz.symm b (away hx xz.symm a hz))
  rw [put_bag (away hx xy.symm a hy) sb, put_bag (away hx xy.symm a hy) bc.symm,
    put_bag hx sa, put_bag hx ac.symm]
  exact e.weak (t s)

/-- Complete the first two moves by sending the last item to the
unvoted slot d. The c-voter can keep c, while d is popular. Thus
neither of the other two slots can be popular. -/
lemma corner {i : Fin 3} (hp : (pending p).card = 3) (room : Room p 2) (tc : Top e p i c)
    (hx : p x = none) (hy : p y = none) (hz : p z = none)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (wu : Win e (put p x a) u) (ud : u ≠ d) (wd : Win e (put p z d) d) :
    (u = b ∨ u = c) ∧
      ∃ j, Win e (put (put p x a) y b) j ∧ (j = c ∨ j = d) := by
  let F := put (put (put p x a) y b) z d
  have hy' := away hx xy.symm a hy
  have hz' := away hx xz.symm a hz
  have hz'' := away hy' yz.symm b hz'
  have cp : Complete F := complete (by
    rw [show F = put (put (put p x a) y b) z d from rfl, put_size hz'', put_size hy',
      put_size hx, hp])
  have pc : Accept e.v F i c := untouched tc hx hy hz xy xz yz ab ac ad bc bd cd
  have pd : Pop e.v F d := by
    unfold F
    rw [swap (put p x a) yz b d, swap p xz a d]
    exact wd.two (away hz xz d hx) (away hz yz d hy) xy ad.symm bd.symm ab
  have restricts {j : Col} (w : Pop e.v F j) : j = c ∨ j = d := by
    by_cases jd : j = d
    · exact Or.inr jd
    exact Or.inl ((block e.lost cp ((room.one hx a).two hy' hz'' bd) jd w pd pc).resolve_right cd).symm
  constructor
  · refine EfPoll.ThreeMoves.cover a b c d u ab ac ad bc bd cd ?_ ud
    intro ua
    subst u
    exact (restricts (wu.two hy' hz' yz ab ad bd)).elim ac ad
  obtain ⟨j,wj⟩ := win_one e
    (p := put (put p x a) y b) (by rw [put_size hy', put_size hx, hp]) ((room.one hx a).one hy' b)
  exact ⟨j,wj,restricts (wj.one hz'' d)⟩

end ThreeMoves

lemma win_three (e : Rule m α) {p : Board m} (hp : (pending p).card = 3) (room : Room p 2) :
    ∃ a, Win e p a := by
  by_contra no
  choose f hf using top_exists e p
  have inj := inject_if_none no f hf
  obtain ⟨d,hd⟩ := unused f
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp hp
  have hx : p x = none := mem_pending.mp (by rw [eq]; simp)
  have hy : p y = none := mem_pending.mp (by rw [eq]; simp)
  have hz : p z = none := mem_pending.mp (by rw [eq]; simp)
  let a := f 0
  let b := f 1
  let c := f 2
  have ab : a ≠ b := inj.ne (by decide : (0 : Fin 3) ≠ 1)
  have ac : a ≠ c := inj.ne (by decide : (0 : Fin 3) ≠ 2)
  have bc : b ≠ c := inj.ne (by decide : (1 : Fin 3) ≠ 2)
  have ad : a ≠ d := hd 0
  have bd : b ≠ d := hd 1
  have cd : c ≠ d := hd 2
  obtain ⟨xd,u,wu,ud⟩ := ThreeMoves.starts hp room hx inj hf hd ad
  obtain ⟨yd,v,wv,vd⟩ := ThreeMoves.starts hp room hy inj hf hd bd
  obtain ⟨zd,w,ww,wd⟩ := ThreeMoves.starts hp room hz inj hf hd cd
  obtain ⟨hu,j,wj,hj⟩ := ThreeMoves.corner hp room (hf 2) hx hy hz xy xz yz
    ab ac ad bc bd cd wu ud zd
  obtain ⟨hv,k,wk,hk⟩ := ThreeMoves.corner hp room (hf 0) hy hz hx yz xy.symm xz.symm
    bc ab.symm bd ac.symm cd ad wv vd xd
  obtain ⟨hw,l,wl,hl⟩ := ThreeMoves.corner hp room (hf 1) hz hx hy xz.symm yz.symm xy
    ac.symm bc.symm cd ab ad bd ww wd yd
  obtain ⟨ej,ek,el⟩ := EfPoll.ThreeMoves.cycle ab ac ad bc bd cd hu hv hw hj hk hl
    (EfCap.compatible hp room hx hy xy wu wv wj)
    (EfCap.compatible hp room hy hz yz wv ww wk)
    (EfCap.compatible hp room hz hx xz.symm ww wu wl)
  subst j
  subst k
  subst l
  let F := put (put (put p x a) y b) z c
  have hy' := away hx xy.symm a hy
  have hz' := away hy' yz.symm b (away hx xz.symm a hz)
  have cp : Complete F := complete (by
    rw [show F = put (put (put p x a) y b) z c from rfl, put_size hz', put_size hy',
      put_size hx, hp])
  have pc : Pop e.v F c := wj.one hz' c
  have pa : Pop e.v F a := by
    unfold F
    rw [swap p xy a b, swap (put p y b) xz a c]
    exact wk.one (away (away hy yz.symm b hz) xz c (away hy xy b hx)) a
  have pb : Pop e.v F b := by
    unfold F
    rw [swap (put p x a) yz b c, swap p xz a c]
    exact wl.one (away (away hz xz c hx) xy.symm a (away hz yz c hy)) b
  exact (two_only e.lost cp ((room.one hx a).two hy' hz' bc) ab pa pb pc).elim ac.symm bc.symm

end EfCap

namespace EfCap
open EfWalk EfBox Finset
open EfPoll (Accept Pop put put_here put_there swap put_bag put_erase put_pending put_size complete approve away weak_two unused fourth)
open EfSeats (Many)
set_option maxHeartbeats 1200000
variable {m : ℕ} {α : Type} [LinearOrder α] {e : Rule m α}
  {p : Board m} {x y z : Fin m} {a b c d s t u : Col}

lemma win_le_three (e : Rule m α) (hp : (pending p).card ≤ 3)
    (room : Room p ((pending p).card - 1)) : ∃ a, Win e p a := by
  interval_cases hh : (pending p).card <;> try rw [hh] at room
  · exact win_zero e (complete hh) room
  · exact win_one e hh room
  · exact win_two e hh room
  exact win_three e hh room

/-- Three different labels on the last three boards imply that
the penultimate insertion is into the original majority slot. -/
lemma demote (hy : p y = none) (hx : put p y t x = none)
    (cp : Complete (put (put p y t) x s)) (room : Room (put (put p y t) x s) 0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (wa : Win e (put (put p y t) x s) a) (wb : Win e (put p y t) b)
    (wc : Win e p c) : t = c := by
  have xy : x ≠ y := by rintro rfl; rw [put_here] at hx; cases hx
  have xx : p x = none := (put_there xy (p := p) (a := t)).symm.trans hx
  rcases wc.dest wb hy bc.symm with h|h
  · exact h
  subst t
  rcases wb.dest wa hx ab.symm with h|h
  · subst s
    exact (ac (wa.fixed wc ((put_bag hx ab).trans (put_bag hy ab))
      ((put_bag hx bc.symm).trans (put_bag hy bc.symm)))).elim
  subst s
  have pc := wc.two hy xx xy.symm bc.symm ac.symm ab.symm
  exact ((two_only e.lost cp room ab wa.pop (wb.one hx a) pc).elim ac.symm bc.symm).elim

/-- If the two-pending board has two distinct weak majorities
the other one remains acceptable in the final board. -/
lemma double_top (hy : p y = none) (hx : put p y t x = none)
    (cp : Complete (put (put p y t) x s)) (room : Room (put (put p y t) x s) 0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (wa : Win e (put (put p y t) x s) a) (wb : Win e (put p y t) b)
    (wc : Win e p c)
    (wd : Many (fun i => ∀ k, e.v i (bag p k) ≤ e.v i (bag p d))) : False := by
  have tc := demote hy hx cp room ab ac bc wa wb wc
  subst c
  have xy : x ≠ y := by rintro rfl; rw [put_here] at hx; cases hx
  have xx : p x = none := (put_there xy (p := p) (a := t)).symm.trans hx
  have ds : d ≠ s := by rcases wb.dest wa hx ab.symm with l|l <;> subst s; exact bd.symm; exact ad.symm
  have ts : t ≠ s := by rcases wb.dest wa hx ab.symm with l|l <;> subst s; exact bc.symm; exact ac.symm
  obtain ⟨i,_,_,hi,_⟩ := wd
  have pd := weak_two hi hy xx xy.symm cd.symm ds ts
  exact (block e.lost cp room ab wa.pop (wb.one hx s) pd).elim ad.symm bd.symm

lemma no_chain (hp : (pending p).card = 3) (r : Room p 2) (hz : p z = none) (hy : put p z u y = none)
    (hx : put (put p z u) y t x = none) (cp : Complete (put (put (put p z u) y t) x s))
    (room : Room (put (put (put p z u) y t) x s) 0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (wa : Win e (put (put (put p z u) y t) x s) a)
    (wb : Win e (put (put p z u) y t) b) (wc : Win e (put p z u) c) (wd : Win e p d) :
    False := by
  have tc := demote hy hx cp room ab ac bc wa wb wc
  subst t
  have yz : y ≠ z := by rintro rfl; rw [put_here] at hy; cases hy
  have yy : p y = none := (put_there yz (p := p) (a := u)).symm.trans hy
  rcases wd.dest wc hz cd.symm with h|h
  · subst u
    obtain ⟨l,wl⟩ := win_two e (p := put p y c) (by rw [put_size yy,hp]) (r.one yy c)
    rcases wd.step wl yy cd.symm with dl|dl
    · subst l
      exact (EfCap.compatible hp r hz yy yz.symm wc wl wb cd).elim bc bd
    subst l
    rw [swap p yz.symm] at wb
    exact (wl.step wb (away yy yz.symm _ hz) cd).elim bc bd
  subst u
  exact bd (wb.fixed wd ((put_bag hy bc).trans (put_bag hz bc))
    ((put_bag hy cd.symm).trans (put_bag hz cd.symm)))

end EfCap

namespace EfLim
open EfBox Finset EfAlt
open EfWalk (Board Values Active rename key key_inj mate Complete Extends padIndex unpad
  unpad_pending pending mem_pending no_pending bag)
open EfSeats (Many)
open EfTag (ghost Rank Elect score score_rename grow voted hop)
open EfCap (Rule Lost Win Room geometry)
open EfPoll (Accept put Pop)
set_option maxHeartbeats 1800000
variable {m : ℕ} {v : Values m} {p q : Board (m+7)}

noncomputable def fixed (lost : Lost v) (hp : Active (ghost p)) : Rule m (Rank m) where
  v := v
  rate r i s := toLex (v i (bag r s),key (ghost p) s)
  inj r i := fun _ _ h => key_inj hp (congrArg (fun z : Rank m => (ofLex z).2) h)
  localize {r s i t} h := by rw [h]
  weak h := Prod.Lex.monotone_fst _ _ h
  lost := lost

lemma read_vote {a : Col} (h : Elect v q a) (lost : Lost v)
    (hp : Active (ghost p)) (eq : ghost q = ghost p) : Win (fixed lost hp) (unpad q) a := by
  unfold Elect score at h
  rw [eq] at h
  exact h

/-- A label is only needed on the actual three-cut boards. -/
lemma pick (lost : Lost v) : ∃ L : Board (m+7) → Col, ∀ u v' w : Tick,
    let p := board (m+7) u v' w
    Elect v p (L p) := by
  classical
  have exists_slot (p : Board (m+7)) :
      ∃ a, (∃ u v' w : Tick, p = board (m+7) u v' w) → Elect v p a := by
    by_cases shape : ∃ u v' w : Tick, p = board (m+7) u v' w
    · obtain ⟨u,v',w,rfl⟩ := shape
      obtain ⟨a,ha⟩ := EfCap.win_le_three (fixed lost (active u v' w))
        ((unpad_pending (board (m+7) u v' w)).trans (pending_bound _ _ _ _)) (geometry u v' w)
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun h => (shape h).elim⟩
  choose L h using exists_slot
  exact ⟨L,fun u v' w => h _ ⟨u,v',w,rfl⟩⟩

lemma map_vote (lost : Lost v) (L : Board (m+7) → Col)
    (σ : Col → Col) (inj : Function.Injective σ) (perm : ∀ x, σ (mate x) = mate (σ x))
    (hp : Elect v p (L p)) (hq : Elect v q (L q)) (act : Active (ghost q))
    (eq : q = rename σ p) : L q = σ (L p) := by
  have h : Elect v q (σ (L p)) := by
    apply Many.mono hp
    intro i t b
    obtain ⟨a,rfl⟩ := Finite.surjective_of_injective inj b
    rw [eq,score_rename v σ inj perm,score_rename v σ inj perm]
    exact t a
  exact (read_vote hq lost act rfl).unique (read_vote h lost act rfl)

lemma glue (lost : Lost v) (L : Board (m+7) → Col)
    (ok : ∀ u v' w : Tick, let p := board (m+7) u v' w; Elect v p (L p)) :
    Boundary (m+7) (paint L) := by
  constructor
  · intro u w
    exact map_vote lost L outer flip_outer (by decide +kernel) (ok (pt 0) w u)
      (ok (pt (m+7)) u w) (active _ _ _) (board_outer _ _ _)
  · intro u w
    exact map_vote lost L first flip_first (by decide +kernel) (ok u (pt 0) w)
      (ok u (pt (m+7)) w) (active _ _ _) (board_first _ _ _)
  intro u w
  exact map_vote lost L second flip_second (by decide +kernel) (ok u w (pt 0))
    (ok u w (pt (m+7))) (active _ _ _) (board_second _ _ _)

end EfLim

namespace EfLim
open EfBox Finset EfAlt
open EfWalk (Board Values Active rename key key_inj mate Complete Extends padIndex unpad
  unpad_pending pending mem_pending no_pending bag)
open EfSeats (Many)
open EfTag (ghost Rank Elect score score_rename grow voted hop)
open EfCap (Rule Lost Win Room geometry)
open EfPoll (Accept put Pop)
set_option maxHeartbeats 1800000
variable {m : ℕ} {v : Values m} {p q : Board (m+7)}

lemma no_flag {F P Q R : Board (m+7)} {a b c d : Col}
    (lost : Lost v) (act : Active (ghost R))
    (cf : Complete F) (fp : Extends F P) (pq : Extends P Q) (qr : Extends Q R)
    (hp : (pending P).card = 1) (hq : (pending Q).card = 2) (hr : (pending R).card = 3)
    (room : Room (unpad F) 0) (base : Room (unpad R) ((pending (unpad R)).card - 1))
    (wa : Elect v F a) (wb : Elect v P b) (wc : Elect v Q c) (wd : Elect v R d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    False := by
  have cp : Complete (unpad F) := fun g => cf (padIndex g)
  have cfp : (pending P).card = (pending F).card + 1 := by rw [hp,no_pending cf]
  have cpq : (pending Q).card = (pending P).card + 1 := by rw [hp,hq]
  have pa : Pop v (unpad F) a := Many.mono wa.weak fun _ h s => .inl (h s)
  have pb := voted wb fp cfp
  have ban : ¬ Pop v (unpad F) c :=
    fun pc => (EfCap.two_only lost cp room ab pa pb pc).elim ac.symm bc.symm
  rcases hop fp cfp with eq|⟨gf,x,s,hx,ef⟩
  · apply ban
    rw [eq]
    exact voted wc pq cpq
  rcases hop pq cpq with eq|⟨gp,y,t,hy,ep⟩
  · apply ban
    rw [ef,eq]
    rw [eq] at hx
    exact Many.mono wc.weak fun _ h k => EfPoll.approve hx s _ _ _ _ (h k)
  have aq := grow qr act
  have A := read_vote wa lost aq (gf.trans gp)
  have B := read_vote wb lost aq gp
  have C := read_vote wc lost aq rfl
  rw [ef,ep] at A cp room
  rw [ep] at hx B
  rcases hop qr (by rw [hr,hq]) with eq|⟨gq,z,u,hz,eq⟩
  · have D := wd.weak
    rw [← eq] at D
    exact EfCap.double_top hy hx cp room ab ac bc ad bd cd A B C D
  have D := read_vote wd lost aq gq.symm
  rw [eq] at A B C cp hy hx room
  have n : (pending (unpad R)).card = 3 := by
    have h := no_pending cp
    rw [EfPoll.put_size hx,EfPoll.put_size hy,EfPoll.put_size hz] at h
    have up := unpad_pending R
    have h₁ := card_pos.mpr ⟨_,mem_pending.mpr hx⟩
    rw [EfPoll.put_size hy,EfPoll.put_size hz] at h₁
    omega
  rw [n] at base
  exact EfCap.no_chain n base hz hy hx cp room ab ac bc ad bd cd A B C D

lemma live_cube (hm : 7 ≤ m) (L : Board m → Col) (bd : Boundary m (paint L)) :
    ∃ i j k, degree (paint L) i j k ≠ 0 := by
  by_contra! no
  have h := ef1_four_box_parity (show 0 < m by omega) _ bd
  simp [volume,no] at h

lemma possible (v : Values m) : ¬ Lost v := by
  intro lost
  obtain ⟨L,ok⟩ := pick lost
  obtain ⟨i,j,k,hd⟩ := live_cube (m := m+7) (by omega) L (glue lost L ok)
  let R := board (m+7) (bar i) (bar j) (bar k)
  apply hd
  apply degree_zero_of_cone (paint L) i j k (L R)
  intro a b c x y z r s t ha hx hr
  obtain ⟨hc,fp,pq,qr,cap,_⟩ := chain (m+7) ha hx hr
  let F := board (m+7) a x r
  let P := board (m+7) b y s
  let Q := board (m+7) c z t
  change full (L F) (L P) (L Q) (L R) = 0
  by_contra col
  have one := fp.fewer (show F ≠ P from fun e => col (by simp [full, e]))
  have two := pq.fewer (show P ≠ Q from fun e => col (by simp [full, e]))
  have three := qr.fewer (show Q ≠ R from fun e => col (by simp [full, e]))
  change (pending F).card < (pending P).card at one
  change (pending P).card < (pending Q).card at two
  change (pending Q).card < (pending R).card at three
  change (pending R).card ≤ 3 at cap
  have hp : (pending P).card = 1 := by omega
  have hq : (pending Q).card = 2 := by omega
  have hr' : (pending R).card = 3 := by omega
  have room := geometry (m := m) a x r
  have comp : Complete (unpad F) := fun g => hc (padIndex g)
  change Room (unpad F) ((pending (unpad F)).card - 1) at room
  rw [no_pending comp] at room
  apply col
  unfold full
  apply if_neg
  rintro ⟨ab,ac,ad,bc,bd,cd⟩
  exact no_flag lost (active (bar i) (bar j) (bar k)) hc fp pq qr hp hq hr' room
    (geometry _ _ _) (ok a x r) (ok b y s) (ok c z t) (ok (bar i) (bar j) (bar k))
    ab ac ad bc bd cd

end EfLim

open EfWalk EfCap in
theorem ef1_four_balanced_observers {m : ℕ} (v : Fin 3 → Finset (Fin m) → ℝ) :
    ∃ p : Board m, Complete p ∧ Shape p ∧
      (∀ a, (m-5)/4 ≤ (bag p a).card ∧ (bag p a).card ≤ (m+1)/4 + 2) ∧
      ∃ f : Fin 3 → Fin 4, Function.Injective f ∧ ∀ i j,
        v i (bag p j) ≤ v i (bag p (f i)) ∨
          ∃ g ∈ bag p (f i) ∪ bag p j, v i ((bag p j).erase g) ≤ v i ((bag p (f i)).erase g) := by
  classical
  have h := EfLim.possible v
  unfold EfCap.Lost at h
  push Not at h
  obtain ⟨p,cp,room,f,hf,ok⟩ := h
  refine ⟨p,cp,room.1,?_,f,hf,ok⟩
  intro a
  refine ⟨?_,room.2 a⟩
  obtain ⟨u,v',w,ext⟩ := room.1
  apply (lower (m := m) u v' w a).trans
  apply Finset.card_le_card
  exact fun g h => mem_bag.mpr (ext g _ (mem_bag.mp h))
