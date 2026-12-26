import AFTD.Prelude
import AFTD.Kb.Tcs.SplitPrefixTraceCount
import AFTD.Kb.Tcs.SplitFourLabelTraceCard
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSquareBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# split_four_label_extremal_order

Topic: combinatorics   Node: 5725ace9b9c2

Provenance: helper lemma. OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. This is the equality case of split_four_label_trace_card, using the projection counts in two_weakly_compatible_square_bound.

On at least six labels R let D consist of |R| sides omitting a fixed label r in R. Assume SplitFour.clean, the two forbidden quartet traces of the square bound. There is a linear order such that any family containing both orientations of D contains every nonempty initial and final segment of R.
-/

namespace SplitOrder
open Finset SplitPuncture
variable {α : Type} [DecidableEq α] {R : Finset α} {D : Finset (Finset α)} {r x y : α}

structure Dense (R : Finset α) (D : Finset (Finset α)) (r : α) : Prop where
  big : 6 ≤ R.card
  inside : r ∈ R
  away : ∀ A ∈ D, r ∉ A
  sub : ∀ A ∈ D, A ⊆ R
  clean : SplitFour.clean R D
  eq : D.card = R.card

lemma Dense.edge (h : Dense R D r) (hx : x ∈ R) (xr : x ≠ r) : (face D x).Nonempty := by
  have p := card_erase_add_one hx
  have sz := h.big
  have u := SplitFour.bound (R.erase x) (del D x) r (by omega) (mem_erase.mpr ⟨xr.symm,h.inside⟩)
    (by
      intro B hb
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
      exact fun z => h.away A ha (mem_erase.mp z).2)
    (by
      intro B hb
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
      exact erase_subset_erase _ (h.sub A ha)) (SplitFour.restrict_clean h.clean _)
  have z := partition D x
  have e := h.eq
  exact card_pos.mp (by omega)

lemma Dense.empty (h : Dense R D r) : ∅ ∈ D := by
  have g : SplitFour.clean R (insert ∅ D) := by
    have p (a b c d : α) (s : Bool) (f : SplitFour.flag (insert ∅ D) a b c d s) :
        SplitFour.flag D a b c d s := by
      obtain ⟨A,ha,t⟩ := f
      rcases mem_insert.mp ha with rfl|ha
      · simp at t
      exact ⟨A,ha,t⟩
    intro a ha b hb c hc d hd ab ac ad bc bd cd f k
    have v := h.clean a ha b hb c hc d hd ab ac ad bc bd cd (p _ _ _ _ _ f) (p _ _ _ _ _ k)
    exact ⟨fun w => v.1 (p _ _ _ _ _ w),fun w => v.2 ⟨p _ _ _ _ _ w.1,p _ _ _ _ _ w.2⟩⟩
  by_contra ne
  have sz := h.big
  have u := SplitFour.bound R (insert ∅ D) r (by omega) h.inside
    (by intro A ha; rcases mem_insert.mp ha with rfl|j; simp; exact h.away _ j)
    (by intro A ha; rcases mem_insert.mp ha with rfl|j; exact empty_subset _; exact h.sub _ j) g
  rw [card_insert_of_notMem ne,h.eq] at u
  omega

/-- Retained one-coordinate edges pay for every discarded coordinate. -/
lemma trace_bound {V : Finset α} (vr : V ⊆ R)
    (edges : ∀ i ∈ R, i ∉ V → (face D i).Nonempty) (sz : D.card ≤ R.card) :
    (D.image (fun A => A ∩ V)).card ≤ V.card := by
  induction R using Finset.strongInductionOn generalizing D with
  | _ R ih =>
    by_cases e : R ⊆ V
    · exact card_image_le.trans (sz.trans (card_le_card e))
    obtain ⟨i,hi,iv⟩ := not_subset.mp e
    have vr' : V ⊆ R.erase i :=
      fun j hj => mem_erase.mpr ⟨by rintro rfl; contradiction,vr hj⟩
    have p := partition D i
    have q := card_pos.mpr (edges i hi iv)
    have w := card_erase_add_one hi
    have s : (del D i).card ≤ (R.erase i).card := by omega
    have ed : ∀ j ∈ R.erase i, j ∉ V → (face (del D i) j).Nonempty := by
      intro j hj jv
      apply Nonempty.mono (commute _ (mem_erase.mp hj).1.symm)
      exact (edges j (mem_of_mem_erase hj) jv).image _
    have z := ih _ (erase_ssubset hi) (D := del D i) vr' ed s
    have eq (A : Finset α) : A.erase i ∩ V = A ∩ V := by
      ext v
      by_cases a : v = i
      · subst v; simp [iv]
      simp [a]
    simpa only [del,image_image,Function.comp_def,eq] using z
end SplitOrder

namespace SplitOrder
open Finset SplitPuncture
variable {α : Type} [DecidableEq α] {R : Finset α} {D : Finset (Finset α)} {r x y : α}

def column (D : Finset (Finset α)) (x : α) := D.filter fun A => x ∈ A

lemma col_mem {A : Finset α} : A ∈ column D x ↔ A ∈ D ∧ x ∈ A := mem_filter

lemma Dense.nested (h : Dense R D r) (hx : x ∈ R) (hy : y ∈ R)
    {C : Finset α} (hc : C ∈ D) (cx : x ∈ C) (cy : y ∈ C) :
    column D x ⊆ column D y ∨ column D y ⊆ column D x := by
  by_contra! bad
  obtain ⟨A,ha,na⟩ := not_subset.mp bad.1
  obtain ⟨B,hb,nb⟩ := not_subset.mp bad.2
  obtain ⟨ad,ax⟩ := col_mem.mp ha
  obtain ⟨bd,by'⟩ := col_mem.mp hb
  have ay : y ∉ A := fun q => na (col_mem.mpr ⟨ad,q⟩)
  have bx : x ∉ B := fun q => nb (col_mem.mpr ⟨bd,q⟩)
  have xy := ne_of_mem_of_not_mem ax ay
  let V := ({r,x,y} : Finset α)
  have sub : V ⊆ R := by simp [V,insert_subset_iff,h.inside,hx,hy]
  have p := trace_bound sub (D := D)
    (fun i hi n => h.edge hi (by rintro rfl; exact n (by simp [V]))) h.eq.le
  have u : A ∩ V = {x} := by ext; simp [V,h.away _ ad,ax,ay]
  have v : B ∩ V = {y} := by ext; simp [V,h.away _ bd,bx,by']
  have w : C ∩ V = {x,y} := by ext; simp [V,h.away _ hc,cx,cy]
  have sub' : ({∅,{x},{y},{x,y}} : Finset (Finset α)) ⊆ D.image (fun F => F ∩ V) := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_image.mpr ⟨_,h.empty,empty_inter _⟩,mem_image.mpr ⟨_,ad,u⟩,
      mem_image.mpr ⟨_,bd,v⟩,mem_image.mpr ⟨_,hc,w⟩⟩
  have low : ({∅,{x},{y},{x,y}} : Finset (Finset α)).card = 4 := by
    have u₁ : ({x} : Finset α) ≠ {x,y} := fun e => by
      have q : y ∈ ({x} : Finset α) := e.symm ▸ mem_insert_of_mem (mem_singleton_self y)
      exact xy.symm (mem_singleton.mp q)
    have u₂ : ({y} : Finset α) ≠ {x,y} := fun e => by
      have q : x ∈ ({y} : Finset α) := e.symm ▸ mem_insert_self _ _
      exact xy (mem_singleton.mp q)
    have zz : (∅ : Finset α) ≠ {x,y} := (show ({x,y} : Finset α).Nonempty from ⟨x,mem_insert_self _ _⟩).ne_empty.symm
    rw [card_insert_of_notMem (by simp [zz]),card_insert_of_notMem (by simp [u₁,xy]),card_pair u₂]
  have a := (card_le_card sub').trans (p.trans (show V.card ≤ 3 from card_le_three))
  omega

lemma Dense.singleton (h : Dense R D r) : ∃ z ∈ R, z ≠ r ∧ ({z} : Finset α) ∈ D := by
  have p := h.big
  have q := card_erase_add_one h.inside
  obtain ⟨z,hz,top⟩ := exists_max_image (R.erase r) (fun i => (column D i).card)
    (card_pos.mp (by omega))
  obtain ⟨zr,zu⟩ := mem_erase.mp hz
  obtain ⟨A,hA⟩ := h.edge zu zr
  obtain ⟨ad,az,ax⟩ := mem_face.mp hA
  refine ⟨z,zu,zr,?_⟩
  have en : A = ∅ := by
    by_contra ne
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
    have ir : i ≠ r := ne_of_mem_of_not_mem hi (h.away _ ad)
    have iu := h.sub A ad hi
    have ng : ¬column D i ⊆ column D z := fun g =>
      az (col_mem.mp (g (col_mem.mpr ⟨ad,hi⟩))).2
    have gt := (h.nested zu iu ax (mem_insert_self _ _) (mem_insert_of_mem hi)).resolve_right ng
    exact ng (eq_of_subset_of_card_le gt (top i (mem_erase.mpr ⟨ir,iu⟩))).ge
  rwa [en] at ax

end SplitOrder

namespace SplitOrder
open Finset SplitPuncture
variable {α : Type} [DecidableEq α] {R : Finset α} {D : Finset (Finset α)} {r z : α}

def turn (R : Finset α) (z : α) (A : Finset α) := if z ∈ A then R \ A else A

lemma turn_back (R : Finset α) {A : Finset α} (ra : r ∉ A) (hr : r ∈ R)
    (sa : A ⊆ R) (z : α) : turn R r (turn R z A) = A := by
  by_cases h : z ∈ A
  · have e : R \ (R \ A) = A := by
      ext i
      simp only [mem_sdiff]
      exact ⟨fun q => by tauto,fun a => ⟨sa a,fun q => q.2 a⟩⟩
    simp [turn,h,hr,ra,e]
  simp [turn,h,ra]

lemma turn_inj (sub : ∀ A ∈ D, A ⊆ R) (rt : ∀ A ∈ D, r ∉ A) (hr : r ∈ R)
    (z : α) : (D.image (turn R z)).card = D.card := by
  apply card_image_of_injOn
  intro A ha B hb eq
  have p := congrArg (turn R r) eq
  rwa [turn_back R (rt A ha) hr (sub A ha),turn_back R (rt B hb) hr (sub B hb)] at p

lemma turn_flag {a b c d : α} {v : Bool}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (f : SplitFour.flag (D.image (turn R z)) a b c d v) :
    SplitFour.flag D a b c d v := by
  obtain ⟨B,hb',g⟩ := f
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hb'
  refine ⟨A,hA,?_⟩
  by_cases h : z ∈ A <;> simpa only [turn,h,if_true,if_false,mem_sdiff,ha,hb,hc,hd,
      true_and,not_iff_not] using g

lemma Dense.turn_dense (h : Dense R D r) (hz : z ∈ R) :
    Dense R (D.image (turn R z)) z := by
  refine ⟨h.big,hz,?_,?_,?_,(turn_inj h.sub h.away h.inside z).trans h.eq⟩
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    by_cases e : z ∈ B <;> simp [turn,e]
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    unfold turn
    split
    · exact sdiff_subset
    · exact h.sub _ hb
  intro a ha b hb c hc d hd ab ac ad bc bd cd p q
  have v := h.clean a ha b hb c hc d hd ab ac ad bc bd cd
    (turn_flag ha hb hc hd p) (turn_flag hb ha hc hd q)
  exact ⟨fun f => v.1 (turn_flag ha hb hc hd f),fun f =>
    v.2 ⟨turn_flag hc hd ha hb f.1,turn_flag hd hc ha hb f.2⟩⟩

end SplitOrder

namespace SplitOrder
open Finset SplitPuncture
variable {α : Type} [DecidableEq α] {R : Finset α} {D : Finset (Finset α)} {r i j : α}

lemma Dense.compare (h : Dense R D r) (all : R.erase r ∈ D) (hi : i ∈ R) (hj : j ∈ R)
    {A : Finset α} (ha : A ∈ D) (ai : i ∈ A) (aj : j ∉ A) :
    column D j ⊂ column D i := by
  have n : ¬column D i ⊆ column D j :=
    fun p => aj (col_mem.mp (p (col_mem.mpr ⟨ha,ai⟩))).2
  refine ⟨?_,n⟩
  by_cases z : j = r
  · intro B hb
    obtain ⟨bd,bj⟩ := col_mem.mp hb
    exact (h.away B bd (z ▸ bj)).elim
  exact (h.nested hi hj all (mem_erase.mpr
    ⟨ne_of_mem_of_not_mem ai (h.away A ha),hi⟩) (mem_erase.mpr ⟨z,hj⟩)).resolve_left n

end SplitOrder
namespace SplitOrder
open Finset SplitPuncture
variable {α : Type} [LinearOrder α] [de : DecidableEq α] {R : Finset α} {D F : Finset (Finset α)} {r : α}

lemma prefixes (h : Dense R D r) (all : R.erase r ∈ D)
    (mono : ∀ i ∈ R, ∀ j ∈ R, column D j ⊂ column D i → i < j)
    (sat : ∀ A ∈ D, A ∈ F ∧ R \ A ∈ F) : SplitPrefix.starts R F := by
  intro i hi
  by_cases ir : i = r
  · subst i
    have big (j) (hj : j ∈ R) (ne : j ≠ r) : j < r :=
      mono j hj r h.inside (h.compare all hj h.inside all (mem_erase.mpr ⟨ne,hj⟩) (notMem_erase _ _))
    have p : R.filter (fun j => j ≤ r) = R := by
      apply filter_true_of_mem
      intro j hj
      by_cases t : j = r
      · exact t.le
      exact (big j hj t).le
    have q : R.filter (fun j => r ≤ j) = R \ R.erase r := by
      ext j
      by_cases hj : j ∈ R
      · by_cases t : j = r
        · subst j; simp
        simp [hj,t,(big j hj t).not_ge]
      simp [hj]
    rw [p,q]
    exact ⟨by simpa using (sat _ h.empty).2,(sat _ all).2⟩
  obtain ⟨A,ha⟩ := h.edge hi ir
  obtain ⟨ad,ia,plus⟩ := mem_face.mp ha
  have low (j) (hj : j ∈ R) (m : j ∈ A) : j < i :=
    mono j hj i hi (h.compare all hj hi ad m ia)
  have high (j) (hj : j ∈ R) (m : j ∉ insert i A) : i < j :=
    mono i hi j hj (h.compare all hi hj plus (mem_insert_self _ _) m)
  have p : R.filter (fun j => j ≤ i) = insert i A := by
    ext j
    rw [mem_filter]
    constructor
    · intro u
      by_contra w
      exact (high j u.1 w).not_ge u.2
    intro u
    have jr := h.sub _ plus u
    refine ⟨jr,?_⟩
    rcases mem_insert.mp u with e|m
    · exact e.le
    exact (low j jr m).le
  have q : R.filter (fun j => i ≤ j) = R \ A := by
    ext j
    rw [mem_filter,mem_sdiff]
    constructor
    · exact fun u => ⟨u.1,fun m => (low j u.1 m).not_ge u.2⟩
    intro u
    by_cases e : j = i
    · exact ⟨u.1,e.ge⟩
    exact ⟨u.1,(high j u.1 (by simp [e,u.2])).le⟩
  rw [p,q]
  exact ⟨(sat _ plus).1,(sat _ ad).2⟩

end SplitOrder

namespace SplitOrder
open Finset
variable {n : ℕ} {R : Finset (Fin n)} {D : Finset (Finset (Fin n))} {r : Fin n}

lemma Dense.order (h : Dense R D r) :
    ∃ o : LinearOrder (Fin n), ∀ F : Finset (Finset (Fin n)),
      (∀ A ∈ D, A ∈ F ∧ R \ A ∈ F) → @SplitPrefix.starts (Fin n) o R F := by
  obtain ⟨z,hz,_,sz⟩ := h.singleton
  let E := D.image (turn R z)
  have g : Dense R E z := h.turn_dense hz
  have all : R.erase z ∈ E := by
    refine mem_image.mpr ⟨{z},sz,?_⟩
    ext j
    simp [turn,and_comm]
  let key (i : Fin n) : ℕᵒᵈ ×ₗ Fin n := toLex (OrderDual.toDual (column E i).card,i)
  have inj : Function.Injective key := by
    intro i j e
    exact congrArg (fun v : ℕᵒᵈ ×ₗ Fin n => (ofLex v).2) e
  let o := LinearOrder.lift' key inj
  refine ⟨o,?_⟩
  intro F sat
  refine @prefixes (Fin n) o _ R E F z g all ?_ ?_
  · intro i _ j _ lt
    change key i < key j
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (card_lt_card lt))
  intro A ha
  obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
  by_cases zb : z ∈ B
  · have e : R \ (R \ B) = B := by
      ext i
      simp only [mem_sdiff]
      exact ⟨fun q => by tauto,fun a => ⟨h.sub B hB a,fun q => q.2 a⟩⟩
    simpa [turn,zb,e] using And.symm (sat B hB)
  simpa [turn,zb] using sat B hB
end SplitOrder

theorem split_four_label_extremal_order {n : ℕ} {R : Finset (Fin n)}
    {D : Finset (Finset (Fin n))} {r : Fin n} (h : SplitOrder.Dense R D r) :
    ∃ o : LinearOrder (Fin n), ∀ F : Finset (Finset (Fin n)),
      (∀ A ∈ D, A ∈ F ∧ R \ A ∈ F) → @SplitPrefix.starts (Fin n) o R F := by
  exact h.order
