import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanHypercubeGraph
import AFTD.Kb.Tcs.BooleanHypercubeGraphEdgeSetFintype
import AFTD.Kb.Tcs.HasAltitudeAtLeast
import AFTD.Kb.Tcs.HasIncreasingPath
import AFTD.Kb.Tcs.IsIncreasingWalk
import AFTD.Kb.Tcs.HypercubeSixHasAltitudeAtMostFive
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# hypercube_six_has_altitude_at_least_five

Topic: graphs   Node: 02c57785a60e

Provenance: original. Related work: OP-4696, arXiv:2612.43876, Section 6, Question 2. Lemma 11 gives four and Theorem 5 gives an upper bound of five. This argument counts oriented edges that can serve as the center of an increasing path.

The six-dimensional Boolean hypercube graph has altitude at least five. For every bijective ordering of its edges there exists a simple path of exactly five edges with strictly increasing edge labels.
-/

namespace CubeSix
open Finset
open scoped Classical

variable {β : Type} [Fintype β] (move : β → Fin 6 → β)

abbrev Arc (β : Type) := β × Fin 6
def rev (p : Arc β) : Arc β := (move p.1 p.2, p.2)
omit [Fintype β] in
lemma rev_rev (inv : ∀ x i, move (move x i) i = x) (p : Arc β) :
    rev move (rev move p) = p := by simp [rev,inv]

variable {α : Type} [LinearOrder α] (f : β → Fin 6 → α)

-- A candidate direction must allow a further edge before reaching this vertex.
def choices (u : β) (i : Fin 6) : Finset (Fin 6) :=
  univ.filter fun j => (∃ k, f (move u j) k < f u j) ∧ f u j < f u i

def bad (k : ℕ) : Finset (Arc β) :=
  univ.filter fun p => (choices move f p.1 p.2).card < k

-- Charge an ineligible direction to the minimum at the far end. Among
-- eligible directions the number of earlier choices is a strict local rank.
lemma bad_card (inv : ∀ x i, move (move x i) i = x) (inj : ∀ u, Function.Injective (f u))
    (sym : ∀ u i, f (move u i) i = f u i) (k : ℕ) :
    (bad move f k).card ≤ Fintype.card β * k + Fintype.card β := by
  let ok (p : Arc β) := ∃ j, f (move p.1 p.2) j < f p.1 p.2
  let S := (bad move f k).filter ok
  let T := (bad move f k).filter (fun p => ¬ ok p)
  have inc (u : β) (i j : Fin 6) (hi : ok (u,i)) (lt : f u i < f u j) :
      (choices move f u i).card < (choices move f u j).card := by
    apply card_lt_card
    constructor
    · intro a ha
      obtain ⟨m,h,l⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨m,h,l.trans lt⟩
    · intro sub
      have had : i ∈ choices move f u j := mem_filter.mpr ⟨mem_univ _,hi,lt⟩
      exact lt_irrefl _ (mem_filter.mp (sub had)).2.2
  have left : S.card ≤ Fintype.card β * k := by
    rw [← card_univ, ← card_range k, ← card_product]
    apply card_le_card_of_injOn (fun p : Arc β => (p.1, (choices move f p.1 p.2).card))
    · intro p hp
      exact mem_product.mpr ⟨mem_univ _, mem_range.mpr
        (mem_filter.mp (mem_filter.mp hp).1).2⟩
    · rintro ⟨u,i⟩ hi ⟨v,j⟩ hj eq
      change (u, (choices move f u i).card) = (v, (choices move f v j).card) at eq
      obtain ⟨rfl, ee⟩ := Prod.mk.inj eq
      rcases lt_trichotomy (f u i) (f u j) with lt|e|gt
      · exact (ne_of_lt (inc u i j (mem_filter.mp hi).2 lt) ee).elim
      · rw [inj u e]
      · exact (ne_of_gt (inc u j i (mem_filter.mp hj).2 gt) ee).elim
  have right : T.card ≤ Fintype.card β := by
    rw [← card_univ]
    apply card_le_card_of_injOn (fun p : Arc β => move p.1 p.2) (fun _ _ => mem_univ _)
    rintro ⟨u,i⟩ hi ⟨v,j⟩ hj eq
    change move u i = move v j at eq
    have a : ¬ ∃ l, f (move u i) l < f u i := (mem_filter.mp hi).2
    have b : ¬ ∃ l, f (move v j) l < f v j := (mem_filter.mp hj).2
    have ij : i = j := by
      apply inj (move u i)
      apply le_antisymm
      · rw [sym]
        exact le_of_not_gt (fun h => a ⟨_,h⟩)
      · rw [eq, sym]
        exact le_of_not_gt (fun h => b ⟨_,h⟩)
    subst j
    have uv := congrArg (fun x => move x i) eq
    simp only [inv] at uv
    rw [uv]
  have co : S.card + T.card = (bad move f k).card := card_filter_add_card_filter_not ok
  omega

lemma center [Nonempty β] (inv : ∀ x i, move (move x i) i = x) (inj : ∀ u, Function.Injective (f u))
    (sym : ∀ u i, f (move u i) i = f u i) :
    ∃ (u : β) (i j k : Fin 6), j ≠ k ∧ j ≠ i ∧ k ≠ i ∧
      (∃ x, f (move u j) x < f u j) ∧ f u j < f u i ∧
      f (move u i) i < f (move u i) k ∧ (∃ y, f (move u i) k < f (move (move u i) k) y) := by
  let g : β → Fin 6 → αᵒᵈ := fun u i => OrderDual.toDual (f u i)
  have a := bad_card move f inv inj sym 2
  have b := bad_card move g inv (fun u => inj u) sym 1
  have union := card_union_le (bad move f 2) ((bad move g 1).image (rev move))
  have bound := card_image_le (f := rev move) (s := bad move g 1)
  have total : (univ : Finset (Arc β)).card = Fintype.card β * 6 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
  have pos := Fintype.card_pos (α := β)
  have miss : ¬ (univ : Finset (Arc β)) ⊆ bad move f 2 ∪ (bad move g 1).image (rev move) := by
    intro sub
    have le := card_le_card sub
    omega
  obtain ⟨⟨u,i⟩,_,out⟩ := not_subset.mp miss
  have ca : 1 < (choices move f u i).card := by
    by_contra! le
    exact out (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,show (choices move f u i).card < 2 by omega⟩))
  have cb : 0 < (choices move g (move u i) i).card := by
    by_contra! le
    apply out
    apply mem_union_right
    exact mem_image.mpr ⟨rev move (u,i),mem_filter.mpr ⟨mem_univ _,show (choices move g (move u i) i).card < 1 by omega⟩,rev_rev move inv _⟩
  obtain ⟨k,hk⟩ := card_pos.mp cb
  obtain ⟨j,hj,jk⟩ := Finset.exists_mem_ne ca k
  obtain ⟨_,px,lt⟩ := mem_filter.mp hj
  obtain ⟨_,py,gt⟩ := mem_filter.mp hk
  exact ⟨u,i,j,k,jk,fun e => lt.ne (congrArg (f u) e),
    fun e => gt.ne (congrArg (g (move u i)) e),px,lt,gt,py⟩
end CubeSix

namespace CubeSix
open Finset
open SimpleGraph

def edge {a b : V} (h : G.Adj a b) : G.edgeSet := ⟨s(a,b),h⟩

lemma swap {a b : V} (h : G.Adj a b) : edge h.symm = edge h :=
  Subtype.ext Sym2.eq_swap

lemma three_diff (u : V) (i j k : Fin 6) (jk : j ≠ k) (ji : j ≠ i) (ki : k ≠ i) :
    3 ≤ hammingDist (flip u j) (flip (flip u i) k) := by
  have sub : ({j,i,k} : Finset (Fin 6)) ⊆
      univ.filter fun a => flip u j a ≠ flip (flip u i) k a := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases ha with h|h|h <;> rw [h]
    · simp [flip,jk,ji]
    · simp [flip,ji.symm,ki.symm]
    · simp [flip,jk.symm,ki]
  have cnt : ({j,i,k} : Finset (Fin 6)).card = 3 := by simp [jk,ji,ki.symm]
  rw [← cnt]
  exact card_le_card sub

lemma simple {a b c d e f : V}
    (h₁ : G.Adj a b) (h₂ : G.Adj b c) (h₃ : G.Adj c d) (h₄ : G.Adj d e) (h₅ : G.Adj e f)
    (ac : a ≠ c) (df : d ≠ f) (far : 3 ≤ hammingDist b e) :
    [a,b,c,d,e,f].Nodup := by
  have ab := h₁.ne
  have bc := h₂.ne
  have cd := h₃.ne
  have de := h₄.ne
  have ef := h₅.ne
  change hammingDist a b = 1 at h₁
  change hammingDist b c = 1 at h₂
  change hammingDist c d = 1 at h₃
  change hammingDist d e = 1 at h₄
  change hammingDist e f = 1 at h₅
  have bd : 2 ≤ hammingDist b d := by have := hammingDist_triangle b d e; omega
  have ce : 2 ≤ hammingDist c e := by have := hammingDist_triangle b c e; omega
  have ae : 2 ≤ hammingDist a e := by have := hammingDist_triangle_left b e a; omega
  have bf : 2 ≤ hammingDist b f := by have := hammingDist_triangle_right b e f; omega
  have ad : a ≠ d := by intro eq; rw [← eq, hammingDist_comm, h₁] at bd; omega
  have cf : c ≠ f := by intro eq; rw [eq, hammingDist_comm, h₅] at ce; omega
  have af : a ≠ f := by intro eq; rw [eq, hammingDist_comm, h₅] at ae; omega
  simp [ab,bc,cd,de,ef,ac,df,ad,cf,af,hammingDist_pos.mp (show 0 < hammingDist b e by omega),
    hammingDist_pos.mp (show 0 < hammingDist b d by omega),
    hammingDist_pos.mp (show 0 < hammingDist c e by omega),
    hammingDist_pos.mp (show 0 < hammingDist a e by omega),
    hammingDist_pos.mp (show 0 < hammingDist b f by omega)]

variable {α : Type} [LinearOrder α]

lemma five (σ : G.edgeSet → α) {a b c d e f : V}
    (h₁ : G.Adj a b) (h₂ : G.Adj b c) (h₃ : G.Adj c d) (h₄ : G.Adj d e) (h₅ : G.Adj e f)
    (far : 3 ≤ hammingDist b e)
    (l₁ : σ (edge h₁) < σ (edge h₂)) (l₂ : σ (edge h₂) < σ (edge h₃))
    (l₃ : σ (edge h₃) < σ (edge h₄)) (l₄ : σ (edge h₄) < σ (edge h₅)) :
    hasIncreasingPath G σ 5 := by
  have ac : a ≠ c := by
    rintro rfl
    exact l₁.ne (congrArg σ (swap h₂))
  have df : d ≠ f := by
    rintro rfl
    exact l₄.ne (congrArg σ (swap h₅))
  refine ⟨a,f,.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ .nil)))),?_,rfl,?_⟩
  · exact (Walk.isPath_def _).mpr (simple h₁ h₂ h₃ h₄ h₅ ac df far)
  · change [σ (edge h₁), σ (edge h₂), σ (edge h₃), σ (edge h₄), σ (edge h₅)].Pairwise (· < ·)
    simp only [List.pairwise_cons_cons_iff_of_trans]
    exact ⟨l₁,l₂,l₃,l₄,by simp⟩

lemma lower_five : hasAltitudeAtLeast G 5 := by
  intro σ
  let f (u : V) (i : Fin 6) := σ (edge (flip_adj u i))
  have inj (u : V) : Function.Injective (f u) := by
    intro i j eq
    apply flip_inj u
    apply (Sym2.congr_right (a := u)).mp
    exact congrArg Subtype.val (σ.injective eq)
  have sym (u : V) (i : Fin 6) : f (flip u i) i = f u i := by
    apply congrArg σ
    apply Subtype.ext
    change s(flip u i, flip (flip u i) i) = s(u, flip u i)
    rw [flip_flip]
    exact Sym2.eq_swap
  obtain ⟨u,i,j,k,jk,ji,ki,⟨x,hx⟩,h1,h2,⟨y,hy⟩⟩ := center flip f flip_flip inj sym
  rw [sym] at h2
  refine five σ (flip_adj (flip u j) x).symm (flip_adj u j).symm (flip_adj u i)
    (flip_adj (flip u i) k) (flip_adj (flip (flip u i) k) y) (three_diff u i j k jk ji ki) ?_ ?_ h2 hy
  · rw [swap (flip_adj (flip u j) x), swap (flip_adj u j)]
    exact hx
  · rw [swap (flip_adj u j)]
    exact h1
end CubeSix

theorem hypercube_six_has_altitude_at_least_five :
    hasAltitudeAtLeast (boolean_hypercube_graph 6) 5 := by
  exact CubeSix.lower_five
