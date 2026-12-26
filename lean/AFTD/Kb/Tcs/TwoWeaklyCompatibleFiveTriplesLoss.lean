import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound

/-!
# two_weakly_compatible_five_triples_loss

Topic: combinatorics   Node: eac990dd5196

Provenance: helper lemma. OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. A local alternative to assuming cheap deletion everywhere. Experiments 79420–79423 tested the five-label configurations.

In a 2-weakly compatible family S on Fin n oriented away from x, suppose x,a,p,b,c are distinct. Suppose S represents all five splits with parts apb, pbc, xpb, xap and xbc. Then deleting p costs at most 3n−7, measured by the number of members not containing p whose extensions by p also belong to S.
-/

namespace SplitBull
open Finset SplitPuncture OP2807.Bridge

variable {n : ℕ} {S : Finset (Finset (Fin n))} {x a p b c : Fin n}
  {U V : Finset (Fin n)}

structure Shape (S : Finset (Finset (Fin n))) (x a p b c : Fin n) : Prop where
  free : split_sides_two_weakly_compatible S
  away : ∀ U ∈ S, x ∉ U
  dist : [x,a,p,b,c].Nodup
  left : Side S {a,p,b}
  right : Side S {p,b,c}
  mid : Side S {x,p,b}
  first : Side S {x,a,p}
  last : Side S {x,b,c}

def rest (x a p b c : Fin n) : Finset (Fin n) := {x,a,p,b,c}ᶜ

lemma outside {r : Fin n} : r ∈ rest x a p b c ↔
    r ≠ x ∧ r ≠ a ∧ r ≠ p ∧ r ≠ b ∧ r ≠ c := by
  simp [rest]

set_option maxHeartbeats 1200000

/-- Two fixed triples at an anchor pair force nesting on the other coordinates. -/
lemma nest_pair {i j u v : Fin n} (h : split_sides_two_weakly_compatible S)
    (ij : i ≠ j) (uv : u ≠ v) (ui : u ≠ i) (uj : u ≠ j) (vi : v ≠ i) (vj : v ≠ j)
    (A : Side S {u,i,j}) (B : Side S {v,i,j})
    (hU : U ∈ S) (hV : V ∈ S)
    (iU : i ∈ U) (jU : j ∈ U) (uU : u ∉ U) (vU : v ∉ U)
    (iV : i ∈ V) (jV : j ∈ V) (uV : u ∉ V) (vV : v ∉ V) :
    U ⊆ V ∨ V ⊆ U := by
  by_contra! hh
  obtain ⟨r,hr,hr'⟩ := not_subset.mp hh.1
  obtain ⟨s,hs,hs'⟩ := not_subset.mp hh.2
  apply four (a := u) (b := v) (c := r) (d := s) h ij A B
    (show Side S U from Or.inl hU) (show Side S V from Or.inl hV)
  all_goals (try simp only [mem_insert,mem_singleton]) <;> grind

lemma small (g : Shape S x a p b c) (hU : U ∈ S)
    (ap : a ∉ U) (pp : p ∈ U) (bp : b ∉ U) (cp : c ∉ U) :
    (U ∩ rest x a p b c).card ≤ 1 := by
  by_contra! hh
  obtain ⟨r,hr,s,hs,rs⟩ := one_lt_card.mp hh
  obtain ⟨rU,rR⟩ := mem_inter.mp hr
  obtain ⟨sU,sR⟩ := mem_inter.mp hs
  rw [outside] at rR sR
  have dd := g.dist
  simp at dd
  have xx := g.away U hU
  apply four (a := x) (b := a) (c := p) (d := b) g.free rs
    g.left.flip g.mid.flip (show Side S U from Or.inl hU) g.first.flip
  all_goals (try simp only [mem_compl,mem_insert,mem_singleton]) <;> grind

/-- On five distinguished labels the traces pb, ab, pc admit no additional point. -/
lemma empty_cap (g : Shape S x a p b c) (hU : U ∈ S)
    (pat : (a ∉ U ∧ p ∈ U ∧ b ∈ U ∧ c ∉ U) ∨
           (a ∈ U ∧ p ∉ U ∧ b ∈ U ∧ c ∉ U) ∨
           (a ∉ U ∧ p ∈ U ∧ b ∉ U ∧ c ∈ U))
    (r : Fin n) (hr : r ∈ rest x a p b c) : r ∉ U := by
  intro rU
  rw [outside] at hr
  have dd := g.dist
  simp at dd
  have xx := g.away U hU
  have w : Side S U := Or.inl hU
  rcases pat with hh|hh|hh
  · apply four (a := a) (b := c) (c := x) (d := r) g.free
      (show p ≠ b by grind) g.left g.right g.mid w
    all_goals (try simp only [mem_compl,mem_insert,mem_singleton]) <;> grind
  · apply four (a := p) (b := b) (c := c) (d := x) g.free hr.2.1
      g.last.flip w g.mid.flip g.right.flip
    all_goals (try simp only [mem_compl,mem_insert,mem_singleton]) <;> grind
  · apply four (a := b) (b := p) (c := a) (d := x) g.free hr.2.2.2.2
      g.first.flip w g.mid.flip g.left.flip
    all_goals (try simp only [mem_compl,mem_insert,mem_singleton]) <;> grind

/-- The traces apc and abc must contain every additional point. -/
lemma full_cap (g : Shape S x a p b c) (hU : U ∈ S)
    (pat : (a ∈ U ∧ p ∈ U ∧ b ∉ U ∧ c ∈ U) ∨ (a ∈ U ∧ p ∉ U ∧ b ∈ U ∧ c ∈ U))
    (r : Fin n) (hr : r ∈ rest x a p b c) : r ∈ U := by
  by_contra rU
  rw [outside] at hr
  have dd := g.dist
  simp at dd
  have xx := g.away U hU
  have w : Side S U := Or.inl hU
  rcases pat with hh|hh
  · apply four (a := b) (b := c) (c := x) (d := r) g.free (show a ≠ p by grind)
      g.left w g.first g.last.flip
    all_goals (try simp only [mem_compl,mem_insert,mem_singleton]) <;> grind
  · apply four (a := p) (b := a) (c := x) (d := r) g.free (show b ≠ c by grind)
      g.right w g.last g.first.flip
    all_goals (try simp only [mem_compl,mem_insert,mem_singleton]) <;> grind

lemma chain_bound (F : Finset (Finset (Fin n))) (R L : Finset (Fin n))
    (bounds : ∀ B ∈ F, L ⊆ B ∧ B ⊆ L ∪ R)
    (nest : ∀ B ∈ F, ∀ C ∈ F, B ⊆ C ∨ C ⊆ B) :
    F.card ≤ R.card + 1 := by
  have hi : F.image Finset.card ⊆ Icc L.card (L.card + R.card) := by
    intro i hi
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hi
    obtain ⟨lo,up⟩ := bounds _ hB
    exact mem_Icc.mpr ⟨card_le_card lo,(card_le_card up).trans (card_union_le _ _)⟩
  have inj : Set.InjOn Finset.card (↑F : Set (Finset (Fin n))) := by
    intro B hb C hc e
    rcases nest B hb C hc with bc|cb
    · exact eq_of_subset_of_card_le bc e.ge
    · exact (eq_of_subset_of_card_le cb e.le).symm
  have le := card_le_card hi
  rw [card_image_of_injOn inj,Nat.card_Icc] at le
  omega

def pre (S : Finset (Finset (Fin n))) (a p b c : Fin n) :=
  (face S p).filter fun B => a ∈ B ∧ b ∉ B ∧ c ∉ B

def post (S : Finset (Finset (Fin n))) (a p b c : Fin n) :=
  (face S p).filter fun B => a ∉ B ∧ b ∈ B ∧ c ∈ B

lemma down (hp : p ∉ U) (hp' : p ∉ V)
    (h : insert p U ⊆ insert p V ∨ insert p V ⊆ insert p U) :
    U ⊆ V ∨ V ⊆ U := by
  rcases h with h|h
  · exact Or.inl fun z hz => (mem_insert.mp (h (mem_insert_of_mem hz))).resolve_left
      (fun e => hp (e ▸ hz))
  · exact Or.inr fun z hz => (mem_insert.mp (h (mem_insert_of_mem hz))).resolve_left
      (fun e => hp' (e ▸ hz))

lemma pre_bound (g : Shape S x a p b c) :
    (pre S a p b c).card ≤ (rest x a p b c).card + 1 := by
  have dd := g.dist
  simp at dd
  apply chain_bound _ _ {a}
  · intro B hb
    simp only [pre,mem_filter,mem_face] at hb
    have xx := g.away B hb.1.1
    refine ⟨singleton_subset_iff.mpr hb.2.1,?_⟩
    intro r hr
    simp only [mem_union,mem_singleton,outside]
    grind
  intro B hb C hc
  simp only [pre,mem_filter,mem_face] at hb hc
  have xx := g.away B hb.1.1
  have yy := g.away C hc.1.1
  apply down hb.1.2.1 hc.1.2.1
  have le : Side S {b,a,p} := by
    rw [show ({b,a,p} : Finset (Fin n)) = {a,p,b} by ext; simp <;> tauto]
    exact g.left
  apply nest_pair g.free (show a ≠ p by grind) (show x ≠ b by grind)
    (by grind) (by grind) (by grind) (by grind) g.first le hb.1.2.2 hc.1.2.2
  all_goals (try simp only [mem_insert]) <;> grind

lemma post_bound (g : Shape S x a p b c) :
    (post S a p b c).card ≤ (rest x a p b c).card + 1 := by
  have dd := g.dist
  simp at dd
  apply chain_bound _ _ {b,c}
  · intro B hb
    simp only [post,mem_filter,mem_face] at hb
    have xx := g.away B hb.1.1
    constructor
    · intro r hr
      simp only [mem_insert,mem_singleton] at hr
      grind
    intro r hr
    simp only [mem_union,mem_insert,mem_singleton,outside]
    grind
  intro B hb C hc
  simp only [post,mem_filter,mem_face] at hb hc
  have xx := g.away B hb.1.1
  have yy := g.away C hc.1.1
  apply down hb.1.2.1 hc.1.2.1
  apply nest_pair g.free (show p ≠ b by grind) (show x ≠ a by grind)
    (by grind) (by grind) (by grind) (by grind) g.mid g.left hb.1.2.2 hc.1.2.2
  all_goals (try simp only [mem_insert]) <;> grind

def special (x a p b c : Fin n) : Finset (Finset (Fin n)) :=
  {{b},{c},{a,b},{x,p,b}ᶜ,{x,p}ᶜ}

def tiny (R : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  insert ∅ (R.image fun r => {r})

lemma cover (g : Shape S x a p b c) :
    face S p ⊆ ((tiny (rest x a p b c) ∪ pre S a p b c) ∪ post S a p b c) ∪
      special x a p b c := by
  intro B hB
  obtain ⟨hb,hp,ht⟩ := mem_face.mp hB
  have hx := g.away B hb
  have dd := g.dist
  simp at dd
  have left : a ∈ B → b ∉ B → c ∉ B → B ∈ pre S a p b c :=
    fun i j k => mem_filter.mpr ⟨hB,i,j,k⟩
  have right : a ∉ B → b ∈ B → c ∈ B → B ∈ post S a p b c :=
    fun i j k => mem_filter.mpr ⟨hB,i,j,k⟩
  simp only [mem_union,special,mem_insert,mem_singleton]
  by_cases ha : a ∈ B <;> by_cases hi : b ∈ B <;> by_cases hc : c ∈ B
  · have fu := full_cap g hb (Or.inr ⟨ha,hp,hi,hc⟩)
    right
    right
    right
    right
    right
    ext r
    have := fu r
    simp only [outside,mem_compl,mem_insert,mem_singleton] at this ⊢
    grind
  · have em := empty_cap g hb (Or.inr (Or.inl ⟨ha,hp,hi,hc⟩))
    right
    right
    right
    left
    ext r
    have := em r
    simp only [outside,mem_insert,mem_singleton] at this ⊢
    grind
  · have fu := full_cap g ht (Or.inl (by simp only [mem_insert]; grind))
    right
    right
    right
    right
    left
    ext r
    have := fu r
    simp only [outside,mem_compl,mem_insert,mem_singleton] at this ⊢
    grind
  · exact Or.inl (Or.inl (Or.inr (left ha hi hc)))
  · exact Or.inl (Or.inr (right ha hi hc))
  · have em := empty_cap g ht (Or.inl (by simp only [mem_insert]; grind))
    right
    left
    ext r
    have := em r
    simp only [outside,mem_insert,mem_singleton] at this ⊢
    grind
  · have em := empty_cap g ht (Or.inr (Or.inr (by simp only [mem_insert]; grind)))
    right
    right
    left
    ext r
    have := em r
    simp only [outside,mem_insert,mem_singleton] at this ⊢
    grind
  · left
    left
    left
    have br : B ⊆ rest x a p b c := by
      intro r hr
      rw [outside]
      grind
    have low := small g ht (by simp [ha]; grind) (mem_insert_self _ _)
      (by simp [hi]; grind) (by simp [hc]; grind)
    have le : B.card ≤ 1 :=
      (card_le_card (show B ⊆ insert p B ∩ rest x a p b c from
        fun r hr => mem_inter.mpr ⟨mem_insert_of_mem hr,br hr⟩)).trans low
    by_cases e : B = ∅
    · exact mem_insert.mpr (Or.inl e)
    have one : B.card = 1 := by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      omega
    obtain ⟨r,rfl⟩ := card_eq_one.mp one
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨r,br (mem_singleton_self _),rfl⟩))

lemma bound (g : Shape S x a p b c) :
    (face S p).card ≤ 3*n - 7 := by
  let R := rest x a p b c
  have h₀ : (tiny R).card ≤ R.card + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
  have h₁ := pre_bound g
  have h₂ := post_bound g
  have h₃ : (special x a p b c).card ≤ 5 := card_le_five
  have h₄ := card_le_card (cover g)
  have h₅ := card_union_le (tiny R) (pre S a p b c)
  have h₆ := card_union_le (tiny R ∪ pre S a p b c) (post S a p b c)
  have h₇ := card_union_le ((tiny R ∪ pre S a p b c) ∪ post S a p b c) (special x a p b c)
  have dd := g.dist
  simp at dd
  have e : ({x,a,p,b,c} : Finset (Fin n)).card = 5 := by
    simp only [card_insert_of_notMem (show x ∉ ({a,p,b,c} : Finset (Fin n)) by simp; grind),
      card_insert_of_notMem (show a ∉ ({p,b,c} : Finset (Fin n)) by simp; grind),
      card_insert_of_notMem (show p ∉ ({b,c} : Finset (Fin n)) by simp; grind),
      card_insert_of_notMem (show b ∉ ({c} : Finset (Fin n)) by simp; grind),card_singleton]
  have he : (rest x a p b c).card + 5 = n := by
    rw [← e,rest,card_compl_add_card,Fintype.card_fin]
  unfold R at *
  omega

end SplitBull

theorem two_weakly_compatible_five_triples_loss {n : ℕ}
    (S : Finset (Finset (Fin n))) (x a p b c : Fin n)
    (hs : split_sides_two_weakly_compatible S)
    (hx : ∀ U ∈ S, x ∉ U)
    (hn : [x,a,p,b,c].Nodup)
    (h₁ : ({a,p,b} : Finset (Fin n)) ∈ S)
    (h₂ : ({p,b,c} : Finset (Fin n)) ∈ S)
    (h₃ : ({x,p,b} : Finset (Fin n))ᶜ ∈ S)
    (h₄ : ({x,a,p} : Finset (Fin n))ᶜ ∈ S)
    (h₅ : ({x,b,c} : Finset (Fin n))ᶜ ∈ S) :
    (SplitPuncture.face S p).card ≤ 3*n - 7 := SplitBull.bound (x := x) (a := a) (b := b) (c := c)
    ⟨hs,hx,hn,Or.inl h₁,Or.inl h₂,Or.inr h₃,Or.inr h₄,Or.inr h₅⟩
