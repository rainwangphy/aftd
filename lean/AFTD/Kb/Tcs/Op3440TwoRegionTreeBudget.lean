import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440SharedMarkCutBudget
import AFTD.Kb.Tcs.Op3440ExteriorPathEdgeBudget
import AFTD.Kb.Tcs.Op3440ExteriorTreeBudget
import AFTD.Kb.Tcs.Op3440MulticomponentCutBudget
import AFTD.Kb.Tcs.Op3440BinaryCutBudget
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440SuccessiveTailAttachments
import AFTD.Kb.Tcs.Op3440ExteriorCycleEdgeBudget
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Bit

/-!
# op3440_two_region_tree_budget

Topic: graphs   Node: c70b48d1f499

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Two exterior components may both meet the same vertex of the longest path. This step serves op3440_mixed_intersection_two_cycle_regions.

Let P be a simple path longest for its ends, with all cycles of length at most c and c no greater than the path length plus one. Give every mark of a set Y of at least three path vertices two chosen neighbors A,B off P. A forest T in the graph has no edge meeting P. Give vertices Boolean colors constant on each tree. Chosen neighbors of the same color are mutually reachable in T. A positive even number of marks have neighbors of different colors. Let E be a set of edges of T. For every binary labeling of the vertices that changes on exactly one edge of E, an odd number of the chosen neighbors are labeled true, with multiplicity. Then the size of E plus twice the number of marks is at most c.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Ports
open SimpleGraph SimpleGraph.Walk Finset Forest Rect
variable {V : Type*} [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {u v w : V}
    {P : G.Walk u v} {C : G.Walk w w} {E : Finset (Sym2 V)}

lemma oneJump (hT : T ≤ G) (ho : ∀ x y, T.Adj x y → x ∉ P.support)
    (col : V → Bool) (hc : ∀ a b, T.Adj a b → col a = col b)
    (L : Sym2 V → V → Bool) (hL : ∀ e ∈ E, ∀ a b, (T.deleteEdges {e}).Reachable a b → L e a = L e b)
    (f g : Sym2 V → V → Bool) {x y d r : V}
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hne : x ≠ y)
    (hxd : G.Adj x d) (hd : d ∉ P.support) (hyr : G.Adj y r) (hr : r ∉ P.support)
    (ht : T.Reachable d r) (hf : ∀ e ∈ E, f e x = L e d) (hg : ∀ e ∈ E, g e y = L e r) :
    ∃ Q : G.Walk x y, Shortcut P Q ∧ (∀ z ∈ Q.support, z ∉ P.support → col z = col d) ∧
      Forest.cross f g E x y + 2 ≤ Q.length := by
  classical
  obtain ⟨Q,hQ⟩ := ht.exists_isPath
  have hl : Forest.cross f g E x y ≤ Q.length := by
    have sub : (E.filter fun e => f e x ≠ g e y) ⊆ Q.edges.toFinset := by
      intro e he
      obtain ⟨he,hn⟩ := mem_filter.mp he
      rw [List.mem_toFinset]
      by_contra h
      apply hn
      rw [hf _ he,hg _ he]
      apply hL e he
      obtain ⟨m,n⟩ := e
      exact reachable_deleteEdges_iff_exists_walk.mpr ⟨Q,h⟩
    have he := (card_le_card sub).trans (List.toFinset_card_le _)
    have hh : Forest.cross f g E x y = (E.filter fun e => f e x ≠ g e y).card := by
      unfold Forest.cross Forest.bit
      trans ∑ e ∈ E, if f e x ≠ g e y then 1 else 0
      · apply sum_congr rfl
        intro e _
        by_cases h : f e x = g e y <;> simp [h]
      · rw [sum_boole,Nat.cast_id]
    rw [hh]
    simpa using he
  have hout : ∀ z ∈ (Q.mapLe hT).support, z ∉ P.support := by
    rw [support_mapLe_eq_support]
    intro z hz
    rcases mem_support_iff_exists_mem_edges.mp hz with rfl|⟨e,he,hz'⟩
    · exact hr
    obtain ⟨i,j⟩ := e
    have hij : T.Adj i j := Q.edges_subset_edgeSet he
    rcases Sym2.mem_iff.mp hz' with rfl|rfl
    · exact ho _ _ hij
    exact ho _ _ hij.symm
  have h1 : (cons hxd (Q.mapLe hT)).IsPath := (cons_isPath_iff _ _).mpr
    (show (Q.mapLe hT).IsPath ∧ x ∉ (Q.mapLe hT).support from
    ⟨by simpa only [isPath_def,support_mapLe_eq_support] using hQ.support_nodup,fun h => hout x h hx⟩)
  have h2 : (cons hyr (cons hxd (Q.mapLe hT)).reverse).IsPath := by
    apply (cons_isPath_iff _ _).mpr
    refine ⟨h1.reverse,?_⟩
    rw [support_reverse,List.mem_reverse,support_cons,List.mem_cons]
    exact fun h => h.elim (Ne.symm hne) (fun h => hout y h hy)
  refine ⟨_,⟨h2.reverse,?_⟩,?_,by simp only [length_reverse,length_cons,length_mapLe]; omega⟩
  · intro z hz hz'
    simp only [support_reverse,List.mem_reverse,support_cons,List.mem_cons] at hz
    exact Or.symm (hz.imp_right (fun h => h.resolve_right (fun h => hout z h hz')))
  intro z hz hz'
  simp only [support_reverse,List.mem_reverse,support_cons,List.mem_cons,support_mapLe_eq_support] at hz
  rcases hz with rfl|rfl|hz
  · exact (hz' hy).elim
  · exact (hz' hx).elim
  obtain ⟨m,n,he⟩ := mem_support_iff_exists_append.mp hz
  exact along (R := fun x => col x = col d) m rfl
    (fun x y h hx => (hc x y h).symm.trans hx)
end OP3440.Ports

namespace OP3440.Ports
open SimpleGraph SimpleGraph.Walk Finset Forest Rect
variable {V ι : Type*} [Fintype V] [DecidableEq V] {G T : SimpleGraph V} {u v w : V}
  {X : Set V} {P : G.Walk u v} {C : G.Walk w w} {E : Finset (Sym2 V)}

lemma labels (ht : T.IsAcyclic) (hE : ∀ e ∈ E, e ∈ T.edgeSet)
    (col : V → Bool) (hc : ∀ a b, T.Adj a b → col a = col b) :
    ∃ (tag : Sym2 V → Bool) (L : Sym2 V → V → Bool),
    ∀ e ∈ E, (∀ a b, (T.deleteEdges {e}).Reachable a b → L e a = L e b) ∧
      (∑ i ∈ E, toll (L e) i) = 1 ∧ (∀ z, L e z = true → col z = tag e) := by
  classical
  have aux (e) : ∃ d l, e ∈ E →
      (∀ a b, (T.deleteEdges {e}).Reachable a b → l a = l b) ∧
      (∑ i ∈ E, toll l i) = 1 ∧ (∀ z, l z = true → col z = d) := by
    by_cases hh : e ∈ E
    swap
    · exact ⟨false,fun _ => false,fun h => (hh h).elim⟩
    obtain ⟨a,b⟩ := e
    let D := T.deleteEdges {s(a,b)}
    let l (z : V) := decide (D.Reachable a z)
    have heq (x y) (hxy : D.Reachable x y) : l x = l y := by
      have hh : D.Reachable a x ↔ D.Reachable a y :=
        ⟨fun h => h.trans hxy,fun h => h.trans hxy.symm⟩
      simp only [l,hh]
    refine ⟨col a,l,fun _ => ⟨heq,?_,?_⟩⟩
    · rw [sum_eq_single_of_mem s(a,b) hh]
      · have hn : ¬D.Reachable a b := isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp ht (hE _ hh))
        change Forest.bit (l a) (l b) = 1
        simp [Forest.bit,l,hn]
      rintro ⟨x,y⟩ hxy hne
      have hD : D.Adj x y := deleteEdges_adj.mpr ⟨hE _ hxy,hne⟩
      change Forest.bit (l x) (l y) = 0
      simp [Forest.bit,heq _ _ hD.reachable]
    intro z hz
    obtain ⟨q⟩ := (of_decide_eq_true hz : D.Reachable a z)
    exact along (R := fun x => col x = col a) q rfl
      (fun x y h hx => (hc x y (deleteEdges_adj.mp h).1).symm.trans hx)
  choose tag L hL using aux
  exact ⟨tag,L,hL⟩
end OP3440.Ports

open SimpleGraph SimpleGraph.Walk Finset OP3440.Forest in
theorem op3440_two_region_tree_budget {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (P : G.Walk u v) (hp : P.IsPath)
    (hmax : ∀ Q : G.Walk u v, Q.IsPath → Q.length ≤ P.length)
    (c : ℕ) (hcap : c ≤ P.length + 1)
    (hm : ∀ x, ∀ D : G.Walk x x, D.IsCycle → D.length ≤ c)
    (Y : Finset V) (hY : ∀ x ∈ Y, x ∈ P.support) (hcard : 3 ≤ Y.card)
    (T : SimpleGraph V) (ht : T ≤ G) (ho : ∀ x y, T.Adj x y → x ∉ P.support)
    (hacy : T.IsAcyclic) (col : V → Bool) (hc : ∀ x y, T.Adj x y → col x = col y)
    (A B : V → V) (hA : ∀ x ∈ Y, ∀ z, z = A x ∨ z = B x → G.Adj x z ∧ z ∉ P.support)
    (hr : ∀ x ∈ Y, ∀ y ∈ Y, ∀ a b, (a = A x ∨ a = B x) → (b = A y ∨ b = B y) →
      col a = col b → T.Reachable a b)
    (hev : (∑ x ∈ Y, OP3440.Forest.bit (col (A x)) (col (B x))) % 2 = 0)
    (hpos : 0 < ∑ x ∈ Y, OP3440.Forest.bit (col (A x)) (col (B x)))
    (E : Finset (Sym2 V)) (he : ∀ e ∈ E, e ∈ T.edgeSet)
    (hodd : ∀ L : V → Bool, (∑ i ∈ E, toll L i) = 1 →
      (∑ x ∈ Y, (OP3440.Forest.bit (L (A x)) false + OP3440.Forest.bit (L (B x)) false)) % 2 = 1) :
    E.card + 2 * Y.card ≤ c := by
  classical
  obtain ⟨tag,L,hL⟩ := OP3440.Ports.labels hacy he col hc
  let F (d : Bool) (x : V) := if col (A x) = d then A x else B x
  let H (d : Bool) (x : V) := if col (B x) = d then B x else A x
  let f (e : Sym2 V) (x : V) := L e (F (tag e) x)
  let g (e : Sym2 V) (x : V) := L e (H (tag e) x)
  let U (d : Bool) := {x | col x = d}
  have hU (d d' : Bool) (hne : d ≠ d') : Disjoint (U d) (U d') :=
    Set.disjoint_left.mpr (fun _ hx hy => hne (Eq.trans (Eq.symm hx) hy))
  apply op3440_shared_mark_cut_budget P hp hmax c hcap hm Y hY hcard
    (col ∘ A) (col ∘ B) hev hpos E tag f g _ _ U hU
  · intro i hi t ht' d x hx y hy hne ha hb
    have pick (i) (hi : i = f ∨ i = g) (x) (ha : OP3440.Ports.useAt (col ∘ A) (col ∘ B) d x) :
        ∃ a, (a = A x ∨ a = B x) ∧ col a = d ∧
          ∀ e ∈ E.filter (fun e => tag e = d), i e x = L e a := by
      change col (A x) = d ∨ col (B x) = d at ha
      rcases hi with rfl|rfl
      · refine ⟨F d x,by unfold F; split <;> simp,?_,?_⟩
        · unfold F
          split
          · assumption
          next h => exact ha.resolve_left h
        intro e he
        simp only [f,(mem_filter.mp he).2]
      · refine ⟨H d x,by unfold H; split <;> simp,?_,?_⟩
        · unfold H
          split
          · assumption
          next h => exact ha.resolve_right h
        intro e he
        simp only [g,(mem_filter.mp he).2]
    obtain ⟨a,ha,ca,fa⟩ := pick i hi x ha
    obtain ⟨b,hb,cb,fb⟩ := pick t ht' y hb
    obtain ⟨xa,oa⟩ := hA x hx _ ha
    obtain ⟨yb,ob⟩ := hA y hy _ hb
    have hh := hr x hx y hy _ _ ha hb (ca.trans cb.symm)
    obtain ⟨Q,hq,hu,hl⟩ := OP3440.Ports.oneJump ht ho col hc L
      (fun e he => (hL _ (mem_filter.mp he).1).1) i t (hY x hx) (hY y hy) hne xa oa yb ob hh fa fb
    exact ⟨Q,hq,fun z hz h => (hu z hz h).trans ca,hl⟩
  · intro e he x hx hn
    have hm := (hL e he).2.2
    by_cases h : col (A x) = tag e
    · by_cases h' : col (B x) = tag e
      · exact ⟨h,h'⟩
      simp [f,g,F,H,h,h'] at hn
    by_cases h' : col (B x) = tag e
    · simp [f,g,F,H,h,h'] at hn
    have h1 := Bool.eq_false_iff.mpr (mt (hm (A x)) h)
    have h2 := Bool.eq_false_iff.mpr (mt (hm (B x)) h')
    simp [f,g,F,H,h,h',h1,h2] at hn
  · intro e he
    rw [← hodd (L e) (hL e he).2.1]
    congr 1
    apply sum_congr rfl
    intro x hx
    have hm := (hL e he).2.2
    have eq (a b : V) : OP3440.Ports.entry (tag e) (col a)
        (L e (if col a = tag e then a else b)) = OP3440.Forest.bit (L e a) false := by
      by_cases h : col a = tag e
      · simp [OP3440.Ports.entry,h,OP3440.Forest.bit]; cases L e a <;> rfl
      have hh := Bool.eq_false_iff.mpr (mt (hm a) h)
      simp [OP3440.Ports.entry,h,OP3440.Forest.bit,hh]
    exact congrArg₂ Nat.add (eq (A x) (B x)) (eq (B x) (A x))
