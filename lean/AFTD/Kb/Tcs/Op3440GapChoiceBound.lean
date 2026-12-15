import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440PricedGateReturns
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op3440_gap_choice_bound

Topic: graphs   Node: 6bba05b76ce1

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Reassignment of exterior paths with shared gates and free ends.

In a finite simple graph let P be longest between its ends and C a longest cycle. Take ordered anchors along P including both ends, with segment lengths r. Take mutually disjoint sets F(i) and T(g) avoiding all anchors, where F(i) contains the interior of segment i. Let I be a nonempty set of segment indices, q integer offsets, A(g) any finite sets of segment indices, and D(i,g) sets of indices in I for i in I. For each j in D(i,g), suppose the anchors of segment j can be ordered a,b with a cycle arc from a to a point z of T(g) contained in T(g) except at a. The arc is in either direction on a rotated C with its last edge removed. Require simple paths A from a to z meeting C only at its ends and Q from z to b with interior in F(i), whose total length plus q(i) exceeds r(i)+q(j). Then the product over g of the sizes of A(g) is at most the sum over i in I of the products over g of the sizes of A(g) minus D(i,g), taking a set difference inside each cardinality.
-/

set_option maxHeartbeats 3000000

open Finset OP3440.Reprice OP3440.Rect in
theorem op3440_gap_choice_bound {ι : Type*} [Fintype ι] {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {u v w : V}
    (P : G.Walk u v) (hp : P.IsPath)
    (hmax : ∀ Q : G.Walk u v, Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hc : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (x : Fin (n+1) → V) (h0 : x 0 = u) (hn : x (Fin.last n) = v)
    (hx : ∀ j, x j ∈ P.support) (ho : StrictMono (fun j => pos P (x j)))
    (F : Fin n → Set V) (T : ι → Set V)
    (hf : ∀ i k, x k ∉ F i) (ht : ∀ g k, x k ∉ T g)
    (hff : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (htt : ∀ g h, g ≠ h → Disjoint (T g) (T h))
    (hft : ∀ i g, Disjoint (F i) (T g))
    (hF : ∀ j : Fin n, ∀ z ∈ P.support,
      pos P (x j.castSucc) < pos P z → pos P z < pos P (x j.succ) → z ∈ F j)
    (r : Fin n → ℕ) (hr : ∀ j, pos P (x j.castSucc) + r j = pos P (x j.succ))
    (I : Finset (Fin n)) (hi : I.Nonempty) (q : Fin n → ℤ)
    (A : ι → Finset (Fin n)) (D : Fin n → ι → Finset (Fin n))
    (hw : ∀ i ∈ I, ∀ g, ∀ j ∈ D i g, j ∈ I ∧ ∃ m : ℕ, (r i : ℤ) + q j < (m : ℤ) + q i ∧
      (GateReturn C (F i) (T g) (x j.castSucc) (x j.succ) m ∨
       GateReturn C (F i) (T g) (x j.succ) (x j.castSucc) m)) :
    (∏ g, (A g).card) ≤ ∑ i ∈ I, ∏ g, (A g \ D i g).card := by
  classical
  let space (A : ι → Finset (Fin n)) : Finset (ι → Fin n) := Fintype.piFinset A
  let avoid (i : Fin n) := space (fun g => A g \ D i g)
  have hcover : space A ⊆ I.biUnion avoid := by
    intro f hf'
    have legal : ∀ g, f g ∈ A g := Fintype.mem_piFinset.mp hf'
    let B (j : Fin n) : Set V := {v | ∃ g, f g = j ∧ v ∈ T g}
    have h1 (i j : Fin n) (k : Fin (n+1)) : x k ∉ F i ∪ B j := by
      rintro (h|⟨g,_,hg⟩)
      · exact hf _ _ h
      · exact ht _ _ hg
    have h2 (i j : Fin n) : Disjoint (F i) (B j) := by
      rw [Set.disjoint_left]
      rintro z hz ⟨g,_,hg⟩
      exact Set.disjoint_left.mp (hft _ _) hz hg
    have h3 (i j a b : Fin n) (ia : i ≠ a) (jb : j ≠ b) :
        Disjoint (F i ∪ B j) (F a ∪ B b) := by
      rw [Set.disjoint_left]
      rintro z (h|h) (k|k)
      · exact Set.disjoint_left.mp (hff _ _ ia) h k
      · exact Set.disjoint_left.mp (h2 _ _) h k
      · exact Set.disjoint_left.mp (h2 _ _) k h
      · obtain ⟨g,hg,hu⟩ := h
        obtain ⟨l,hl,hv⟩ := k
        have hne : g ≠ l := fun e => jb (hg.symm.trans ((congrArg f e).trans hl))
        exact Set.disjoint_left.mp (htt _ _ hne) hu hv
    obtain ⟨p,hp'⟩ := op3440_priced_gate_returns P hp hmax C hc hCmax x h0 hn hx ho F B h1 h3 h2 hF r hr
    obtain ⟨i,hI,hbig⟩ := exists_max_image I (fun i => (r i : ℤ) + p i - q i) hi
    refine mem_biUnion.mpr ⟨i,hI,Fintype.mem_piFinset.mpr ?_⟩
    intro g
    refine mem_sdiff.mpr ⟨legal g,?_⟩
    intro hg
    obtain ⟨hj,m,hlt,hm⟩ := hw _ hI _ _ hg
    have lift (a b : V) (h : GateReturn C (F i) (T g) a b m) : GateReturn C (F i) (B (f g)) a b m := by
      obtain ⟨z,c,e,U,M,Q,hz,hu,hs,rest⟩ := h
      refine ⟨z,c,e,U,M,Q,⟨g,rfl,hz⟩,hu,?_,rest⟩
      exact fun v hv => (hs _ hv).imp_right (fun h => ⟨g,rfl,h⟩)
    have hu := hp' i (f g) m (hm.imp (lift _ _) (lift _ _))
    have hv := hbig _ hj
    omega
  have h := (card_le_card hcover).trans card_biUnion_le
  simpa only [avoid,space,Fintype.card_piFinset] using h
