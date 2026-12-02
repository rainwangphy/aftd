import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# trees_single_vertex_gluing

Topic: algorithms   Node: cf0a936659d8

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

Two finite trees mapped into vertex sets that cover the ambient type and meet in exactly one vertex form a tree when their mapped edge sets are united.
-/

open scoped Classical
open Finset

theorem trees_single_vertex_gluing {Z : Type*} [Fintype Z] [DecidableEq Z]
    (A B : Finset Z) (r : Z) (hu : A ∪ B = Finset.univ) (hi : A ∩ B = {r})
    (TA : SimpleGraph (↑A : Set Z)) (TB : SimpleGraph (↑B : Set Z))
    (hta : TA.IsTree) (htb : TB.IsTree) :
    (TA.map (Function.Embedding.subtype (· ∈ (↑A : Set Z))) ⊔
      TB.map (Function.Embedding.subtype (· ∈ (↑B : Set Z)))).IsTree := by
  classical
  have hr : r ∈ A ∩ B := by rw [hi]; simp
  have ha : r ∈ A := (Finset.mem_inter.mp hr).1
  have hb : r ∈ B := (Finset.mem_inter.mp hr).2
  let fa := Function.Embedding.subtype (· ∈ (↑A : Set Z))
  let fb := Function.Embedding.subtype (· ∈ (↑B : Set Z))
  let GA : SimpleGraph Z := TA.map fa
  let GB : SimpleGraph Z := TB.map fb
  let H : SimpleGraph Z := GA ⊔ GB
  let homA : TA →g H := ⟨fa, by
    intro u v h
    exact (show GA ≤ H from le_sup_left) ((SimpleGraph.map_adj fa TA (fa u) (fa v)).mpr ⟨u,v,h,rfl,rfl⟩)⟩
  let homB : TB →g H := ⟨fb, by
    intro u v h
    exact (show GB ≤ H from le_sup_right) ((SimpleGraph.map_adj fb TB (fb u) (fb v)).mpr ⟨u,v,h,rfl,rfl⟩)⟩
  have connected : H.Connected := by
    letI : Nonempty Z := ⟨r⟩
    refine ⟨?_⟩
    have paths : ∀ x, H.Reachable r x := by
      intro x
      have hx : x ∈ A ∨ x ∈ B := by
        have : x ∈ A ∪ B := by rw [hu]; simp
        exact Finset.mem_union.mp this
      rcases hx with hx | hx
      · exact (hta.connected ⟨r,ha⟩ ⟨x,hx⟩).map homA
      · exact (htb.connected ⟨r,hb⟩ ⟨x,hx⟩).map homB
    exact fun x y => (paths x).symm.trans (paths y)
  have ga_in {u v : Z} (h : GA.Adj u v) : u ∈ A ∧ v ∈ A := by
    obtain ⟨x,y,_,rfl,rfl⟩ := (SimpleGraph.map_adj fa TA u v).mp h
    exact ⟨x.2,y.2⟩
  have gb_in {u v : Z} (h : GB.Adj u v) : u ∈ B ∧ v ∈ B := by
    obtain ⟨x,y,_,rfl,rfl⟩ := (SimpleGraph.map_adj fb TB u v).mp h
    exact ⟨x.2,y.2⟩
  have hd : Disjoint GA.edgeFinset GB.edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro e heA heB
    induction e using Sym2.inductionOn with
    | hf u v =>
      have a := ga_in ((GA.mem_edgeFinset).mp heA)
      have b := gb_in ((GB.mem_edgeFinset).mp heB)
      have eu : u = r := by
        have x : u ∈ A ∩ B := Finset.mem_inter.mpr ⟨a.1,b.1⟩
        simpa [hi] using x
      have ev : v = r := by
        have x : v ∈ A ∩ B := Finset.mem_inter.mpr ⟨a.2,b.2⟩
        simpa [hi] using x
      have adj : GA.Adj u v := (GA.mem_edgeFinset).mp heA
      subst u
      subst v
      exact adj.ne rfl
  have hc : H.edgeFinset.card = GA.edgeFinset.card + GB.edgeFinset.card := by
    change (GA ⊔ GB).edgeFinset.card = _
    rw [SimpleGraph.edgeFinset_sup,Finset.card_union_of_disjoint hd]
  have ea : GA.edgeFinset.card = TA.edgeFinset.card := SimpleGraph.card_edgeFinset_map fa TA
  have eb : GB.edgeFinset.card = TB.edgeFinset.card := SimpleGraph.card_edgeFinset_map fb TB
  have ca := hta.card_edgeFinset
  have cb := htb.card_edgeFinset
  have cv := Finset.card_union_add_card_inter A B
  rw [hu,hi,Finset.card_univ,Finset.card_singleton] at cv
  have eqcard : Nat.card H.edgeSet + 1 = Nat.card Z := by
    simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hc ea eb ca cb
    have cardA : Nat.card (↑A : Set Z) = A.card := by simp [Nat.card_eq_fintype_card]
    have cardB : Nat.card (↑B : Set Z) = B.card := by simp [Nat.card_eq_fintype_card]
    rw [cardA] at ca
    rw [cardB] at cb
    simp only [← Nat.card_eq_fintype_card] at cv
    omega
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨connected,eqcard⟩
