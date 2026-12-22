import AFTD.Prelude
import AFTD.Kb.Tcs.PetrialNullityPolyLeafFinset
import AFTD.Kb.Tcs.PetrialNullityPolyDisjointFinsetUnion
import AFTD.Kb.Tcs.PetrialNullityPolyCardOneFinset
import AFTD.Kb.Tcs.PetrialNullityPolyEmptyFinset
import AFTD.Kb.Tcs.PetrialNullityPolyIso
import AFTD.Kb.Tcs.PetrialNullityPoly
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op_1239_subcubic_transfer_induction

Topic: combinatorics   Node: b55b25fda448

Provenance: helper lemma. GH-2 part (b), OP-1239. Rooted transfer induction from the induced-graph leaf recurrence of arXiv:2611.07503. The path transfer realizes the length recurrence in the issue supplement at https://github.com/tomato414941/truth-mines/blob/00d945de9c/experiments/partial-petrial-trees/SUBDIVISIONS.md .

Let G be a finite tree on a nontrivial vertex type with decidable equality and adjacency, and maximum degree at most three. Let R(n,A,B) be a predicate on natural numbers and pairs of polynomials over the naturals. Suppose R contains (0,1,1), is closed under (n,A,B) ↦ (n,A+2B,A), and combines (n,A,B) and (m,C,D) into (n+m+1,AC+2(AD+BC+XBD),AC). If b is the number of vertices of degree three, there are A,B with R(b,A,B) and nullity polynomial of G equal to A+2B+XA.
-/

open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500
namespace SixBranch
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {s t a b : Finset V} {x y z u : V}

-- A nonempty branch meets its complement by exactly one oriented edge.
def Cut (G : SimpleGraph V) (s : Finset V) (x u : V) : Prop :=
  x ∈ s ∧ u ∉ s ∧ G.Adj x u ∧ ∀ i ∈ s, ∀ j ∉ s, G.Adj i j → i=x ∧ j=u

def Arm (G : SimpleGraph V) (t : Finset V) (x : V) : Prop :=
  t = ∅ ∨ ∃ y, Cut G t y x

lemma closed (tree : G.IsTree) (t : Finset V) (x : V) (out : x ∉ t)
    (step : ∀ i ∈ t, ∀ j, G.Adj i j → j ∈ t) : t=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  apply out
  have e := (reachable_iff_reflTransGen _ _).mp (tree.connected v x)
  clear out
  induction e with
  | refl => exact hv
  | tail _ h ih => exact step _ ih _ h

lemma child (tree : G.IsTree) (cs : Cut G s x u) (hy : G.Adj x y) (ne : y≠u) :
    ∃ t : Finset V, t ⊆ s ∧ Cut G t y x := by
  classical
  let H := G.deleteEdges {s(y,x)}
  let t := s.filter (H.Reachable y)
  have ys : y ∈ s := Classical.byContradiction fun h => ne (cs.2.2.2 x cs.1 y h hy).2
  have nx : ¬ H.Reachable y x := isBridge_iff.mp
    (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic hy.symm)
  refine ⟨t,filter_subset _ _,mem_filter.mpr ⟨ys,.refl _⟩,fun h => nx (mem_filter.mp h).2,
    hy.symm,?_⟩
  intro i hi j nj ij
  obtain ⟨is',yi⟩ := mem_filter.mp hi
  have ix : i≠x := by rintro rfl; exact nx yi
  have js : j ∈ s := Classical.byContradiction fun h => ix (cs.2.2.2 i is' j h ij).1
  have he : s(i,j) = s(y,x) := by
    by_contra h
    exact nj (mem_filter.mpr ⟨js,yi.trans (show H.Adj i j from
      deleteEdges_adj.mpr ⟨ij,by simpa only [Set.mem_singleton_iff] using h⟩).reachable⟩)
  exact (Sym2.eq_iff.mp he).resolve_right (fun e => ix e.1)

lemma exclusive (tree : G.IsTree) (ca : Cut G a y x) (cb : Cut G b z x) (ne : y≠z) :
    Disjoint a b := by
  have eq : a ∩ b=∅ := by
    apply closed tree _ x (fun h => ca.2.1 (mem_inter.mp h).1)
    intro i hi j ij
    obtain ⟨ia,ib⟩ := mem_inter.mp hi
    have ix : i≠x := by rintro rfl;exact ca.2.1 ia
    have no : j≠x := by
      rintro rfl
      exact ne ((ca.2.2.2 _ ia _ ca.2.1 ij).1.symm.trans (cb.2.2.2 _ ib _ cb.2.1 ij).1)
    exact mem_inter.mpr ⟨Classical.byContradiction fun q => no (ca.2.2.2 _ ia _ q ij).2,
      Classical.byContradiction fun q => no (cb.2.2.2 _ ib _ q ij).2⟩
  exact disjoint_iff_inter_eq_empty.mpr eq

lemma Arm.out (w : Arm G a x) : x ∉ a := by
  rcases w with rfl|⟨_,h⟩
  · simp
  exact h.2.1

lemma Arm.exit (w : Arm G a x) (i : V) (hi : i ∈ a) (j : V) (hj : j ∉ a) (ij : G.Adj i j) :
    j=x := by
  rcases w with rfl|⟨_,h⟩
  · simp at hi
  exact (h.2.2.2 _ hi _ hj ij).2

lemma partition (tree : G.IsTree) (cs : Cut G s x u)
    (aa : Arm G a x) (ab : Arm G b x) (sa : a ⊆ s) (sb : b ⊆ s)
    (cover : ∀ i, G.Adj x i → i≠u → i ∈ a ∪ b) :
    s = insert x (a ∪ b) := by
  have eq : s \ insert x (a ∪ b)=∅ := by
    apply closed tree _ x (by simp)
    intro i hi j ij
    obtain ⟨is',ni⟩ := mem_sdiff.mp hi
    simp only [mem_insert,mem_union,not_or] at ni
    have js : j ∈ s := Classical.byContradiction fun h => ni.1 (cs.2.2.2 _ is' j h ij).1
    refine mem_sdiff.mpr ⟨js,?_⟩
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact (not_or.mpr ni.2) (mem_union.mp (cover i ij.symm (by rintro rfl;exact cs.2.1 is')))
    rcases mem_union.mp h with h|h
    · exact ni.1 (aa.exit j h i ni.2.1 ij.symm)
    exact ni.1 (ab.exit j h i ni.2.2 ij.symm)
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp eq)
    (insert_subset cs.1 (union_subset sa sb))

lemma split (tree : G.IsTree) (deg : G.maxDegree ≤ 3) (cs : Cut G s x u) :
    ∃ a b : Finset V, Arm G a x ∧ Arm G b x ∧ Disjoint a b ∧
      s = insert x (a ∪ b) ∧ (G.degree x=3 ↔ a≠∅ ∧ b≠∅) := by
  let t := (G.neighborFinset x).erase u
  have mem (i) : i ∈ t ↔ i≠u ∧ G.Adj x i := by simp [t]
  have e : t.card+1=G.degree x := by
    exact card_erase_add_one (show u ∈ G.neighborFinset x by simpa using cs.2.2.1)
  have d := (G.degree_le_maxDegree x).trans deg
  have emp : Arm G ∅ x := .inl rfl
  have cases : t.card=0 ∨ t.card=1 ∨ t.card=2 := by omega
  rcases cases with h|h|h
  · refine ⟨∅,∅,emp,emp,by simp,partition tree cs emp emp (empty_subset _) (empty_subset _) ?_,
      by simp [show G.degree x≠3 by omega]⟩
    intro i adj ne
    exact False.elim (by simpa [card_eq_zero.mp h] using (mem i).mpr ⟨ne,adj⟩)
  · obtain ⟨y,hy⟩ := card_eq_one.mp h
    obtain ⟨ne,adj⟩ := (mem y).mp (by simp [hy])
    obtain ⟨a,sa,ca⟩ := child tree cs adj ne
    have aa : Arm G a x := .inr ⟨y,ca⟩
    refine ⟨a,∅,aa,emp,by simp,partition tree cs aa emp sa (empty_subset _) ?_,
      by simp [show G.degree x≠3 by omega]⟩
    intro i ad nu
    have eq : i=y := by simpa [hy] using (mem i).mpr ⟨nu,ad⟩
    exact mem_union_left _ (eq.symm ▸ ca.1)
  obtain ⟨y,z,yz,hy⟩ := card_eq_two.mp h
  obtain ⟨ny,ay⟩ := (mem y).mp (by simp [hy])
  obtain ⟨nz,az⟩ := (mem z).mp (by simp [hy])
  obtain ⟨a,sa,ca⟩ := child tree cs ay ny
  obtain ⟨b,sb,cb⟩ := child tree cs az nz
  have aa : Arm G a x := .inr ⟨y,ca⟩
  have ab : Arm G b x := .inr ⟨z,cb⟩
  refine ⟨a,b,aa,ab,exclusive tree ca cb yz,partition tree cs aa ab sa sb ?_,?_⟩
  · intro i ad nu
    have eq : i=y ∨ i=z := by simpa [hy] using (mem i).mpr ⟨nu,ad⟩
    rcases eq with rfl|rfl
    · exact mem_union_left _ ca.1
    exact mem_union_right _ cb.1
  exact iff_of_true (by omega) ⟨nonempty_iff_ne_empty.mp ⟨y,ca.1⟩,nonempty_iff_ne_empty.mp ⟨z,cb.1⟩⟩
end SixBranch

open Finset SimpleGraph Polynomial
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
namespace SixBranch
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {s t a b : Finset V} {x y z u : V}

noncomputable def P (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :=
  petrial_nullity_poly (G.induce (s : Set V))

lemma entire (G : SimpleGraph V) [DecidableRel G.Adj] :
    P G univ=petrial_nullity_poly G := by
  let e : G.induce ((univ : Finset V) : Set V) ≃g G := {
    toEquiv := {
      toFun := fun x => x.val
      invFun := fun v => ⟨v,mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    map_rel_iff' := by rfl }
  exact petrial_nullity_poly_iso _ _ e

lemma insertLeaf (xt : x ∉ t) (adj : G.Adj x u)
    (only : ∀ v ∈ t, G.Adj x v → v=u) :
    P G (insert x t) =
      if u ∈ t then P G t + 2*P G (t.erase u) else (1+X)*P G t := by
  split
  · rename_i hu
    have hx := mem_insert_self x t
    have h := mem_insert_of_mem (b:=x) hu
    have dg : (G.induce ((insert x t : Finset V) : Set V)).degree ⟨x,hx⟩=1 := by
      apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      refine ⟨⟨u,h⟩,adj,?_⟩
      intro w hw
      exact Subtype.ext (only w.1 ((mem_insert.mp w.2).resolve_left
        (SimpleGraph.Adj.ne (show G.Adj x w.1 from hw)).symm) hw)
    have e := petrial_nullity_poly_leaf_finset G _ x u hx h dg adj
    change P G (insert x t) = P G ((insert x t).erase x)+2*P G (((insert x t).erase x).erase u) at e
    rw [erase_insert xt] at e
    exact e
  rename_i hu
  have e := petrial_nullity_poly_disjoint_finset_union G {x} t
    (by simpa using xt) (by
      intro i hi j hj hj'
      have ix : i=x := mem_singleton.mp hi
      subst i
      exact hu (only _ hj hj' ▸ hj))
  rw [petrial_nullity_poly_card_one_finset G {x} (by simp)] at e
  change P G ({x} ∪ t) = (1+X)*P G t at e
  rw [singleton_union] at e
  exact e

-- Test in every disjoint context. If the parent u occurs, the second
-- term removes it. If absent, the separated branch has value A + X*B.
def Resp (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (u : V)
    (A B : Polynomial ℕ) : Prop :=
  ∀ t : Finset V, Disjoint s t →
    P G (s ∪ t) = if u ∈ t then A*P G t+2*B*P G (t.erase u) else (A+X*B)*P G t

lemma emptyResp (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Resp G ∅ u 1 0 := by
  intro t _
  simp

lemma compose (cs : Cut G s x u) (aa : Arm G a x) (ab : Arm G b x) (dis : Disjoint a b)
    (eq : s = insert x (a ∪ b)) {A B C D : Polynomial ℕ}
    (ra : Resp G a x A B) (rb : Resp G b x C D) :
    Resp G s u (A*C+2*(A*D+B*C+X*B*D)) (A*C) := by
  intro t dt
  have dt' := dt
  rw [eq,disjoint_insert_left,disjoint_union_left] at dt'
  obtain ⟨xt,at',bt⟩ := dt'
  have leaf := insertLeaf xt cs.2.2.1 (fun v hv h => (cs.2.2.2 _ cs.1 v
    (fun m => disjoint_left.mp dt m hv) h).2)
  have d : Disjoint a (insert x (b ∪ t)) :=
    disjoint_insert_right.mpr ⟨aa.out,disjoint_union_right.mpr ⟨dis,at'⟩⟩
  have f : Disjoint b (insert x t) := disjoint_insert_right.mpr ⟨ab.out,bt⟩
  have e : s ∪ t=a ∪ insert x (b ∪ t) := by
    ext i
    simp only [eq,mem_insert,mem_union]
    tauto
  rw [e,ra _ d,if_pos (mem_insert_self _ _),erase_insert (show x ∉ b ∪ t by simp [ab.out,xt]),
      rb _ bt,if_neg xt,show insert x (b ∪ t)=b ∪ insert x t by ext; simp,
      rb _ f,if_pos (mem_insert_self _ _),erase_insert xt,leaf]
  split <;> ring

noncomputable def branches (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :=
  (s.filter fun v => G.degree v=3).card

lemma count (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (s : Finset V) (out : x ∉ s) :
    branches G (insert x s) = branches G s + if G.degree x=3 then 1 else 0 := by
  unfold branches
  by_cases e : G.degree x=3 <;> simp [filter_insert,e,out]

lemma total (G : SimpleGraph V) [DecidableRel G.Adj] (d : Disjoint a b) :
    branches G (a ∪ b) = branches G a + branches G b := by
  unfold branches
  rw [filter_union,card_union_of_disjoint]
  exact d.mono (filter_subset _ _) (filter_subset _ _)
end SixBranch

open Finset SimpleGraph Polynomial
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
namespace SixBranch
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {s t a b : Finset V} {x y z u : V}

lemma build (tree : G.IsTree) (deg : G.maxDegree ≤ 3) (R : ℕ → Polynomial ℕ → Polynomial ℕ → Prop)
    (leaf : R 0 1 1)
    (path : ∀ n A B, R n A B → R n (A+2*B) A)
    (fork : ∀ n m A B C D, R n A B → R m C D →
      R (n+m+1) (A*C+2*(A*D+B*C+X*B*D)) (A*C))
    (s : Finset V) (u : V) (arm : Arm G s u) :
    ∃ A B, Resp G s u A B ∧
      ((s=∅ ∧ A=1 ∧ B=0) ∨ (s≠∅ ∧ R (branches G s) A B)) := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    rcases arm with rfl|⟨x,cs⟩
    · exact ⟨1,0,emptyResp G u,Or.inl ⟨rfl,rfl,rfl⟩⟩
    obtain ⟨a,b,aa,ab,dis,eq,dg⟩ := split tree deg cs
    have xn := aa.out
    have xb := ab.out
    have sa : a ⊂ s := by
      rw [eq]
      exact ⟨(subset_union_left.trans (subset_insert _ _)),fun e => xn (e (mem_insert_self _ _))⟩
    have sb : b ⊂ s := by
      rw [eq]
      exact ⟨(subset_union_right.trans (subset_insert _ _)),fun e => xb (e (mem_insert_self _ _))⟩
    obtain ⟨A,B,ra,ha⟩ := ih a sa x aa
    obtain ⟨C,D,rb,hb⟩ := ih b sb x ab
    refine ⟨_,_,compose cs aa ab dis eq ra rb,Or.inr ⟨nonempty_iff_ne_empty.mp ⟨x,cs.1⟩,?_⟩⟩
    rw [eq,count _ _ _ (by simp [xn,xb]),total G dis,if_congr dg rfl rfl]
    have empty : branches G ∅=0 := by simp [branches]
    rcases ha with ⟨rfl,rfl,rfl⟩|⟨na,ha⟩ <;>
      rcases hb with ⟨rfl,rfl,rfl⟩|⟨nb,hb⟩
    · simpa [empty] using leaf
    · simpa [empty] using path _ _ _ hb
    · simpa [empty] using path _ _ _ ha
    simpa [na,nb] using fork _ _ _ _ _ _ ha hb

lemma start (G : SimpleGraph V) [DecidableRel G.Adj] (tree : G.IsTree) [Nontrivial V] :
    ∃ x u, G.degree u=1 ∧ Cut G (univ.erase u) x u := by
  obtain ⟨u,hu⟩ := tree.exists_vert_degree_one_of_nontrivial
  obtain ⟨x,hx,h⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu
  refine ⟨x,u,hu,mem_erase.mpr ⟨hx.ne.symm,mem_univ _⟩,notMem_erase _ _,hx.symm,?_⟩
  intro i _ j hj ij
  have ju : j=u := by simpa using hj
  subst j
  exact ⟨h i ij.symm,rfl⟩
end SixBranch

open SixBranch

theorem op_1239_subcubic_transfer_induction {V : Type*} [Nontrivial V] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (tree : G.IsTree) (deg : G.maxDegree ≤ 3)
    (R : ℕ → Polynomial ℕ → Polynomial ℕ → Prop)
    (leaf : R 0 1 1)
    (path : ∀ n A B, R n A B → R n (A+2*B) A)
    (fork : ∀ n m A B C D, R n A B → R m C D →
      R (n+m+1) (A*C+2*(A*D+B*C+Polynomial.X*B*D)) (A*C)) :
    ∃ A B, R (Finset.univ.filter fun v => G.degree v=3).card A B ∧
      petrial_nullity_poly G = (A+2*B)+Polynomial.X*A := by
  rw [← entire G]
  change ∃ A B, R (branches G univ) A B ∧ _
  obtain ⟨x,u,hu,cs⟩ := start G tree
  obtain ⟨A,B,ra,ha⟩ := build tree deg R leaf path fork (univ.erase u) u (.inr ⟨x,cs⟩)
  have nu : univ.erase u ≠ (∅ : Finset V) := nonempty_iff_ne_empty.mp ⟨x,cs.1⟩
  have cnt : branches G univ = branches G (univ.erase u) := by
    have h := count G u (univ.erase u) (notMem_erase _ _)
    simpa [hu] using h
  rw [cnt]
  refine ⟨_,_,(ha.resolve_left fun g => nu g.1).2,?_⟩
  have recu := ra {u} (by simp)
  have h1 : P G {u} = 1+X := petrial_nullity_poly_card_one_finset _ _ (by simp)
  have h0 : P G ∅ = 1 := petrial_nullity_poly_empty_finset _
  rw [show univ.erase u ∪ ({u}:Finset V)=univ by ext; simp,
    if_pos (mem_singleton_self _),erase_singleton,h1,h0] at recu
  rw [recu]
  ring
