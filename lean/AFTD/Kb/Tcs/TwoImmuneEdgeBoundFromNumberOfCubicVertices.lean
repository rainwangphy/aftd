import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneBipartiteCubicSideSharpEdgeBound
import AFTD.Kb.Tcs.TwoImmuneEdgeHighDegreeEndpoint
import AFTD.Kb.Tcs.GraphHasDCut
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.G

/-!
# two_immune_edge_bound_from_number_of_cubic_vertices

Topic: graphs   Node: 15dde6079b89

Provenance: original. Related work: Original partial bound on arXiv:2611.26556 Question 1, from the distinct-neighbor reservation argument for its cubic-side subfamily.

If a finite simple 2-immune graph has n ≥ 5 vertices, m edges and t vertices of degree three, then 3m ≥ 5(n−1)+2t.
-/

open Finset
open scoped Classical
noncomputable section
namespace ImmuneMixed2092
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Token (V : Type*) := V ⊕ (Sym2 V × Fin 3)
def row (G K : SimpleGraph V) (i : V) : Finset (Token V) :=
  (G.neighborFinset i).disjSum ((K.incidenceFinset i) ×ˢ (Finset.univ : Finset (Fin 3)))
def opp (N : Finset V) (R : Set V) (i : V) := N.filter (fun j => ¬(j ∈ R ↔ i ∈ R))

theorem mem_opp (T : Finset V) (R : Set V) (i j : V) :
    j ∈ opp T R i ↔ j ∈ T ∧ ¬(j ∈ R ↔ i ∈ R) := Finset.mem_filter

theorem extract (G K : SimpleGraph V) (H : Finset V) (closed : ∀ i ∈ H, K.neighborFinset i ⊆ H)
    (col : ImmuneReserve2092.coloring H (row G K)) :
    ∃ (R B : Set V), (∃ i ∈ H, i ∈ R) ∧ (∃ i ∈ H, i ∉ R) ∧
      ∀ i ∈ H, ((G.neighborFinset i).filter (fun l => ¬(l ∈ B ↔ i ∈ R))).card +
        (opp (K.neighborFinset i) R i).card ≤ 2 := by
  classical
  obtain ⟨R,B,p,q,red,blue⟩ := col
  let bad (i : V) := (row G K i).filter (fun t => ¬(t ∈ B ↔ i ∈ R))
  have bnd (i : V) (ih : i ∈ H) : (bad i).card ≤ 2 := by
    by_cases h : i ∈ R
    · simpa [bad,h] using red i ih h
    · simpa [bad,h] using blue i ih h
  refine ⟨R,{v | Sum.inl v ∈ B},p,q,?_⟩
  intro i ih
  let X := opp (K.neighborFinset i) R i
  have exists_copy (j : V) (hj : j ∈ X) : ∃ k : Fin 3, ¬(Sum.inr (s(i,j),k) ∈ B ↔ i ∈ R) := by
    obtain ⟨adj,opp'⟩ := Finset.mem_filter.mp hj
    have edge := (K.mem_neighborFinset _ _).mp adj
    by_contra! fail
    let copy : Fin 3 → Token V := fun k => Sum.inr (s(i,j),k)
    have cin : Function.Injective copy := by intro a b h; simpa [copy] using h
    have sub : Finset.univ.image copy ⊆ bad j := by
      intro z hz; obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
      apply Finset.mem_filter.mpr
      refine ⟨Finset.inr_mem_disjSum.mpr (Finset.mem_product.mpr ⟨(K.mem_incidenceFinset _ _).mpr
        (K.mk'_mem_incidenceSet_right_iff.mpr edge),Finset.mem_univ _⟩),?_⟩
      intro eq
      exact opp' (eq.symm.trans (fail k))
    have l := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ cin,Finset.card_univ,Fintype.card_fin] at l
    have h := bnd j (closed i ih adj); omega
  let k (j : V) := if h : j ∈ X then (exists_copy j h).choose else (0 : Fin 3)
  let Y := (G.neighborFinset i).filter (fun l => ¬(Sum.inl l ∈ B ↔ i ∈ R))
  let g := fun j => (s(i,j),k j)
  have inj : Function.Injective g := by
    intro x y he; have eq := congrArg Prod.fst he
    change s(i,x)=s(i,y) at eq
    exact (Sym2.mkEmbedding i).injective eq
  have sub : Y.disjSum (X.image g) ⊆ bad i := by
    intro t ht
    rcases Finset.mem_disjSum.mp ht with ⟨l,hl,rfl⟩|⟨z,hz,rfl⟩
    · obtain ⟨adj,oe⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨Finset.inl_mem_disjSum.mpr adj,oe⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨adj,oe⟩ := Finset.mem_filter.mp hj
      have badk := (exists_copy j hj).choose_spec
      refine Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mpr (Finset.mem_product.mpr ⟨(K.mem_incidenceFinset _ _).mpr
        (K.mk'_mem_incidenceSet_left_iff.mpr ((K.mem_neighborFinset _ _).mp adj)),Finset.mem_univ _⟩),?_⟩
      simpa [g,k,hj] using badk
  have l := (Finset.card_le_card sub).trans (bnd i ih)
  rw [Finset.card_disjSum,Finset.card_image_of_injective _ inj] at l
  exact l

theorem repaired_cut (G : SimpleGraph V) (P : Finset V) (low : ∀ i ∈ P, G.neighborFinset i ⊆ Pᶜ)
    (deg : ∀ i ∈ P, G.degree i ≤ 3) (R : Set V)
    (yes : ∃ i ∈ Pᶜ, i ∈ R) (no : ∃ i ∈ Pᶜ, i ∉ R)
    (hi : ∀ i ∈ Pᶜ, (opp (G.neighborFinset i) R i).card ≤ 2) : graph_has_d_cut G 2 := by
  classical
  let N := fun i => G.neighborFinset i
  let flip := fun i => i ∈ P ∧ 3 ≤ (opp (N i) R i).card
  let S := Finset.univ.filter (fun i => if flip i then i ∉ R else i ∈ R)
  have fixed {i : V} (h : i ∈ Pᶜ) : i ∈ S ↔ i ∈ R := by simp [S,flip,Finset.mem_compl.mp h]
  have all {i : V} (h : flip i) : ∀ j ∈ N i, ¬(j ∈ R ↔ i ∈ R) := by
    have u : (N i).card ≤ 3 := (G.card_neighborFinset_eq_degree i).le.trans (deg i h.1)
    have sub : opp (N i) R i ⊆ N i := Finset.filter_subset _ _
    have low' := h.2
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    intro j hj
    exact (Finset.mem_filter.mp (eq.symm ▸ hj : j ∈ opp (N i) R i)).2
  have bound (i : V) : (opp (N i) (S : Set V) i).card ≤ 2 := by
    by_cases f : flip i
    · have z : opp (N i) (S : Set V) i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro j hj
        obtain ⟨jn,os⟩ := (mem_opp _ _ _ _).mp hj
        have jj := fixed (low i f.1 jn)
        have r := all f j jn
        have ii : i ∈ S ↔ i ∉ R := by simp [S,f]
        apply os; change j ∈ S ↔ i ∈ S; rw [jj,ii]; tauto
      simp [z]
    · have ii : i ∈ S ↔ i ∈ R := by simp [S,f]
      have sub : opp (N i) (S : Set V) i ⊆ opp (N i) R i := by
        intro j hj; obtain ⟨jn,os⟩ := (mem_opp _ _ _ _).mp hj
        apply Finset.mem_filter.mpr; refine ⟨jn,?_⟩
        by_cases fj : flip j
        · have adj := (G.mem_neighborFinset _ _).mp jn
          exact fun e => all fj i ((G.mem_neighborFinset _ _).mpr adj.symm) e.symm
        · have jj : j ∈ S ↔ j ∈ R := by simp [S,fj]
          exact fun e => os (jj.trans (e.trans ii.symm))
      have cap : (opp (N i) R i).card ≤ 2 := by
        by_cases ip : i ∈ P
        · have nf : ¬3 ≤ (opp (N i) R i).card := fun h => f ⟨ip,h⟩; omega
        · exact hi i (Finset.mem_compl.mpr ip)
      exact (Finset.card_le_card sub).trans cap
  obtain ⟨a,ah,ar⟩ := yes; obtain ⟨b,bh,br⟩ := no
  refine ⟨S,⟨a,(fixed ah).mpr ar⟩,⟨b,Finset.mem_compl.mpr (fun h => br ((fixed bh).mp h))⟩,?_,?_⟩
  · intro i ih
    have e : opp (N i) (S : Set V) i = N i \ S := by ext j; simp [opp,ih]
    exact e ▸ bound i
  · intro i ih
    have n := Finset.mem_compl.mp ih
    have e : opp (N i) (S : Set V) i = N i ∩ S := by ext j; simp [opp,n]
    exact e ▸ bound i

attribute [-instance] SimpleGraph.instDecidableRelAdjBetweenOfDecidablePredMemSet in
set_option maxHeartbeats 1000000 in
theorem direct_count (G : SimpleGraph V) (P : Finset V) (low : ∀ i ∈ P, G.neighborFinset i ⊆ Pᶜ)
    (cubic : ∀ i ∈ P, G.degree i=3) (imm : graph_is_d_immune G 2) :
    5*(Pᶜ.card-1) ≤ 2*P.card+3*(G.between (Pᶜ : Finset V) (Pᶜ : Finset V)).edgeFinset.card ∧
    3*P.card+(G.between (Pᶜ : Finset V) (Pᶜ : Finset V)).edgeFinset.card=G.edgeFinset.card := by
  classical
  let H := Pᶜ
  let T := G.between (P : Set V) (H : Set V)
  let K := G.between (H : Set V) (H : Set V)
  have ih {i : V} : i ∈ H ↔ i ∉ P := Finset.mem_compl
  have lh {i : V} (ip : i ∈ P) : i ∉ H := fun h => (ih.mp h) ip
  have bip : T.IsBipartiteWith (P : Set V) (H : Set V) := by
    apply G.between_isBipartiteWith; exact Set.disjoint_left.mpr (fun _ h t => (ih.mp t) h)
  have lrow {i : V} (ip : i ∈ P) : T.neighborFinset i = G.neighborFinset i := by
    ext j; simp only [SimpleGraph.mem_neighborFinset]
    exact ⟨fun adj => adj.1,fun adj => ⟨adj,Or.inl ⟨ip,low i ip ((G.mem_neighborFinset _ _).mpr adj)⟩⟩⟩
  have sumL := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges bip
  have sumH := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' bip
  have dl (i : V) (ip : i ∈ P) : T.degree i=3 := by
    rw [← T.card_neighborFinset_eq_degree,lrow ip,G.card_neighborFinset_eq_degree,cubic i ip]
  rw [Finset.sum_congr rfl dl] at sumL
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at sumL
  have dis : Disjoint T.edgeFinset K.edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro e; induction e using Sym2.inductionOn with
    | _ i j =>
      intro t k
      have u : T.Adj i j := by simpa using t
      have v : K.Adj i j := by simpa using k
      rcases u.2 with ⟨ip,_⟩|⟨_,jp⟩ <;> rcases v.2 with ⟨ih,jh⟩|⟨ih,jh⟩
      all_goals first | exact lh ip ih | exact lh jp jh
  have join : T.edgeFinset ∪ K.edgeFinset=G.edgeFinset := by
    ext e; induction e using Sym2.inductionOn with
    | _ i j =>
      simp only [Finset.mem_union,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      constructor
      · exact fun h => h.elim (fun t => t.1) (fun k => k.1)
      · intro a; by_cases ip : i ∈ P
        · exact Or.inl ⟨a,Or.inl ⟨ip,low i ip ((G.mem_neighborFinset _ _).mpr a)⟩⟩
        · by_cases jp : j ∈ P
          · exact Or.inl ⟨a,Or.inr ⟨ih.mpr ip,jp⟩⟩
          · exact Or.inr ⟨a,Or.inl ⟨ih.mpr ip,ih.mpr jp⟩⟩
  have m := Finset.card_union_of_disjoint dis
  rw [join] at m
  refine ⟨?_,by change 3*P.card+K.edgeFinset.card=G.edgeFinset.card; omega⟩
  change 5*(H.card-1) ≤ 2*P.card+3*K.edgeFinset.card
  by_contra! fail
  have closed (i : V) (_ : i ∈ H) : K.neighborFinset i ⊆ H := by
    intro j hj; have h := (K.mem_neighborFinset _ _).mp hj
    exact h.2.elim And.right And.right
  have si : ∑ i ∈ H,K.degree i = 2*K.edgeFinset.card := by
    rw [← K.sum_degrees_eq_twice_card_edges]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ nin
    rw [← K.card_neighborFinset_eq_degree,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro j hj
    have h := (K.mem_neighborFinset _ _).mp hj; exact nin (h.2.elim And.left And.left)
  have sums : (∑ i ∈ H,(row T K i).card) = 3*P.card+6*K.edgeFinset.card := by
    simp only [row,Finset.card_disjSum,Finset.card_product,Finset.card_univ,Fintype.card_fin,
      SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_incidenceFinset_eq_degree,
      Finset.sum_add_distrib,← Finset.sum_mul]
    rw [sumH,si]; omega
  have all : P.disjSum (K.edgeFinset ×ˢ (Finset.univ : Finset (Fin 3))) ⊆ H.biUnion (row T K) := by
    intro t ht
    rcases Finset.mem_disjSum.mp ht with ⟨l,lp,rfl⟩|⟨⟨e,k⟩,ek,rfl⟩
    · have deg : (G.neighborFinset l).card=3 := (G.card_neighborFinset_eq_degree _).trans (cubic l lp)
      obtain ⟨i,il⟩ := Finset.card_pos.mp (by omega : 0<(G.neighborFinset l).card)
      have a := (G.mem_neighborFinset _ _).mp il
      have h : T.Adj i l := ⟨a.symm,Or.inr ⟨low l lp il,lp⟩⟩
      exact Finset.mem_biUnion.mpr ⟨i,low l lp il,Finset.inl_mem_disjSum.mpr ((T.mem_neighborFinset _ _).mpr h)⟩
    · obtain ⟨eh,_⟩ := Finset.mem_product.mp ek
      induction e using Sym2.inductionOn with
      | _ i j =>
        have kj : K.Adj i j := by simpa using eh
        refine Finset.mem_biUnion.mpr ⟨i,kj.2.elim And.left And.left,Finset.inr_mem_disjSum.mpr ?_⟩
        exact Finset.mem_product.mpr ⟨(K.mem_incidenceFinset _ _).mpr (K.mk'_mem_incidenceSet_left_iff.mpr kj),Finset.mem_univ _⟩
  have count := Finset.card_le_card all
  simp only [Finset.card_disjSum,Finset.card_product,Finset.card_univ,Fintype.card_fin] at count
  have budget : ImmuneReserve2092.sparse H (row T K) := by unfold ImmuneReserve2092.sparse; rw [sums]; omega
  obtain ⟨R,B,yes,no,cap⟩ := extract T K H closed (ImmuneReserve2092.abstract_cut H _ budget)
  let S : Set V := {i | if i ∈ P then i ∈ B else i ∈ R}
  have hh {i : V} (h : i ∈ H) : i ∈ S ↔ i ∈ R := by simp [S,ih.mp h]
  apply imm
  apply repaired_cut G P low (fun i h => (cubic i h).le) S
  · obtain ⟨i,h,r⟩ := yes; exact ⟨i,h,(hh h).mpr r⟩
  · obtain ⟨i,h,r⟩ := no; exact ⟨i,h,fun t => r ((hh h).mp t)⟩
  · intro i h
    let Y := (T.neighborFinset i).filter (fun l => ¬(l ∈ B ↔ i ∈ R))
    let X := opp (K.neighborFinset i) R i
    have sub : opp (G.neighborFinset i) S i ⊆ Y ∪ X := by
      intro j hj
      obtain ⟨jn,os⟩ := (mem_opp _ S i j).mp hj
      have a := (G.mem_neighborFinset _ _).mp jn
      by_cases jp : j ∈ P
      · apply Finset.mem_union_left; apply Finset.mem_filter.mpr
        exact ⟨(T.mem_neighborFinset _ _).mpr ⟨a,Or.inr ⟨h,jp⟩⟩,fun e => os ((show j ∈ S ↔ j ∈ B by simp [S,jp]).trans (e.trans (hh h).symm))⟩
      · have jh := ih.mpr jp
        apply Finset.mem_union_right; apply Finset.mem_filter.mpr
        exact ⟨(K.mem_neighborFinset _ _).mpr ⟨a,Or.inl ⟨h,jh⟩⟩,fun e => os ((hh jh).trans (e.trans (hh h).symm))⟩
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (cap i h))
end ImmuneMixed2092
end

open scoped Classical in
/-- A density inequality in terms of the number of cubic vertices in an arbitrary 2-immune graph. -/
theorem two_immune_edge_bound_from_number_of_cubic_vertices
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V) :
    5*(Fintype.card V-1) + 2*(Finset.univ.filter (fun i => G.degree i=3)).card ≤ 3*G.edgeFinset.card := by
  classical
  let P := Finset.univ.filter (fun i : V => G.degree i=3)
  have cubic (i : V) (ip : i ∈ P) := (Finset.mem_filter.mp ip).2
  have low (i : V) (ip : i ∈ P) : G.neighborFinset i ⊆ Pᶜ := by
    intro j jn; apply Finset.mem_compl.mpr; intro jp
    have h := two_immune_edge_high_degree_endpoint G imm ((G.mem_neighborFinset _ _).mp jn)
    have x := cubic i ip; have y := cubic j jp; omega
  obtain ⟨bound,count⟩ := ImmuneMixed2092.direct_count G P low cubic imm
  have all := Finset.card_add_card_compl P
  change 5*(Fintype.card V-1)+2*P.card ≤ 3*G.edgeFinset.card
  by_cases h : Pᶜ.card=0
  · have emp := Finset.card_eq_zero.mp h
    have ne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x,hx⟩ := ne
    have deg : (G.neighborFinset x).card=3 := (G.card_neighborFinset_eq_degree _).trans (cubic x hx)
    have l := Finset.card_le_card (low x hx); omega
  · omega
