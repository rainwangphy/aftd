import AFTD.Prelude
import AFTD.Kb.Tcs.TwoDirectGlobalIncidenceColoringFromRepeatedIncidenceBudget
import AFTD.Kb.Tcs.TwoDirectOneCriticalSideHasColoring
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices
import AFTD.Kb.Tcs.TwoImmuneEdgeHighDegreeEndpoint
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# two_immune_edge_count_with_two_units_of_direct_edge_surplus

Topic: graphs   Node: d45ecb80f9fa

Provenance: original. Related work: OP-2092, arXiv:2611.26556, Section 5, Question 1. This is a partial result in the incidence reduction.

For a finite 2-immune graph on at least five vertices with n vertices, m edges, t cubic vertices and e edges between noncubic vertices, 3m is at least 5(n−1)+2t+min(2,e).
-/

open Finset
open scoped Classical
noncomputable section
namespace CriticalWingGraph2092
open ImmuneOne2092 (errors penalty live)
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem relabel_cut {L : Type*} [Fintype L] [DecidableEq L] (H : Finset V) (N : V → Finset L) (a b c d : V)
    (ac : a ∈ H) (bc : b ∈ H) (cc : c ∈ H) (dc : d ∈ H) (ab : a ≠ b) (cd : c ≠ d)
    (under : (∑ i ∈ H,(N i).card)+4 < (H.biUnion N).card+5*(H.card-1)) :
    ∃ (R : Set V) (T : Set L), (∃ i ∈ H,i ∈ R) ∧ (∃ i ∈ H,i ∉ R) ∧ ∀ i ∈ H,
      errors N R T i + penalty R a b i + penalty R c d i ≤ 2 := by
  classical
  let f := Fintype.equivFin V
  let g := Fintype.equivFin L
  let H' := H.map f.toEmbedding
  let N' := fun i => (N (f.symm i)).map g.toEmbedding
  have hh (i : V) : f i ∈ H' ↔ i ∈ H := by simp [H']
  have nn (i : V) : N' (f i)=(N i).map g.toEmbedding := by simp [N']
  have un : H'.biUnion N' = (H.biUnion N).map g.toEmbedding := by
    ext j; obtain ⟨l,rfl⟩ := g.surjective j
    constructor
    · intro h; obtain ⟨i,ih,li⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v,rfl⟩ := f.surjective i
      rw [nn] at li
      exact Finset.mem_map.mpr ⟨l,Finset.mem_biUnion.mpr ⟨v,(hh v).mp ih,by simpa using li⟩,rfl⟩
    · intro h; have h' : l ∈ H.biUnion N := by simpa using h
      obtain ⟨i,ih,li⟩ := Finset.mem_biUnion.mp h'
      exact Finset.mem_biUnion.mpr ⟨f i,(hh i).mpr ih,by simpa [nn] using li⟩
  have sum : (∑ i ∈ H',(N' i).card) = ∑ i ∈ H,(N i).card := by
    simp [H',N',Finset.sum_map]
  have fa : f a ≠ f b := fun e => ab (f.injective e)
  have fc : f c ≠ f d := fun e => cd (f.injective e)
  have u : CriticalWing2092.budget2 H' N' (f a) (f b) (f c) (f d) := by
    have cardH : H'.card=H.card := Finset.card_map _
    unfold CriticalWing2092.budget2
    rw [sum,un,Finset.card_map,cardH]
    simp only [live,fa,fc,ne_eq,hh,ac,bc,cc,dc,not_false_eq_true,and_self,if_true]
    omega
  obtain ⟨R,T,⟨r,rh,rr⟩,⟨z,zh,zr⟩,cap⟩ := CriticalWing2092.sparse_cut H' N' (f a) (f b) (f c) (f d)
    ((hh a).mpr ac) ((hh b).mpr bc) ((hh c).mpr cc) ((hh d).mpr dc) u
  obtain ⟨r,rfl⟩ := f.surjective r
  obtain ⟨z,rfl⟩ := f.surjective z
  refine ⟨f ⁻¹' R,g ⁻¹' T,⟨r,(hh r).mp rh,rr⟩,⟨z,(hh z).mp zh,zr⟩,?_⟩
  intro i ih
  have ok := cap (f i) ((hh i).mpr ih)
  have er : errors N' R T (f i) = errors N (f ⁻¹' R) (g ⁻¹' T) i := by
    simp only [errors,nn,Finset.filter_map,Finset.card_map,Function.comp_def,Set.mem_preimage]
    apply congrArg Finset.card; ext l; simp
  rw [er] at ok
  simpa [penalty] using ok


open ImmuneMixed2092
theorem extract_paid (G K : SimpleGraph V) (H : Finset V) (closed : ∀ i ∈ H, K.neighborFinset i ⊆ H)
    (R : Set V) (B : Set (Token V)) (pay : V → ℕ)
    (bound : ∀ i ∈ H, errors (row G K) R B i+pay i ≤ 2) :
    ∀ i ∈ H, ((G.neighborFinset i).filter (fun l => ¬(Sum.inl l ∈ B ↔ i ∈ R))).card +
        (opp (K.neighborFinset i) R i).card + pay i ≤ 2 := by
  classical
  let bad (i : V) := (row G K i).filter (fun t => ¬(t ∈ B ↔ i ∈ R))
  have bnd (i : V) (ih : i ∈ H) : (bad i).card ≤ 2 := by
    have h := bound i ih
    have e : (bad i).card = errors (row G K) R B i := by
      unfold errors; apply congrArg Finset.card; ext x; simp [bad]
    omega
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
  have l := Finset.card_le_card sub
  rw [Finset.card_disjSum,Finset.card_image_of_injective _ inj] at l
  have e : (bad i).card = errors (row G K) R B i := by
    unfold errors; apply congrArg Finset.card; ext x; simp [bad]
  have boundi := bound i ih
  change Y.card+X.card+_ ≤ _
  omega

attribute [-instance] SimpleGraph.instDecidableRelAdjBetweenOfDecidablePredMemSet SimpleGraph.instDecidableRelAdjDeleteEdgesOfDecidablePredSym2MemSetOfDecidableEq in
set_option maxHeartbeats 2500000 in
theorem saved_two (G : SimpleGraph V) (P : Finset V) (low : ∀ i ∈ P, G.neighborFinset i ⊆ Pᶜ)
    (cub : ∀ i ∈ P, G.degree i=3) (imm : graph_is_d_immune G 2)
    (hn : 5 ≤ Fintype.card V) (a b c d : V) (ab : a ≠ b) (cd : c ≠ d) (ah : a ∈ Pᶜ) (bh : b ∈ Pᶜ) (ch : c ∈ Pᶜ) (dh : d ∈ Pᶜ)
    (distinct : s(a,b) ≠ s(c,d))
    (edge1 : G.Adj a b) (edge2 : G.Adj c d) :
    5*(Pᶜ.card-1)+2 ≤ 2*P.card+3*(G.between (Pᶜ : Finset V) (Pᶜ : Finset V)).edgeFinset.card := by
  classical
  let H := Pᶜ
  let T := G.between (P : Set V) (H : Set V)
  let K := G.between (H : Set V) (H : Set V)
  have ih {i : V} : i ∈ H ↔ i ∉ P := Finset.mem_compl
  have bip : T.IsBipartiteWith (P : Set V) (H : Set V) := by
    apply G.between_isBipartiteWith; exact Set.disjoint_left.mpr (fun _ h t => (ih.mp t) h)
  let E : Finset (Sym2 V) := {s(a,b),s(c,d)}
  let D := K.deleteEdges (E : Set (Sym2 V))
  have keepD {i j : V} (h : D.Adj i j) : i ∈ H ∧ j ∈ H := by
    have kk : K.Adj i j := (SimpleGraph.deleteEdges_adj.mp h).1
    exact kk.2.elim id id
  have closed (i : V) (_ : i ∈ H) : D.neighborFinset i ⊆ H := by
    intro j hj; exact (keepD ((D.mem_neighborFinset _ _).mp hj)).2
  have subE : E ⊆ K.edgeFinset := by
    intro e he
    have g1 : K.Adj a b := ⟨edge1,Or.inl ⟨ah,bh⟩⟩
    have g2 : K.Adj c d := ⟨edge2,Or.inl ⟨ch,dh⟩⟩
    rcases Finset.mem_insert.mp he with rfl|h
    · simpa using g1
    · have ecd := Finset.mem_singleton.mp h
      simpa [ecd] using g2
  have numD : D.edgeFinset.card+2=K.edgeFinset.card := by
    have diff : D.edgeFinset=K.edgeFinset \ E := SimpleGraph.edgeFinset_deleteEdges E
    rw [diff,← show E.card=2 by simp [E,distinct]]
    exact Finset.card_sdiff_add_card_eq_card subE
  have di (i : V) (ip : i ∈ P) : T.degree i=3 := by
    have eq : T.neighborFinset i = G.neighborFinset i := by
      ext j; simp only [SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.1,fun h => ⟨h,Or.inl ⟨ip,low i ip ((G.mem_neighborFinset _ _).mpr h)⟩⟩⟩
    rw [← T.card_neighborFinset_eq_degree,eq,G.card_neighborFinset_eq_degree,cub i ip]
  have ml := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges bip
  have mh := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' bip
  rw [Finset.sum_congr rfl di] at ml; simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at ml
  have union : H.biUnion (fun i => T.neighborFinset i)=P := by
    ext l; constructor
    · intro hl; obtain ⟨i,iH,il⟩ := Finset.mem_biUnion.mp hl; exact bip.mem_of_mem_adj' iH ((T.mem_neighborFinset _ _).mp il).symm
    · intro lp
      have c := (T.card_neighborFinset_eq_degree l).trans (di l lp)
      obtain ⟨i,li⟩ := Finset.card_pos.mp (by omega : 0<(T.neighborFinset l).card)
      have h := (T.mem_neighborFinset _ _).mp li; exact Finset.mem_biUnion.mpr ⟨i,bip.mem_of_mem_adj lp h,(T.mem_neighborFinset _ _).mpr h.symm⟩
  have si : ∑ i ∈ H,D.degree i = 2*D.edgeFinset.card := by
    rw [← D.sum_degrees_eq_twice_card_edges]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ nin
    rw [← D.card_neighborFinset_eq_degree,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro j hj
    have h := (D.mem_neighborFinset _ _).mp hj; exact nin (keepD h).1
  have sums : (∑ i ∈ H,(row T D i).card) = 3*P.card+6*D.edgeFinset.card := by
    simp only [row,Finset.card_disjSum,Finset.card_product,Finset.card_univ,Fintype.card_fin,
      SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_incidenceFinset_eq_degree,
      Finset.sum_add_distrib,← Finset.sum_mul]
    rw [mh,si]; omega
  have all : P.disjSum (D.edgeFinset ×ˢ (Finset.univ : Finset (Fin 3))) ⊆ H.biUnion (row T D) := by
    intro t ht
    rcases Finset.mem_disjSum.mp ht with ⟨l,lp,rfl⟩|⟨⟨e,k⟩,ek,rfl⟩
    · have deg : (G.neighborFinset l).card=3 := (G.card_neighborFinset_eq_degree _).trans (cub l lp)
      obtain ⟨i,il⟩ := Finset.card_pos.mp (by omega : 0<(G.neighborFinset l).card)
      have a := (G.mem_neighborFinset _ _).mp il
      have h : T.Adj i l := ⟨a.symm,Or.inr ⟨low l lp il,lp⟩⟩
      exact Finset.mem_biUnion.mpr ⟨i,low l lp il,Finset.inl_mem_disjSum.mpr ((T.mem_neighborFinset _ _).mpr h)⟩
    · obtain ⟨eh,_⟩ := Finset.mem_product.mp ek
      induction e using Sym2.inductionOn with
      | _ i j =>
        have kj : D.Adj i j := by simpa using eh
        refine Finset.mem_biUnion.mpr ⟨i,(keepD kj).1,Finset.inr_mem_disjSum.mpr ?_⟩
        exact Finset.mem_product.mpr ⟨(D.mem_incidenceFinset _ _).mpr (D.mk'_mem_incidenceSet_left_iff.mpr kj),Finset.mem_univ _⟩
  have count := Finset.card_le_card all
  simp only [Finset.card_disjSum,Finset.card_product,Finset.card_univ,Fintype.card_fin] at count
  change 5*(H.card-1)+2 ≤ 2*P.card+3*K.edgeFinset.card
  by_contra! bad
  have u : (∑ i ∈ H,(row T D i).card)+4 < (H.biUnion (row T D)).card+5*(H.card-1) := by
    rw [sums]; omega
  obtain ⟨R,B0,⟨r,rh,rr⟩,⟨z,zh,zr⟩,cap0⟩ := relabel_cut H _ a b c d ah bh ch dh ab cd u
  let B : Set V := {l | Sum.inl l ∈ B0}
  have cap := extract_paid T D H closed R B0 (fun i => penalty R a b i+penalty R c d i)
    (fun i hi => by simpa [add_assoc] using cap0 i hi)
  let S : Set V := {i | if i ∈ P then i ∈ B else i ∈ R}
  have hh {i : V} (h : i ∈ H) : i ∈ S ↔ i ∈ R := by simp [S,ih.mp h]
  apply imm; apply repaired_cut G P low (fun i ip => (cub i ip).le) S
  · exact ⟨r,rh,(hh rh).mpr rr⟩
  · exact ⟨z,zh,fun zs => zr ((hh zh).mp zs)⟩
  · intro i iH
    let X := (G.neighborFinset i).filter (fun j => j ∈ H ∧ ¬(j ∈ R ↔ i ∈ R))
    let Y := (T.neighborFinset i).filter (fun l => ¬(l ∈ B ↔ i ∈ R))
    let F (u v : V) := X.filter (fun j => s(i,j)=s(u,v))
    have pair (u v : V) {j : V} (jF : j ∈ F u v) :
        (i=u ∧ j=v ∨ i=v ∧ j=u) ∧ ¬(j ∈ R ↔ i ∈ R) := by
      obtain ⟨jx,e⟩ := Finset.mem_filter.mp jF
      refine ⟨?_,(Finset.mem_filter.mp jx).2.2⟩
      simpa only [Sym2.eq,Sym2.rel_iff',Prod.mk.injEq,Prod.swap_prod_mk] using e
    have capF (u v : V) : (F u v).card ≤ penalty R u v i := by
      by_cases pos : (F u v).Nonempty
      · obtain ⟨j,hj⟩ := pos
        have h := pair u v hj
        have used : (i=u ∨ i=v) ∧ ¬(u ∈ R ↔ v ∈ R) := by
          rcases h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
        simp only [penalty,used,if_true]
        apply Finset.card_le_one.mpr; intro x hx y hy
        rcases (pair u v hx).1 with h1|h1 <;> rcases (pair u v hy).1 with h2|h2 <;> grind
      · simp [Finset.not_nonempty_iff_eq_empty.mp pos]
    let Z := opp (D.neighborFinset i) R i
    have cover : X ⊆ Z ∪ (F a b ∪ F c d) := by
      intro j jx
      obtain ⟨jn,jh,op⟩ := Finset.mem_filter.mp jx
      have adj : K.Adj i j := ⟨(G.mem_neighborFinset _ _).mp jn,Or.inl ⟨iH,jh⟩⟩
      by_cases inE : s(i,j) ∈ E
      · apply Finset.mem_union_right
        rcases Finset.mem_insert.mp inE with e|he
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨jx,e⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨jx,Finset.mem_singleton.mp he⟩)
      · apply Finset.mem_union_left; apply Finset.mem_filter.mpr
        exact ⟨(D.mem_neighborFinset _ _).mpr (SimpleGraph.deleteEdges_adj.mpr ⟨adj,inE⟩),op⟩
    have xl := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have fl := (Finset.card_union_le (F a b) (F c d)).trans (Nat.add_le_add (capF a b) (capF c d))
    have sub : opp (G.neighborFinset i) S i ⊆ Y ∪ X := by
      intro j hj; obtain ⟨jn,os⟩ := (mem_opp _ S i j).mp hj
      by_cases jp : j ∈ P
      · apply Finset.mem_union_left; apply Finset.mem_filter.mpr
        refine ⟨(T.mem_neighborFinset _ _).mpr ⟨(G.mem_neighborFinset _ _).mp jn,Or.inr ⟨iH,jp⟩⟩,?_⟩
        exact fun e => os ((show j ∈ S ↔ j ∈ B by simp [S,jp]).trans (e.trans (hh iH).symm))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨jn,ih.mpr jp,fun e => os ((hh (ih.mpr jp)).trans (e.trans (hh iH).symm))⟩)
    have t := (Finset.card_le_card sub).trans (Finset.card_union_le Y X)
    have h := cap i iH
    change Y.card+Z.card+(penalty R a b i+penalty R c d i) ≤ 2 at h
    omega
end CriticalWingGraph2092
end

open scoped Classical in
theorem two_immune_edge_count_with_two_units_of_direct_edge_surplus
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V) :
    5*(Fintype.card V-1) + 2*(Finset.univ.filter (fun i => G.degree i=3)).card +
      min 2 (G.between {v | G.degree v ≠ 3} {v | G.degree v ≠ 3}).edgeFinset.card ≤ 3*G.edgeFinset.card := by
  classical
  let P := Finset.univ.filter (fun i : V => G.degree i=3)
  let K := G.between ((Pᶜ : Finset V) : Set V) ((Pᶜ : Finset V) : Set V)
  letI : DecidableRel K.Adj := fun x y => Classical.propDecidable (K.Adj x y)
  let E := (G.between {v | G.degree v ≠ 3} {v | G.degree v ≠ 3}).edgeFinset
  have eq : (↑(Pᶜ : Finset V) : Set V) = {v | G.degree v ≠ 3} := by ext i; simp [P]
  have edges : K.edgeFinset=E := by
    ext e; simp only [E,SimpleGraph.mem_edgeFinset]; dsimp only [K]; rw [eq]
  have cub (i : V) (ip : i ∈ P) := (Finset.mem_filter.mp ip).2
  have low (i : V) (ip : i ∈ P) : G.neighborFinset i ⊆ Pᶜ := by
    intro j jn; apply Finset.mem_compl.mpr; intro jp
    have h := two_immune_edge_high_degree_endpoint G imm ((G.mem_neighborFinset _ _).mp jn)
    have x := cub i ip; have y := cub j jp; omega
  have cnt := (ImmuneMixed2092.direct_count G P low cub imm).2
  change 3*P.card+K.edgeFinset.card=G.edgeFinset.card at cnt
  change 5*(Fintype.card V-1)+2*P.card+min 2 E.card ≤ 3*G.edgeFinset.card
  rw [← edges]
  by_cases few : K.edgeFinset.card ≤ 1
  · have h := two_immune_sharp_edge_bound_at_most_one_edge_between_noncubic_vertices G imm hn
        (show E.card ≤ 1 by rwa [← edges])
    omega
  obtain ⟨e,em,f,fm,ne⟩ := Finset.one_lt_card.mp (by omega : 1<K.edgeFinset.card)
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d =>
      have adj : K.Adj a b := by simpa using em
      have adj' : K.Adj c d := by simpa using fm
      obtain ⟨ah,bh⟩ := adj.2.elim id id
      obtain ⟨ch,dh⟩ := adj'.2.elim id id
      have bound := CriticalWingGraph2092.saved_two G P low cub imm hn a b c d adj.ne adj'.ne
        ah bh ch dh ne adj.1 adj'.1
      change 5*(Pᶜ.card-1)+2 ≤ 2*P.card+3*K.edgeFinset.card at bound
      have tot := Finset.card_add_card_compl P
      have pos : 0<Pᶜ.card := Finset.card_pos.mpr ⟨a,ah⟩
      omega
