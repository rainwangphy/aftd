import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneDominatingCoreDensityGapWithoutSevenVertexAttachment
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.Tcs.GraphHasDCut
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# cheap_two_root_dominated_graph_reduces_to_sixteen_orders_or_exact_attachment

Topic: graphs   Node: 89c3f2e81761

Provenance: helper lemma. Original proof toward Question 1 of arXiv:2611.26556 (OP-2092).

For distinct nonadjacent roots in a finite simple graph, suppose each noncubic exterior vertex meets a root and no two-cut avoids both roots. If seven times the edge count is below fifteen times the number of exterior vertices plus eight, either the order belongs to {2,3,4,5,6,7,9,10,11,12,13,16,17,18,23,24} or a copy of the complete bipartite graph with parts of size three and five attaches at one root, sharing only that root with the remainder.
-/

open Finset
open scoped Classical
noncomputable section
namespace RootHost2092
open ImmuneMixed2092
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev W (V : Type*) := V ⊕ Fin 3
def liftV : V ↪ W V := Function.Embedding.inl
def frame (a b : V) : Finset (W V) := ({a,b}:Finset V).disjSum Finset.univ

def clique {W : Type*} (S : Finset W) : SimpleGraph W where
  Adj x y := x≠y ∧ x∈S ∧ y∈S
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def host (G : SimpleGraph V) (a b : V) := G.map liftV ⊔ clique (frame a b)

@[simp] theorem inl_mem (a b x : V) : liftV x∈frame a b ↔ x=a ∨ x=b := by change Sum.inl x∈({a,b}:Finset V).disjSum (Finset.univ : Finset (Fin 3)) ↔ _; simp
@[simp] theorem inr_mem (a b : V) (j : Fin 3) : Sum.inr j∈frame a b := by simp [frame]
theorem frame_size {a b : V} (ab : a≠b) : (frame a b).card=5 := by simp [frame,ab]

theorem lift_adj (G : SimpleGraph V) (a b : V) {x y : V} (e : G.Adj x y) : (host G a b).Adj (liftV x) (liftV y) :=
  Or.inl ((G.map_adj liftV _ _).mpr ⟨x,y,e,rfl,rfl⟩)
theorem core_adj (G : SimpleGraph V) {a b : V} {x y : W V} (xx : x∈frame a b) (yy : y∈frame a b) (ne : x≠y) :
    (host G a b).Adj x y := Or.inr ⟨ne,xx,yy⟩

theorem outside_row (G : SimpleGraph V) {a b v : V} (va : v≠a) (vb : v≠b) :
    (host G a b).neighborFinset (liftV v)=(G.neighborFinset v).map liftV := by
  classical
  ext z; simp only [SimpleGraph.mem_neighborFinset,Finset.mem_map]
  constructor
  · intro h
    rcases h with h|c
    · obtain ⟨i,j,e,iv,rfl⟩ := (G.map_adj liftV _ _).mp h
      obtain rfl := liftV.injective iv
      exact ⟨j,e,rfl⟩
    · exact False.elim (((inl_mem a b v).mp c.2.1).elim va vb)
  · rintro ⟨j,n,rfl⟩; exact lift_adj G a b n

theorem core_high (G : SimpleGraph V) {a b : V} (ab : a≠b) {v : W V} (vs : v∈frame a b) :
    4≤(host G a b).degree v := by
  classical
  have sub : (frame a b).erase v⊆(host G a b).neighborFinset v := by
    intro x hx; obtain ⟨n,xs⟩ := Finset.mem_erase.mp hx; exact ((host G a b).mem_neighborFinset _ _).mpr (core_adj G vs xs n.symm)
  have t := Finset.card_erase_add_one vs; have c := frame_size ab; have d := Finset.card_le_card sub
  rw [(host G a b).card_neighborFinset_eq_degree] at d; omega

theorem core_edge_count {U : Type*} [Fintype U] [DecidableEq U] (S : Finset U) (sz : S.card=5) :
    (clique S).edgeFinset.card=10 := by
  classical
  let K := clique S
  have r (v : U) (vs : v∈S) : K.neighborFinset v=S.erase v := by
    ext u; simp only [SimpleGraph.mem_neighborFinset,Finset.mem_erase]
    change (v≠u ∧ v∈S ∧ u∈S) ↔ u≠v ∧ u∈S
    simp [vs,ne_comm]
  have out (v : U) (vs : v∉S) : K.degree v=0 := by
    rw [← K.card_neighborFinset_eq_degree,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro u hu; exact vs ((K.mem_neighborFinset _ _).mp hu).2.1
  have all := K.sum_degrees_eq_twice_card_edges
  have eq : (∑ v∈S,K.degree v)=∑v:U,K.degree v := Finset.sum_subset (Finset.subset_univ _) (fun v _ => out v)
  have d (v : U) (vs : v∈S) : K.degree v=4 := by
    rw [← K.card_neighborFinset_eq_degree,r v vs]; have q := Finset.card_erase_add_one vs; omega
  rw [← eq,Finset.sum_congr rfl d] at all; simp [sz] at all; change K.edgeFinset.card=10; omega

theorem edge_count (G : SimpleGraph V) {a b : V} (ab : a≠b) (noEdge : ¬G.Adj a b) :
    (host G a b).edgeFinset.card=G.edgeFinset.card+10 := by
  classical
  let A := G.map liftV
  let B := clique (frame a b)
  have dis : Disjoint A.edgeFinset B.edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro e; induction e using Sym2.inductionOn with
    | _ u v =>
      intro x y
      have h : A.Adj u v := by simpa using x
      have g : B.Adj u v := by simpa using y
      obtain ⟨i,j,edge,rfl,rfl⟩ := (G.map_adj liftV _ _).mp h
      have iso := (inl_mem a b i).mp g.2.1; have jso := (inl_mem a b j).mp g.2.2
      rcases iso with rfl|rfl <;> rcases jso with rfl|rfl
      all_goals first | exact edge.ne rfl | exact noEdge edge | exact noEdge edge.symm
  have mapped : A.edgeFinset.card=G.edgeFinset.card := by
    exact SimpleGraph.card_edgeFinset_map liftV G
  have core : B.edgeFinset.card=10 := core_edge_count _ (frame_size ab)
  have eq : (host G a b).edgeFinset=A.edgeFinset ∪ B.edgeFinset := by
    ext e; simp only [SimpleGraph.mem_edgeFinset,Finset.mem_union]
    change e∈(A⊔B).edgeSet ↔ _
    rw [SimpleGraph.edgeSet_sup]; rfl
  rw [eq,Finset.card_union_of_disjoint dis,mapped,core]

theorem no_cut (G : SimpleGraph V) {a b : V} (ab : a≠b)
    (lock : ∀ T : Finset V,a∉T → b∉T → ¬graph_is_d_cut G 2 T) : graph_is_d_immune (host G a b) 2 := by
  classical
  let S := frame a b; let K := host G a b
  rintro ⟨T,cut⟩
  have aa : liftV a∈S := (inl_mem ..).mpr (Or.inl rfl)
  have bb : liftV b∈S := (inl_mem ..).mpr (Or.inr rfl)
  have clash {u v : W V} (us : u∈S) (vs : v∈S) (ut : u∈T) (vt : v∉T) : False := by
    have red : S \ T⊆K.neighborFinset u \ T := by
      intro x h; obtain ⟨xs,xt⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨(K.mem_neighborFinset _ _).mpr (core_adj G us xs (fun e => xt (e ▸ ut))),xt⟩
    have blue : S ∩ T⊆K.neighborFinset v ∩ T := by
      intro x h; obtain ⟨xs,xt⟩ := Finset.mem_inter.mp h
      exact Finset.mem_inter.mpr ⟨(K.mem_neighborFinset _ _).mpr (core_adj G vs xs (fun e => vt (e.symm ▸ xt))),xt⟩
    have p := (Finset.card_le_card red).trans (cut.2.2.1 _ ut)
    have q := (Finset.card_le_card blue).trans (cut.2.2.2 _ (Finset.mem_compl.mpr vt))
    have z := Finset.card_sdiff_add_card_inter S T; have sz : S.card=5 := frame_size ab; omega
  have mono {v : W V} (vs : v∈S) : v∈T ↔ liftV a∈T := by
    constructor
    · intro vb; by_contra no; exact clash vs aa vb no
    · intro vb; by_contra no; exact clash aa vs vb no
  let U := Finset.univ.filter (fun x : V => ¬(liftV x∈T ↔ liftV a∈T))
  have member (x : V) : x∈U ↔ ¬(liftV x∈T ↔ liftV a∈T) := by simp [U]
  have part (v : V) (w : V) : (v∈U ↔ w∈U) ↔ (liftV v∈T ↔ liftV w∈T) := by
    rw [member,member]; tauto
  have ao : a∉U := fun h => (member a).mp h Iff.rfl
  have bo : b∉U := fun h => (member b).mp h (mono bb)
  have oppV : ∃ v : W V, ¬(v∈T ↔ liftV a∈T) := by
    by_cases inside : liftV a∈T
    · obtain ⟨v,vc⟩ := cut.2.1
      exact ⟨v,fun eq => Finset.mem_compl.mp vc (eq.mpr inside)⟩
    · obtain ⟨v,vt⟩ := cut.1
      exact ⟨v,fun eq => inside (eq.mp vt)⟩
  obtain ⟨v,out⟩ := oppV
  have non : U.Nonempty := by
    cases v with
    | inl v => exact ⟨v,(member v).mpr out⟩
    | inr j => exact False.elim (out (mono (inr_mem a b j)))
  have cross (i : V) : (opp (G.neighborFinset i) (U:Set V) i).card≤2 := by
    let A := opp (G.neighborFinset i) (U:Set V) i
    have sub : A.map liftV⊆opp (K.neighborFinset (liftV i)) (T:Set (W V)) (liftV i) := by
      intro z hz; obtain ⟨j,jh,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨n,bad⟩ := (mem_opp _ _ _ _).mp jh
      exact (mem_opp _ _ _ _).mpr ⟨(K.mem_neighborFinset _ _).mpr (lift_adj G a b ((G.mem_neighborFinset _ _).mp n)),fun eq => bad ((part j i).mpr eq)⟩
    have bound : (opp (K.neighborFinset (liftV i)) (T:Set (W V)) (liftV i)).card≤2 := by
      by_cases r : liftV i∈T
      · have eq : opp (K.neighborFinset (liftV i)) (T:Set (W V)) (liftV i)=K.neighborFinset (liftV i) \ T := by ext j; simp [opp,r]
        rw [eq]; exact cut.2.2.1 _ r
      · have eq : opp (K.neighborFinset (liftV i)) (T:Set (W V)) (liftV i)=K.neighborFinset (liftV i) ∩ T := by ext j; simp [opp,r]
        rw [eq]; exact cut.2.2.2 _ (Finset.mem_compl.mpr r)
    simpa [A] using (Finset.card_le_card sub).trans bound
  apply lock U ao bo
  refine ⟨non,⟨a,Finset.mem_compl.mpr ao⟩,?_,?_⟩
  · intro i ii
    have eq : opp (G.neighborFinset i) (U:Set V) i=G.neighborFinset i \ U := by ext j; simp [opp,ii]
    exact eq ▸ cross i
  · intro i ii
    have iu := Finset.mem_compl.mp ii
    have eq : opp (G.neighborFinset i) (U:Set V) i=G.neighborFinset i ∩ U := by ext j; simp [opp,iu]
    exact eq ▸ cross i

open Domination2092

theorem frame_inner (G : SimpleGraph V) {a b : V} (ab : a≠b) :
    Domination2092.inner (host G a b) (frame a b)=10 := by
  classical
  let S := frame a b
  calc
    _ = (clique S).edgeFinset.card := by
      unfold Domination2092.inner
      apply congrArg Finset.card
      ext e; induction e using Sym2.inductionOn with
      | _ v w =>
        simp only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨z,mem⟩
          rcases mem with h|h
          · exact ⟨z.ne,h.1,h.2⟩
          · exact ⟨z.ne,h.1,h.2⟩
        · rintro ⟨ne,vs,ws⟩
          exact ⟨core_adj G vs ws ne,Or.inl ⟨vs,ws⟩⟩
    _ = 10 := core_edge_count S (frame_size ab)

def attachment (G : SimpleGraph V) (a b : V) : Prop :=
  ∃ C U : Finset V, ∃ p, (p=a ∨ p=b) ∧
    (∀i∈C,i≠a ∧ i≠b ∧ G.degree i≠3) ∧ (∀i∈U,i≠a ∧ i≠b ∧ G.degree i=3) ∧
    C.card=3 ∧ U.card=4 ∧ (∀i∈C,G.neighborFinset i=insert p U) ∧ (∀u∈U,G.neighborFinset u=C)

theorem rooted_gap (G : SimpleGraph V) {a b : V} (ab : a≠b) (bare : ¬G.Adj a b)
    (dom : ∀v,v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b)
    (lock : ∀ T : Finset V,a∉T → b∉T → ¬graph_is_d_cut G 2 T) :
    48*(Fintype.card V-2)≤22*G.edgeFinset.card ∨ attachment G a b := by
  classical
  let S := frame a b; let K := host G a b
  have immune := no_cut G ab lock
  have ss : S.card=5 := frame_size ab
  have enough := Finset.card_le_univ S
  have sub : S⊆(cubes K)ᶜ := by
    intro i hi; apply Finset.mem_compl.mpr; intro ci
    have four := core_high G ab hi; have three := mem_cubes.mp ci
    change K.degree i=3 at three; change 4≤K.degree i at four; omega
  have off {x : V} (outside : liftV x∉S) : x≠a ∧ x≠b := by
    exact ⟨fun h => outside ((inl_mem ..).mpr (Or.inl h)),fun h => outside ((inl_mem ..).mpr (Or.inr h))⟩
  have d {x : V} (outside : liftV x∉S) : K.degree (liftV x)=G.degree x := by
    obtain ⟨xa,xb⟩ := off outside
    rw [← K.card_neighborFinset_eq_degree,outside_row G xa xb,Finset.card_map,G.card_neighborFinset_eq_degree]
  have reach (i : W V) (ix : i∈out K S) : (near K i S).Nonempty := by
    obtain ⟨nc,os⟩ := mem_out.mp ix
    cases i with
    | inr j => exact False.elim (os (inr_mem a b j))
    | inl x =>
      obtain ⟨va,vb⟩ := off os
      have high : G.degree x≠3 := fun h => nc (mem_cubes.mpr ((d os).trans h))
      rcases dom x va vb high with q|q
      · exact ⟨liftV a,mem_near.mpr ⟨lift_adj G a b q,(inl_mem ..).mpr (Or.inl rfl)⟩⟩
      · exact ⟨liftV b,mem_near.mpr ⟨lift_adj G a b q,(inl_mem ..).mpr (Or.inr rfl)⟩⟩
  rcases stability_general K immune (by omega) S sub reach with bound|bl
  · left
    have t : Fintype.card (W V)=Fintype.card V+3 := by simp [W]
    have e : K.edgeFinset.card=G.edgeFinset.card+10 := edge_count G ab bare
    have fin : Domination2092.inner K S=10 := frame_inner G ab
    omega
  right
  obtain ⟨C,U,p,ps,cx,uc,cs,us,rows,leaves⟩ := bl
  have cf {i : W V} (h : i∈C) : i∉S := (mem_out.mp (cx h)).2
  have uf {i : W V} (h : i∈U) : i∉S := fun s => (Finset.mem_compl.mp (sub s)) (uc h)
  have recard (A : Finset (W V)) (ao : ∀i∈A,i∉S) : A.toLeft.card=A.card := by
    have emp : A.toRight=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro j h; exact ao _ (Finset.mem_toRight.mp h) (inr_mem a b j))
    have num := Finset.card_toLeft_add_card_toRight (u:=A); rw [emp,Finset.card_empty,add_zero] at num; exact num
  obtain ⟨v,vc⟩ := Finset.card_pos.mp (show 0<C.toLeft.card by rw [recard C (fun _ => cf),cs]; decide)
  have cv : liftV v∈C := Finset.mem_toLeft.mp vc
  obtain ⟨va,vb⟩ := off (cf cv)
  have incl : p∈K.neighborFinset (liftV v) := (rows _ cv).symm ▸ Finset.mem_insert_self _ _
  rw [outside_row G va vb] at incl
  obtain ⟨r,_,rfl⟩ := Finset.mem_map.mp incl
  refine ⟨C.toLeft,U.toLeft,r,(inl_mem ..).mp ps,?_,?_,(recard C (fun _ => cf)).trans cs,
    (recard U (fun _ => uf)).trans us,?_,?_⟩
  · intro i hi
    have ci : liftV i∈C := Finset.mem_toLeft.mp hi
    have ofi := cf ci; obtain ⟨ia,ib⟩ := off ofi
    refine ⟨ia,ib,fun z => (mem_out.mp (cx ci)).1 (mem_cubes.mpr ((d ofi).trans z))⟩
  · intro i hi
    have ui : liftV i∈U := Finset.mem_toLeft.mp hi
    have ofi := uf ui; obtain ⟨ia,ib⟩ := off ofi
    exact ⟨ia,ib,(d ofi).symm.trans (mem_cubes.mp (uc ui))⟩
  · intro i hi
    have ci : liftV i∈C := Finset.mem_toLeft.mp hi; obtain ⟨ia,ib⟩ := off (cf ci)
    have row := rows _ ci; rw [outside_row G ia ib] at row
    ext j
    have p := Finset.ext_iff.mp row (liftV j)
    simp only [Finset.mem_map',Finset.mem_insert,Function.Embedding.apply_eq_iff_eq] at p
    rw [Finset.mem_insert]
    exact p.trans (or_congr_right Finset.mem_toLeft.symm)
  · intro i hi
    have ui : liftV i∈U := Finset.mem_toLeft.mp hi; obtain ⟨ia,ib⟩ := off (uf ui)
    have row := leaves _ ui; rw [outside_row G ia ib] at row
    ext j
    have p := Finset.ext_iff.mp row (liftV j)
    simp only [Finset.mem_map'] at p
    exact p.trans Finset.mem_toLeft.symm

theorem rooted_orders (G : SimpleGraph V) {a b : V} (ab : a≠b) (bare : ¬G.Adj a b)
    (dom : ∀v,v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b)
    (lock : ∀ T : Finset V,a∉T → b∉T → ¬graph_is_d_cut G 2 T)
    (cheap : 7*G.edgeFinset.card<15*(Fintype.card V-2)+8) :
    Fintype.card V∈({2,3,4,5,6,7,9,10,11,12,13,16,17,18,23,24}:Finset ℕ) ∨ attachment G a b := by
  classical
  rcases rooted_gap G ab bare dom lock with bound|bl
  · left
    let n := Fintype.card V
    have lo : 2≤n := by have h := Finset.card_le_univ ({a,b}:Finset V); simpa [ab,n] using h
    change 48*(n-2)≤22*G.edgeFinset.card at bound
    change 7*G.edgeFinset.card<15*(n-2)+8 at cheap
    have hi : n≤27 := by omega
    change n∈_
    simp only [Finset.mem_insert,Finset.mem_singleton]
    interval_cases n <;> omega
  · exact Or.inr bl

end RootHost2092
end

open scoped Classical in
open RootHost2092 in
theorem cheap_two_root_dominated_graph_reduces_to_sixteen_orders_or_exact_attachment {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {a b : V} (ab : a≠b) (bare : ¬G.Adj a b)
    (dom : ∀v,v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b)
    (lock : ∀ T : Finset V,a∉T → b∉T → ¬graph_is_d_cut G 2 T)
    (cheap : 7*G.edgeFinset.card<15*(Fintype.card V-2)+8) :
    Fintype.card V∈({2,3,4,5,6,7,9,10,11,12,13,16,17,18,23,24}:Finset ℕ) ∨ attachment G a b := by
  exact RootHost2092.rooted_orders G ab bare dom lock cheap
