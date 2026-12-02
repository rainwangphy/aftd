import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.Tcs.TwoImmuneSharpBoundAndExtremalBlocksWithADominatingNoncubicVertex
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# two_immune_dominating_core_density_gap_without_seven_vertex_attachment

Topic: graphs   Node: 271b6cf3845f

Provenance: original. Related work: Original partial result toward OP-2092, Question 1 of arXiv:2611.26556. Related work on bounded-degree cuts: doi:10.4230/LIPIcs.IPEC.2019.19.

In any finite simple 2-immune graph on n ≥ 5 vertices with m edges, let S be a set of k noncubic vertices dominating all other noncubic vertices, e(S) its internal edge count, and r(S) the number of repeated incidences from S to cubic vertices. Either 22(m−e(S)) ≥ 48(n−k)+9r(S), or three outside noncubic vertices have the same neighborhood of four cubic vertices and one vertex of S, and each of the four cubic vertices has precisely those three as its neighbors.
-/

open Finset
open scoped Classical
noncomputable section
namespace Domination2092
variable {V : Type*} [Fintype V] [DecidableEq V]
def blade (G : SimpleGraph V) (S : Finset V) :=
  ∃ (C U : Finset V) (p : V), p∈S ∧ C⊆out G S ∧ U⊆cubes G ∧
    C.card=3 ∧ U.card=4 ∧ (∀ i∈C,G.neighborFinset i=insert p U) ∧ (∀ u∈U,G.neighborFinset u=C)

def eligible (l b : ℕ) := if b+4≤l then (l-b)/2 else 0

theorem profile_arithmetic (j k l b a : ℕ) (jp : 1≤j) (deg : 4≤j+k+l) (bl : b≤l) (ak : a≤k)
    (pair : 0<a → 2+b≤l) (three : j=1 → k=0 → l=3 → 3≤b)
    (no : j=1 → k=1 → l=2 → b≠0) :
    2*(if j=1 ∧ k=0 ∧ l=4 ∧ b=0 then 0 else 6+2*l+b+14*eligible l b) + 42*a ≤
      44*(7*j+3*k+2*l+b-15)+22*k := by
  by_cases reg : j=1 ∧ k=0 ∧ l=4 ∧ b=0
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := reg; simp; omega
  · rw [if_neg reg]
    by_cases p : b+4≤l <;> simp only [eligible,p,if_true,if_false,Nat.mul_zero,add_zero]
    all_goals
      by_cases ax : a=0
      · by_cases x : j=1 <;> by_cases y : k=0 <;> by_cases z : l≤3 <;> omega
      · have at' := pair (by omega)
        by_cases x : j=1 <;> by_cases y : k=1 <;> by_cases z : l≤2 <;> omega

theorem regular_cost (G : SimpleGraph V) (imm : graph_is_d_immune G 2)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (none : ¬blade G S) :
    let X := out G S
    let A := X.filter (regular G S)
    A.card ≤ (∑ i∈X \ A,eligible (near G i (cubes G)).card (near G i (seen G S)).card) := by
  classical
  let X := out G S
  let A := X.filter (regular G S)
  let B := X \ A
  let I := cubes G \ seen G S
  let E := B.filter (fun w => 4 ≤ (near G w I).card)
  have ax : A⊆X := Finset.filter_subset _ _
  have reg {i : V} (h : i∈A) := (Finset.mem_filter.mp h).2
  have seenSub : seen G S⊆cubes G := by
    intro u hu; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu; exact (mem_near.mp hi).2
  have split (i : V) : (near G i I).card+(near G i (seen G S)).card=(near G i (cubes G)).card := by
    have eq := inc_right G ({i} : Finset V) seenSub
    simpa only [inc,Finset.sum_singleton] using eq
  have get (i : V) (hi : i∈A) : ∃ w∈E, near G i I⊆near G w I := by
    rcases regular_alternative G imm S sub (ax hi) (reg hi) with ⟨w,wx,bad,sw⟩|⟨C,p,ps,_,cx,cs,rows,leaf⟩
    · have cover : near G i I⊆near G w I := by
        intro u hu; obtain ⟨ai,ui⟩ := mem_near.mp hu
        have c := sw (mem_near.mpr ⟨ai,(Finset.mem_sdiff.mp ui).1⟩)
        exact mem_near.mpr ⟨(mem_near.mp c).1,ui⟩
      have s := split i; have four := (reg hi).2.2.1; have zero := (reg hi).2.2.2
      have large := Finset.card_le_card cover
      exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨wx,fun wa => bad (reg wa)⟩,by omega⟩,cover⟩
    · exact False.elim (none ⟨C,near G i (cubes G),p,ps,cx,Finset.inter_subset_right,
          cs,(reg hi).2.2.1,rows,leaf⟩)
  let owner (i : V) := if hi : i∈A then (get i hi).choose else i
  have assigned {i : V} (hi : i∈A) : owner i∈E ∧ near G i I⊆near G (owner i) I := by
    simpa only [owner,dif_pos hi] using (get i hi).choose_spec
  let D (w : V) := A.filter (fun i => owner i=w)
  have cover (w : V) (wb : w∈B) : (D w).card ≤ eligible (near G w (cubes G)).card (near G w (seen G S)).card := by
    have noA := (Finset.mem_sdiff.mp wb).2
    have noD : w∉D w := fun h => noA (Finset.mem_filter.mp h).1
    by_cases small : 4≤(near G w I).card
    · have cnt (u : V) (uw : u∈near G w I) : (near G u (D w)).card≤2 := by
        have wu := (mem_near.mp uw).1.symm
        have incl : insert w (near G u (D w)) ⊆ G.neighborFinset u := Finset.insert_subset
          ((G.mem_neighborFinset _ _).mpr wu) Finset.inter_subset_left
        have bound := Finset.card_le_card incl
        rw [Finset.card_insert_of_notMem (fun h => noD (mem_near.mp h).2),G.card_neighborFinset_eq_degree,
          mem_cubes.mp (Finset.mem_sdiff.mp (mem_near.mp uw).2).1] at bound
        omega
      have sum := Finset.sum_le_sum (s := near G w I) cnt
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at sum
      change inc G (near G w I) (D w)≤(near G w I).card*2 at sum
      rw [flip] at sum
      have eq : inc G (D w) (near G w I)=(D w).card*4 := by
        unfold inc
        rw [Finset.sum_congr rfl (g := fun _ => 4)]; swap
        · intro i hi
          obtain ⟨ia,ow⟩ := Finset.mem_filter.mp hi
          have part := (assigned ia).2
          have whole : near G i (near G w I)=near G i I := by
            ext u; simp only [mem_near]
            constructor
            · exact fun h => ⟨h.1,h.2.2⟩
            · intro h
              have m := mem_near.mp (part (mem_near.mpr h)); rw [ow] at m
              exact ⟨h.1,m⟩
          rw [whole]
          have q := split i; have l := (reg ia).2.2.1; have z := (reg ia).2.2.2; omega
        · simp
      have sp := split w
      unfold eligible; rw [if_pos (by omega)]; omega
    · have emp : D w=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro i hi
        obtain ⟨ia,ow⟩ := Finset.mem_filter.mp hi
        have h := (Finset.mem_filter.mp (assigned ia).1).2
        exact small (ow ▸ h)
      rw [emp,Finset.card_empty]; omega
  have count : A.card=∑ w∈B,(D w).card := Finset.card_eq_sum_card_fiberwise
    (fun i ia => (Finset.mem_filter.mp (assigned ia).1).1)
  change A.card ≤ (∑ i∈B,eligible (near G i (cubes G)).card (near G i (seen G S)).card)
  exact count.le.trans (Finset.sum_le_sum cover)

theorem kernel_local (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) {v : V} (vx : v∈out G S) (dom : (near G v S).Nonempty) :
    2*(if regular G S v then 0 else 6+2*(near G v (cubes G)).card+(near G v (seen G S)).card+
        14*eligible (near G v (cubes G)).card (near G v (seen G S)).card)+
      42*(near G v ((out G S).filter (needs G S))).card+(if needs G S v then 2 else 0) ≤
      44*(allot G S v-15)+22*(near G v (out G S)).card := by
  classical
  let X := out G S
  let W := X.filter (needs G S)
  have wx : W⊆X := Finset.filter_subset _ _
  have ak := Finset.card_le_card (show near G v W⊆near G v X from Finset.inter_subset_inter_left wx)
  have se : seen G S⊆cubes G := by
    intro x hx; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx; exact (mem_near.mp hi).2
  have bl := Finset.card_le_card (show near G v (seen G S) ⊆ near G v (cubes G) from Finset.inter_subset_inter_left se)
  have four : 4≤G.degree v := by
    have m := two_immune_min_degree_ge_three G imm (by omega) v
    have vc := (mem_out.mp vx).1; simp only [mem_cubes] at vc; omega
  have d := degree_split G S sub v
  by_cases need : needs G S v
  · have a0 : near G v W=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro w h; obtain ⟨a,ww⟩ := mem_near.mp h
      exact not_adj_needs G imm hn S sub vx (wx ww) need (Finset.mem_filter.mp ww).2 a)
    obtain ⟨j,k,l,b⟩ := need
    change 2*(if regular G S v then 0 else _) + 42*(near G v W).card+_ ≤ _
    simp [allot,regular,needs,j,k,l,b,a0,eligible]
  · have pair (p : 0<(near G v W).card) : 2+(near G v (seen G S)).card ≤ (near G v (cubes G)).card := by
      obtain ⟨w,wn⟩ := Finset.card_pos.mp p
      obtain ⟨a,ww⟩ := mem_near.mp wn
      have needw := (Finset.mem_filter.mp ww).2
      let L := near G w (cubes G)
      have nearw : L ⊆ near G v (cubes G) := fun x hx =>
        mem_near.mpr ⟨same_leaf_pair G imm hn S sub needw a.symm vx x hx,(mem_near.mp hx).2⟩
      have sep : Disjoint L (near G v (seen G S)) := by
        apply Finset.disjoint_left.mpr; intro x xl xs
        have pos := Finset.card_pos.mpr (show (near G w (seen G S)).Nonempty from
          ⟨x,mem_near.mpr ⟨(mem_near.mp xl).1,(mem_near.mp xs).2⟩⟩)
        have z := needw.2.2.2; omega
      have un := Finset.card_le_card (Finset.union_subset nearw (Finset.inter_subset_inter_left se))
      change (L ∪ near G v (seen G S)).card ≤ _ at un
      rw [Finset.card_union_of_disjoint sep] at un
      change (near G w (cubes G)).card+_ ≤ _ at un
      rw [needw.2.2.1] at un; exact un
    change (near G v W).card ≤ (near G v (out G S)).card at ak
    have prof := profile_arithmetic _ _ _ _ _ (Finset.card_pos.mpr dom) (by omega) bl ak pair
      (fun j k l => by have h := Finset.card_le_card (unique_three G imm hn S sub j k l); omega)
      (fun j k l b => need ⟨j,k,l,b⟩)
    by_cases rg : regular G S v
    · have yes := rg
      unfold regular at yes
      simpa only [allot,if_pos rg,if_pos yes,if_neg need,add_zero] using prof
    · have no := rg
      unfold regular at no
      simpa only [allot,if_neg rg,if_neg no,if_neg need,add_zero] using prof

theorem stability_general (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (dom : ∀ v∈out G S,(near G v S).Nonempty)
    : 48*(Fintype.card V-S.card)+22*inner G S+9*(inc G S (cubes G)-(seen G S).card) ≤ 22*G.edgeFinset.card ∨ blade G S := by
  classical
  by_cases exists' : blade G S
  · exact Or.inr exists'
  left
  let P := cubes G
  let X := out G S
  let A := X.filter (regular G S)
  let B := X \ A
  let W := X.filter (needs G S)
  let Z := seen G S
  have ax : A⊆X := Finset.filter_subset _ _
  have zp : Z.card ≤ inc G S P := Finset.card_biUnion_le
  have hs := Finset.card_sdiff_add_card_eq_card sub
  change X.card+S.card=Pᶜ.card at hs
  have all := Finset.card_add_card_compl P
  have low (i : V) (ii : i∈P) : G.neighborFinset i⊆Pᶜ := by
    intro j jn; apply Finset.mem_compl.mpr; intro jp
    exact cube_independent G imm ii jp ((G.mem_neighborFinset _ _).mp jn)
  have m := (ImmuneMixed2092.direct_count G P low (fun i h => mem_cubes.mp h) imm).2
  change 3*P.card+inner G Pᶜ=G.edgeFinset.card at m
  let q := fun v => allot G S v-15
  have total : (∑ v∈X,q v)+X.card*15=∑ v∈X,allot G S v := by
    rw [← show (∑ _v∈X,15)=X.card*15 by simp]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v vx
    have l := local_charge G imm hn S sub vx (dom _ vx)
    change 15≤allot G S v at l; dsimp [q]; omega
  have book := allot_exact G imm S sub
  change (∑ v∈X,allot G S v)+3*inc G S P+7*inner G S+inner G X =
    6*P.card+7*inner G Pᶜ+3*Z.card+W.card at book
  have wdeg : inc G X W=W.card := by
    rw [flip]; unfold inc
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun i iw => (Finset.mem_filter.mp iw).2.2.1)]; simp
  have loc := Finset.sum_le_sum (s := X) (fun i ix => kernel_local G imm hn S sub ix (dom _ ix))
  have nonA : X.filter (fun v => ¬regular G S v)=B := by ext i; simp [B,A]; tauto
  let capB := ∑ v∈B,eligible (near G v P).card (near G v Z).card
  have raw : (∑ v∈X,if regular G S v then 0 else 6+2*(near G v P).card+(near G v Z).card+14*eligible (near G v P).card (near G v Z).card)=
      6*B.card+2*inc G B P+inc G B Z+14*capB := by
    have swap (v : V) : (if regular G S v then 0 else 6+2*(near G v P).card+(near G v Z).card+14*eligible (near G v P).card (near G v Z).card)=
        (if ¬regular G S v then 6+2*(near G v P).card+(near G v Z).card+14*eligible (near G v P).card (near G v Z).card else 0) := by
      by_cases h : regular G S v <;> simp [h]
    simp_rw [swap]; rw [← Finset.sum_filter,nonA]
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,← Finset.mul_sum,inc,capB]
    omega
  have w4 : (∑ v∈X,if needs G S v then 2 else 0)= 2*W.card := by
    rw [← Finset.sum_filter]; simp [W,Nat.mul_comm]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at loc
  change 2*(∑ v∈X,if regular G S v then 0 else 6+2*(near G v P).card+(near G v Z).card+14*eligible (near G v P).card (near G v Z).card)+
      42*inc G X W+(∑v∈X,if needs G S v then 2 else 0) ≤ 44*(∑v∈X,q v)+22*inc G X X at loc
  rw [raw,wdeg,w4,twice_inner] at loc
  have wb := needs_bound G imm hn S sub
  change W.card ≤ inner G X at wb
  have reg := regular_cost G imm S sub exists'
  change A.card≤capB at reg
  have leaf := leaf_account G imm S sub
  change 2*inc G X P+inc G X Z+3*inc G S P=6*P.card+3*Z.card at leaf
  have summ := inc_left G ax P; have sumb := inc_left G ax Z
  have regP : inc G A P=A.card*4 := by
    unfold inc; rw [Finset.sum_congr rfl (g := fun _ => 4) (fun v hi => (Finset.mem_filter.mp hi).2.2.2.1)]; simp
  have regZ : inc G A Z=0 := Finset.sum_eq_zero (fun v hi => (Finset.mem_filter.mp hi).2.2.2.2)
  change inc G B P+inc G A P=inc G X P at summ
  change inc G B Z+inc G A Z=inc G X Z at sumb
  have ab := Finset.card_sdiff_add_card_eq_card ax
  change B.card+A.card=X.card at ab
  change 48*(Fintype.card V-S.card)+22*inner G S+9*(inc G S P-Z.card) ≤ 22*G.edgeFinset.card
  omega
end Domination2092
end

attribute [-instance] SimpleGraph.instDecidableRelAdjBetweenOfDecidablePredMemSet in
open scoped Classical in
theorem two_immune_dominating_core_density_gap_without_seven_vertex_attachment {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V) (S : Finset V)
    (high : ∀ v∈S, G.degree v≠3)
    (dom : ∀ v, G.degree v≠3 → v∉S → ∃ w∈S, G.Adj v w) :
    48*(Fintype.card V-S.card)+22*(G.between (S : Set V) (S : Set V)).edgeFinset.card+
      9*((∑ i∈S,(G.neighborFinset i ∩ (Finset.univ.filter (fun v => G.degree v=3))).card)-
        (S.biUnion (fun i => G.neighborFinset i ∩ (Finset.univ.filter (fun v => G.degree v=3)))).card) ≤ 22*G.edgeFinset.card ∨
    ∃ (C U : Finset V) (p : V), p∈S ∧ (∀ i∈C,i∉S ∧ G.degree i≠3) ∧ (∀ i∈U,G.degree i=3) ∧
      C.card=3 ∧ U.card=4 ∧ (∀ i∈C,G.neighborFinset i=insert p U) ∧ (∀ i∈U,G.neighborFinset i=C) := by
  classical
  have sub : S⊆(Domination2092.cubes G)ᶜ := fun v hv =>
    Finset.mem_compl.mpr (fun c => high v hv (Domination2092.mem_cubes.mp c))
  have reach (v : V) (vx : v∈Domination2092.out G S) : (Domination2092.near G v S).Nonempty := by
    obtain ⟨vc,vs⟩ := Domination2092.mem_out.mp vx
    obtain ⟨w,ws,adj⟩ := dom v (fun z => vc (Domination2092.mem_cubes.mpr z)) vs
    exact ⟨w,Domination2092.mem_near.mpr ⟨adj,ws⟩⟩
  rcases Domination2092.stability_general G imm hn S sub reach with bound|⟨C,U,p,ps,cx,us,cs,sz,rows,leaf⟩
  · exact Or.inl bound
  right
  refine ⟨C,U,p,ps,?_,fun i hi => Domination2092.mem_cubes.mp (us hi),cs,sz,rows,leaf⟩
  intro i hi
  obtain ⟨ic,is'⟩ := Domination2092.mem_out.mp (cx hi)
  exact ⟨is',fun h => ic (Domination2092.mem_cubes.mpr h)⟩
