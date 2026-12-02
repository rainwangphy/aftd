import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.Tcs.TwoImmuneSharpBoundWhenOneVertexDominatesLowChargeNoncubicVertices
import AFTD.Kb.Tcs.TwoImmuneFiveCubicNeighborsForceLargePartnerOrCompleteBlock
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# two_immune_sharp_bound_and_extremal_blocks_with_a_dominating_noncubic_vertex

Topic: graphs   Node: be8237de869a

Provenance: original. Related work: Original partial result toward OP-2092, Question 1 of arXiv:2611.26556. Related work on bounded-degree cuts: doi:10.4230/LIPIcs.IPEC.2019.19.

Suppose a noncubic vertex u is adjacent to all other noncubic vertices in a finite simple 2-immune graph on n ≥ 5 vertices with m edges. Then 7m ≥ 15(n−1). At equality every other noncubic vertex lies among three noncubic vertices, distinct from u, whose neighbor sets are exactly u and the same four cubic vertices. Each of those four cubic vertices has precisely the three noncubic vertices as neighbors.
-/

open Finset
open scoped Classical
noncomputable section
namespace Domination2092
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem unique_three (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) {v : V} (one : (near G v S).card=1)
    (zero : (near G v (out G S)).card=0) (three : (near G v (cubes G)).card=3) :
    (near G v (cubes G)) ⊆ near G v (seen G S) := by
  classical
  have four : G.degree v=4 := by have d := degree_split G S sub v; omega
  intro x hx
  have nx : near G v (cubes G) ≠ {x} := fun h => by rw [h] at three; simp at three
  obtain ⟨y,hy,xy⟩ : ∃ y ∈ near G v (cubes G), y ≠ x := by
    by_contra! no
    exact nx (Finset.Subset.antisymm (fun y hy => Finset.mem_singleton.mpr (no y hy))
      (Finset.singleton_subset_iff.mpr hx))
  obtain ⟨z,az,zx,_⟩ := third_witness G imm hn four (mem_near.mp hx).1 (mem_near.mp hy).1 xy.symm (mem_near.mp hx).2 (mem_near.mp hy).2
  have zc : z∉cubes G := fun h => cube_independent G imm h (mem_near.mp hx).2 zx
  have zs : z∈S := by
    by_contra n
    have u := Finset.card_pos.mpr (show (near G v (out G S)).Nonempty from ⟨z,mem_near.mpr ⟨az,mem_out.mpr ⟨zc,n⟩⟩⟩)
    omega
  exact mem_near.mpr ⟨(mem_near.mp hx).1,sees zs zx (mem_near.mp hx).2⟩

theorem no_need_eq (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (dom : ∀ v∈out G S,(near G v S).Nonempty)
    (all : ∀ v∈out G S,allot G S v=15) {v : V} (vx : v∈out G S) : ¬needs G S v := by
  classical
  intro need
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (by have := need.2.1; omega : 0<(near G v (out G S)).card)
  obtain ⟨adj,wx⟩ := mem_near.mp hw
  have n := not_adj_needs G imm hn S sub vx wx need
  have nw : ¬needs G S w := fun h => n h adj
  have q := all w wx
  simp only [allot,if_neg nw,add_zero] at q
  have jpos := Finset.card_pos.mpr (dom w wx)
  have kpos := Finset.card_pos.mpr (show (near G w (out G S)).Nonempty from ⟨v,mem_near.mpr ⟨adj.symm,vx⟩⟩)
  have cover : near G v (cubes G) ⊆ near G w (cubes G) := fun x hx =>
    mem_near.mpr ⟨same_leaf_pair G imm hn S sub need adj wx x hx,(mem_near.mp hx).2⟩
  have l := Finset.card_le_card cover; have two := need.2.2.1
  have same : near G v (cubes G)=near G w (cubes G) := Finset.eq_of_subset_of_card_le cover (by omega)
  have empty : near G w (seen G S) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro x hx
    obtain ⟨_,sx⟩ := mem_near.mp hx
    obtain ⟨i,is',hi⟩ := Finset.mem_biUnion.mp sx
    have xw := mem_near.mpr ⟨(mem_near.mp hx).1,(mem_near.mp hi).2⟩
    have xv : x∈near G v (cubes G) := same.symm ▸ xw
    have pos := Finset.card_pos.mpr (show (near G v (seen G S)).Nonempty from ⟨x,mem_near.mpr ⟨(mem_near.mp xv).1,sx⟩⟩)
    have b := need.2.2.2; omega
  rw [empty,Finset.card_empty] at q; omega

theorem equality_regular (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (dom : ∀ v∈out G S,(near G v S).Nonempty)
    (eq : 15*(out G S).card + 3*inc G S (cubes G)+7*inner G S =
      6*(cubes G).card+7*inner G (cubes G)ᶜ+3*(seen G S).card) :
    ∀ v∈out G S,regular G S v := by
  classical
  let X := out G S
  have lo (v : V) (vx : v∈X) : 15≤allot G S v := local_charge G imm hn S sub vx (dom _ vx)
  have exact' := allot_exact G imm S sub
  have bd := needs_bound G imm hn S sub
  have tot := Finset.sum_le_sum (s := X) lo
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at tot
  change (∑v∈X,allot G S v)+_+_+inner G X= _+(X.filter (needs G S)).card at exact'
  change (X.filter (needs G S)).card ≤ inner G X at bd
  change 15*X.card+_+_= _ at eq
  have tight : (∑ v∈X,allot G S v)=X.card*15 := by omega
  have edge : inner G X=(X.filter (needs G S)).card := by omega
  have all (v : V) (vx : v∈X) : allot G S v=15 := by
    have h := Finset.sum_erase_add X (allot G S) vx
    have ord := Finset.card_erase_add_one vx
    have rem := Finset.sum_le_sum (s := X.erase v) (fun i hi => lo i ((X.erase_subset v) hi))
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at rem
    have lv := lo v vx; omega
  have no (v : V) (vx : v∈X) := no_need_eq G imm hn S sub dom all vx
  have emp : X.filter (needs G S)=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v h => no v (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
  rw [emp,Finset.card_empty] at edge
  intro v vx
  have zero := twice_inner G X
  rw [edge,Nat.mul_zero] at zero
  have k0 := Finset.single_le_sum (s := X) (f := fun i => (near G i X).card) (fun i _ => Nat.zero_le _) vx
  change (near G v X).card ≤ inc G X X at k0
  have k : (near G v (out G S)).card=0 := by change (near G v X).card=0; omega
  have q := all v vx; have jpos := Finset.card_pos.mpr (dom v vx)
  simp only [allot,if_neg (no v vx),k,Nat.mul_zero,add_zero] at q
  have high := (mem_out.mp vx).1
  have four : G.degree v≥4 := by
    have m := two_immune_min_degree_ge_three G imm (by omega) v
    simp only [mem_cubes] at high; omega
  have d := degree_split G S sub v
  have j : (near G v S).card=1 := by omega
  by_cases l3 : (near G v (cubes G)).card=3
  · have b := Finset.card_le_card (unique_three G imm hn S sub j k l3); omega
  · exact ⟨j,k,by omega,by omega⟩

theorem extend_regular (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (S C U : Finset V) (sub : S⊆(cubes G)ᶜ)
    (non : C.Nonempty) (cc : C.card≤2) (cx : C⊆out G S) (reg : ∀ i ∈ C,regular G S i)
    (same : ∀ i∈C,near G i (cubes G)=U) (sz : U.card=4) :
    ∃ z ∈ out G S, z ∉ C ∧ U⊆near G z (cubes G) := by
  classical
  obtain ⟨v,vc⟩ := non
  let F (u : V) := G.neighborFinset u \ C
  have uc {u : V} (iu : u∈U) : u∈cubes G := (mem_near.mp ((same v vc).symm ▸ iu)).2
  have join {i u : V} (ii : i∈C) (iu : u∈U) : G.Adj i u :=
    (mem_near.mp ((same i ii).symm ▸ iu)).1
  have ns {i : V} (ii : i∈C) : i∉S := (mem_out.mp (cx ii)).2
  have root (i : V) (ii : i∈C) : (near G i S).Nonempty := Finset.card_pos.mp (by have := (reg i ii).1; omega)
  obtain ⟨p,pn⟩ := root v vc
  have ps := (mem_near.mp pn).2
  have unseen (w : V) (ws : w∈S) {u : V} (iu : u∈U) : ¬G.Adj w u := by
    intro a; have seen' := sees ws a (uc iu)
    have := Finset.card_pos.mpr (show (near G v (seen G S)).Nonempty from ⟨u,mem_near.mpr ⟨join vc iu,seen'⟩⟩)
    have := (reg v vc).2.2.2; omega
  have small (u : V) (iu : u∈U) : (F u).card ≤ 2 := by
    have one : (G.neighborFinset u ∩ C).Nonempty := ⟨v,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (join vc iu).symm,vc⟩⟩
    have a := Finset.card_pos.mpr one; have b := Finset.card_sdiff_add_card_inter (G.neighborFinset u) C
    rw [G.card_neighborFinset_eq_degree,mem_cubes.mp (uc iu)] at b
    dsimp [F]; omega
  have triples (T : Finset V) (tu : T⊆U) (tsz : T.card=3) : ∃ w, ∀ u∈T,w∈F u := by
    by_contra! none
    apply imm; let A := C∪T
    have pp : p∉A := by
      intro pa; rcases Finset.mem_union.mp pa with pc|pt
      · exact ns pc ps
      · exact (Finset.mem_compl.mp (sub ps)) (uc (tu pt))
    have proper : A.card<Fintype.card V := by
      have pos := Finset.card_pos.mpr (show Aᶜ.Nonempty from ⟨p,Finset.mem_compl.mpr pp⟩)
      have tot := Finset.card_add_card_compl A; omega
    refine ⟨A,ImmuneShore2092.small_side G ⟨v,Finset.mem_union_left _ vc⟩ proper ?_ ?_⟩
    · intro i ii
      rcases Finset.mem_union.mp ii with ic|it
      · have r := reg i ic
        have j := degree_split G S sub i
        have cut : T⊆G.neighborFinset i ∩ A := fun u ut =>
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (join ic (tu ut)),Finset.mem_union_right _ ut⟩
        have l := Finset.card_le_card cut; obtain ⟨j1,k,l4,b⟩ := r; omega
      · have h := Finset.card_pos.mpr (show (G.neighborFinset i ∩ A).Nonempty from
          ⟨v,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (join vc (tu it)).symm,Finset.mem_union_left _ vc⟩⟩)
        have d := mem_cubes.mp (uc (tu it)); omega
    · intro w wo
      have wc : w∉C := fun h => wo (Finset.mem_union_left _ h)
      by_cases special : w∈S ∨ w∈cubes G
      · have incl : G.neighborFinset w ∩ A ⊆ C := by
          intro x hx; obtain ⟨na,xa⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_union.mp xa with h|h
          · exact h
          · have a := (G.mem_neighborFinset _ _).mp na
            exact False.elim (special.elim (fun ws => unseen _ ws (tu h) a)
              (fun wq => cube_independent G imm wq (uc (tu h)) a))
        exact (Finset.card_le_card incl).trans cc
      · have wx : w∈out G S := mem_out.mpr ⟨fun h => special (Or.inr h),fun h => special (Or.inl h)⟩
        have avoid {i : V} (ic : i∈C) : ¬G.Adj w i := by
          intro a; have pos := Finset.card_pos.mpr (show (near G i (out G S)).Nonempty from ⟨w,mem_near.mpr ⟨a.symm,wx⟩⟩)
          have z := (reg i ic).2.1; omega
        have incl : G.neighborFinset w ∩ A ⊆ T := by
          intro x hx; obtain ⟨na,xa⟩ := Finset.mem_inter.mp hx
          exact (Finset.mem_union.mp xa).resolve_left (fun xc => avoid xc ((G.mem_neighborFinset _ _).mp na))
        obtain ⟨u,ut,bad⟩ := none w
        have ne : G.neighborFinset w ∩ A ≠ T := by
          intro eq; have na := (Finset.mem_inter.mp (eq.symm ▸ ut)).1
          exact bad (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp na).symm,wc⟩)
        have small' := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl,ne⟩); omega
  obtain ⟨z,cover⟩ := ImmunePartner2092.meet U F (by omega) small triples
  obtain ⟨u,uu⟩ := Finset.card_pos.mp (by omega : 0<U.card)
  have h := Finset.mem_sdiff.mp (cover u uu)
  have adj := ((G.mem_neighborFinset _ _).mp h.1).symm
  exact ⟨z,mem_out.mpr ⟨fun c => cube_independent G imm c (uc uu) adj,fun s => unseen _ s uu adj⟩,h.2,
    fun x hx => mem_near.mpr ⟨((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (cover x hx)).1).symm,uc hx⟩⟩

theorem regular_alternative (G : SimpleGraph V) (imm : graph_is_d_immune G 2)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) {v : V} (vx : v∈out G S) (vr : regular G S v) :
    let U := near G v (cubes G)
    (∃ w∈out G S, ¬regular G S w ∧ U⊆near G w (cubes G)) ∨
    ∃ C : Finset V, ∃ p∈S, v∈C ∧ C⊆out G S ∧ C.card=3 ∧
      (∀ i∈C,G.neighborFinset i=insert p U) ∧ (∀ u∈U,G.neighborFinset u=C) := by
  classical
  let U := near G v (cubes G)
  change (∃ w∈out G S, ¬regular G S w ∧ U⊆near G w (cubes G)) ∨ _
  by_cases exception : ∃ w∈out G S, ¬regular G S w ∧ U⊆near G w (cubes G)
  · exact Or.inl exception
  right
  have sz : U.card=4 := vr.2.2.1
  have uc {u : V} (h : u∈U) := (mem_near.mp h).2
  have next (C : Finset V) (vc : v∈C) (sz' : C.card≤2) (cx : C⊆out G S)
      (all : ∀ i∈C, regular G S i ∧ near G i (cubes G)=U) :
      ∃ w∈out G S, w∉C ∧ regular G S w ∧ near G w (cubes G)=U := by
    obtain ⟨w,wx,wc,ws⟩ := extend_regular G imm S C U sub ⟨v,vc⟩ sz' cx
      (fun i h => (all i h).1) (fun i h => (all i h).2) sz
    have wr : regular G S w := by by_contra neg; exact exception ⟨w,wx,neg,ws⟩
    exact ⟨w,wx,wc,wr,(Finset.eq_of_subset_of_card_le ws (by rw [wr.2.2.1,sz])).symm⟩
  obtain ⟨w,wx,wn,wr,wu⟩ := next {v} (by simp) (by simp) (Finset.singleton_subset_iff.mpr vx)
    (by intro i hi; obtain rfl := Finset.mem_singleton.mp hi; exact ⟨vr,rfl⟩)
  have wv : w≠v := by simpa using wn
  obtain ⟨z,zx,zn,zr,zu⟩ := next {v,w} (by simp) (by simp [Ne.symm wv])
    (by intro i hi; simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl; exact vx; exact wx)
    (by intro i hi; simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl; exact ⟨vr,rfl⟩; exact ⟨wr,wu⟩)
  have neq : z≠v ∧ z≠w := by simpa using zn
  let C : Finset V := {z,v,w}
  have cs : C.card=3 := by simp [C,neq.1,neq.2,Ne.symm wv]
  have vc : v∈C := by simp [C]
  have all (i : V) (ic : i∈C) : i∈out G S ∧ regular G S i ∧ near G i (cubes G)=U := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at ic
    rcases ic with rfl|rfl|rfl
    · exact ⟨zx,zr,zu⟩
    · exact ⟨vx,vr,rfl⟩
    · exact ⟨wx,wr,wu⟩
  have cub (u : V) (uu : u∈U) : G.neighborFinset u=C := by
    apply Eq.symm; apply Finset.eq_of_subset_of_card_le
    · intro i ic; exact (G.mem_neighborFinset _ _).mpr (mem_near.mp ((all i ic).2.2.symm ▸ uu)).1.symm
    · rw [G.card_neighborFinset_eq_degree,mem_cubes.mp (uc uu),cs]
  have outside {i w : V} (ic : i∈C) (aw : G.Adj i w) (wu' : w∉U) : w∈S := by
    obtain ⟨_,ir,same⟩ := all i ic
    by_contra ws
    have no : w∉cubes G := fun c => wu' (same ▸ mem_near.mpr ⟨aw,c⟩)
    have lk := Finset.card_pos.mpr (show (near G i (out G S)).Nonempty from ⟨w,mem_near.mpr ⟨aw,mem_out.mpr ⟨no,ws⟩⟩⟩)
    have := ir.2.1; omega
  have root : ∃ p∈S, C⊆G.neighborFinset p := by
    by_contra! no
    let A := C∪U
    obtain ⟨p,pn⟩ := Finset.card_pos.mp (by have := vr.1; omega : 0<(near G v S).card)
    have ps := (mem_near.mp pn).2
    have pa : p∉A := fun h => (Finset.mem_union.mp h).elim (fun pc => (mem_out.mp (all p pc).1).2 ps)
      (fun pu => Finset.mem_compl.mp (sub ps) (uc pu))
    have proper : A.card<Fintype.card V := by
      have po := Finset.card_pos.mpr (show Aᶜ.Nonempty from ⟨p,Finset.mem_compl.mpr pa⟩)
      have h := Finset.card_add_card_compl A; omega
    apply imm
    refine ⟨A,ImmuneShore2092.small_side G ⟨v,Finset.mem_union_left _ vc⟩ proper ?_ ?_⟩
    · intro i ia
      rcases Finset.mem_union.mp ia with ic|iu
      · obtain ⟨_,⟨j,k,l,b⟩,same⟩ := all i ic
        have dg := degree_split G S sub i
        have incl : U⊆G.neighborFinset i ∩ A := fun t tu =>
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_near.mp (same.symm ▸ tu)).1,Finset.mem_union_right _ tu⟩
        have lb := Finset.card_le_card incl; omega
      · have eq : G.neighborFinset i ∩ A=C := by rw [cub i iu,Finset.inter_eq_left.mpr Finset.subset_union_left]
        rw [eq,mem_cubes.mp (uc iu),cs]; decide
    · intro i ia
      have noU : i∉U := fun h => ia (Finset.mem_union_right _ h)
      have noC : i∉C := fun h => ia (Finset.mem_union_left _ h)
      have incl : G.neighborFinset i ∩ A⊆C := by
        intro t ht; obtain ⟨it,ta⟩ := Finset.mem_inter.mp ht
        rcases Finset.mem_union.mp ta with yes|tu
        · exact yes
        · exact False.elim (noC (cub t tu ▸ (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp it).symm))
      have neq' : G.neighborFinset i ∩ A≠C := by
        intro eq
        have all' : C⊆G.neighborFinset i := fun t tc => (Finset.mem_inter.mp (eq.symm ▸ tc)).1
        have is' := outside vc ((G.mem_neighborFinset _ _).mp (all' vc)).symm noU
        exact no i is' all'
      have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl,neq'⟩)
      omega
  obtain ⟨p,ps,cover⟩ := root
  refine ⟨C,p,ps,vc,fun i hi => (all i hi).1,cs,?_,cub⟩
  intro i ic
  obtain ⟨_,ir,same⟩ := all i ic
  have adj := ((G.mem_neighborFinset _ _).mp (cover ic)).symm
  have one : near G i S={p} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (mem_near.mpr ⟨adj,ps⟩)) (by simpa using ir.1.le)).symm
  ext w; simp only [SimpleGraph.mem_neighborFinset,Finset.mem_insert]
  constructor
  · intro a; by_cases wu' : w∈U
    · exact Or.inr wu'
    · exact Or.inl (Finset.mem_singleton.mp (one ▸ mem_near.mpr ⟨a,outside ic a wu'⟩))
  · rintro (rfl|wu'); exact adj
    change w∈U at wu'
    exact (mem_near.mp (same.symm ▸ wu')).1

theorem blocks_at_equality (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (dom : ∀ v∈out G S,(near G v S).Nonempty)
    (eq : 15*(out G S).card + 3*inc G S (cubes G)+7*inner G S =
      6*(cubes G).card+7*inner G (cubes G)ᶜ+3*(seen G S).card)
    {v : V} (vx : v∈out G S) :
    ∃ (C U : Finset V) (p : V), p∈S ∧ v∈C ∧ C⊆out G S ∧ U⊆cubes G ∧ C.card=3 ∧ U.card=4 ∧
      (∀ i∈C,G.neighborFinset i=insert p U) ∧ (∀ i∈U,G.neighborFinset i=C) := by
  classical
  have all := equality_regular G imm hn S sub dom eq
  rcases regular_alternative G imm S sub vx (all v vx) with ⟨w,wx,bad,_⟩ | ⟨C,p,ps,vc,cx,sz,rows,cubes'⟩
  · exact False.elim (bad (all w wx))
  · exact ⟨C,near G v (cubes G),p,ps,vc,cx,Finset.inter_subset_right,sz,(all v vx).2.2.1,rows,cubes'⟩

theorem hub_equality (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (u : V) (uh : u∉cubes G) (dom : ∀ v, v∉cubes G → v≠u → G.Adj v u)
    (eq : 7*G.edgeFinset.card=15*(Fintype.card V-1)) (v : V) (vh : v∉cubes G) (vu : v≠u) :
    ∃ C U : Finset V, v∈C ∧ C⊆out G {u} ∧ U⊆cubes G ∧ C.card=3 ∧ U.card=4 ∧
      (∀ i∈C,G.neighborFinset i=insert u U) ∧ (∀ i∈U,G.neighborFinset i=C) := by
  classical
  let S : Finset V := {u}
  have sub : S ⊆ (cubes G)ᶜ := Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr uh)
  have reach (i : V) (ix : i∈out G S) : (near G i S).Nonempty := by
    obtain ⟨hi,hp⟩ := mem_out.mp ix
    exact ⟨u,mem_near.mpr ⟨dom i hi (by simpa [S] using hp),Finset.mem_singleton_self _⟩⟩
  have inc' : inc G S (cubes G)=(seen G S).card := by simp [inc,seen,S]
  have inner' := twice_inner G S
  have zero : inc G S S=0 := by simp [inc,S,near]
  rw [zero] at inner'
  have size := Finset.card_sdiff_add_card_eq_card sub
  change (out G S).card+S.card=(cubes G)ᶜ.card at size
  have ss : S.card=1 := Finset.card_singleton _
  have total := Finset.card_add_card_compl (cubes G)
  have low (i : V) (ii : i∈cubes G) : G.neighborFinset i ⊆ (cubes G)ᶜ := by
    intro j h; exact Finset.mem_compl.mpr (fun c => cube_independent G imm ii c ((G.mem_neighborFinset _ _).mp h))
  have m := (ImmuneMixed2092.direct_count G (cubes G) low (fun _ h => mem_cubes.mp h) imm).2
  change 3*(cubes G).card+inner G (cubes G)ᶜ=G.edgeFinset.card at m
  obtain ⟨C,U,p,ps,vc,cx,us,cs,uc,rs,ls⟩ := blocks_at_equality G imm hn S sub reach
    (by omega) (v := v) (mem_out.mpr ⟨vh,by simpa [S] using vu⟩)
  obtain rfl := Finset.mem_singleton.mp ps
  exact ⟨C,U,vc,cx,us,cs,uc,rs,ls⟩
end Domination2092
end

attribute [-instance] SimpleGraph.instDecidableRelAdjBetweenOfDecidablePredMemSet in
open scoped Classical in
theorem two_immune_sharp_bound_and_extremal_blocks_with_a_dominating_noncubic_vertex {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V) (u : V) (uh : G.degree u≠3)
    (dom : ∀ v, G.degree v≠3 → v≠u → G.Adj v u) :
    15*(Fintype.card V-1) ≤ 7*G.edgeFinset.card ∧
    (7*G.edgeFinset.card=15*(Fintype.card V-1) → ∀ v, G.degree v≠3 → v≠u →
      ∃ C U : Finset V, v∈C ∧ (∀ i∈C,i≠u ∧ G.degree i≠3) ∧ (∀ i∈U,G.degree i=3) ∧ C.card=3 ∧ U.card=4 ∧
        (∀ i∈C,G.neighborFinset i=insert u U) ∧ (∀ i∈U,G.neighborFinset i=C)) := by
  classical
  have uc : u∉Domination2092.cubes G := fun h => uh (Domination2092.mem_cubes.mp h)
  have reach (v : V) (vc : v∉Domination2092.cubes G) (vu : v≠u) := dom v (fun d => vc (Domination2092.mem_cubes.mpr d)) vu
  refine ⟨Domination2092.hub_bound G imm hn u uc reach,?_⟩
  intro eq v vh vu
  obtain ⟨C,U,vc,cx,us,cs,sz,rows,leaf⟩ := Domination2092.hub_equality G imm hn u uc reach eq v
    (fun c => vh (Domination2092.mem_cubes.mp c)) vu
  refine ⟨C,U,vc,?_,fun i h => Domination2092.mem_cubes.mp (us h),cs,sz,rows,leaf⟩
  intro i ci
  obtain ⟨ic,iu⟩ := Domination2092.mem_out.mp (cx ci)
  exact ⟨by simpa using iu,fun z => ic (Domination2092.mem_cubes.mpr z)⟩
