import AFTD.Prelude
import AFTD.Kb.Tcs.CheapTwoRootDominatedGraphReducesToSixteenOrdersOrExactAttachment
import AFTD.Kb.Tcs.DominatedTwoImmuneGraphHasPositiveIntegerOwnerPricesWithExactSum
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.TwoImmuneSharpBoundAndExtremalBlocksWithADominatingNoncubicVertex
import AFTD.Kb.Tcs.TwoImmuneDominatingCoreDensityGapWithoutSevenVertexAttachment
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# cheap_locked_two_root_layer_has_enumerated_owner_profile

Topic: graphs   Node: fef8a792bac4

Provenance: helper lemma. Original reduction toward Question 1 of arXiv:2611.26556 (OP-2092).

Suppose distinct nonadjacent roots dominate all noncubic exterior vertices, no two-cut avoids both roots, seven times the edge count is less than fifteen times the exterior order plus eight, and there is no seven-vertex attachment at a root. In the five-clique completion there is an owner assignment and a sorted bag in the finite price-fourteen search. The bag has the exact sums of every row field of the actual assigned owners and satisfies the size and parity conditions at the input order. At most two cubic incidences are repeated at the frame. Every regular exterior vertex shares all its unseen cubic neighbors with its assigned owner.
-/

open Finset
open scoped Classical
noncomputable section
namespace RootData2092
open Domination2092
variable {V : Type*} [Fintype V] [DecidableEq V]

def repeated (G : SimpleGraph V) (S : Finset V) := inc G S (cubes G)-(seen G S).card

theorem sum_prices (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (dom : ∀v∈out G S,(near G v S).Nonempty) :
    (∑ v∈owners G S,priceRow G S v)+6*repeated G S+14*Domination2092.inner G S+30*(Fintype.card V-S.card)=14*G.edgeFinset.card := by
  classical
  let P := cubes G; let X := out G S; let Z := seen G S
  have ord := Finset.card_sdiff_add_card_eq_card sub
  change X.card+S.card=Pᶜ.card at ord
  have whole := Finset.card_add_card_compl P
  have bound : Z.card ≤ inc G S P := Finset.card_biUnion_le
  have low (i : V) (ii : i∈P) : G.neighborFinset i⊆Pᶜ := by
    intro j jn; apply Finset.mem_compl.mpr; intro jp
    exact cube_independent G imm ii jp ((G.mem_neighborFinset _ _).mp jn)
  have ed := (ImmuneMixed2092.direct_count G P low (fun i h => mem_cubes.mp h) imm).2
  change 3*P.card+Domination2092.inner G Pᶜ=G.edgeFinset.card at ed
  have book := (profile_budget G imm hn S sub dom).2
  change _+6*inc G S P+14*Domination2092.inner G S+30*X.card=12*P.card+14*Domination2092.inner G Pᶜ+6*Z.card at book
  change _+6*(inc G S P-Z.card)+14*Domination2092.inner G S+_=_; omega

structure Row where
  roots : ℕ
  direct : ℕ
  leaves : ℕ
  seen : ℕ
  needy : ℕ
  regular : ℕ
  deriving DecidableEq, Repr

def Row.cost (r : Row) := 2*(7*r.roots+3*r.direct+2*r.leaves+r.seen-15)+r.direct-r.needy

def Row.valid (r : Row) : Prop :=
  1≤r.roots ∧ r.roots≤2 ∧ r.direct≤14 ∧ r.leaves≤16 ∧ r.seen≤r.leaves ∧
  4≤r.roots+r.direct+r.leaves ∧ (r.roots=1 → r.direct=0 → r.leaves=3 → r.seen=3) ∧
  ¬(r.roots=1 ∧ r.direct=1 ∧ r.leaves=2 ∧ r.seen=0) ∧
  ¬(r.roots=1 ∧ r.direct=0 ∧ r.leaves=4 ∧ r.seen=0) ∧
  r.needy≤r.direct ∧ (0<r.needy → r.seen+2≤r.leaves) ∧
  r.regular≤eligible r.leaves r.seen ∧ 0<r.cost ∧ r.cost≤14

def spec (G : SimpleGraph V) (S : Finset V) (f : V→V) (v : V) : Row :=
  ⟨(near G v S).card,(near G v (out G S)).card,(near G v (cubes G)).card,(near G v (seen G S)).card,
    (near G v ((out G S).filter (needs G S))).card,((out G S).filter (fun j => regular G S j ∧ f j=v)).card⟩

theorem spec_cost (G : SimpleGraph V) (S : Finset V) (f : V→V) {v : V} (own : v∈owners G S) :
    (spec G S f v).cost=priceRow G S v := by
  have nd := (Finset.mem_filter.mp own).2.2
  simp [Row.cost,spec,priceRow,allot,nd]

theorem all_specs (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (dom : ∀v∈out G S,(near G v S).Nonempty)
    (j2 : ∀v∈out G S,(near G v S).card≤2) (none : ¬blade G S)
    (small : (∑v∈owners G S,priceRow G S v)+6*repeated G S≤14) :
    ∃ f : V→V, (∀ v∈owners G S,(spec G S f v).valid) ∧
      (∀ j∈out G S, regular G S j → f j∈owners G S ∧ near G j (cubes G \ seen G S)⊆near G (f j) (cubes G \ seen G S)) ∧
      (∑ v∈owners G S,(spec G S f v).cost)+6*repeated G S≤14 := by
  classical
  obtain ⟨f,assign,cap⟩ := owner_map G imm S sub none
  let X := out G S; let W := X.filter (needs G S)
  have wx : W⊆X := Finset.filter_subset _ _
  have zsub : seen G S⊆cubes G := by
    intro u hu; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu; exact (mem_near.mp hi).2
  have rem {v : V} (own : v∈owners G S) := (Finset.mem_filter.mp own).2
  refine ⟨f,?_,fun j hx h => assign j (Finset.mem_filter.mpr ⟨hx,h⟩),?_⟩
  · intro v own
    have vx := (Finset.mem_filter.mp own).1; obtain ⟨rg,nd⟩ := rem own
    have pos := Finset.card_pos.mpr (dom v vx)
    have high := j2 v vx
    have ak := Finset.card_le_card (show near G v W⊆near G v X from Finset.inter_subset_inter_left wx)
    have bl := Finset.card_le_card (show near G v (seen G S)⊆near G v (cubes G) from Finset.inter_subset_inter_left zsub)
    have d := degree_split G S sub v
    have min := two_immune_min_degree_ge_three G imm (by omega) v
    have non := (mem_out.mp vx).1; simp only [mem_cubes] at non
    have four : 4≤G.degree v := by omega
    have cost := (profile_budget G imm hn S sub dom).1 v own
    have ub := Finset.single_le_sum (s:=owners G S) (f:=priceRow G S) (fun _ _ => Nat.zero_le _) own
    have price : priceRow G S v≤14 := by omega
    have eql := spec_cost G S f own
    have limit := cap v own
    have cc : (spec G S f v).regular≤eligible (near G v (cubes G)).card (near G v (seen G S)).card := by
      simpa only [spec,Finset.filter_filter] using limit
    have db : (near G v X).card≤14 ∧ (near G v (cubes G)).card≤16 := by
      change 2*(allot G S v-15)+(near G v X).card-(near G v W).card≤14 at price
      unfold allot at price; rw [if_neg nd,add_zero] at price
      change 2*(7*(near G v S).card+3*(near G v X).card+2*(near G v (cubes G)).card+(near G v (seen G S)).card-15)+(near G v X).card-(near G v W).card≤14 at price
      omega
    have pair (nz : 0<(near G v W).card) : 2+(near G v (seen G S)).card≤(near G v (cubes G)).card := by
      obtain ⟨w,wn⟩ := Finset.card_pos.mp nz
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
      have un := Finset.card_le_card (Finset.union_subset nearw (Finset.inter_subset_inter_left zsub))
      change (L ∪ near G v (seen G S)).card ≤ _ at un
      rw [Finset.card_union_of_disjoint sep] at un
      change (near G w (cubes G)).card+_ ≤ _ at un
      rw [needw.2.2.1] at un; exact un
    have tri (j : (near G v S).card=1) (k : (near G v X).card=0) (l : (near G v (cubes G)).card=3) :
        (near G v (seen G S)).card=3 := by
      have q := Finset.card_le_card (unique_three G imm hn S sub j k l); omega
    have deg : 4≤(near G v S).card+(near G v X).card+(near G v (cubes G)).card := by exact d.symm ▸ four
    refine ⟨pos,high,db.1,db.2,bl,deg,tri,nd,rg,ak,fun h => ?_,cc,eql.symm ▸ cost,eql.symm ▸ price⟩
    have p := pair h; exact (Nat.add_comm _ 2).trans_le p
  · rw [Finset.sum_congr rfl (g:=priceRow G S) (fun _ h => spec_cost G S f h)]
    exact small

end RootData2092
end

open Finset
open scoped Classical
noncomputable section
namespace RootHost2092
open Domination2092 RootData2092
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem numeric_data (G : SimpleGraph V) {a b : V} (ab : a≠b) (bare : ¬G.Adj a b)
    (dom : ∀v,v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b)
    (lock : ∀ T : Finset V,a∉T → b∉T → ¬graph_is_d_cut G 2 T)
    (cost : 7*G.edgeFinset.card<15*(Fintype.card V-2)+8) (none : ¬attachment G a b) :
    let K := host G a b; let S := frame a b
    ∃ f : W V → W V, (∀v∈owners K S,(spec K S f v).valid) ∧
      (∀j∈out K S,regular K S j → f j∈owners K S ∧ near K j (cubes K \ seen K S)⊆near K (f j) (cubes K \ seen K S)) ∧
      (∑ v∈owners K S,(spec K S f v).cost)+6*repeated K S≤14 := by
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
  have recover (bl : blade K S) : attachment G a b := by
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
  have j2 (i : W V) (ix : i∈out K S) : (near K i S).card≤2 := by
    have o := (mem_out.mp ix).2
    cases i with
    | inr j => exact False.elim (o (inr_mem a b j))
    | inl v =>
      obtain ⟨va,vb⟩ := off o
      have part : near K (liftV v) S⊆({liftV a,liftV b}:Finset (W V)) := by
        intro w h
        obtain ⟨x,y⟩ := Finset.mem_inter.mp h
        change w∈(host G a b).neighborFinset (liftV v) at x
        rw [outside_row G va vb] at x
        obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp x
        rcases (inl_mem ..).mp y with rfl|rfl <;> simp
      exact (Finset.card_le_card part).trans (by simp [show liftV a≠liftV b from fun h => ab (liftV.injective h)])
  have num := sum_prices K immune (by omega) S sub reach
  have n : Fintype.card (W V)=Fintype.card V+3 := by simp [W]
  have e : K.edgeFinset.card=G.edgeFinset.card+10 := edge_count G ab bare
  have q : Domination2092.inner K S=10 := frame_inner G ab
  have two : 2≤Fintype.card V := by have h := Finset.card_le_univ ({a,b}:Finset V); simpa [ab] using h
  apply all_specs K immune (by omega) S sub reach j2 (fun h => none (recover h))
  omega
end RootHost2092
end
open Finset
open scoped Classical
noncomputable section
namespace RootData2092
open Domination2092
variable {V : Type*} [Fintype V] [DecidableEq V]

def Row.size (r : Row) := 1+r.needy+r.regular
def Row.allLeaves (r : Row) := r.leaves+2*r.needy+4*r.regular
def Row.allDegrees (r : Row) := r.direct+r.needy

theorem owner_totals (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (f : V→V)
    (parent : ∀j∈out G S, regular G S j → f j∈owners G S) :
    (∑v∈owners G S,(spec G S f v).size)=(out G S).card ∧
    (∑v∈owners G S,(spec G S f v).allLeaves)=inc G (out G S) (cubes G) ∧
    (∑v∈owners G S,(spec G S f v).seen)=inc G (out G S) (seen G S) ∧
    (∑v∈owners G S,(spec G S f v).allDegrees)=inc G (out G S) (out G S) := by
  classical
  let X := out G S; let O := owners G S; let A := X.filter (regular G S); let W := X.filter (needs G S)
  have ax : A⊆X := Finset.filter_subset _ _; have wx : W⊆X := Finset.filter_subset _ _
  have ox : O⊆X := Finset.filter_subset _ _
  have both {i : V} (r : regular G S i) (n : needs G S i) : False := by
    have q := r.2.1; have p := n.2.1; omega
  have part : O∪A∪W=X := by ext i; simp [O,A,W,X,owners]; tauto
  have d1 : Disjoint O A := Finset.disjoint_left.mpr (fun i h a => (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp a).2)
  have d2 : Disjoint (O∪A) W := by
    apply Finset.disjoint_left.mpr; intro i h w
    rcases Finset.mem_union.mp h with o|a
    · exact (Finset.mem_filter.mp o).2.2 (Finset.mem_filter.mp w).2
    · exact both (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp w).2
  have num := Finset.card_union_of_disjoint d2; rw [part,Finset.card_union_of_disjoint d1] at num
  have divide (funct : V→ℕ) : (∑v∈X,funct v)=(∑v∈O,funct v)+(∑v∈A,funct v)+(∑v∈W,funct v) := by
    calc
      _ = ∑v∈O∪A∪W,funct v := by rw [part]
      _ = _ := by rw [Finset.sum_union d2,Finset.sum_union d1]
  have regCount : (∑v∈O,(spec G S f v).regular)=A.card := by
    have t := Finset.card_eq_sum_card_fiberwise (s:=A) (t:=O) (f:=f)
      (fun i h => parent i (ax h) (Finset.mem_filter.mp h).2)
    simpa only [A,X,Finset.filter_filter,spec] using t.symm
  have needRow (i : V) (h : i∈W) : near G i O=near G i X := by
    apply Finset.Subset.antisymm (Finset.inter_subset_inter_left ox)
    intro v vh; obtain ⟨a,vx⟩ := mem_near.mp vh
    apply mem_near.mpr; refine ⟨a,Finset.mem_filter.mpr ⟨vx,?_,?_⟩⟩
    · intro rg; have q := rg.2.1
      have z := Finset.card_pos.mpr (show (near G v X).Nonempty from ⟨i,mem_near.mpr ⟨a.symm,wx h⟩⟩)
      change (near G v X).card=0 at q; omega
    · intro nd; exact not_adj_needs G imm hn S sub (wx h) vx (Finset.mem_filter.mp h).2 nd a
  have needCount : (∑v∈O,(spec G S f v).needy)=W.card := by
    change inc G O W=W.card
    rw [Domination2092.flip G O W]; unfold inc
    rw [Finset.sum_congr rfl (g:=fun _ => 1) (fun v h => (congrArg Finset.card (needRow v h)).trans (Finset.mem_filter.mp h).2.2.1)]
    simp
  have totals (T : Finset V) (u w : ℕ) (a : ∀i∈A,(near G i T).card=u) (b : ∀i∈W,(near G i T).card=w) :
      inc G X T=inc G O T+A.card*u+W.card*w := by
    have x : inc G A T=∑ _i∈A,u := Finset.sum_congr rfl a
    have y : inc G W T=∑ _i∈W,w := Finset.sum_congr rfl b
    have p := divide (fun i => (near G i T).card)
    change inc G X T=inc G O T+inc G A T+inc G W T at p
    simpa [x,y] using p
  have leaf := totals (cubes G) 4 2 (fun _ a => (Finset.mem_filter.mp a).2.2.2.1) (fun _ b => (Finset.mem_filter.mp b).2.2.2.1)
  have hit := totals (seen G S) 0 0 (fun _ a => (Finset.mem_filter.mp a).2.2.2.2) (fun _ b => (Finset.mem_filter.mp b).2.2.2.2)
  have dk := totals X 0 1 (fun _ a => (Finset.mem_filter.mp a).2.2.1) (fun _ b => (Finset.mem_filter.mp b).2.2.1)
  refine ⟨?_,?_,?_,?_⟩
  · change (∑v∈O,(1+(spec G S f v).needy+(spec G S f v).regular))=X.card
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,regCount,needCount]; simp; omega
  · change (∑v∈O,((spec G S f v).leaves+2*(spec G S f v).needy+4*(spec G S f v).regular))=inc G X (cubes G)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,regCount,needCount]
    change inc G O (cubes G)+2*W.card+4*A.card=_; omega
  · change inc G O (seen G S)=inc G X (seen G S); omega
  · change (∑v∈O,((spec G S f v).direct+(spec G S f v).needy))=inc G X X
    rw [Finset.sum_add_distrib,needCount]; change inc G O X+W.card=_; omega

theorem leaf_counts (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (S : Finset V)
    (sub : S⊆(cubes G)ᶜ) (two : ∀u∈cubes G,(near G u S).card≤2) :
    let P := cubes G; let Z := seen G S; let X := out G S; let r := repeated G S
    r≤Z.card ∧ inc G X P=3*(P.card-Z.card)+inc G X Z ∧ inc G X Z=2*(Z.card-r)+r ∧
    ((Z.filter (fun j => (near G j S).card=2)).card=r) := by
  classical
  let P := cubes G; let Z := seen G S; let X := out G S
  have zsub : Z⊆P := by intro i hi; obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp hi; exact (mem_near.mp h).2
  have pos {i : V} (hi : i∈Z) : 0<(near G i S).card := by
    obtain ⟨v,vs,h⟩ := Finset.mem_biUnion.mp hi
    exact Finset.card_pos.mpr ⟨v,mem_near.mpr ⟨(mem_near.mp h).1.symm,vs⟩⟩
  have sf (i : V) (hi : i∈P \ Z) : (near G i S).card=0 := by
    apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv; obtain ⟨a,vs⟩ := mem_near.mp hv
    exact (Finset.mem_sdiff.mp hi).2 (sees vs a.symm (Finset.mem_sdiff.mp hi).1)
  have zero : inc G (P \ Z) S=0 := Finset.sum_eq_zero sf
  have ins := inc_left G zsub S; rw [zero,zero_add,flip G P S] at ins
  let B := Z.filter (fun i => (near G i S).card=2)
  have atZ (i : V) (hi : i∈Z) : (near G i S).card=1+(if (near G i S).card=2 then 1 else 0) := by
    have p := pos hi; have t := two i (zsub hi); split_ifs <;> omega
  have contacts : inc G S P=Z.card+B.card := by
    rw [← ins]; unfold inc; rw [Finset.sum_congr rfl atZ,Finset.sum_add_distrib]
    simp [B]
  have r : repeated G S=B.card := by change inc G S P - Z.card=_; omega
  have ub := Finset.card_le_card (show B⊆Z from Finset.filter_subset _ _)
  have du := Finset.card_sdiff_add_card_eq_card zsub
  have calcInc (D : Finset V) (dp : D⊆P) : inc G D S+inc G D X=3*D.card := by
    have full := cube_sum G imm D dp
    change inc G D Pᶜ=3*D.card at full
    have split := inc_right G D sub
    change inc G D X+inc G D S=inc G D Pᶜ at split; omega
  have a := calcInc (P \ Z) Finset.sdiff_subset; rw [zero,zero_add,Domination2092.flip G _ X] at a
  have b := calcInc Z zsub; rw [ins,contacts,flip G Z X] at b
  have all := inc_right G X zsub; rw [a] at all
  change repeated G S≤Z.card ∧ inc G X P=3*(P.card-Z.card)+inc G X Z ∧ inc G X Z=2*(Z.card-repeated G S)+repeated G S ∧ B.card=repeated G S
  omega
end RootData2092
end
open Finset
open scoped Classical
namespace RootData2092
def table : List Row := [
  ⟨1,1,2,1,0,0⟩,
  ⟨1,0,3,3,0,0⟩,
  ⟨1,0,4,1,0,0⟩,
  ⟨1,1,3,0,1,0⟩,
  ⟨1,2,1,0,0,0⟩,
  ⟨1,1,2,2,0,0⟩,
  ⟨1,1,3,0,0,0⟩,
  ⟨1,0,4,2,0,0⟩,
  ⟨1,0,5,0,0,0⟩,
  ⟨1,0,5,0,0,1⟩,
  ⟨1,0,5,0,0,2⟩,
  ⟨1,1,3,1,1,0⟩,
  ⟨1,2,1,1,0,0⟩,
  ⟨1,2,2,0,2,0⟩,
  ⟨1,1,3,1,0,0⟩,
  ⟨1,2,2,0,1,0⟩,
  ⟨1,3,0,0,0,0⟩,
  ⟨1,0,4,3,0,0⟩,
  ⟨1,0,5,1,0,0⟩,
  ⟨1,0,5,1,0,1⟩,
  ⟨1,0,5,1,0,2⟩,
  ⟨1,1,4,0,1,0⟩,
  ⟨1,1,4,0,1,1⟩,
  ⟨1,1,4,0,1,2⟩,
  ⟨1,2,2,0,0,0⟩,
  ⟨2,0,2,0,0,0⟩,
  ⟨1,1,3,2,0,0⟩,
  ⟨1,1,4,0,0,0⟩,
  ⟨1,1,4,0,0,1⟩,
  ⟨1,1,4,0,0,2⟩,
  ⟨1,0,4,4,0,0⟩,
  ⟨1,0,5,2,0,0⟩,
  ⟨1,0,6,0,0,0⟩,
  ⟨1,0,6,0,0,1⟩,
  ⟨1,0,6,0,0,2⟩,
  ⟨1,0,6,0,0,3⟩,
  ⟨1,1,4,1,1,0⟩,
  ⟨1,2,2,1,0,0⟩,
  ⟨1,2,3,0,2,0⟩,
  ⟨2,0,2,1,0,0⟩,
  ⟨1,1,3,3,0,0⟩,
  ⟨1,1,4,1,0,0⟩,
  ⟨1,2,3,0,1,0⟩,
  ⟨1,3,1,0,0,0⟩,
  ⟨2,1,1,0,0,0⟩,
  ⟨1,0,5,3,0,0⟩,
  ⟨1,0,6,1,0,0⟩,
  ⟨1,0,6,1,0,1⟩,
  ⟨1,0,6,1,0,2⟩,
  ⟨1,1,4,2,1,0⟩,
  ⟨1,1,5,0,1,0⟩,
  ⟨1,1,5,0,1,1⟩,
  ⟨1,1,5,0,1,2⟩,
  ⟨1,2,2,2,0,0⟩,
  ⟨1,2,3,0,0,0⟩,
  ⟨1,2,3,1,2,0⟩,
  ⟨1,3,2,0,3,0⟩,
  ⟨2,0,2,2,0,0⟩,
  ⟨2,0,3,0,0,0⟩,
  ⟨1,1,4,2,0,0⟩,
  ⟨1,1,5,0,0,0⟩,
  ⟨1,1,5,0,0,1⟩,
  ⟨1,1,5,0,0,2⟩,
  ⟨1,2,3,1,1,0⟩,
  ⟨1,3,1,1,0,0⟩,
  ⟨1,3,2,0,2,0⟩,
  ⟨2,1,1,1,0,0⟩,
  ⟨1,0,5,4,0,0⟩,
  ⟨1,0,6,2,0,0⟩,
  ⟨1,0,6,2,0,1⟩,
  ⟨1,0,6,2,0,2⟩,
  ⟨1,0,7,0,0,0⟩,
  ⟨1,0,7,0,0,1⟩,
  ⟨1,0,7,0,0,2⟩,
  ⟨1,0,7,0,0,3⟩,
  ⟨1,1,5,1,1,0⟩,
  ⟨1,1,5,1,1,1⟩,
  ⟨1,1,5,1,1,2⟩,
  ⟨1,2,3,1,0,0⟩,
  ⟨1,2,4,0,2,0⟩,
  ⟨1,2,4,0,2,1⟩,
  ⟨1,2,4,0,2,2⟩,
  ⟨1,3,2,0,1,0⟩,
  ⟨1,4,0,0,0,0⟩,
  ⟨2,0,3,1,0,0⟩,
  ⟨2,1,2,0,1,0⟩,
  ⟨2,2,0,0,0,0⟩,
  ⟨1,1,4,3,0,0⟩,
  ⟨1,1,5,1,0,0⟩,
  ⟨1,1,5,1,0,1⟩,
  ⟨1,1,5,1,0,2⟩,
  ⟨1,2,4,0,1,0⟩,
  ⟨1,2,4,0,1,1⟩,
  ⟨1,2,4,0,1,2⟩,
  ⟨1,3,2,0,0,0⟩,
  ⟨2,1,2,0,0,0⟩,
  ⟨1,0,5,5,0,0⟩,
  ⟨1,0,6,3,0,0⟩,
  ⟨1,0,7,1,0,0⟩,
  ⟨1,0,7,1,0,1⟩,
  ⟨1,0,7,1,0,2⟩,
  ⟨1,0,7,1,0,3⟩,
  ⟨1,1,5,2,1,0⟩,
  ⟨1,1,6,0,1,0⟩,
  ⟨1,1,6,0,1,1⟩,
  ⟨1,1,6,0,1,2⟩,
  ⟨1,1,6,0,1,3⟩,
  ⟨1,2,3,2,0,0⟩,
  ⟨1,2,4,0,0,0⟩,
  ⟨1,2,4,0,0,1⟩,
  ⟨1,2,4,0,0,2⟩,
  ⟨1,2,4,1,2,0⟩,
  ⟨1,3,3,0,3,0⟩,
  ⟨2,0,3,2,0,0⟩,
  ⟨2,0,4,0,0,0⟩,
  ⟨2,0,4,0,0,1⟩,
  ⟨2,0,4,0,0,2⟩]
def validB (r : Row) : Bool :=
  decide (1≤r.roots) && decide (r.roots≤2) && decide (r.direct≤14) && decide (r.leaves≤16) &&
  decide (r.seen≤r.leaves) && decide (4≤r.roots+r.direct+r.leaves) &&
  !(decide (r.roots=1 ∧ r.direct=0 ∧ r.leaves=3) && !(r.seen==3)) &&
  !decide (r.roots=1 ∧ r.direct=1 ∧ r.leaves=2 ∧ r.seen=0) &&
  !decide (r.roots=1 ∧ r.direct=0 ∧ r.leaves=4 ∧ r.seen=0) &&
  decide (r.needy≤r.direct) && (r.needy==0 || decide (r.seen+2≤r.leaves)) &&
  decide (r.regular≤(if r.seen+4≤r.leaves then (r.leaves-r.seen)/2 else 0)) &&
  decide (0<r.cost) && decide (r.cost≤14)

theorem valid_boolean (r : Row) (h : r.valid) : validB r=true := by
  obtain ⟨jp,jb,kb,lb,bl,deg,tri,nd,rg,ak,pair,eb,cp,ub⟩ := h
  have triple : r.roots=1 ∧ r.direct=0 ∧ r.leaves=3 → r.seen=3 := fun h => tri h.1 h.2.1 h.2.2
  have cond : r.needy=0 ∨ r.seen+2≤r.leaves := by omega
  unfold Domination2092.eligible at eb
  have ng : ¬ (r.roots = 1 ∧ r.direct = 0 ∧ r.leaves = 3) ∨ r.seen = 3 := by by_cases hh : r.roots = 1 ∧ r.direct = 0 ∧ r.leaves = 3; exact Or.inr (triple hh); exact Or.inl hh
  simp only [validB,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.and_eq_false_iff,
    Bool.not_eq_false',beq_iff_eq,Bool.or_eq_true,decide_eq_false_iff_not]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨jp,jb⟩,kb⟩,lb⟩,bl⟩,deg⟩,ng⟩,nd⟩,rg⟩,ak⟩,cond⟩,eb⟩,cp⟩,ub⟩

def rangeRows : List Row := (List.range 3).flatMap fun j =>
  (List.range 6).flatMap fun k => (List.range 8).flatMap fun l =>
    (List.range (l+1)).flatMap fun b => (List.range (k+1)).flatMap fun a =>
      (List.range (l/2+1)).map fun g => ⟨j,k,l,b,a,g⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2500000 in
theorem tableCovers : rangeRows.all (fun r => !validB r || table.contains r)=true := by decide

theorem row_in_table (r : Row) (h : r.valid) : r∈table := by
  obtain ⟨j,k,l,b,a,g⟩ := r
  have normal := valid_boolean _ h
  rcases h with ⟨jp,jb,_,_,bl,deg,tri,nd,rg,ak,pair,eb,cp,ub⟩
  change 1≤j at jp; change j≤2 at jb; change a≤k at ak; change b≤l at bl
  change 2*(7*j+3*k+2*l+b-15)+k-a≤14 at ub
  have bd : k<6 ∧ l<8 := by omega
  change g≤Domination2092.eligible l b at eb
  have cap : g≤l/2 := by unfold Domination2092.eligible at eb; split_ifs at eb <;> omega
  have inside : (⟨j,k,l,b,a,g⟩ : Row)∈rangeRows := by
    simp only [rangeRows,List.mem_flatMap,List.mem_map,List.mem_range]
    exact ⟨j,by omega,k,bd.1,l,bd.2,b,by omega,a,by omega,g,by omega,rfl⟩
  have spec := List.all_eq_true.mp tableCovers _ inside
  simpa [normal] using spec

def costIndex (i : ℕ) := (table[i]?.map Row.cost).getD 0

def bags : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,_ => [[]]
  | t+1,first,budget => [] :: ((List.range table.length).filter (fun i => decide (first ≤ i ∧ costIndex i≤budget))).flatMap
      (fun i => (bags t i (budget-costIndex i)).map (i::·))

theorem ordered_bag (codes : List ℕ) (fuel first budget : ℕ) (len : codes.length≤fuel)
    (order : codes.Pairwise (·≤·)) (range : ∀i∈codes,first ≤ i ∧ i<table.length)
    (spent : (codes.map costIndex).sum≤budget) : codes∈bags fuel first budget := by
  induction fuel generalizing codes first budget with
  | zero =>
    have e : codes=[] := List.length_eq_zero_iff.mp (by omega); simp [e,bags]
  | succ t ih =>
    cases codes with
    | nil => simp [bags]
    | cons i rest =>
      have s : costIndex i+(rest.map costIndex).sum≤budget := spent
      have r := range i (by simp)
      have p := List.pairwise_cons.mp order
      have child := ih rest i (budget-costIndex i) (by simpa using len) p.2
        (fun j h => ⟨p.1 j h,(range j (List.mem_cons_of_mem _ h)).2⟩) (by omega)
      simp only [bags,List.mem_cons,List.mem_flatMap,List.mem_filter,List.mem_range,List.mem_map,decide_eq_true_eq]
      exact Or.inr ⟨i,⟨r.2,r.1,by omega⟩,rest,child,rfl⟩
end RootData2092

open Finset
open scoped Classical
noncomputable section

end
open Finset
open scoped Classical
noncomputable section
namespace RootData2092
variable {V : Type*} [DecidableEq V]

def fieldIndex (F : Row→ℕ) (i : ℕ) := (table[i]?.map F).getD 0

theorem sorted_owner_codes (O : Finset V) (row : V→Row)
    (valid : ∀v∈O,(row v).valid) (shared : ℕ)
    (cap : (∑v∈O,(row v).cost)+6*shared≤14) :
    ∃ codes ∈ bags 14 0 (14-6*shared),
      ∀ F : Row→ℕ,(codes.map (fieldIndex F)).sum=∑v∈O,F (row v) := by
  classical
  let code := fun v : V => table.idxOf (row v)
  let ms := O.val.map code
  let codes := ms.sort (·≤·)
  have member {v : V} (vO : v∈O) := row_in_table (row v) (valid v vO)
  have idx {v : V} (vO : v∈O) : code v<table.length := List.idxOf_lt_length_iff.mpr (member vO)
  have read {v : V} (vO : v∈O) : table[code v]?=some (row v) := List.getElem?_idxOf (member vO)
  have totals (F : Row→ℕ) : (codes.map (fieldIndex F)).sum=∑v∈O,F (row v) := by
    have sorted : (codes : Multiset ℕ)=ms := Multiset.sort_eq _ _
    calc
      _ = ((codes : Multiset ℕ).map (fieldIndex F)).sum := by simp
      _ = (O.val.map (fun v => fieldIndex F (code v))).sum := by rw [sorted]; simp [ms,Multiset.map_map,Function.comp_def]
      _ = ∑v∈O,fieldIndex F (code v) := rfl
      _ = _ := Finset.sum_congr rfl (fun v hv => by simp [fieldIndex,read hv])
  have pos (v : V) (hv : v∈O) : 1≤(row v).cost := by
    have h := valid v hv; rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,c,_⟩; exact c
  have len : codes.length=O.card := by simp [codes,ms]
  have cost := totals Row.cost
  change (codes.map costIndex).sum=∑v∈O,(row v).cost at cost
  have count : O.card≤∑v∈O,(row v).cost := by
    calc O.card = ∑_v∈O,1 := by simp
         _ ≤ _ := Finset.sum_le_sum pos
  refine ⟨codes,ordered_bag codes 14 0 (14-6*shared) (by omega) (Multiset.pairwise_sort _ _) ?_ (by omega),totals⟩
  intro j hj
  have m : j∈ms := (Multiset.mem_sort _).mp hj
  obtain ⟨v,hv,eq⟩ := Multiset.mem_map.mp m
  exact ⟨Nat.zero_le _,eq ▸ idx hv⟩

def sumField (codes : List ℕ) (F : Row→ℕ) := (codes.map (fieldIndex F)).sum

def admitted (codes : List ℕ) (shared n : ℕ) : Prop :=
  let h := sumField codes Row.size
  let labels := sumField codes Row.allLeaves
  let visible := sumField codes Row.seen
  sumField codes Row.cost % 2=0 ∧ sumField codes Row.allDegrees % 2=0 ∧
  shared≤visible ∧ (visible-shared)%2=0 ∧ (labels-visible)%3=0 ∧
  n=2+h+(labels-visible)/3+(visible-shared)/2+shared

theorem admissible_of_counts (codes : List ℕ) (shared n p z d price : ℕ)
    (cost : sumField codes Row.cost+6*shared=2*price)
    (degree : sumField codes Row.allDegrees=2*d)
    (sz : shared≤z) (zp : z≤p)
    (seen : sumField codes Row.seen=2*(z-shared)+shared)
    (incidence : sumField codes Row.allLeaves=3*(p-z)+sumField codes Row.seen)
    (vertices : n=2+sumField codes Row.size+p) : admitted codes shared n := by
  unfold admitted; dsimp only
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

end RootData2092
end
open Finset
open scoped Classical
noncomputable section
namespace RootHost2092
open Domination2092 RootData2092
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem profile_in_finite_search (G : SimpleGraph V) {a b : V} (ab : a≠b) (bare : ¬G.Adj a b)
    (dom : ∀v,v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b)
    (lock : ∀ T : Finset V,a∉T → b∉T → ¬graph_is_d_cut G 2 T)
    (cost : 7*G.edgeFinset.card<15*(Fintype.card V-2)+8) (none : ¬attachment G a b) :
    let K := host G a b; let S := frame a b; let r := repeated K S
    ∃ (f : W V→W V) (codes : List ℕ), codes∈bags 14 0 (14-6*r) ∧ r≤2 ∧
      admitted codes r (Fintype.card V) ∧
      (∀F : Row→ℕ,sumField codes F=∑v∈owners K S,F (spec K S f v)) ∧
      (∀j∈out K S,regular K S j → f j∈owners K S ∧ near K j (cubes K \ seen K S)⊆near K (f j) (cubes K \ seen K S)) := by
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
  have maxTwo (i : W V) (o : i∉S) : (near K i S).card≤2 := by
    cases i with
    | inr j => exact False.elim (o (inr_mem a b j))
    | inl v =>
      obtain ⟨va,vb⟩ := off o
      have part : near K (liftV v) S⊆({liftV a,liftV b}:Finset (W V)) := by
        intro w h
        obtain ⟨x,y⟩ := Finset.mem_inter.mp h
        change w∈(host G a b).neighborFinset (liftV v) at x
        rw [outside_row G va vb] at x
        obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp x
        rcases (inl_mem ..).mp y with rfl|rfl <;> simp
      exact (Finset.card_le_card part).trans (by simp [show liftV a≠liftV b from fun h => ab (liftV.injective h)])
  obtain ⟨f,valid,parent,cap⟩ := numeric_data G ab bare dom lock cost none
  obtain ⟨codes,bag,tot⟩ := sorted_owner_codes (owners K S) (spec K S f) valid (repeated K S) cap
  obtain ⟨sz,leaves,seenCount,degs⟩ := owner_totals K immune (by omega) S sub f (fun i hi h => (parent i hi h).1)
  obtain ⟨rz,allC,vis,sharedCount⟩ := leaf_counts K immune S sub
    (fun i ci => maxTwo i (fun s => (Finset.mem_compl.mp (sub s)) ci))
  have zsub : seen K S⊆cubes K := by intro i hi; obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp hi; exact (mem_near.mp h).2
  let P := cubes K; let Z := seen K S; let X := out K S; let r := repeated K S
  have full := sum_prices K immune (by omega) S sub reach
  have cr : (∑v∈owners K S,(spec K S f v).cost)=∑v∈owners K S,priceRow K S v :=
    Finset.sum_congr rfl (fun v hv => spec_cost K S f hv)
  have total (F : Row→ℕ) : sumField codes F=∑v∈owners K S,F (spec K S f v) := tot F
  have c := (total Row.cost).trans cr
  have parity : sumField codes Row.cost+6*r=2*((sumField codes Row.cost+6*r)/2) := by
    change _+6*r+14*Domination2092.inner K S+30*(Fintype.card (W V)-S.card)=14*K.edgeFinset.card at full
    omega
  have z := (total Row.seen).trans seenCount
  have e := (total Row.allLeaves).trans leaves
  have v := (total Row.size).trans sz
  have d := ((total Row.allDegrees).trans degs).trans (twice_inner K X)
  have htotal : Fintype.card (W V)=Fintype.card V+3 := by simp [W]
  have hc := Finset.card_add_card_compl P
  have xc := Finset.card_sdiff_add_card_eq_card sub
  change X.card+S.card=Pᶜ.card at xc
  change sumField codes Row.size=X.card at v
  have nv : Fintype.card V=2+sumField codes Row.size+P.card := by omega
  refine ⟨f,codes,bag,by omega,?_,total,parent⟩
  apply admissible_of_counts codes r (Fintype.card V) P.card Z.card (Domination2092.inner K X)
    ((sumField codes Row.cost+6*r)/2) parity d rz (Finset.card_le_card zsub)
  · exact z.trans vis
  · rw [e,z]; exact allC
  · exact nv
end RootHost2092
end

open scoped Classical in
open Domination2092 RootData2092 RootHost2092 in
theorem cheap_locked_two_root_layer_has_enumerated_owner_profile {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {a b : V} (ab : a≠b) (bare : ¬G.Adj a b)
    (dom : ∀v,v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b)
    (lock : ∀ T : Finset V,a∉T → b∉T → ¬graph_is_d_cut G 2 T)
    (cost : 7*G.edgeFinset.card<15*(Fintype.card V-2)+8) (none : ¬attachment G a b) :
    let K := host G a b; let S := frame a b; let r := repeated K S
    ∃ (f : W V→W V) (codes : List ℕ), codes∈bags 14 0 (14-6*r) ∧ r≤2 ∧
      admitted codes r (Fintype.card V) ∧
      (∀F : Row→ℕ,sumField codes F=∑v∈owners K S,F (spec K S f v)) ∧
      (∀j∈out K S,regular K S j → f j∈owners K S ∧ near K j (cubes K \ seen K S)⊆near K (f j) (cubes K \ seen K S)) := by
  exact RootHost2092.profile_in_finite_search G ab bare dom lock cost none
