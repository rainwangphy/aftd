import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSparseGraphHasLargeNoncubicDominationNumberOrSevenVertexAttachment
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.Tcs.TwoImmuneDominatingCoreDensityGapWithoutSevenVertexAttachment
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.GraphHasDCut
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.TwoImmuneSharpBoundAndExtremalBlocksWithADominatingNoncubicVertex
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# reduced_two_immune_sparse_graph_with_adjacent_dominating_pair_has_four_possible_large_orders

Topic: graphs   Node: 7f06b1be396f

Provenance: helper lemma. Original partial work toward Question 1 of arXiv:2611.26556 (OP-2092).

A 2-immune graph of order at least fifteen with two adjacent noncubic vertices dominating the other noncubic vertices either satisfies the conjectured edge bound, has a seven-vertex complete bipartite attachment at one of the two vertices, or has order 16, 17, 18 or 23.
-/

open Finset
open scoped Classical
noncomputable section
namespace Domination2092
variable {V : Type*} [Fintype V] [DecidableEq V]
def floorCharge (G : SimpleGraph V) (S : Finset V) (v : V) :=
  2*(if regular G S v then 0 else 6+2*(near G v (cubes G)).card+(near G v (seen G S)).card+
        14*eligible (near G v (cubes G)).card (near G v (seen G S)).card)+
      42*(near G v ((out G S).filter (needs G S))).card+(if needs G S v then 2 else 0)
def roomCharge (G : SimpleGraph V) (S : Finset V) (v : V) :=
  44*(allot G S v-15)+22*(near G v (out G S)).card

theorem equal_terms {I : Type*} [DecidableEq I] (A : Finset I) {f g : I→ℕ} (le : ∀ i∈A,f i≤g i)
    (eq : (∑ i∈A,f i)=∑ i∈A,g i) : ∀ i∈A,f i=g i := by
  intro i ia
  have l := Finset.sum_le_sum (s := A.erase i) (fun j h => le j ((A.erase_subset i) h))
  have r := Finset.sum_erase_add A f ia
  have s := Finset.sum_erase_add A g ia
  have t := le i ia; omega

attribute [-instance] Classical.propDecidable in
def shapeTest (j k l b a : ℕ) : Bool :=
  if 1≤j then
  if 4≤j+k+l then
  if b≤l then
  if a≤k then
  if (a=0 ∨ 2+b≤l) then
  if (j≠1 ∨ k≠0 ∨ l≠3 ∨ 3≤b) then
  if (j≠1 ∨ k≠1 ∨ l≠2 ∨ b≠0) then
  if ¬(j=1 ∧ k=0 ∧ l=4 ∧ b=0) then
  if 2*(6+2*l+b+14*(if b+4≤l then (l-b)/2 else 0))+42*a=44*(7*j+3*k+2*l+b-15)+22*k then
  decide ((j=1 ∧ k=0 ∧ l=5 ∧ b=0 ∧ a=0) ∨ (j=1 ∧ k=1 ∧ l=2 ∧ b=1 ∧ a=0) ∨ (j=1 ∧ k=1 ∧ l=3 ∧ b=0 ∧ a=1)) else true else true else true else true else true else true else true else true else true

attribute [-instance] Classical.propDecidable in
set_option maxHeartbeats 1800000 in
theorem local_equality_cases (j k l b a : ℕ) (jp : 1≤j) (deg : 4≤j+k+l) (bl : b≤l) (ak : a≤k)
    (pair : 0<a → 2+b≤l) (three : j=1 → k=0 → l=3 → 3≤b)
    (no : j=1 → k=1 → l=2 → b≠0) (ir : ¬(j=1 ∧ k=0 ∧ l=4 ∧ b=0))
    (eq : 2*(6+2*l+b+14*eligible l b)+42*a=44*(7*j+3*k+2*l+b-15)+22*k) :
    (j=1 ∧ k=0 ∧ l=5 ∧ b=0 ∧ a=0) ∨ (j=1 ∧ k=1 ∧ l=2 ∧ b=1 ∧ a=0) ∨
    (j=1 ∧ k=1 ∧ l=3 ∧ b=0 ∧ a=1) := by
  have cap : 2*eligible l b≤l := by unfold eligible; split_ifs <;> omega
  have env : 308*j+112*k+70*l+42*b≤672 := by
    clear three pair no ir deg jp bl
    omega
  have bound : j≤2 ∧ k≤3 ∧ l≤5 := by clear eq cap no ir three pair; omega
  have tab : ∀ (j : Fin 3) (k : Fin 4) (l b : Fin 6) (a : Fin 4),shapeTest j.val k.val l.val b.val a.val=true := by decide
  obtain ⟨jb,kb,lb⟩ := bound
  have check := tab ⟨j,by omega⟩ ⟨k,by omega⟩ ⟨l,by omega⟩ ⟨b,by omega⟩ ⟨a,by omega⟩
  change shapeTest j k l b a=true at check
  have u : a=0 ∨ 2+b≤l := by omega
  have t : j≠1 ∨ k≠0 ∨ l≠3 ∨ 3≤b := by omega
  have n : j≠1 ∨ k≠1 ∨ l≠2 ∨ b≠0 := by omega
  unfold eligible at eq
  unfold shapeTest at check
  rw [if_pos jp,if_pos deg,if_pos bl,if_pos ak,if_pos u,if_pos t,if_pos n,if_pos ir,if_pos eq] at check
  exact of_decide_eq_true check


theorem two_shared (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) {v w : V} (adj : G.Adj v w) (wx : w∈out G S)
    (j : (near G v S).card=1) (k : (near G v (out G S)).card=1) (l : (near G v (cubes G)).card=2)
    (b : (near G v (seen G S)).card≤1) : near G v (cubes G)⊆near G w (cubes G) := by
  classical
  have four : G.degree v=4 := by have h := degree_split G S sub v; omega
  intro x hx
  have nx : near G v (cubes G) ≠ {x} := fun h => by rw [h] at l; simp at l
  obtain ⟨y,hy,xy⟩ : ∃ y ∈ near G v (cubes G), y ≠ x := by
    by_contra! no
    exact nx (Finset.Subset.antisymm (fun y hy => Finset.mem_singleton.mpr (no y hy)) (Finset.singleton_subset_iff.mpr hx))
  obtain ⟨z,az,zx,zy⟩ := third_witness G imm hn four (mem_near.mp hx).1 (mem_near.mp hy).1 xy.symm (mem_near.mp hx).2 (mem_near.mp hy).2
  have zc : z∉cubes G := fun h => cube_independent G imm h (mem_near.mp hx).2 zx
  have zs : z∉S := by
    intro h
    have incl : ({x,y} : Finset V)⊆near G v (seen G S) := by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl|ht
      · exact mem_near.mpr ⟨(mem_near.mp hx).1,sees h zx (mem_near.mp hx).2⟩
      obtain rfl := Finset.mem_singleton.mp ht
      exact mem_near.mpr ⟨(mem_near.mp hy).1,sees h zy (mem_near.mp hy).2⟩
    have q := Finset.card_le_card incl; simp [Ne.symm xy] at q; omega
  have eq : near G v (out G S)={w} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (mem_near.mpr ⟨adj,wx⟩)) (by simpa using k.le)).symm
  have zw : z=w := Finset.mem_singleton.mp (eq ▸ mem_near.mpr ⟨az,mem_out.mpr ⟨zc,zs⟩⟩)
  exact mem_near.mpr ⟨zw ▸ zx,(mem_near.mp hx).2⟩

theorem no_matching_patch (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S U : Finset V) {v w : V} (vx : v∈out G S) (wx : w∈out G S) (adj : G.Adj v w)
    (kv : (near G v (out G S)).card=1) (kw : (near G w (out G S)).card=1)
    (us : U.card≤2) (uv : U⊆near G v (cubes G)) (uw : U⊆near G w (cubes G))
    (free : Disjoint U (seen G S)) (dv : G.degree v≤U.card+3) (dw : G.degree w≤U.card+3) : False := by
  classical
  have uc {u : V} (hu : u∈U) := (mem_near.mp (uv hu)).2
  have vn : v∉U := fun h => (mem_out.mp vx).1 (uc h)
  have wn : w∉U := fun h => (mem_out.mp wx).1 (uc h)
  let A := insert v (insert w U)
  have sz : A.card=U.card+2 := by simp [A,adj.ne,vn,wn,Finset.card_insert_of_notMem]
  have inner' {i o : V} (io : G.Adj i o) (oa : o∈A) (ou : o∉U) (incl : U⊆near G i (cubes G)) :
      U.card+1 ≤ (G.neighborFinset i ∩ A).card := by
    have s : insert o U⊆G.neighborFinset i ∩ A := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl|h
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr io,oa⟩
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_near.mp (incl h)).1,by simp [A,h]⟩
    have q := Finset.card_le_card s; rwa [Finset.card_insert_of_notMem ou] at q
  apply imm
  refine ⟨A,ImmuneShore2092.small_side G ⟨v,by simp [A]⟩ (by omega) ?_ ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · have l := inner' adj (by simp [A]) wn uv; omega
    rcases Finset.mem_insert.mp h with rfl|h
    · have l := inner' adj.symm (by simp [A]) vn uw; omega
    have d := mem_cubes.mp (uc h)
    have pos := Finset.card_pos.mpr (show (G.neighborFinset i ∩ A).Nonempty from
      ⟨v,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_near.mp (uv h)).1.symm,by simp [A]⟩⟩)
    omega
  · intro z zo
    by_cases typ : z∈S ∨ z∈cubes G
    · have no {u : V} (hu : u∈U) : ¬G.Adj z u := by
        intro a; rcases typ with zs|zc
        · exact Finset.disjoint_left.mp free hu (sees zs a (uc hu))
        · exact cube_independent G imm zc (uc hu) a
      have incl : G.neighborFinset z ∩ A⊆{v,w} := by
        intro x hx; obtain ⟨ne,xa⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_insert.mp xa with rfl|xx; simp
        rcases Finset.mem_insert.mp xx with rfl|xu; simp
        exact False.elim (no xu ((G.mem_neighborFinset _ _).mp ne))
      exact (Finset.card_le_card incl).trans (by simp [adj.ne])
    · have zx : z∈out G S := mem_out.mpr ⟨fun h => typ (Or.inr h),fun h => typ (Or.inl h)⟩
      have avoid {i o : V} (io : G.Adj i o) (ox : o∈out G S) (oa : o∈A) (one : (near G i (out G S)).card=1) : ¬G.Adj z i := by
        intro h
        have eq : near G i (out G S)={o} := (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr (mem_near.mpr ⟨io,ox⟩)) (by simpa using one.le)).symm
        have same : z=o := Finset.mem_singleton.mp (eq ▸ mem_near.mpr ⟨h.symm,zx⟩)
        exact zo (same.symm ▸ oa)
      have av := avoid adj wx (by simp [A]) kv
      have aw := avoid adj.symm vx (by simp [A]) kw
      have incl : G.neighborFinset z ∩ A⊆U := by
        intro x hx; obtain ⟨ne,xa⟩ := Finset.mem_inter.mp hx
        have a := (G.mem_neighborFinset _ _).mp ne
        rcases Finset.mem_insert.mp xa with rfl|xx; exact False.elim (av a)
        rcases Finset.mem_insert.mp xx with rfl|xx; exact False.elim (aw a)
        exact xx
      exact (Finset.card_le_card incl).trans us

def anchor (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  (near G v S).card=1 ∧ (near G v (out G S)).card=0 ∧
  (near G v (cubes G)).card=5 ∧ (near G v (seen G S)).card=0

set_option maxHeartbeats 1800000 in
theorem tied_account (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (dom : ∀ v∈out G S,(near G v S).Nonempty)
    (exists' : ¬blade G S)
    (tie : 48*(Fintype.card V-S.card)+22*inner G S+9*(inc G S (cubes G)-(seen G S).card) = 22*G.edgeFinset.card) :
    (∀ v∈out G S,floorCharge G S v=roomCharge G S v) ∧
    ((out G S).filter (regular G S)).card = ∑ v∈out G S \ ((out G S).filter (regular G S)),
      eligible (near G v (cubes G)).card (near G v (seen G S)).card := by
  classical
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
  have pt (v : V) (vx : v∈X) : floorCharge G S v ≤ roomCharge G S v := kernel_local G imm hn S sub vx (dom _ vx)
  have summed := Finset.sum_le_sum (s := X) pt
  let gap := (∑ v∈X,roomCharge G S v)-(∑ v∈X,floorCharge G S v)
  have loc : (∑ v∈X,floorCharge G S v)+gap=∑ v∈X,roomCharge G S v := by dsimp [gap]; omega
  unfold floorCharge roomCharge at loc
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
      42*inc G X W+(∑v∈X,if needs G S v then 2 else 0)+gap = 44*(∑v∈X,q v)+22*inc G X X at loc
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
  change 48*(Fintype.card V-S.card)+22*inner G S+9*(inc G S P-Z.card) = 22*G.edgeFinset.card at tie
  have g0 : gap=0 := by omega
  have eq : A.card=capB := by omega
  exact ⟨equal_terms X pt (by dsimp [gap] at g0; omega),eq⟩


def needyDeg (G : SimpleGraph V) (S : Finset V) (v : V) := (near G v ((out G S).filter (needs G S))).card
def thin (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  (near G v S).card=1 ∧ (near G v (out G S)).card=1 ∧
  (near G v (cubes G)).card=2 ∧ (near G v (seen G S)).card=1 ∧ needyDeg G S v=0
def linked (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  (near G v S).card=1 ∧ (near G v (out G S)).card=1 ∧
  (near G v (cubes G)).card=3 ∧ (near G v (seen G S)).card=0 ∧ needyDeg G S v=1

theorem seen_subset (G : SimpleGraph V) (S : Finset V) : seen G S⊆cubes G := by
  intro u hu; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu; exact (mem_near.mp hi).2

theorem tied_profiles (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) {v : V} (vx : v∈out G S) (dom : (near G v S).Nonempty)
    (eq : floorCharge G S v=roomCharge G S v) :
    regular G S v ∨ needs G S v ∨ anchor G S v ∨ thin G S v ∨ linked G S v := by
  classical
  by_cases rg : regular G S v; exact Or.inl rg
  right
  by_cases nd : needs G S v; exact Or.inl nd
  right
  let W := (out G S).filter (needs G S)
  have wx : W⊆out G S := Finset.filter_subset _ _
  have ak : (near G v W).card ≤ (near G v (out G S)).card := Finset.card_le_card (Finset.inter_subset_inter_left wx)
  have bl : (near G v (seen G S)).card≤(near G v (cubes G)).card := Finset.card_le_card (Finset.inter_subset_inter_left (seen_subset G S))
  have dg := degree_split G S sub v
  have four : 4≤G.degree v := by
    have min := two_immune_min_degree_ge_three G imm (by omega) v
    have hi := (mem_out.mp vx).1; simp only [mem_cubes] at hi; omega
  have pair (z : 0<(near G v W).card) : 2+(near G v (seen G S)).card≤(near G v (cubes G)).card := by
    obtain ⟨w,wh⟩ := Finset.card_pos.mp z
    obtain ⟨adj,ww⟩ := mem_near.mp wh
    have n := (Finset.mem_filter.mp ww).2
    let U := near G w (cubes G)
    have sep : Disjoint U (near G v (seen G S)) := by
      apply Finset.disjoint_left.mpr; intro x xu xs
      have po := Finset.card_pos.mpr (show (near G w (seen G S)).Nonempty from ⟨x,mem_near.mpr ⟨(mem_near.mp xu).1,(mem_near.mp xs).2⟩⟩)
      have zero := n.2.2.2; omega
    have ul : U ⊆ near G v (cubes G) := fun x hx => mem_near.mpr ⟨same_leaf_pair G imm hn S sub n adj.symm vx x hx,(mem_near.mp hx).2⟩
    have ub := Finset.card_le_card (show U ∪ near G v (seen G S)⊆near G v (cubes G) from Finset.union_subset ul (Finset.inter_subset_inter_left (seen_subset G S)))
    rw [Finset.card_union_of_disjoint sep] at ub
    change (near G w (cubes G)).card+_≤_ at ub
    rwa [n.2.2.1] at ub
  simp only [floorCharge,roomCharge,allot,if_neg rg,if_neg nd,add_zero] at eq
  have prof := local_equality_cases _ _ _ _ _ (Finset.card_pos.mpr dom) (by omega) bl ak pair
    (fun j k l => by have h := Finset.card_le_card (unique_three G imm hn S sub j k l); omega)
    (fun j k l b => nd ⟨j,k,l,b⟩) rg eq
  rcases prof with ⟨j,k,l,b,_⟩|b|c
  · exact Or.inl ⟨j,k,l,b⟩
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr c)

theorem matching_outside (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ)
    (types : ∀ v∈out G S,regular G S v ∨ needs G S v ∨ anchor G S v ∨ thin G S v ∨ linked G S v) :
    ∀ v∈out G S, regular G S v ∨ anchor G S v := by
  classical
  let X := out G S
  let W := X.filter (needs G S)
  have noL (w : V) (wx : w∈X) (h : linked G S w) : False := by
    obtain ⟨jw,kw,lw,bw,one⟩ := h
    obtain ⟨v,vm⟩ := Finset.card_pos.mp (show 0<(near G w W).card from by change 0<needyDeg G S w; omega)
    obtain ⟨wa,vw⟩ := mem_near.mp vm
    obtain ⟨vx,n⟩ := Finset.mem_filter.mp vw
    let U := near G v (cubes G)
    have dv := degree_split G S sub v; have dw := degree_split G S sub w
    obtain ⟨j,k,l,b⟩ := n
    have sep : Disjoint U (seen G S) := by
      apply Finset.disjoint_left.mpr; intro u hu us
      have pos := Finset.card_pos.mpr (show (near G v (seen G S)).Nonempty from ⟨u,mem_near.mpr ⟨(mem_near.mp hu).1,us⟩⟩); omega
    have u2 : U.card=2 := l
    exact no_matching_patch G imm hn S U vx wx wa.symm k kw u2.le (Finset.Subset.refl _)
      (two_shared G imm hn S sub wa.symm wx j k l (by omega)) sep (by omega) (by omega)
  have noN (v : V) (vx : v∈X) (n : needs G S v) : False := by
    obtain ⟨w,wm⟩ := Finset.card_pos.mp (show 0<(near G v X).card from by change 0<(near G v (out G S)).card; have := n.2.1; omega)
    obtain ⟨adj,wx⟩ := mem_near.mp wm
    have wn := Finset.card_pos.mpr (show (near G w W).Nonempty from ⟨v,mem_near.mpr ⟨adj.symm,Finset.mem_filter.mpr ⟨vx,n⟩⟩⟩)
    have wp := Finset.card_pos.mpr (show (near G w (out G S)).Nonempty from ⟨v,mem_near.mpr ⟨adj.symm,vx⟩⟩)
    change 0<needyDeg G S w at wn
    rcases types w wx with rg|nd|an|th|li
    · have := rg.2.1; omega
    · exact not_adj_needs G imm hn S sub vx wx n nd adj
    · have := an.2.1; omega
    · have := th.2.2.2.2; omega
    · exact noL w wx li
  have noT (v : V) (vx : v∈X) (t : thin G S v) : False := by
    obtain ⟨j,k,l,b,a⟩ := t
    obtain ⟨w,wm⟩ := Finset.card_pos.mp (show 0<(near G v (out G S)).card by omega)
    obtain ⟨adj,wx⟩ := mem_near.mp wm
    have wp := Finset.card_pos.mpr (show (near G w (out G S)).Nonempty from ⟨v,mem_near.mpr ⟨adj.symm,vx⟩⟩)
    have wt : thin G S w := by
      rcases types w wx with rg|nd|an|th|li
      · have := rg.2.1; omega
      · exact False.elim (noN w wx nd)
      · have := an.2.1; omega
      · exact th
      · exact False.elim (noL w wx li)
    obtain ⟨jw,kw,lw,_,_⟩ := wt
    let U := near G v (cubes G) \ near G v (seen G S)
    have un (u : V) (hu : u∈U) : u∉seen G S := by
      obtain ⟨p,n⟩ := Finset.mem_sdiff.mp hu
      exact fun s => n (mem_near.mpr ⟨(mem_near.mp p).1,s⟩)
    have le : near G v (seen G S)⊆near G v (cubes G) := Finset.inter_subset_inter_left (seen_subset G S)
    have sz := Finset.card_sdiff_add_card_eq_card le
    change U.card+_=_ at sz
    have dv := degree_split G S sub v; have dw := degree_split G S sub w
    exact no_matching_patch G imm hn S U vx wx adj k kw (by omega) Finset.sdiff_subset
      (Finset.Subset.trans Finset.sdiff_subset (two_shared G imm hn S sub adj wx j k l b.le))
      (Finset.disjoint_left.mpr (fun i hi => un i hi)) (by omega) (by omega)
  intro v vx
  rcases types v vx with rg|nd|an|th|li
  · exact Or.inl rg
  · exact False.elim (noN v vx nd)
  · exact Or.inr an
  · exact False.elim (noT v vx th)
  · exact False.elim (noL v vx li)

def patch (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  ∃ p∈S, ∃ C U : Finset V, v∈C ∧ C⊆out G S ∧ U⊆cubes G ∧
    (∀ i∈C, near G i S={p} ∧ near G i (cubes G)⊆U) ∧
    (U.filter (fun u => ¬G.neighborFinset u⊆C)).card≤2

theorem patch_from_three (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (S C : Finset V)
    (sub : S⊆(cubes G)ᶜ) {w : V} (wc : w∈C) (cx : C⊆out G S) (sz : C.card=3)
    (ac : anchor G S w) (rg : ∀ i ∈ C.erase w,regular G S i)
    (incl : ∀ i∈C,near G i (cubes G)⊆near G w (cubes G)) : ∀ i∈C,patch G S i := by
  classical
  let U := near G w (cubes G)
  have us : U.card=5 := ac.2.2.1
  have uc : U⊆cubes G := Finset.inter_subset_right
  have profile (i : V) (ic : i∈C) : (near G i S).card=1 ∧ (near G i (out G S)).card=0 := by
    by_cases e : i=w
    · exact e.symm ▸ ⟨ac.1,ac.2.1⟩
    · have r := rg i (Finset.mem_erase.mpr ⟨e,ic⟩); exact ⟨r.1,r.2.1⟩
  have eq (i : V) (ic : i∈C) : near G i U=near G i (cubes G) := by
    ext u; simp only [mem_near]; exact ⟨fun h => ⟨h.1,uc h.2⟩,fun h => ⟨h.1,incl i ic (mem_near.mpr h)⟩⟩
  have count : inc G C U=13 := by
    have e := Finset.sum_erase_add C (fun i => (near G i U).card) wc
    have rr : (∑i∈C.erase w,(near G i U).card)=8 := by
      rw [Finset.sum_congr rfl (g := fun _ => 4) (fun i ih => by rw [eq i (Finset.mem_of_mem_erase ih),(rg i ih).2.2.1])]
      have t := Finset.card_erase_add_one wc; simp; omega
    rw [rr,eq w wc,ac.2.2.1] at e
    unfold inc; omega
  have extCount : inc G Cᶜ U=2 := by
    have h := inc_right G U (Finset.subset_univ C)
    have all : inc G U Finset.univ=U.card*3 := by
      unfold inc
      rw [Finset.sum_congr rfl (g := fun _ => 3) (fun i hi => by
        simp only [near,Finset.inter_univ,G.card_neighborFinset_eq_degree,mem_cubes.mp (uc hi)])]; simp
    have co : (Finset.univ : Finset V) \ C=Cᶜ := by ext i; simp
    rw [co,flip G U Cᶜ,flip G U C,count,all,us] at h; omega
  have free (u : V) (uu : u∈U) (p : V) (ps : p∈S) : ¬G.Adj p u := by
    intro a
    have po := Finset.card_pos.mpr (show (near G w (seen G S)).Nonempty from
      ⟨u,mem_near.mpr ⟨(mem_near.mp uu).1,sees ps a (uc uu)⟩⟩)
    have z := ac.2.2.2; omega
  have avoid (z : V) (za : z∉C∪U) (zs : z∉S) (i : V) (ic : i∈C) : ¬G.Adj z i := by
    intro a; by_cases zc : z∈cubes G
    · exact za (Finset.mem_union_right _ (incl i ic (mem_near.mpr ⟨a.symm,zc⟩)))
    · have po := Finset.card_pos.mpr (show (near G i (out G S)).Nonempty from ⟨z,mem_near.mpr ⟨a.symm,mem_out.mpr ⟨zc,zs⟩⟩⟩)
      have z := (profile i ic).2; omega
  have parent : ∃ p∈S,C⊆G.neighborFinset p := by
    by_contra! no
    let A := C∪U
    obtain ⟨p,ph⟩ := Finset.card_pos.mp (show 0<(near G w S).card by have := ac.1; omega)
    have ps := (mem_near.mp ph).2
    have off : p∉A := fun h => (Finset.mem_union.mp h).elim (fun pc => (mem_out.mp (cx pc)).2 ps)
      (fun pu => (Finset.mem_compl.mp (sub ps)) (uc pu))
    have proper : A.card<Fintype.card V := by
      have q := Finset.card_pos.mpr (show Aᶜ.Nonempty from ⟨p,Finset.mem_compl.mpr off⟩); have r := Finset.card_add_card_compl A; omega
    apply imm
    refine ⟨A,ImmuneShore2092.small_side G ⟨w,Finset.mem_union_left _ wc⟩ proper ?_ ?_⟩
    · intro i ia; rcases Finset.mem_union.mp ia with ic|iu
      · obtain ⟨j,k⟩ := profile i ic; have d := degree_split G S sub i
        have low := Finset.card_le_card (show near G i (cubes G)⊆G.neighborFinset i ∩ A from fun u uh =>
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_near.mp uh).1,Finset.mem_union_right _ (incl i ic uh)⟩)
        omega
      · have po := Finset.card_pos.mpr (show (G.neighborFinset i ∩ A).Nonempty from
          ⟨w,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_near.mp iu).1.symm,Finset.mem_union_left _ wc⟩⟩)
        have d := mem_cubes.mp (uc iu); omega
    · intro z zo; by_cases zs : z∈S
      · have less : G.neighborFinset z ∩ A ⊂ C := by
          apply Finset.ssubset_iff_subset_ne.mpr
          constructor
          · intro i hi; obtain ⟨adj,ia⟩ := Finset.mem_inter.mp hi
            exact (Finset.mem_union.mp ia).resolve_right (fun iu => free i iu z zs ((G.mem_neighborFinset _ _).mp adj))
          · intro eq
            exact no z zs (fun t tc => (Finset.mem_inter.mp (eq.symm ▸ tc)).1)
        have q := Finset.card_lt_card less; omega
      · have zc : z∈Cᶜ := Finset.mem_compl.mpr (fun h => zo (Finset.mem_union_left _ h))
        have ub := Finset.single_le_sum (s := Cᶜ) (f := fun i => (near G i U).card) (fun _ _ => Nat.zero_le _) zc
        change (near G z U).card ≤ inc G Cᶜ U at ub
        have lower : G.neighborFinset z ∩ A⊆near G z U := by
          intro t ht; obtain ⟨at',ta⟩ := Finset.mem_inter.mp ht; have a := (G.mem_neighborFinset _ _).mp at'
          exact mem_near.mpr ⟨a,(Finset.mem_union.mp ta).resolve_left (fun tc => avoid z zo zs t tc a)⟩
        exact (Finset.card_le_card lower).trans (by omega)
  obtain ⟨p,ps,cover⟩ := parent
  have bad : (U.filter (fun u => ¬G.neighborFinset u⊆C)).card≤2 := by
    have bound (i : V) (iu : i∈U) : (if ¬G.neighborFinset i⊆C then 1 else 0)≤(near G i Cᶜ).card := by
      by_cases h : ¬G.neighborFinset i⊆C
      · rw [if_pos h]
        obtain ⟨z,zn,zc⟩ := Finset.not_subset.mp h
        exact Finset.card_pos.mpr ⟨z,mem_near.mpr ⟨(G.mem_neighborFinset _ _).mp zn,Finset.mem_compl.mpr zc⟩⟩
      · rw [if_neg h]; omega
    have b := Finset.sum_le_sum (s := U) bound
    have ind : (∑ i∈U,if ¬G.neighborFinset i⊆C then 1 else 0)=(U.filter (fun u => ¬G.neighborFinset u⊆C)).card := by
      rw [← Finset.sum_filter]; simp
    rw [ind] at b
    change _ ≤ inc G U Cᶜ at b
    rw [flip,extCount] at b; exact b
  intro v vc
  refine ⟨p,ps,C,U,vc,cx,uc,?_,bad⟩
  intro i ic
  have nt := mem_near.mpr ⟨((G.mem_neighborFinset _ _).mp (cover ic)).symm,ps⟩
  exact ⟨(Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr nt) (by simpa using (profile i ic).1.le)).symm,incl i ic⟩

theorem tied_patches (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (S : Finset V) (sub : S⊆(cubes G)ᶜ)
    (none : ¬blade G S) (rows : ∀ i∈out G S,regular G S i ∨ anchor G S i)
    (sat : ((out G S).filter (regular G S)).card=∑i∈out G S \ ((out G S).filter (regular G S)),eligible (near G i (cubes G)).card (near G i (seen G S)).card) :
    ∀ v∈out G S,patch G S v := by
  classical
  let X := out G S; let A := X.filter (regular G S); let B := X \ A
  have rg {i : V} (h : i∈A) := (Finset.mem_filter.mp h).2
  have ax : A⊆X := Finset.filter_subset _ _
  have bn {i : V} (h : i∈B) : anchor G S i := (rows i (Finset.mem_sdiff.mp h).1).resolve_left
    (fun r => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1,r⟩))
  have get (i : V) (hi : i∈A) : ∃ w∈B, near G i (cubes G)⊆near G w (cubes G) := by
    rcases regular_alternative G imm S sub (ax hi) (rg hi) with ⟨w,wx,bad,sw⟩|⟨C,p,ps,_,cx,cs,rows',leaf⟩
    · exact ⟨w,Finset.mem_sdiff.mpr ⟨wx,fun wa => bad (rg wa)⟩,sw⟩
    · exact False.elim (none ⟨C,near G i (cubes G),p,ps,cx,Finset.inter_subset_right,cs,(rg hi).2.2.1,rows',leaf⟩)
  let owner (i : V) := if hi : i∈A then (get i hi).choose else i
  let D (w : V) := A.filter (fun i => owner i=w)
  have assigned {i : V} (hi : i∈A) : owner i∈B ∧ near G i (cubes G)⊆near G (owner i) (cubes G) := by
    simpa only [owner,dif_pos hi] using (get i hi).choose_spec
  have cap (w : V) (wb : w∈B) : (D w).card≤2 := by
    let U := near G w (cubes G)
    have us : U.card=5 := (bn wb).2.2.1
    have wd : w∉D w := fun h => (Finset.mem_sdiff.mp wb).2 (Finset.mem_filter.mp h).1
    have cnt (u : V) (uu : u∈U) : (near G u (D w)).card≤2 := by
      have incl : insert w (near G u (D w))⊆G.neighborFinset u := Finset.insert_subset
        ((G.mem_neighborFinset _ _).mpr (mem_near.mp uu).1.symm) Finset.inter_subset_left
      have c := Finset.card_le_card incl
      rw [Finset.card_insert_of_notMem (fun h => wd (mem_near.mp h).2),G.card_neighborFinset_eq_degree,mem_cubes.mp (mem_near.mp uu).2] at c
      omega
    have q := Finset.sum_le_sum (s := U) cnt
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at q
    change inc G U (D w)≤U.card*2 at q
    rw [flip] at q
    have e : inc G (D w) U=(D w).card*4 := by
      unfold inc; rw [Finset.sum_congr rfl (g := fun _ => 4)]; swap
      · intro i id; obtain ⟨ia,ow⟩ := Finset.mem_filter.mp id
        have inc' := (assigned ia).2; rw [ow] at inc'
        have eq : near G i U=near G i (cubes G) := by
          ext u; simp only [mem_near]; exact ⟨fun h => ⟨h.1,(mem_near.mp h.2).2⟩,fun h => ⟨h.1,inc' (mem_near.mpr h)⟩⟩
        rw [eq,(rg ia).2.2.1]
      · simp
    omega
  have all : A.card=∑ w∈B,(D w).card := Finset.card_eq_sum_card_fiberwise (fun i ia => (assigned ia).1)
  change A.card = ∑ i∈B,eligible (near G i (cubes G)).card (near G i (seen G S)).card at sat
  rw [Finset.sum_congr rfl (g := fun _ => 2) (fun i hi => by simp [eligible,(bn hi).2.2.1,(bn hi).2.2.2])] at sat
  have tight := equal_terms B cap (all.symm.trans sat)
  have around (w : V) (wb : w∈B) : ∀ v∈insert w (D w),patch G S v := by
    have wd : w∉D w := fun h => (Finset.mem_sdiff.mp wb).2 (Finset.mem_filter.mp h).1
    apply patch_from_three G imm S (insert w (D w)) sub (w := w) (Finset.mem_insert_self _ _)
    · intro i hi; rcases Finset.mem_insert.mp hi with rfl|h; exact (Finset.mem_sdiff.mp wb).1; exact ax (Finset.mem_filter.mp h).1
    · rw [Finset.card_insert_of_notMem wd,tight w wb]
    · exact bn wb
    · intro i hi; rw [Finset.erase_insert wd] at hi; exact rg (Finset.mem_filter.mp hi).1
    · intro i hi; rcases Finset.mem_insert.mp hi with rfl|h; exact Finset.Subset.refl _
      obtain ⟨ia,ow⟩ := Finset.mem_filter.mp h
      exact ow ▸ (assigned ia).2
  intro v vx
  by_cases va : v∈A
  · exact around (owner v) (assigned va).1 v (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨va,rfl⟩))
  · exact around v (Finset.mem_sdiff.mpr ⟨vx,va⟩) v (Finset.mem_insert_self _ _)

def core (G : SimpleGraph V) (S : Finset V) := S ∪ (cubes G).filter (fun u => G.neighborFinset u⊆S)

theorem extend_core (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (S : Finset V) (sub : S⊆(cubes G)ᶜ)
    (rows : ∀ v∈out G S,regular G S v ∨ anchor G S v) (patches : ∀ v∈out G S,patch G S v)
    (R : Set V) (yes : ∃ i∈core G S,i∈R) (no : ∃ i∈core G S,i∉R)
    (cap : ∀ i∈core G S,((near G i (core G S)).filter (fun j => ¬(j∈R ↔ i∈R))).card≤2) : False := by
  classical
  let X := out G S; let K := core G S; let P := cubes G
  let redHigh := X.filter (fun v => ∃ p∈S,G.Adj v p ∧ p∈R)
  let col (v : V) : Prop := if v∈K then v∈R else if v∈X then v∈redHigh else (near G v redHigh).Nonempty
  have sk : S⊆K := Finset.subset_union_left
  have away {i : V} (ix : i∈X) : i∉K := fun h =>
    (Finset.mem_union.mp h).elim (mem_out.mp ix).2 (fun c => (mem_out.mp ix).1 (Finset.mem_filter.mp c).1)
  have full {u : V} (uk : u∉K) (ux : u∉X) : u∈cubes G := by
    by_contra c; exact ux (mem_out.mpr ⟨c,fun h => uk (sk h)⟩)
  have coreColor {i : V} (ik : i∈K) : col i ↔ i∈R := by simp [col,ik]
  have highColor {i : V} (ix : i∈X) : col i ↔ i∈redHigh := by simp [col,ix,away ix]
  have isRoot {p i : V} (ix : i∈X) (ps : p∈S) (only : near G i S={p}) : i∈redHigh ↔ p∈R := by
    constructor
    · intro h; obtain ⟨z,zs,az,zr⟩ := (Finset.mem_filter.mp h).2
      have zz : z=p := Finset.mem_singleton.mp (only ▸ mem_near.mpr ⟨az,zs⟩)
      exact zz ▸ zr
    · intro pr
      have e := mem_near.mp (show p∈near G i S from only.symm ▸ Finset.mem_singleton_self _)
      exact Finset.mem_filter.mpr ⟨ix,p,ps,e.1,pr⟩
  have allHigh {u : V} (uk : u∉K) (ux : u∉X) : G.neighborFinset u⊆X := by
    have cu := full uk ux
    obtain ⟨v,vn,vs⟩ : ∃ v∈G.neighborFinset u,v∉S := by
      apply Finset.not_subset.mp; intro h
      exact uk (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨cu,h⟩))
    have vx : v∈X := mem_out.mpr ⟨fun vc => cube_independent G imm cu vc ((G.mem_neighborFinset _ _).mp vn),vs⟩
    have zero : (near G v (seen G S)).card=0 := (rows v vx).elim (fun h => h.2.2.2) (fun h => h.2.2.2)
    intro w wh
    have adj := (G.mem_neighborFinset _ _).mp wh
    apply mem_out.mpr; refine ⟨fun wc => cube_independent G imm cu wc adj,?_⟩
    intro ws
    have po := Finset.card_pos.mpr (show (near G v (seen G S)).Nonempty from
      ⟨u,mem_near.mpr ⟨((G.mem_neighborFinset _ _).mp vn).symm,sees ws adj.symm cu⟩⟩); omega
  have nearCore {p t : V} (pk : p∈K) (tk : t∉K) (pt : G.Adj p t) : col p ↔ col t := by
    by_cases tx : t∈X
    · have ps : p∈S := by
        rcases Finset.mem_union.mp pk with s|c; exact s
        exact False.elim ((mem_out.mp tx).2 ((Finset.mem_filter.mp c).2 ((G.mem_neighborFinset _ _).mpr pt)))
      obtain ⟨z,zs,C,U,tc,cx,uc,all,_⟩ := patches t tx
      have one := (all t tc).1
      have pz : p=z := Finset.mem_singleton.mp (one ▸ mem_near.mpr ⟨pt.symm,ps⟩)
      subst z
      exact (coreColor pk).trans ((highColor tx).trans (isRoot tx ps one)).symm
    · exact False.elim (away (allHigh tk tx ((G.mem_neighborFinset _ _).mpr pt.symm)) pk)
  have bound (v : V) : ((G.neighborFinset v).filter (fun i => ¬(col i ↔ col v))).card≤2 := by
    by_cases vk : v∈K
    · apply (Finset.card_le_card ?_).trans (cap v vk)
      intro i hi; obtain ⟨a,opp⟩ := Finset.mem_filter.mp hi; have adj := (G.mem_neighborFinset _ _).mp a
      by_cases ik : i∈K
      · exact Finset.mem_filter.mpr ⟨mem_near.mpr ⟨adj,ik⟩,fun align => opp ((coreColor ik).trans (align.trans (coreColor vk).symm))⟩
      · exact False.elim (opp (nearCore vk ik adj).symm)
    by_cases vx : v∈X
    · obtain ⟨p,ps,C,U,vc,cx,uc,info,bc⟩ := patches v vx
      have cell {z : V} (zc : z∈C) : col z ↔ p∈R := (highColor (cx zc)).trans (isRoot (cx zc) ps (info z zc).1)
      apply (Finset.card_le_card ?_).trans bc
      intro i h; obtain ⟨nn,opp⟩ := Finset.mem_filter.mp h; have adj := (G.mem_neighborFinset _ _).mp nn
      have ik : i∉K := fun hi => opp (nearCore hi vk adj.symm)
      have ix : i∉X := by
        intro xx
        have po := Finset.card_pos.mpr (show (near G v (out G S)).Nonempty from ⟨i,mem_near.mpr ⟨adj,xx⟩⟩)
        have zero : (near G v (out G S)).card=0 := (rows v vx).elim (fun r => r.2.1) (fun r => r.2.1)
        omega
      have iu := (info v vc).2 (mem_near.mpr ⟨adj,full ik ix⟩)
      refine Finset.mem_filter.mpr ⟨iu,?_⟩
      intro inside
      have leafColor : col i ↔ p∈R := by
        change (if i∈K then i∈R else if i∈X then i∈redHigh else (near G i redHigh).Nonempty) ↔ _
        rw [if_neg ik,if_neg ix]
        constructor
        · rintro ⟨z,zn⟩; obtain ⟨az,red⟩ := mem_near.mp zn
          have zc := inside ((G.mem_neighborFinset _ _).mpr az)
          exact (isRoot (cx zc) ps (info z zc).1).mp red
        · intro pr; exact ⟨v,mem_near.mpr ⟨adj.symm,(isRoot vx ps (info v vc).1).mpr pr⟩⟩
      exact opp (leafColor.trans (cell vc).symm)
    · have cu := full vk vx
      have size := (G.card_neighborFinset_eq_degree v).trans (mem_cubes.mp cu)
      obtain ⟨u,un⟩ := Finset.card_pos.mp (show 0<(G.neighborFinset v).card by omega)
      have match' : ∃ z∈G.neighborFinset v, col z ↔ col v := by
        by_cases h : (near G v redHigh).Nonempty
        · obtain ⟨z,zz⟩ := h
          have cx := (mem_near.mp zz).2; have zx := (Finset.mem_filter.mp cx).1
          have red := (highColor zx).mpr cx
          exact ⟨z,(G.mem_neighborFinset _ _).mpr (mem_near.mp zz).1,iff_of_true red (by simpa only [col,if_neg vk,if_neg vx] using (show (near G v redHigh).Nonempty from ⟨z,zz⟩))⟩
        · have ux := allHigh vk vx un
          have off : u∉redHigh := fun r => h ⟨u,mem_near.mpr ⟨(G.mem_neighborFinset _ _).mp un,r⟩⟩
          have cu' : ¬col u := fun r => off ((highColor ux).mp r)
          exact ⟨u,un,iff_of_false cu' (by simpa only [col,if_neg vk,if_neg vx] using h)⟩
      obtain ⟨z,zn,agree⟩ := match'
      let D := (G.neighborFinset v).filter (fun i => ¬(col i ↔ col v))
      have strict : D ⊂ G.neighborFinset v := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun eq =>
        (Finset.mem_filter.mp (eq.symm ▸ zn : z∈D)).2 agree⟩
      have less := Finset.card_lt_card strict; change D.card≤2; omega
  let T := Finset.univ.filter col
  have belongs (v : V) : v∈T ↔ col v := by simp [T]
  apply imm
  obtain ⟨a,ak,ar⟩ := yes; obtain ⟨b,bk,br⟩ := no
  refine ⟨T,⟨a,(belongs a).mpr ((coreColor ak).mpr ar)⟩,⟨b,Finset.mem_compl.mpr (fun h => br ((coreColor bk).mp ((belongs b).mp h)))⟩,?_,?_⟩
  · intro v vt
    have m := (belongs v).mp vt
    have eq : (G.neighborFinset v \ T)=(G.neighborFinset v).filter (fun i => ¬(col i ↔ col v)) := by
      ext i; simp [T,m]
    rw [eq]; exact bound v
  · intro v vt
    have m : ¬col v := fun h => Finset.mem_compl.mp vt ((belongs v).mpr h)
    have eq : G.neighborFinset v ∩ T=(G.neighborFinset v).filter (fun i => ¬(col i ↔ col v)) := by
      ext i; simp [T,m]
    rw [eq]; exact bound v

theorem pair_strict (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (sz : S.card=2) (dom : ∀v∈out G S,(near G v S).Nonempty)
    (none : ¬blade G S) :
    48*(Fintype.card V-S.card)+22*inner G S+9*(inc G S (cubes G)-(seen G S).card) < 22*G.edgeFinset.card := by
  classical
  have gap := (stability_general G imm hn S sub dom).resolve_right none
  apply Nat.lt_of_le_of_ne gap; intro tie
  obtain ⟨per,total⟩ := tied_account G imm hn S sub dom none tie
  have rows := matching_outside G imm hn S sub (fun v vx => tied_profiles G imm hn S sub vx (dom v vx) (per v vx))
  have patches := tied_patches G imm S sub none rows total
  obtain ⟨a,aa⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  obtain ⟨b,bb⟩ := Finset.card_pos.mp (show 0<(S.erase a).card by have := Finset.card_erase_add_one aa; omega)
  obtain ⟨ba,bs⟩ := Finset.mem_erase.mp bb
  have eq : core G S=S := by
    apply Finset.union_eq_left.mpr; intro i hi
    obtain ⟨ic,incl⟩ := Finset.mem_filter.mp hi
    have c := Finset.card_le_card incl; rw [G.card_neighborFinset_eq_degree,mem_cubes.mp ic] at c; omega
  apply extend_core G imm S sub rows patches ({a} : Set V)
  · exact ⟨a,eq.symm ▸ aa,rfl⟩
  · exact ⟨b,eq.symm ▸ bs,ba⟩
  · intro i ik
    have sub' : ImmuneMixed2092.opp (near G i (core G S)) ({a}:Set V) i ⊆ core G S := by
      intro v h; exact (mem_near.mp ((ImmuneMixed2092.mem_opp _ _ _ _).mp h).1).2
    exact (Finset.card_le_card sub').trans (by rw [eq,sz])

theorem pair_orders (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 15≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (sz : S.card=2) (dom : ∀v∈out G S,(near G v S).Nonempty)
    (edge : 0 < inner G S) (under : 7*G.edgeFinset.card<15*(Fintype.card V-1)) :
    Fintype.card V∈({16,17,18,23} : Finset ℕ) ∨ blade G S := by
  classical
  by_cases b : blade G S; exact Or.inr b
  left
  have gap := pair_strict G imm (by omega) S sub sz dom b
  let n := Fintype.card V
  change n∈({16,17,18,23} : Finset ℕ)
  change 15≤n at hn
  change 7*G.edgeFinset.card<15*(n-1) at under
  change 48*(n-S.card)+22*inner G S+_ < _ at gap
  have hi : n≤24 := (pair_arithmetic n G.edgeFinset.card (inner G S) (by omega) (by omega) under).2 edge
  simp only [Finset.mem_insert,Finset.mem_singleton]
  interval_cases n <;> omega

end Domination2092
end

attribute [-instance] SimpleGraph.instDecidableRelAdjBetweenOfDecidablePredMemSet in
open scoped Classical in
theorem reduced_two_immune_sparse_graph_with_adjacent_dominating_pair_has_four_possible_large_orders {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (hn : 15≤Fintype.card V) (S : Finset V)
    (high : ∀ v∈S, G.degree v≠3)
    (dom : ∀ v, G.degree v≠3 → v∉S → ∃ w∈S, G.Adj v w) (sz : S.card=2)
    (edge : 0<(G.between (S : Set V) (S : Set V)).edgeFinset.card)
    (under : 7*G.edgeFinset.card<15*(Fintype.card V-1)) :
    Fintype.card V∈({16,17,18,23} : Finset ℕ) ∨
    ∃ (C U : Finset V) (p : V), p∈S ∧ (∀ i∈C,i∉S ∧ G.degree i≠3) ∧ (∀ i∈U,G.degree i=3) ∧
      C.card=3 ∧ U.card=4 ∧ (∀ i∈C,G.neighborFinset i=insert p U) ∧ (∀ i∈U,G.neighborFinset i=C) := by
  classical
  have sub : S⊆(Domination2092.cubes G)ᶜ := fun v hv =>
    Finset.mem_compl.mpr (fun c => high v hv (Domination2092.mem_cubes.mp c))
  have reach (v : V) (vx : v∈Domination2092.out G S) : (Domination2092.near G v S).Nonempty := by
    obtain ⟨vc,vs⟩ := Domination2092.mem_out.mp vx
    obtain ⟨w,ws,adj⟩ := dom v (fun z => vc (Domination2092.mem_cubes.mpr z)) vs
    exact ⟨w,Domination2092.mem_near.mpr ⟨adj,ws⟩⟩
  rcases Domination2092.pair_orders G imm hn S sub sz reach edge under with ord|⟨C,U,p,ps,cx,us,cs,ls,rows,leaf⟩
  · exact Or.inl ord
  right
  refine ⟨C,U,p,ps,?_,fun i hi => Domination2092.mem_cubes.mp (us hi),cs,ls,rows,leaf⟩
  intro i hi
  obtain ⟨ic,is'⟩ := Domination2092.mem_out.mp (cx hi)
  exact ⟨is',fun h => ic (Domination2092.mem_cubes.mpr h)⟩
