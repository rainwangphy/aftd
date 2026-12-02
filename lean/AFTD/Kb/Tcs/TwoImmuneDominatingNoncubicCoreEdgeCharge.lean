import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.TwoImmuneEdgeHighDegreeEndpoint
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.G

/-!
# two_immune_dominating_noncubic_core_edge_charge

Topic: graphs   Node: 93eff15d351d

Provenance: original. Related work: Original partial result toward OP-2092, Question 1 of arXiv:2611.26556. Related work on bounded-degree cuts: doi:10.4230/LIPIcs.IPEC.2019.19.

In a finite simple 2-immune graph of order at least five, let H be the noncubic vertices and S a subset of H adjacent to every vertex of H outside S. Write t for the number of cubic vertices, e(T) for the number of edges inside T, and r(S) for the total number of incidences from S to cubic vertices minus the number of distinct cubic vertices hit. Then 15|H∖S|+3r(S)+7e(S)+e(H∖S) ≤ 6t+7e(H).
-/

open Finset
open scoped Classical
noncomputable section
namespace Domination2092
variable {V : Type*} [Fintype V] [DecidableEq V]
def cubes (G : SimpleGraph V) := Finset.univ.filter (fun i => G.degree i=3)
def near (G : SimpleGraph V) (v : V) (S : Finset V) := G.neighborFinset v ∩ S
def seen (G : SimpleGraph V) (S : Finset V) := S.biUnion (fun i => near G i (cubes G))
def out (G : SimpleGraph V) (S : Finset V) := (cubes G)ᶜ \ S
def needs (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  (near G v S).card=1 ∧ (near G v (out G S)).card=1 ∧
  (near G v (cubes G)).card=2 ∧ (near G v (seen G S)).card=0

@[simp] theorem mem_near {G : SimpleGraph V} {S : Finset V} {v w : V} :
    w∈near G v S ↔ G.Adj v w ∧ w∈S := by simp [near]
@[simp] theorem mem_cubes {G : SimpleGraph V} {v : V} : v∈cubes G ↔ G.degree v=3 := by simp [cubes]
@[simp] theorem mem_out {G : SimpleGraph V} {S : Finset V} {v : V} :
    v∈out G S ↔ v∉cubes G ∧ v∉S := by simp [out]
theorem sees {G : SimpleGraph V} {S : Finset V} {v z : V} (zs : z∈S) (adj : G.Adj z v) (c : v∈cubes G) :
    v∈seen G S := Finset.mem_biUnion.mpr ⟨z,zs,mem_near.mpr ⟨adj,c⟩⟩

theorem cube_independent (G : SimpleGraph V) (imm : graph_is_d_immune G 2)
    {v w : V} (av : v∈cubes G) (aw : w∈cubes G) : ¬G.Adj v w := by
  intro a; have h := two_immune_edge_high_degree_endpoint G imm a
  have x := mem_cubes.mp av; have y := mem_cubes.mp aw; omega

theorem degree_split (G : SimpleGraph V) (S : Finset V) (sub : S⊆(cubes G)ᶜ) (v : V) :
    (near G v S).card+(near G v (out G S)).card+(near G v (cubes G)).card=G.degree v := by
  classical
  have dj : Disjoint (near G v S) (near G v (out G S)) := by
    apply Finset.disjoint_left.mpr
    exact fun _ h k => (mem_out.mp (mem_near.mp k).2).2 (mem_near.mp h).2
  have dk : Disjoint (near G v S ∪ near G v (out G S)) (near G v (cubes G)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hp
    have ip := (mem_near.mp hp).2
    rcases Finset.mem_union.mp hi with h|h
    · exact (Finset.mem_compl.mp (sub (mem_near.mp h).2)) ip
    · exact (mem_out.mp (mem_near.mp h).2).1 ip
  have eq : (near G v S ∪ near G v (out G S)) ∪ near G v (cubes G)=G.neighborFinset v := by
    ext i; simp only [Finset.mem_union,mem_near,mem_out,SimpleGraph.mem_neighborFinset]; tauto
  rw [← Finset.card_union_of_disjoint dj,← Finset.card_union_of_disjoint dk,eq,G.card_neighborFinset_eq_degree]

theorem third_witness (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    {v x y : V} (degree : G.degree v=4) (ax : G.Adj v x) (ay : G.Adj v y)
    (xy : x ≠ y) (cx : x∈cubes G) (cy : y∈cubes G) :
    ∃ z, G.Adj v z ∧ G.Adj z x ∧ G.Adj z y := by
  classical
  by_contra! none
  let A : Finset V := {v,x,y}
  have sz : A.card=3 := by simp [A,ax.ne,ay.ne,xy]
  apply imm; refine ⟨A,ImmuneShore2092.small_side G ⟨v,by simp [A]⟩ (by omega) ?_ ?_⟩
  · intro i hi
    have hi' : i=v ∨ i=x ∨ i=y := by simpa [A] using hi
    rcases hi' with rfl|rfl|rfl
    · have sub : ({x,y} : Finset V) ⊆ G.neighborFinset i ∩ A := by
        intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl <;> simp [A,ax,ay]
      have l := Finset.card_le_card sub; simp [xy] at l; omega
    · have l := Finset.card_pos.mpr (show (G.neighborFinset i ∩ A).Nonempty from ⟨v,by simp [A,ax.symm]⟩)
      have q := mem_cubes.mp cx; omega
    · have l := Finset.card_pos.mpr (show (G.neighborFinset i ∩ A).Nonempty from ⟨v,by simp [A,ay.symm]⟩)
      have q := mem_cubes.mp cy; omega
  · intro z _
    have strict : G.neighborFinset z ∩ A ⊂ A := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,?_⟩
      intro eq
      have av (j : V) (hj : j ∈ A) : G.Adj z j := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (eq.symm ▸ hj : j ∈ G.neighborFinset z ∩ A)).1
      exact none z (av v (by simp [A])).symm (av x (by simp [A])) (av y (by simp [A]))
    have l := Finset.card_lt_card strict; omega

theorem local_charge (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) {v : V} (vx : v∈out G S) (dom : (near G v S).Nonempty) :
    15 ≤ 7*(near G v S).card+3*(near G v (out G S)).card+
      2*(near G v (cubes G)).card+(near G v (seen G S)).card+(if needs G S v then 1 else 0) := by
  classical
  have split := degree_split G S sub v
  have lo := two_immune_min_degree_ge_three G imm (by omega) v
  have high := (mem_out.mp vx).1
  have dg : 4 ≤ G.degree v := by simp only [mem_cubes] at high; omega
  have pos := Finset.card_pos.mpr dom
  by_cases special : (near G v S).card=1 ∧ (near G v (out G S)).card=0 ∧ (near G v (cubes G)).card=3
  · obtain ⟨one,zero,three⟩ := special
    have four : G.degree v=4 := by omega
    have except : near G v (cubes G) ⊆ near G v (seen G S) := by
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
    have q := Finset.card_le_card except; omega
  · by_cases need : needs G S v
    · obtain ⟨j,k,l,b⟩ := need
      simp only [j,k,l,b,needs,if_true,true_and]; omega
    · simp only [if_neg need]
      unfold needs at need
      omega

theorem same_leaf_pair (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) {v w : V} (need : needs G S v)
    (aw : G.Adj v w) (wx : w∈out G S) :
    ∀ x∈near G v (cubes G), G.Adj w x := by
  classical
  obtain ⟨one,k,two,zero⟩ := need
  have four : G.degree v=4 := by have h := degree_split G S sub v; omega
  intro x hx
  have nx : near G v (cubes G) ≠ {x} := fun h => by rw [h] at two; simp at two
  obtain ⟨y,hy,xy⟩ : ∃ y ∈ near G v (cubes G), y ≠ x := by
    by_contra! no
    exact nx (Finset.Subset.antisymm (fun y hy => Finset.mem_singleton.mpr (no y hy))
      (Finset.singleton_subset_iff.mpr hx))
  obtain ⟨z,az,zx,_⟩ := third_witness G imm hn four (mem_near.mp hx).1 (mem_near.mp hy).1 xy.symm (mem_near.mp hx).2 (mem_near.mp hy).2
  have zc : z∉cubes G := fun h => cube_independent G imm h (mem_near.mp hx).2 zx
  have zs : z∉S := by
    intro zs
    have pos := Finset.card_pos.mpr (show (near G v (seen G S)).Nonempty from
      ⟨x,mem_near.mpr ⟨(mem_near.mp hx).1,sees zs zx (mem_near.mp hx).2⟩⟩)
    omega
  have eq : near G v (out G S)={w} :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (mem_near.mpr ⟨aw,wx⟩)) (by simpa using k.le) |>.symm
  have zw : z=w := Finset.mem_singleton.mp (eq ▸ mem_near.mpr ⟨az,mem_out.mpr ⟨zc,zs⟩⟩)
  exact zw ▸ zx

theorem not_adj_needs (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) {v w : V} (vx : v∈out G S) (wx : w∈out G S)
    (vn : needs G S v) (wn : needs G S w) : ¬G.Adj v w := by
  classical
  intro adj
  let U := near G v (cubes G)
  have uw : U=near G w (cubes G) := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun x hx => mem_near.mpr ⟨same_leaf_pair G imm hn S sub vn adj wx x hx,(mem_near.mp hx).2⟩
    · change _ ≤ (near G v (cubes G)).card
      rw [vn.2.2.1,wn.2.2.1]
  have us : U.card=2 := vn.2.2.1
  have vu : v∉U := fun h => (mem_out.mp vx).1 (mem_near.mp h).2
  have wu : w∉U := fun h => (mem_out.mp wx).1 (mem_near.mp h).2
  let A := insert v (insert w U)
  have asz : A.card=4 := by simp [A,adj.ne,vu,wu,us]
  have inside (a : V) (ar : a=v ∨ a=w) : G.degree a ≤ (G.neighborFinset a ∩ A).card+2 := by
    have d : G.degree a=4 := by
      have t := degree_split G S sub a
      have h : needs G S a := ar.elim (fun q => q.symm ▸ vn) (fun q => q.symm ▸ wn)
      obtain ⟨j,k,l,b⟩ := h; omega
    have covered : U ⊆ G.neighborFinset a ∩ A := by
      intro x hx
      refine Finset.mem_inter.mpr ⟨?_,by simp [A,hx]⟩
      rcases ar with rfl|rfl
      · exact (G.mem_neighborFinset _ _).mpr (mem_near.mp hx).1
      · exact (G.mem_neighborFinset _ _).mpr (mem_near.mp (uw ▸ hx)).1
    have h := Finset.card_le_card covered; omega
  apply imm
  refine ⟨A,ImmuneShore2092.small_side G ⟨v,Finset.mem_insert_self _ _⟩ (by omega) ?_ ?_⟩
  · intro a ah
    rcases Finset.mem_insert.mp ah with rfl|au
    · exact inside _ (Or.inl rfl)
    rcases Finset.mem_insert.mp au with rfl|au
    · exact inside _ (Or.inr rfl)
    have d := mem_cubes.mp (mem_near.mp au).2
    have h := Finset.card_pos.mpr (show (G.neighborFinset a ∩ A).Nonempty from
      ⟨v,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_near.mp au).1.symm,Finset.mem_insert_self _ _⟩⟩)
    omega
  · intro z zo
    have zv : z≠v := fun e => zo (e.symm ▸ Finset.mem_insert_self _ _)
    have zw : z≠w := fun e => zo (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    by_cases zs : z∈S
    · have no (x : V) (xu : x∈U) : ¬G.Adj z x := by
        intro a; have se := sees zs a (mem_near.mp xu).2
        have h := Finset.card_pos.mpr (show (near G v (seen G S)).Nonempty from ⟨x,mem_near.mpr ⟨(mem_near.mp xu).1,se⟩⟩)
        have b := vn.2.2.2; omega
      have incl : G.neighborFinset z ∩ A ⊆ {v,w} := by
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with rfl|h
        · simp
        rcases Finset.mem_insert.mp h with rfl|h
        · simp
        exact False.elim (no x h ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).1))
      exact (Finset.card_le_card incl).trans (by simp [adj.ne])
    · by_cases zc : z∈cubes G
      · have incl : G.neighborFinset z ∩ A ⊆ {v,w} := by
          intro x hx
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with rfl|h
          · simp
          rcases Finset.mem_insert.mp h with rfl|h
          · simp
          exact False.elim (cube_independent G imm zc (mem_near.mp h).2 ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).1))
        exact (Finset.card_le_card incl).trans (by simp [adj.ne])
      · have zx := mem_out.mpr ⟨zc,zs⟩
        have avoid (i j : V) (n : needs G S i) (b : G.Adj i j) (jx : j∈out G S) (ne : z≠j) : ¬G.Adj z i := by
          intro zz
          have pair : ({z,j} : Finset V) ⊆ near G i (out G S) := by
            intro t ht; simp only [Finset.mem_insert,Finset.mem_singleton] at ht
            rcases ht with rfl|rfl; exact mem_near.mpr ⟨zz.symm,zx⟩; exact mem_near.mpr ⟨b,jx⟩
          have h := Finset.card_le_card pair; simp [ne,n.2.1] at h
        have va := avoid v w vn adj wx zw; have wa := avoid w v wn adj.symm vx zv
        have incl : G.neighborFinset z ∩ A ⊆ U := by
          intro t ht
          have adjt := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ht).1
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp ht).2 with rfl|h
          · exact False.elim (va adjt)
          rcases Finset.mem_insert.mp h with rfl|h
          · exact False.elim (wa adjt)
          exact h
        exact (Finset.card_le_card incl).trans us.le

def inc (G : SimpleGraph V) (A B : Finset V) := ∑ i ∈ A,(near G i B).card
attribute [-instance] SimpleGraph.instDecidableRelAdjBetweenOfDecidablePredMemSet in
def inner (G : SimpleGraph V) (A : Finset V) := (G.between (A : Set V) (A : Set V)).edgeFinset.card
theorem flip (G : SimpleGraph V) (A B : Finset V) : inc G A B=inc G B A := by
  classical
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := A) (t := B)
  have ab (i : V) : near G i B=B.bipartiteAbove G.Adj i := by ext j; simp [and_comm]
  have ba (i : V) : near G i A=A.bipartiteBelow G.Adj i := by ext j; simp [and_comm,G.adj_comm]
  unfold inc; simp only [ab,ba]; exact h

theorem inc_left (G : SimpleGraph V) {A B : Finset V} (s : A⊆B) (D : Finset V) :
    inc G (B \ A) D + inc G A D=inc G B D := Finset.sum_sdiff s
theorem inc_right (G : SimpleGraph V) (D : Finset V) {A B : Finset V} (s : A⊆B) :
    inc G D (B \ A) + inc G D A=inc G D B := by
  rw [flip G D (B \ A),flip G D A,flip G D B,inc_left G s]
theorem inc_mono (G : SimpleGraph V) (A : Finset V) {B C : Finset V} (h : B⊆C) :
    inc G A B ≤ inc G A C := by
  apply Finset.sum_le_sum
  intro i _
  exact Finset.card_le_card (Finset.inter_subset_inter_left h)

attribute [-instance] SimpleGraph.instDecidableRelAdjBetweenOfDecidablePredMemSet in
theorem twice_inner (G : SimpleGraph V) (A : Finset V) : inc G A A=2*inner G A := by
  classical
  let K := G.between (A : Set V) (A : Set V)
  have on (i : V) (ia : i∈A) : near G i A=K.neighborFinset i := by
    ext j
    simp only [mem_near,SimpleGraph.mem_neighborFinset]; change G.Adj i j ∧ j∈A ↔ G.Adj i j ∧ ((i∈A ∧ j∈A) ∨ (i∈A ∧ j∈A))
    tauto
  have no (i : V) (ia : i∉A) : K.degree i=0 := by
    rw [← K.card_neighborFinset_eq_degree,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro j h
    have e := (K.mem_neighborFinset _ _).mp h
    exact ia (e.2.elim And.left And.left)
  calc
    inc G A A = ∑ i ∈ A,K.degree i := Finset.sum_congr rfl (fun i hi => (congrArg Finset.card (on i hi)).trans (K.card_neighborFinset_eq_degree i))
    _ = ∑ i : V,K.degree i := Finset.sum_subset (Finset.subset_univ _) (fun i _ => no i)
    _ = 2*inner G A := K.sum_degrees_eq_twice_card_edges

theorem edge_split (G : SimpleGraph V) {A B : Finset V} (s : A⊆B) :
    inc G (B \ A) A + inner G (B \ A) + inner G A=inner G B := by
  have x := inc_left G s B
  have y := inc_right G (B \ A) s
  have z := inc_right G A s
  rw [flip G A (B \ A),twice_inner] at z
  rw [twice_inner] at x y
  omega

theorem needs_bound (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) :
    ((out G S).filter (needs G S)).card ≤ inner G (out G S) := by
  classical
  let X := out G S
  let W := X.filter (needs G S)
  have wx : W⊆X := Finset.filter_subset _ _
  have zero : inc G W W=0 := by
    apply Finset.sum_eq_zero
    intro i iw; rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro j jn
    have ji := mem_near.mp jn
    exact not_adj_needs G imm hn S sub (wx iw) (wx ji.2) (Finset.mem_filter.mp iw).2 (Finset.mem_filter.mp ji.2).2 ji.1
  have deg : inc G W X=W.card := by
    unfold inc
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun i iw => (Finset.mem_filter.mp iw).2.2.1)]
    simp
  have cross := inc_right G W wx
  rw [zero,deg,add_zero,flip G W (X \ W)] at cross
  have le := inc_mono G (X \ W) wx
  have count := inc_left G wx X
  rw [deg,twice_inner] at count
  change W.card ≤ inner G X; omega

theorem cube_sum (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (T : Finset V) (sub : T⊆cubes G) :
    inc G T (cubes G)ᶜ=3*T.card := by
  classical
  unfold inc
  have all (i : V) (ii : i∈T) : near G i (cubes G)ᶜ = G.neighborFinset i := by
    apply Finset.inter_eq_left.mpr
    intro j hj; apply Finset.mem_compl.mpr; intro jp
    exact cube_independent G imm (sub ii) jp ((G.mem_neighborFinset _ _).mp hj)
  rw [Finset.sum_congr rfl (g := fun _ => 3) (fun i hi => (congrArg Finset.card (all i hi)).trans ((G.card_neighborFinset_eq_degree i).trans (mem_cubes.mp (sub hi))))]
  simp [Nat.mul_comm]

theorem leaf_account (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (S : Finset V) (sub : S⊆(cubes G)ᶜ) :
    2*inc G (out G S) (cubes G)+inc G (out G S) (seen G S)+3*inc G S (cubes G) =
      6*(cubes G).card+3*(seen G S).card := by
  classical
  have se : seen G S⊆cubes G := by
    intro x hx; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx; exact (mem_near.mp hi).2
  have same : inc G S (cubes G)=inc G S (seen G S) := by
    apply Finset.sum_congr rfl; intro i ii; apply congrArg Finset.card
    ext j; simp only [mem_near]; exact ⟨fun h => ⟨h.1,sees ii h.1 h.2⟩,fun h => ⟨h.1,se h.2⟩⟩
  have x := inc_left G sub (cubes G); have y := inc_left G sub (seen G S)
  rw [flip G (cubes G)ᶜ (cubes G),cube_sum G imm _ (Finset.Subset.refl _)] at x
  rw [← same,flip G (cubes G)ᶜ (seen G S),cube_sum G imm _ se] at y
  change inc G (out G S) (cubes G)+inc G S (cubes G)=3*(cubes G).card at x
  change inc G (out G S) (seen G S)+inc G S (cubes G)=3*(seen G S).card at y
  omega

theorem charge_bound (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (dom : ∀ v∈out G S,(near G v S).Nonempty ∨
      15 ≤ 3*(near G v (out G S)).card+2*(near G v (cubes G)).card+(near G v (seen G S)).card) :
    15*(out G S).card + 3*inc G S (cubes G) + 7*inner G S ≤
      6*(cubes G).card+7*inner G (cubes G)ᶜ+3*(seen G S).card := by
  classical
  let X := out G S
  have per (v : V) (hv : v∈X) :
      15 ≤ 7*(near G v S).card+3*(near G v (out G S)).card+2*(near G v (cubes G)).card+
        (near G v (seen G S)).card+(if needs G S v then 1 else 0) := by
    rcases dom v hv with h|h
    · exact local_charge G imm hn S sub hv h
    · omega
  have add := Finset.sum_le_sum (s := X) per
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at add
  have ones : (∑ v ∈ X,if needs G S v then 1 else 0)= (X.filter (needs G S)).card := by
    simp [Finset.sum_boole]
  rw [ones] at add
  change X.card*15 ≤ 7*inc G X S+3*inc G X X+2*inc G X (cubes G)+inc G X (seen G S)+(X.filter (needs G S)).card at add
  rw [twice_inner] at add
  have q := needs_bound G imm hn S sub
  have r := edge_split G sub
  have t := leaf_account G imm S sub
  change (X.filter (needs G S)).card ≤ inner G X at q
  change inc G X S+inner G X+inner G S=inner G (cubes G)ᶜ at r
  change 2*inc G X (cubes G)+inc G X (seen G S)+_= _ at t
  change 15*X.card+_+_ ≤ _
  omega

theorem dom_bound (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5 ≤ Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (dom : ∀ v∈out G S,(near G v S).Nonempty) :
    15*(out G S).card + 3*inc G S (cubes G) + 7*inner G S ≤
      6*(cubes G).card+7*inner G (cubes G)ᶜ+3*(seen G S).card :=
  charge_bound G imm hn S sub (fun v hv => Or.inl (dom v hv))

def allot (G : SimpleGraph V) (S : Finset V) (v : V) :=
  7*(near G v S).card+3*(near G v (out G S)).card+2*(near G v (cubes G)).card+
    (near G v (seen G S)).card+(if needs G S v then 1 else 0)
def regular (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  (near G v S).card=1 ∧ (near G v (out G S)).card=0 ∧
  (near G v (cubes G)).card=4 ∧ (near G v (seen G S)).card=0

theorem allot_exact (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (S : Finset V) (sub : S⊆(cubes G)ᶜ) :
    (∑ v∈out G S,allot G S v)+3*inc G S (cubes G)+7*inner G S+inner G (out G S)=
      6*(cubes G).card+7*inner G (cubes G)ᶜ+3*(seen G S).card+((out G S).filter (needs G S)).card := by
  classical
  have ones : (∑ v∈out G S,if needs G S v then 1 else 0)=((out G S).filter (needs G S)).card := by simp
  simp only [allot,Finset.sum_add_distrib,← Finset.mul_sum,ones]
  change 7*inc G (out G S) S+3*inc G (out G S) (out G S)+2*inc G (out G S) (cubes G)+
    inc G (out G S) (seen G S)+_+_+_+_ = _
  rw [twice_inner]; have t := leaf_account G imm S sub; have r := edge_split G sub
  change inc G (out G S) S+inner G (out G S)+inner G S=inner G (cubes G)ᶜ at r
  omega

theorem needy_neighbors_charge (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) {v : V} (vx : v∈out G S) (dom : (near G v S).Nonempty) :
    15+(near G v ((out G S).filter (needs G S))).card ≤ allot G S v := by
  classical
  let X := out G S
  let W := X.filter (needs G S)
  have wx : W⊆X := Finset.filter_subset _ _
  have cap : (near G v W).card≤(near G v X).card := Finset.card_le_card (Finset.inter_subset_inter_left wx)
  change 15+(near G v W).card ≤ allot G S v
  by_cases none : (near G v W).card=0
  · rw [none,add_zero]; exact local_charge G imm hn S sub vx dom
  obtain ⟨w,wh⟩ := Finset.card_pos.mp (by omega : 0<(near G v W).card)
  obtain ⟨a,ww⟩ := mem_near.mp wh
  have need := (Finset.mem_filter.mp ww).2
  have no : ¬needs G S v := fun h => not_adj_needs G imm hn S sub vx (wx ww) h need a
  have pair : near G w (cubes G) ⊆ near G v (cubes G) := fun x hx =>
    mem_near.mpr ⟨same_leaf_pair G imm hn S sub need a.symm vx x hx,(mem_near.mp hx).2⟩
  have l := Finset.card_le_card pair
  have two := need.2.2.1
  have sep : Disjoint (near G w (cubes G)) (near G v (seen G S)) := by
    apply Finset.disjoint_left.mpr; intro x xl xs
    have pos := Finset.card_pos.mpr (show (near G w (seen G S)).Nonempty from
      ⟨x,mem_near.mpr ⟨(mem_near.mp xl).1,(mem_near.mp xs).2⟩⟩)
    have z := need.2.2.2; omega
  have se : seen G S⊆cubes G := by
    intro x hx; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx; exact (mem_near.mp hi).2
  have all := Finset.card_le_card (Finset.union_subset pair (Finset.inter_subset_inter_left se))
  change (near G w (cubes G) ∪ near G v (seen G S)).card ≤ _ at all
  rw [Finset.card_union_of_disjoint sep,two] at all
  have j := Finset.card_pos.mpr dom
  simp only [allot,if_neg no,add_zero]
  change (near G v W).card≤(near G v (out G S)).card at cap
  unfold needs at no
  omega

theorem refined_dom_bound (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V)
    (S : Finset V) (sub : S⊆(cubes G)ᶜ) (dom : ∀ v∈out G S,(near G v S).Nonempty) :
    15*(out G S).card + 3*inc G S (cubes G)+7*inner G S+inner G (out G S) ≤
      6*(cubes G).card+7*inner G (cubes G)ᶜ+3*(seen G S).card := by
  classical
  let X := out G S
  let W := X.filter (needs G S)
  have sum := Finset.sum_le_sum (s := X) (fun v hv => needy_neighbors_charge G imm hn S sub hv (dom _ hv))
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at sum
  change X.card*15+inc G X W≤∑ v∈X,allot G S v at sum
  have wd : inc G X W=W.card := by
    rw [flip]; unfold inc
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun i iw => (Finset.mem_filter.mp iw).2.2.1)]; simp
  have h := allot_exact G imm S sub
  change (∑ v∈X,allot G S v)+_+_+inner G X = _+W.card at h
  change 15*X.card+_+_+inner G X ≤ _
  omega
end Domination2092
end

attribute [-instance] SimpleGraph.instDecidableRelAdjBetweenOfDecidablePredMemSet in
open scoped Classical in
theorem two_immune_dominating_noncubic_core_edge_charge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (imm : graph_is_d_immune G 2) (hn : 5≤Fintype.card V) (S : Finset V)
    (high : ∀ v∈S, G.degree v≠3)
    (dom : ∀ v, G.degree v≠3 → v∉S → ∃ w∈S, G.Adj v w) :
    let P := Finset.univ.filter (fun v => G.degree v=3)
    let H := Pᶜ
    15*(H \ S).card+3*(∑ i∈S,(G.neighborFinset i ∩ P).card)+7*(G.between (S : Set V) (S : Set V)).edgeFinset.card+
      (G.between ((H \ S : Finset V) : Set V) ((H \ S : Finset V) : Set V)).edgeFinset.card ≤
      6*P.card+7*(G.between (H : Set V) (H : Set V)).edgeFinset.card+3*(S.biUnion (fun i => G.neighborFinset i ∩ P)).card := by
  classical
  have sub : S⊆(Domination2092.cubes G)ᶜ := fun v hv =>
    Finset.mem_compl.mpr (fun c => high v hv (Domination2092.mem_cubes.mp c))
  have reach (v : V) (vx : v∈Domination2092.out G S) : (Domination2092.near G v S).Nonempty := by
    obtain ⟨vc,vs⟩ := Domination2092.mem_out.mp vx
    obtain ⟨w,ws,adj⟩ := dom v (fun z => vc (Domination2092.mem_cubes.mpr z)) vs
    exact ⟨w,Domination2092.mem_near.mpr ⟨adj,ws⟩⟩
  exact Domination2092.refined_dom_bound G imm hn S sub reach
