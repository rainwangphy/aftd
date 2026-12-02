import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.Tcs.TwoImmuneMinDegreeGeThree
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# cheap_locked_two_root_layer_with_two_noncubic_exterior_vertices_has_isolated_root

Topic: graphs   Node: 6e1becc3ecf0

Provenance: helper lemma. Original proof toward Question 1 of arXiv:2611.26556 (OP-2092).

Suppose a finite simple graph has two distinct nonadjacent roots, exactly two other vertices of degree at least four each adjacent to a root, and all remaining vertices of degree three. If no two-cut avoids both roots and seven times the edge count is below fifteen times the number of exterior vertices plus eight, then one of the roots is isolated.
-/

open Finset
open scoped Classical
noncomputable section
namespace TwoSatellite2092
open Domination2092
variable {V : Type*} [Fintype V] [DecidableEq V]

def bit (p : Prop) := if p then 1 else 0

theorem card_two (G : SimpleGraph V) (v i j : V) (ij : i≠j) :
    (near G v {i,j}).card=bit (G.Adj v i)+bit (G.Adj v j) := by
  classical
  have eq : near G v {i,j}=({i,j}:Finset V).filter (G.Adj v) := by ext z; simp [and_comm]
  rw [eq]; by_cases a : G.Adj v i <;> by_cases b : G.Adj v j <;> simp [Finset.filter_insert,Finset.filter_singleton,bit,a,b,ij]

theorem pair_free (G : SimpleGraph V) (a b : V)
    (lock : ∀ T : Finset V,a∉T → b∉T → ¬graph_is_d_cut G 2 T)
    {x y : V} (xa : a≠x) (xb : b≠x) (ya : a≠y) (yb : b≠y) (dx : G.degree x≤3) (dy : G.degree y≤3) :
    ¬G.Adj x y := by
  classical
  intro edge
  let A : Finset V := {x,y}
  have sz : A.card=2 := by simp [A,edge.ne]
  have aa : a∉A := by simp [A,xa,ya]
  have bb : b∉A := by simp [A,xb,yb]
  have cp := Finset.card_pos.mpr (show Aᶜ.Nonempty from ⟨a,Finset.mem_compl.mpr aa⟩)
  have tt := Finset.card_add_card_compl A
  apply lock A aa bb
  apply ImmuneShore2092.small_side G ⟨x,by simp [A]⟩ (by omega)
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · have cp := Finset.card_pos.mpr (show (G.neighborFinset i ∩ A).Nonempty from ⟨y,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,by simp [A]⟩⟩); omega
    · obtain rfl := Finset.mem_singleton.mp h
      have cp := Finset.card_pos.mpr (show (G.neighborFinset i ∩ A).Nonempty from ⟨x,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge.symm,by simp [A]⟩⟩); omega
  · exact fun _ _ => (Finset.card_le_card Finset.inter_subset_right).trans sz.le

theorem witness (G : SimpleGraph V) (a b : V) (T : Finset V)
    (lock : ∀ U : Finset V,a∉U → b∉U → ¬graph_is_d_cut G 2 U)
    (aa : a∉T) (bb : b∉T) (sz : T.card=3)
    (inside : ∀ i∈T,G.degree i≤(G.neighborFinset i ∩ T).card+2) :
    ∃ z∉T, T⊆G.neighborFinset z := by
  classical
  by_contra! no
  have cp := Finset.card_pos.mpr (show Tᶜ.Nonempty from ⟨a,Finset.mem_compl.mpr aa⟩)
  have tt := Finset.card_add_card_compl T
  apply lock T aa bb
  apply ImmuneShore2092.small_side G (Finset.card_pos.mp (by omega)) (by omega) inside
  intro z zo
  have lt : G.neighborFinset z ∩ T ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,fun eq =>
    no z zo (fun i hi => (Finset.mem_inter.mp (eq.symm ▸ hi)).1)⟩
  have q := Finset.card_lt_card lt; omega

theorem two_satellites (G : SimpleGraph V) (a b x y : V)
    (ab : a≠b) (xy : x≠y) (ax : a≠x) (ay : a≠y) (bx : b≠x) (by' : b≠y)
    (bare : ¬G.Adj a b) (dx : 4≤G.degree x) (dy : 4≤G.degree y)
    (domx : G.Adj x a ∨ G.Adj x b) (domy : G.Adj y a ∨ G.Adj y b)
    (cubic : ∀ v,v∉({a,b,x,y}:Finset V) → G.degree v=3)
    (lock : ∀ T : Finset V,a∉T → b∉T → ¬graph_is_d_cut G 2 T)
    (cheap : 7*G.edgeFinset.card<15*(Fintype.card V-2)+8) : G.degree a=0 ∨ G.degree b=0 := by
  classical
  let R : Finset V := {a,b}; let X : Finset V := {x,y}; let P := (R∪X)ᶜ
  let e := bit (G.Adj x y)
  have r2 : R.card=2 := by simp [R,ab]
  have x2 : X.card=2 := by simp [X,xy]
  have dis : Disjoint R X := by simp [R,X,Finset.disjoint_left,ax,ay,bx,by']
  have n : P.card+4=Fintype.card V := by
    have h := Finset.card_add_card_compl (R∪X); rw [Finset.card_union_of_disjoint dis,r2,x2] at h
    change (R∪X)ᶜ.card+4=_; omega
  have cu {i : V} (ip : i∈P) : G.degree i=3 := by
    apply cubic; simpa [P,R,X,or_assoc] using ip
  have outside {i : V} (ip : i∈P) : a≠i ∧ b≠i ∧ x≠i ∧ y≠i := by
    simpa [P,R,X,not_or,eq_comm,or_assoc] using ip
  have free {i j : V} (ip : i∈P) (jp : j∈P) := pair_free G a b lock (outside ip).1 (outside ip).2.1 (outside jp).1 (outside jp).2.1 (cu ip).le (cu jp).le
  have cmp {i : V} (ir : i∉R) (ix : i∉X) : i∈P := Finset.mem_compl.mpr (fun h => (Finset.mem_union.mp h).elim ir ix)
  have cross (D : Finset V) : inc G D P+inc G D R+inc G D X=inc G D Finset.univ := by
    have q := inc_right G D (Finset.subset_univ (R∪X))
    have cp : (Finset.univ : Finset V) \ (R∪X)=P := by ext z; simp [P]
    have un : inc G D (R∪X)=inc G D R+inc G D X := by
      rw [flip G D (R∪X),flip G D R,flip G D X]; exact Finset.sum_union dis
    rw [cp,un] at q; omega
  have ip : inc G P P=0 := Finset.sum_eq_zero (by
    intro i hi; apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j h; exact free hi (mem_near.mp h).2 (mem_near.mp h).1)
  have ptotal : inc G P Finset.univ=3*P.card := by
    unfold inc
    rw [Finset.sum_congr rfl (g:=fun _ => 3) (fun i hi => by simp [near,cu hi])]
    simp [Nat.mul_comm]
  have rzero : inc G R R=0 := by
    have ba : ¬G.Adj b a := fun h => bare h.symm
    simp [inc,R,ab,card_two,bit,bare,ba]
  have xdeg : inc G X X=2*e := by
    have s := G.adj_comm y x
    by_cases yes : G.Adj x y <;> simp [inc,X,xy,card_two,e,s,yes,bit,two_mul]
  have tt : inc G Finset.univ Finset.univ=2*G.edgeFinset.card := by
    simpa [inc,near] using G.sum_degrees_eq_twice_card_edges
  have jr : inc G X R=(near G x R).card+(near G y R).card := by simp [inc,X,xy]
  have edges : 3*P.card+(near G x R).card+(near G y R).card+e=G.edgeFinset.card := by
    have all := cross Finset.univ
    rw [flip G Finset.univ P,flip G Finset.univ R,flip G Finset.univ X] at all
    have r := cross R; have h := cross X; have p := cross P
    rw [flip G R X] at r; rw [flip G P R,flip G P X] at p
    omega
  have row (i : V) : (near G i P).card+(near G i R).card+(near G i X).card=G.degree i := by
    have k := cross ({i}:Finset V)
    simpa only [inc,Finset.sum_singleton,near,Finset.inter_univ,G.card_neighborFinset_eq_degree] using k
  have xx : (near G x X).card=e := by simp [X,e,card_two G x x y xy,bit]
  have yy : (near G y X).card=e := by simp [X,e,card_two G y x y xy,bit,G.adj_comm y x]
  have ex : e≤1 := by unfold e bit; split <;> omega
  have rlo {i : V} (u : G.Adj i a ∨ G.Adj i b) : 1≤(near G i R).card := Finset.card_pos.mpr (u.elim
    (fun h => ⟨a,mem_near.mpr ⟨h,by simp [R]⟩⟩) (fun h => ⟨b,mem_near.mpr ⟨h,by simp [R]⟩⟩))
  have rx := rlo domx; have ry := rlo domy
  have maxr (i : V) := (Finset.card_le_card (show near G i R⊆R from Finset.inter_subset_right)).trans r2.le
  have maxp (i : V) := Finset.card_le_card (show near G i P⊆P from Finset.inter_subset_right)
  have ux := maxr x; have uy := maxr y; have lx := maxp x; have ly := maxp y
  have sx := row x; have sy := row y
  rw [xx] at sx; rw [yy] at sy
  have jx : (near G x R).card=1 := by omega
  have jy : (near G y R).card=1 := by omega
  have fullx : near G x P=P := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have fully : near G y P=P := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have xp (i : V) (hi : i∈P) : G.Adj x i := (mem_near.mp (show i∈near G x P from fullx.symm ▸ hi)).1
  have yp (i : V) (hi : i∈P) : G.Adj y i := (mem_near.mp (show i∈near G y P from fully.symm ▸ hi)).1
  have gx : G.degree x=4 := by omega
  have gy : G.degree y=4 := by omega
  have psize : 2≤P.card := by omega
  have common (i : V) (ip : i∈P) {s t : V} (sr : s∈R) (tr : t∈R) (sa : G.Adj s i) (ta : G.Adj t i) : s=t := by
    by_contra ne
    have ds : s≠x ∧ s≠y := by rcases Finset.mem_insert.mp sr with rfl|h; exact ⟨ax,ay⟩; obtain rfl := Finset.mem_singleton.mp h; exact ⟨bx,by'⟩
    have dt : t≠x ∧ t≠y := by rcases Finset.mem_insert.mp tr with rfl|h; exact ⟨ax,ay⟩; obtain rfl := Finset.mem_singleton.mp h; exact ⟨bx,by'⟩
    have sz : ({s,t,x,y}:Finset V).card=4 := by simp [ne,ds.1,ds.2,dt.1,dt.2,xy]
    have sub : ({s,t,x,y}:Finset V)⊆G.neighborFinset i := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,SimpleGraph.mem_neighborFinset]
      exact ⟨sa.symm,ta.symm,(xp i ip).symm,(yp i ip).symm⟩
    have q := Finset.card_le_card sub; rw [sz,G.card_neighborFinset_eq_degree,cu ip] at q; omega
  obtain ⟨p,ps,par⟩ : ∃ p∈R,near G x R={p} := by
    obtain ⟨p,eq⟩ := Finset.card_eq_one.mp jx
    exact ⟨p,(mem_near.mp (show p∈near G x R from eq.symm ▸ Finset.mem_singleton_self _)).2,eq⟩
  obtain ⟨q,qs,qar⟩ : ∃ q∈R,near G y R={q} := by
    obtain ⟨q,eq⟩ := Finset.card_eq_one.mp jy
    exact ⟨q,(mem_near.mp (show q∈near G y R from eq.symm ▸ Finset.mem_singleton_self _)).2,eq⟩
  have pin (v p : V) (card : G.degree v=4) (root : near G v R={p})
      (apart : a≠v ∧ b≠v) (vx : v∈X) (spoke : ∀ i∈P,G.Adj v i)
      (alone : ∀ z∈X,¬G.Adj v z) (i : V) (ip : i∈P) : G.Adj p i := by
    obtain ⟨j,jp,ji⟩ : ∃ j∈P,j≠i := by
      by_contra! no
      have c := Finset.card_le_card (show P⊆{i} from fun z h => Finset.mem_singleton.mpr (no z h)); simp at c; omega
    have vi := spoke i ip; have vj := spoke j jp
    let A : Finset V := {v,i,j}
    obtain ⟨z,zo,all⟩ := witness G a b A lock
      (by simp [A,apart.1,(outside ip).1,(outside jp).1])
      (by simp [A,apart.2,(outside ip).2.1,(outside jp).2.1])
      (by simp [A,vi.ne,vj.ne,Ne.symm ji]) (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · have u : ({i,j}:Finset V)⊆G.neighborFinset z ∩ A := by simp [A,vi,vj]
          have b := Finset.card_le_card u; simp [Ne.symm ji] at b; omega
        · rcases Finset.mem_insert.mp hz with rfl|h
          · have c := Finset.card_pos.mpr (show (G.neighborFinset z ∩ A).Nonempty from ⟨v,by simp [A,vi.symm]⟩); have d := cu ip; omega
          · obtain rfl := Finset.mem_singleton.mp h
            have c := Finset.card_pos.mpr (show (G.neighborFinset z ∩ A).Nonempty from ⟨v,by simp [A,vj.symm]⟩); have d := cu jp; omega)
    have zv := (G.mem_neighborFinset _ _).mp (all (show v∈A by simp [A]))
    have zi := (G.mem_neighborFinset _ _).mp (all (show i∈A by simp [A]))
    have zr : z∈R := by by_contra out; exact free (cmp out (fun zx => alone z zx zv.symm)) ip zi
    have eq : z=p := Finset.mem_singleton.mp (root ▸ mem_near.mpr ⟨zv.symm,zr⟩)
    exact eq ▸ zi
  have claim : p=q ∧ ∀ i∈P,G.Adj p i := by
    by_cases edge : G.Adj x y
    · have tri (i : V) (ip : i∈P) : ∃ z∈R,G.Adj z x ∧ G.Adj z y ∧ G.Adj z i := by
        let A : Finset V := {x,y,i}
        have vi := xp i ip; have wi := yp i ip
        obtain ⟨z,zo,all⟩ := witness G a b A lock (by simp [A,ax,ay,(outside ip).1])
          (by simp [A,bx,by',(outside ip).2.1]) (by simp [A,xy,vi.ne,wi.ne]) (by
            intro t ht; rcases Finset.mem_insert.mp ht with rfl|h
            · have sub : ({y,i}:Finset V)⊆G.neighborFinset t ∩ A := by simp [A,edge,vi]
              have cc := Finset.card_le_card sub; simp [wi.ne] at cc; omega
            · rcases Finset.mem_insert.mp h with rfl|h
              · have sub : ({x,i}:Finset V)⊆G.neighborFinset t ∩ A := by simp [A,edge.symm,wi]
                have cc := Finset.card_le_card sub; simp [vi.ne] at cc; omega
              · obtain rfl := Finset.mem_singleton.mp h
                have cc := Finset.card_pos.mpr (show (G.neighborFinset t ∩ A).Nonempty from ⟨x,by simp [A,vi.symm]⟩)
                have dd := cu ip; omega)
        have zi := (G.mem_neighborFinset _ _).mp (all (show i∈A by simp [A]))
        have zr : z∈R := by
          by_contra out; apply free (cmp out (fun h => zo (by simpa [X,A,or_assoc] using (Finset.mem_union_left ({i}:Finset V) h)))) ip zi
        exact ⟨z,zr,(G.mem_neighborFinset _ _).mp (all (by simp [A])),(G.mem_neighborFinset _ _).mp (all (by simp [A])),zi⟩
      have res (i : V) (ip : i∈P) : p=q ∧ G.Adj p i := by
        obtain ⟨z,zr,zx,zy,zi⟩ := tri i ip
        have zp : z=p := Finset.mem_singleton.mp (par ▸ mem_near.mpr ⟨zx.symm,zr⟩)
        have zq : z=q := Finset.mem_singleton.mp (qar ▸ mem_near.mpr ⟨zy.symm,zr⟩)
        exact ⟨zp.symm.trans zq,zp ▸ zi⟩
      obtain ⟨i,ip⟩ := Finset.card_pos.mp (show 0<P.card by omega)
      exact ⟨(res i ip).1,fun i hi => (res i hi).2⟩
    · have nx (v : V) (h : v∈X) : ¬G.Adj x v := by rcases Finset.mem_insert.mp h with rfl|h; exact G.loopless.irrefl _; obtain rfl := Finset.mem_singleton.mp h; exact edge
      have ny (v : V) (h : v∈X) : ¬G.Adj y v := by rcases Finset.mem_insert.mp h with rfl|h; exact fun a => edge a.symm; obtain rfl := Finset.mem_singleton.mp h; exact G.loopless.irrefl _
      have first := pin x p gx par ⟨ax,bx⟩ (by simp [X]) xp nx
      have second := pin y q gy qar ⟨ay,by'⟩ (by simp [X]) yp ny
      obtain ⟨i,ip⟩ := Finset.card_pos.mp (show 0<P.card by omega)
      exact ⟨common i ip ps qs (first i ip) (second i ip),first⟩
  have off (z : V) (zr : z∈R) (ne : z≠p) : G.degree z=0 := by
    rw [← G.card_neighborFinset_eq_degree,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro w nw; have zw := (G.mem_neighborFinset _ _).mp nw
    by_cases wr : w∈R
    · rcases Finset.mem_insert.mp zr with rfl|hz <;> rcases Finset.mem_insert.mp wr with rfl|hw
      · exact zw.ne rfl
      · obtain rfl := Finset.mem_singleton.mp hw; exact bare zw
      · obtain rfl := Finset.mem_singleton.mp hz; exact bare zw.symm
      · obtain rfl := Finset.mem_singleton.mp hz; obtain rfl := Finset.mem_singleton.mp hw; exact zw.ne rfl
    by_cases wx : w∈X
    · rcases Finset.mem_insert.mp wx with rfl|hw
      · exact ne (Finset.mem_singleton.mp (par ▸ mem_near.mpr ⟨zw.symm,zr⟩))
      · obtain rfl := Finset.mem_singleton.mp hw
        exact ne ((Finset.mem_singleton.mp (qar ▸ mem_near.mpr ⟨zw.symm,zr⟩)).trans claim.1.symm)
    · have wp := cmp wr wx
      exact ne (common w wp zr ps zw (claim.2 w wp))
  by_cases z : a=p
  · exact Or.inr (off b (by simp [R]) (fun h => ab (z.trans h.symm)))
  · exact Or.inl (off a (by simp [R]) z)
end TwoSatellite2092
end

open scoped Classical in
open TwoSatellite2092 in
theorem cheap_locked_two_root_layer_with_two_noncubic_exterior_vertices_has_isolated_root {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a b x y : V)
    (ab : a≠b) (xy : x≠y) (ax : a≠x) (ay : a≠y) (bx : b≠x) (by' : b≠y)
    (bare : ¬G.Adj a b) (dx : 4≤G.degree x) (dy : 4≤G.degree y)
    (domx : G.Adj x a ∨ G.Adj x b) (domy : G.Adj y a ∨ G.Adj y b)
    (cubic : ∀ v,v∉({a,b,x,y}:Finset V) → G.degree v=3)
    (lock : ∀ T : Finset V,a∉T → b∉T → ¬graph_is_d_cut G 2 T)
    (cheap : 7*G.edgeFinset.card<15*(Fintype.card V-2)+8) : G.degree a=0 ∨ G.degree b=0 := by
  exact TwoSatellite2092.two_satellites G a b x y ab xy ax ay bx by' bare dx dy domx domy cubic lock cheap
