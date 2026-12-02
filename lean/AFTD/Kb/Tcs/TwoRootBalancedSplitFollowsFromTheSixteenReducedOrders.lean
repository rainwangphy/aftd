import AFTD.Prelude
import AFTD.Kb.Tcs.CheapTwoRootDominatedGraphReducesToSixteenOrdersOrExactAttachment
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.C

/-!
# two_root_balanced_split_follows_from_the_sixteen_reduced_orders

Topic: graphs   Node: 223aa302aeef

Provenance: helper lemma. Original proof toward the two-root reduction for Question 1 of arXiv:2611.26556.

Suppose the balanced split exists in each of the sixteen orders 2,3,4,5,6,7,9,10,11,12,13,16,17,18,23,24 for finite graphs with distinct nonadjacent dominating roots, no two-cut avoiding the roots, and price below eight. Then it exists in every order under the same assumptions. A balanced split separates the roots with at most one crossing at each, and at most two crossings everywhere else; only noncubic exterior vertices must meet a root.
-/

open Finset
open scoped Classical
noncomputable section
namespace RootPeel2092
open Domination2092 ImmuneMixed2092
variable {V : Type*} [Fintype V] [DecidableEq V]

def cross (G : SimpleGraph V) (T : Finset V) (v : V) := (opp (G.neighborFinset v) (T:Set V) v).card
theorem cut_cross (G : SimpleGraph V) (T : Finset V) :
    graph_is_d_cut G 2 T ↔ T.Nonempty ∧ Tᶜ.Nonempty ∧ ∀v,cross G T v≤2 := by
  classical
  have yes {v : V} (h : v∈T) : cross G T v=(G.neighborFinset v \ T).card := by
    unfold cross; congr 1; ext j; simp [opp,h]
  have no {v : V} (h : v∉T) : cross G T v=(G.neighborFinset v ∩ T).card := by
    unfold cross; congr 1; ext j; simp [opp,h]
  constructor
  · rintro ⟨p,q,a,b⟩; refine ⟨p,q,fun v => ?_⟩
    by_cases h : v∈T
    · rw [yes h]; exact a v h
    · rw [no h]; exact b v (Finset.mem_compl.mpr h)
  · rintro ⟨p,q,b⟩; exact ⟨p,q,fun v h => yes h ▸ b v,fun v h => no (Finset.mem_compl.mp h) ▸ b v⟩

def fold (E : Finset V) (p : E) (x : V) : E := if h : x∈E then ⟨x,h⟩ else p

theorem lift_cut (G : SimpleGraph V) (E : Finset V) (p : E)
    (boundary : ∀ x∉E, ∀ y∈E, G.Adj x y → y=p.val)
    (T : Finset E) (cut : graph_is_d_cut (G.induce (E:Set V)) 2 T) :
    ∃ U : Finset V,(∀ v : E,v.val∈U ↔ v∈T) ∧ (∀v : E,cross G U v.val≤cross (G.induce (E:Set V)) T v) ∧
      graph_is_d_cut G 2 U := by
  classical
  let f := fold E p
  let U := Finset.univ.filter (fun v => f v∈T)
  let K := G.induce (E:Set V)
  have mem (v : V) : v∈U ↔ f v∈T := by simp [U]
  have fix (v : E) : f v.val=v := by simp [f,fold,v.property]
  have keep (v : E) : v.val∈U ↔ v∈T := by rw [mem,fix]
  have step {u v : V} (uv : G.Adj u v) (ne : f u≠f v) : u∈E ∧ v∈E := by
    by_cases uin : u∈E <;> by_cases vin : v∈E
    · exact ⟨uin,vin⟩
    · have eq := boundary v vin u uin uv.symm
      exact False.elim (ne (Subtype.ext (by simp [f,fold,uin,vin,eq])))
    · have eq := boundary u uin v vin uv
      exact False.elim (ne (Subtype.ext (by simp [f,fold,uin,vin,eq])))
    · exact False.elim (ne (by simp [f,fold,uin,vin]))
  have cap (v : V) : cross G U v≤cross K T (f v) := by
    unfold cross
    have data {j : V} (h : j∈opp (G.neighborFinset v) (U:Set V) v) :
        G.Adj v j ∧ v∈E ∧ j∈E ∧ ¬(f j∈T ↔ f v∈T) := by
      obtain ⟨jn,bad⟩ := (mem_opp _ _ _ _).mp h
      have adj := (G.mem_neighborFinset _ _).mp jn
      have z : ¬(f j∈T ↔ f v∈T) := fun h => bad ((mem j).trans (h.trans (mem v).symm))
      have b := step adj (fun eq => z (by rw [eq]))
      exact ⟨adj,b.1,b.2,z⟩
    apply Finset.card_le_card_of_injOn f
    · intro j h
      obtain ⟨adj,vi,ji,diff⟩ := data h
      apply (mem_opp _ _ _ _).mpr; refine ⟨(K.mem_neighborFinset _ _).mpr ?_,diff⟩
      change G.Adj (f v).val (f j).val
      simpa [f,fold,vi,ji] using adj
    · intro j jh k kh eq
      have h := congrArg Subtype.val eq
      simpa [f,fold,(data jh).2.2.1,(data kh).2.2.1] using h
  obtain ⟨⟨i,it⟩,⟨j,jt⟩,allowed⟩ := (cut_cross _ _).mp cut
  refine ⟨U,keep,fun v => by simpa only [fix] using cap v.val,(cut_cross _ _).mpr ?_⟩
  exact ⟨⟨i.val,(keep i).mpr it⟩,⟨j.val,Finset.mem_compl.mpr (fun u => Finset.mem_compl.mp jt ((keep j).mp u))⟩,
    fun v => (cap v).trans (allowed _)⟩

theorem induced_inc (G : SimpleGraph V) (E : Finset V) : inc G E E=2*(G.induce (E:Set V)).edgeFinset.card := by
  classical
  let K := G.induce (E:Set V)
  have eq (v : E) : K.degree v=(near G v.val E).card := by
    let emb : E ↪ V := Function.Embedding.subtype _
    have row : (K.neighborFinset v).map emb=near G v.val E := by
      ext x; simp only [Finset.mem_map,mem_near]
      constructor
      · rintro ⟨w,wn,rfl⟩; exact ⟨(K.mem_neighborFinset _ _).mp wn,w.property⟩
      · rintro ⟨adj,xe⟩; exact ⟨⟨x,xe⟩,(K.mem_neighborFinset _ _).mpr adj,rfl⟩
    rw [← K.card_neighborFinset_eq_degree,← row,Finset.card_map]
  have t := K.sum_degrees_eq_twice_card_edges
  simp_rw [eq] at t
  have sum : (∑ i : E,(near G i.val E).card)=inc G E E := Finset.sum_attach E (fun i => (near G i E).card)
  exact sum.symm.trans t

theorem peel_counts (G : SimpleGraph V) (C U : Finset V) (p : V) (dis : Disjoint C U)
    (pc : p∉C) (pu : p∉U) (cs : C.card=3) (us : U.card=4)
    (rows : ∀ v∈C,G.neighborFinset v=insert p U) (leaves : ∀ u∈U,G.neighborFinset u=C) :
    let E := (C∪U)ᶜ
    let K := G.induce (E:Set V)
    Fintype.card E+7=Fintype.card V ∧ K.edgeFinset.card+15=G.edgeFinset.card ∧
      (∀ x∉E,∀ y∈E,G.Adj x y → y=p) := by
  classical
  let M := C∪U; let E := Mᶜ
  have pe : p∈E := Finset.mem_compl.mpr (fun h => (Finset.mem_union.mp h).elim pc pu)
  have sm : M.card=7 := by rw [show M=C∪U from rfl,Finset.card_union_of_disjoint dis,cs,us]
  have n : Fintype.card E+7=Fintype.card V := by
    have q := Finset.card_add_card_compl M; rw [sm] at q; change 7+E.card=Fintype.card V at q; simp only [Fintype.card_coe]; exact (Nat.add_comm _ 7).trans q
  have boundary (x : V) (xe : x∉E) (y : V) (ye : y∈E) (a : G.Adj x y) : y=p := by
    have ym := Finset.mem_compl.mp ye
    have xn : x∈M := by simpa [E] using xe
    have yn := (G.mem_neighborFinset _ _).mpr a
    rcases Finset.mem_union.mp xn with xc|xu
    · rw [rows x xc] at yn; exact (Finset.mem_insert.mp yn).resolve_right (fun u => ym (Finset.mem_union_right C u))
    · rw [leaves x xu] at yn; exact False.elim (ym (Finset.mem_union_left U yn))
  have union (A : Finset V) : inc G M A=inc G C A+inc G U A := Finset.sum_union dis
  have ce (i : V) (ic : i∈C) : near G i E={p} := by
    ext j; constructor
    · intro h; obtain ⟨ad,je⟩ := mem_near.mp h
      exact Finset.mem_singleton.mpr (boundary i (fun z => Finset.mem_compl.mp z (Finset.mem_union_left U ic)) j je ad)
    · intro h; obtain rfl := Finset.mem_singleton.mp h
      exact mem_near.mpr ⟨(G.mem_neighborFinset _ _).mp ((rows _ ic).symm ▸ Finset.mem_insert_self _ _),pe⟩
  have ue (i : V) (iu : i∈U) : near G i E=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro j h
    obtain ⟨ad,je⟩ := mem_near.mp h; have z := (G.mem_neighborFinset _ _).mpr ad
    rw [leaves _ iu] at z; exact Finset.mem_compl.mp je (Finset.mem_union_left U z)
  have incE : inc G M E=3 := by
    have c : inc G C E=∑ _i∈C,(1:ℕ) := Finset.sum_congr rfl (fun v h => by rw [ce _ h,Finset.card_singleton])
    have u : inc G U E=∑ _i∈U,(0:ℕ) := Finset.sum_congr rfl (fun v h => by rw [ue _ h,Finset.card_empty])
    rw [union,c,u]; simp [cs]
  have incAll : inc G M Finset.univ=27 := by
    have c : inc G C Finset.univ=∑ _i∈C,(5:ℕ) := Finset.sum_congr rfl (fun v h => by simp [near,rows v h,Finset.card_insert_of_notMem pu,us])
    have u : inc G U Finset.univ=∑ _i∈U,(3:ℕ) := Finset.sum_congr rfl (fun v h => by simp [near,leaves v h,cs])
    rw [union,c,u]; simp [cs,us]
  have c := inc_right G E (Finset.subset_univ M)
  have h := inc_left G (Finset.subset_univ M) Finset.univ
  have eq : Finset.univ \ M = E := by ext v; simp [E]
  rw [eq,flip G E M,incE,induced_inc] at c
  rw [eq,incAll] at h
  have top : inc G Finset.univ Finset.univ=2*G.edgeFinset.card := by simpa [inc,near] using G.sum_degrees_eq_twice_card_edges
  exact ⟨n,by change (G.induce (E:Set V)).edgeFinset.card+15=_; omega,boundary⟩

end RootPeel2092
end
open Finset
open scoped Classical
noncomputable section
namespace RootFinite2092
open RootPeel2092
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def orders : Finset ℕ := {2,3,4,5,6,7,9,10,11,12,13,16,17,18,23,24}
def dominated (G : SimpleGraph V) (a b : V) := ∀v,v≠a → v≠b → G.degree v≠3 → G.Adj v a ∨ G.Adj v b
def locked (G : SimpleGraph V) (a b : V) := ∀ T : Finset V,a∉T → b∉T → ¬graph_is_d_cut G 2 T
def splitRoot (G : SimpleGraph V) (a b : V) := ∃ T : Finset V,a∈T ∧ b∉T ∧ graph_is_d_cut G 2 T ∧ cross G T a≤1 ∧ cross G T b≤1
def cheap (G : SimpleGraph V) := 7*G.edgeFinset.card<15*(Fintype.card V-2)+8

set_option maxHeartbeats 1500000 in
theorem reduce_orders
    (finiteCase : ∀ {W : Type u} [Fintype W] [DecidableEq W], ∀ (G : SimpleGraph W) (a b : W),
      Fintype.card W∈orders → a≠b → ¬G.Adj a b → dominated G a b → locked G a b → cheap G → splitRoot G a b)
    (n : ℕ) : ∀ {W : Type u} [Fintype W] [DecidableEq W], ∀ (G : SimpleGraph W) (a b : W),
      Fintype.card W=n → a≠b → ¬G.Adj a b → dominated G a b → locked G a b → cheap G → splitRoot G a b := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ G a b nsize ab bare dom lock cost
    rcases RootHost2092.rooted_orders G ab bare dom lock cost with small|⟨C,U,p,root,cOut,uOut,cs,us,rows,leaves⟩
    · exact finiteCase G a b small ab bare dom lock cost
    have dis : Disjoint C U := Finset.disjoint_left.mpr (fun v vc vu => (cOut v vc).2.2 (uOut v vu).2.2)
    let E := (C∪U)ᶜ
    have outRoots (v : W) (h : v=a ∨ v=b) : v∈E := by
      apply Finset.mem_compl.mpr; intro m
      rcases Finset.mem_union.mp m with c|u
      · exact h.elim (cOut _ c).1 (cOut _ c).2.1
      · exact h.elim (uOut _ u).1 (uOut _ u).2.1
    have pe := outRoots _ root
    have pc : p∉C := fun h => Finset.mem_compl.mp pe (Finset.mem_union_left U h)
    have pu : p∉U := fun h => Finset.mem_compl.mp pe (Finset.mem_union_right C h)
    let a' : E := ⟨a,outRoots _ (Or.inl rfl)⟩; let b' : E := ⟨b,outRoots _ (Or.inr rfl)⟩
    let p' : E := ⟨p,pe⟩; let K := G.induce (E:Set W)
    obtain ⟨ord,edges,border⟩ := peel_counts G C U p dis pc pu cs us rows leaves
    have rootNe : a'≠b' := fun eq => ab (congrArg Subtype.val eq)
    have atLeast : 2≤Fintype.card E := by
      have z := Finset.card_le_univ ({a',b'}:Finset E); simpa [rootNe] using z
    change Fintype.card E+7=Fintype.card W at ord
    change K.edgeFinset.card+15=G.edgeFinset.card at edges
    have kd : dominated K a' b' := by
      intro v va vb non
      have a0 : v.val≠a := fun eq => va (Subtype.ext eq)
      have b0 : v.val≠b := fun eq => vb (Subtype.ext eq)
      have vp : v.val≠p := fun eq => root.elim (fun h => a0 (eq.trans h)) (fun h => b0 (eq.trans h))
      have closed : G.neighborSet v.val⊆(E:Set W) := by
        intro j ad; by_contra no; exact vp (border j no v.val v.property ad.symm)
      have dg : K.degree v=G.degree v.val := by
        let emb : E ↪ W := Function.Embedding.subtype _
        have row : (K.neighborFinset v).map emb=G.neighborFinset v.val := by
          ext j; simp only [Finset.mem_map,SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨z,hit,rfl⟩; exact hit
          · intro hit; exact ⟨⟨j,closed hit⟩,hit,rfl⟩
        have z := congrArg Finset.card row
        simpa only [Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree] using z
      exact dom v.val a0 b0 (fun d => non (dg.trans d))
    have kl : locked K a' b' := by
      intro T na nb cut
      obtain ⟨T',agree,_,ok⟩ := lift_cut G E p' border T cut
      exact lock T' (fun ha => na ((agree a').mp ha)) (fun hb => nb ((agree b').mp hb)) ok
    have kc : cheap K := by
      change 7*K.edgeFinset.card<15*(Fintype.card E-2)+8
      change 7*G.edgeFinset.card<15*(Fintype.card W-2)+8 at cost
      omega
    obtain ⟨T,red,blue,cut,ac,bc⟩ := ih (Fintype.card E) (by omega) K a' b' rfl rootNe bare kd kl kc
    obtain ⟨T',agree,budget,ok⟩ := lift_cut G E p' border T cut
    exact ⟨T',(agree a').mpr red,fun hb => blue ((agree b').mp hb),ok,(budget a').trans ac,(budget b').trans bc⟩
end RootFinite2092
end

open scoped Classical in
open RootFinite2092 in
theorem two_root_balanced_split_follows_from_the_sixteen_reduced_orders.{u}
    (small : ∀ {W : Type u} [Fintype W] [DecidableEq W], ∀ (G : SimpleGraph W) (a b : W),
      Fintype.card W∈orders → a≠b → ¬G.Adj a b → dominated G a b → locked G a b → cheap G → splitRoot G a b)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a b : V) (ab : a≠b)
    (bare : ¬G.Adj a b) (dom : dominated G a b) (lock : locked G a b) (price : cheap G) :
    splitRoot G a b := by
  exact RootFinite2092.reduce_orders small (Fintype.card V) G a b rfl ab bare dom lock price
