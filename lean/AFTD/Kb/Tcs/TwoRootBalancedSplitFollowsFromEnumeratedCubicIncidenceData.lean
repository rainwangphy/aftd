import AFTD.Prelude
import AFTD.Kb.Tcs.CheapLockedTwoRootLayerRealizesValidFiniteIncidenceData
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromTheSixteenReducedOrders
import AFTD.Kb.Tcs.CubicNeighborMultiplicityBoundsCertifyCutsWithPrescribedLoads
import AFTD.Kb.Tcs.CheapLockedTwoRootLayerHasEnumeratedOwnerProfile
import AFTD.Kb.Tcs.CheapTwoRootDominatedGraphReducesToSixteenOrdersOrExactAttachment
import AFTD.Kb.Tcs.TwoImmuneEdgeBoundFromNumberOfCubicVertices
import AFTD.Kb.Tcs.DominatedTwoImmuneGraphHasPositiveIntegerOwnerPricesWithExactSum
import AFTD.Kb.Tcs.TwoImmuneDominatingNoncubicCoreEdgeCharge
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F

/-!
# two_root_balanced_split_follows_from_enumerated_cubic_incidence_data

Topic: graphs   Node: 94925582ce7c

Provenance: helper lemma. Original partial result toward Question 1 on the minimum size of a 2-immune graph, arXiv:2611.26556, OP-2092.

Suppose every valid incidence model on the enumerated profiles at the sixteen reduced orders admits a cut certificate with the prescribed vertex loads. Then every cheap locked layer dominated by two distinct nonadjacent roots has a 2-cut that separates the roots and crosses at most one edge incident to each root.
-/

open Finset
open scoped Classical
noncomputable section
namespace RootLift2092
open ImmuneMixed2092 GroupedCut2092
variable {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]

def paid (C : Finset H) (p q : Finset H→ℕ) (i : H) (t : Finset H) :=
  if i∈t ∧ mixed t C then (if i∈C then q t else p t) else 0

theorem of_indexed_box (G : SimpleGraph V) (P : Finset V) (e : H ↪ V) (C : Finset H)
    (coverV : ∀v,v∈Pᶜ ↔ ∃i,e i=v)
    (cubic : ∀u∈P,G.degree u≤3)
    (kind : V→Finset H) (rows : ∀u∈P,G.neighborFinset u=(kind u).map e)
    (adj : H→Finset H) (graph : ∀i j,j∈adj i ↔ G.Adj (e i) (e j))
    (red : C.Nonempty) (blue : Cᶜ.Nonempty)
    (p q : Finset H→ℕ) (supply : ∀ t,mixed t C → (slot P kind t).card≤p t+q t)
    (cap : H→ℕ) (two : ∀i,cap i≤2)
    (room : ∀i,(opp (adj i) (C:Set H) i).card+(∑t : Finset H,paid C p q i t)≤cap i) :
    ∃ T : Finset V,(∀i,e i∈T ↔ i∈C) ∧
      (∀i,(opp (G.neighborFinset (e i)) (T:Set V) (e i)).card≤cap i) ∧ graph_is_d_cut G 2 T := by
  classical
  let S := C.map e
  have ec (i) : e i∈S ↔ i∈C := Finset.mem_map' e
  have nc (i) : e i∈Pᶜ := (coverV _).mpr ⟨i,rfl⟩
  have mixed_map (t : Finset H) : mixed (t.map e) S ↔ mixed t C := by
    simp only [S,mixed,← Finset.map_inter,← Finset.map_sdiff,Finset.map_nonempty]
  have closed (u) (up : u∈P) : G.neighborFinset u⊆Pᶜ := by
    rw [rows u up]; intro v h; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h; exact nc i
  have direct (i) : G.neighborFinset (e i) ∩ Pᶜ=(adj i).map e := by
    ext v; simp only [Finset.mem_inter,SimpleGraph.mem_neighborFinset,coverV,Finset.mem_map,graph]
    constructor
    · rintro ⟨a,j,rfl⟩; exact ⟨j,a,rfl⟩
    · rintro ⟨j,h,rfl⟩; exact ⟨h,j,rfl⟩
  have cross (i) : opp (G.neighborFinset (e i)∩Pᶜ) (S:Set V) (e i) = (opp (adj i) (C:Set H) i).map e := by
    rw [direct]; ext v
    simp only [mem_opp,Finset.mem_map,Finset.mem_coe]
    constructor
    · rintro ⟨⟨j,ja,rfl⟩,os⟩; exact ⟨j,⟨ja,by simpa only [ec] using os⟩,rfl⟩
    · rintro ⟨j,⟨ja,os⟩,rfl⟩; exact ⟨⟨j,ja,rfl⟩,by simpa only [ec] using os⟩
  let read (v : V) := if h : ∃i,e i=v then cap h.choose else 0
  have eq (i : H) : read (e i)=cap i := by
    have h : ∃j,e j=e i := ⟨i,rfl⟩
    simp only [read,dif_pos h,e.injective h.choose_spec]
  have price_eq (i : H) (t : Finset H) : price (fun t : Finset H => t.map e) S p q (e i) t=paid C p q i t := by
    simp only [price,paid,Finset.mem_map',mixed_map,ec]
  obtain ⟨r,rc⟩ := red; obtain ⟨b,bc⟩ := blue
  obtain ⟨T,agree,loads,cut⟩ := grouped_cubic_box G P S kind (fun t : Finset H => t.map e) closed cubic rows
    ⟨e r,nc r,(ec _).mpr rc⟩ ⟨e b,nc b,fun h => (Finset.mem_compl.mp bc) ((ec _).mp h)⟩
    p q (fun t h => supply t ((mixed_map _).mp h)) read (by
      intro v h; obtain ⟨i,rfl⟩ := (coverV v).mp h; rw [eq]; exact two i) (by
      intro v h; obtain ⟨i,rfl⟩ := (coverV v).mp h
      simpa only [cross,Finset.card_map,price_eq,eq] using room i)
  exact ⟨T,fun i => (agree _ (nc i)).trans (ec i),
    fun i => (loads _ (nc i)).trans_eq (eq i),cut⟩
end RootLift2092
end
open Finset
open scoped Classical
noncomputable section
namespace RootModel2092
open Domination2092 RootHost2092 RootData2092 RootLayout2092 RootChildren2092 RootFibers2092
open ImmuneMixed2092 GroupedCut2092 RootLift2092
variable {V : Type*} [Fintype V] [DecidableEq V]

def rel {cs : List ℕ} (s : Data cs) : Core cs → Core cs → Prop
  | .inl _,.inl _ => False
  | .inl r,.inr i | .inr i,.inl r => s.mark r i
  | .inr i,.inr j => s.direct i j
def neighbors {cs : List ℕ} (s : Data cs) (i : Core cs) := Finset.univ.filter (rel s i)
def cap {cs : List ℕ} (C : Finset (Core cs)) (i : Core cs) : ℕ :=
  if .inl false∈C ∧ i∈frameIx cs then 1 else 2
def Good {cs : List ℕ} (s : Data cs) : Prop :=
  ∃ (C : Finset (Core cs)) (p q : Finset (Core cs)→ℕ),
    C.Nonempty ∧ .inl true∉C ∧ (∀t,mixed t C → s.mass t≤p t+q t) ∧
    ∀i,(opp (neighbors s i) (C:Set (Core cs)) i).card+(∑t : Finset (Core cs),paid C p q i t)≤cap C i

theorem orig {a b : V} {I : Type*} (lab : I ↪ W V) (off : ∀i,lab i∉frame a b) (i : I) :
    ∃v : V,liftV v=lab i := by
  cases e : lab i with
  | inl v => exact ⟨v,rfl⟩
  | inr j => exact False.elim (off i (e.symm ▸ inr_mem a b j))

def originalColumns {I : Type*} (col : I ↪ W V) (h : ∀i,∃v : V,liftV v=col i) : I ↪ V where
  toFun i := (h i).choose
  inj' := fun {i j} eq => col.injective ((h i).choose_spec.symm.trans ((congrArg liftV eq).trans (h j).choose_spec))

theorem source_cut (G : SimpleGraph V) (a b : V) (ab : a≠b) (bare : ¬G.Adj a b)
    (imm : graph_is_d_immune (host G a b) 2) {cs : List ℕ} (lab : Index cs ↪ W V)
    (lay : Realizes (host G a b) (frame a b) cs lab) :
    let K := host G a b; let S := frame a b
    let off := fun i => (mem_out.mp ((lay.range _).mpr ⟨i,rfl⟩)).2
    let col := columns a b ab lab off
    let s : Data cs := ⟨fun i j => decide (K.Adj (lab (.owner i)) (lab (.owner j))),
      fun r i => decide (K.Adj (col (.inl r)) (lab i)),fun t => (fiber K col t).card⟩
    Good s → ∃T : Finset V,b∉T ∧ graph_is_d_cut G 2 T ∧
      (a∈T → (G.neighborFinset a \ T).card≤1 ∧ (G.neighborFinset b ∩ T).card≤1) := by
  classical
  let K := host G a b; let S := frame a b
  have off (i) : lab i∉S := (mem_out.mp ((lay.range _).mpr ⟨i,rfl⟩)).2
  let col := columns a b ab lab off
  let s : Data cs := ⟨fun i j => decide (K.Adj (lab (.owner i)) (lab (.owner j))),
    fun r i => decide (K.Adj (col (.inl r)) (lab i)),fun t => (fiber K col t).card⟩
  change Good s → _
  intro good
  have rep (i : Core cs) : ∃v : V,liftV v=col i := by
    cases i with
    | inl r => cases r <;> exact ⟨_,rfl⟩
    | inr j => exact orig lab off j
  let e : Core cs ↪ V := originalColumns col rep
  have ec (i) : liftV (e i)=col i := (rep i).choose_spec
  have ea : e (.inl false)=a := liftV.injective (ec (.inl false))
  have eb : e (.inl true)=b := liftV.injective (ec (.inl true))
  have ns (u) (uc : u∈cubes K) : u∉S := by
    intro h; have f := core_high G ab h; have t := mem_cubes.mp uc
    change K.degree u=3 at t; change 4≤K.degree u at f; omega
  let P := Finset.univ.filter (fun v : V => liftV v∈cubes K)
  have pc (v : V) : v∈P ↔ liftV v∈cubes K := by simp [P]
  have pmap : P.map liftV=cubes K := by
    ext u; cases u with
    | inl v => change liftV v∈P.map liftV ↔ _; simp only [Finset.mem_map',pc]; rfl
    | inr j =>
      have no : Sum.inr j∉cubes K := fun h => ns _ h (inr_mem a b j)
      simp [liftV,no,Finset.mem_map]
  have complete := (host_columns G a b ab imm lab lay.range).1
  have fixed (v : V) : v∈Pᶜ ↔ ∃i,e i=v := by
    simp only [Finset.mem_compl,pc]
    constructor
    · intro nc
      by_cases va : v=a
      · exact ⟨.inl false,ea.trans va.symm⟩
      by_cases vb : v=b
      · exact ⟨.inl true,eb.trans vb.symm⟩
      have out : liftV v∈Domination2092.out K S := mem_out.mpr ⟨nc,fun h => ((inl_mem ..).mp h).elim va vb⟩
      obtain ⟨i,m⟩ := (lay.range _).mp out
      exact ⟨.inr i,liftV.injective ((ec (.inr i)).trans m)⟩
    · rintro ⟨i,rfl⟩; rw [ec]; cases i with
      | inl r =>
        intro h; apply ns _ h; cases r <;> simp [S,col,columns,columnMap]
      | inr i => exact (mem_out.mp ((lay.range _).mpr ⟨i,rfl⟩)).1
  let kind := fun v : V => mask K col (liftV v)
  have away {v : V} (outside : liftV v∉S) : v≠a ∧ v≠b := by
    simpa [S,not_or] using outside
  have source_adj (v w : V) (outside : liftV v∉S) : K.Adj (liftV v) (liftV w) ↔ G.Adj v w := by
    obtain ⟨va,vb⟩ := away outside
    rw [← K.mem_neighborFinset,show K.neighborFinset (liftV v)=_ from outside_row G va vb,Finset.mem_map',G.mem_neighborFinset]
  have O (i : Index cs) : liftV (e (.inr i))∉S := (ec _).symm ▸ off i
  have rows (u) (up : u∈P) : G.neighborFinset u=(kind u).map e := by
    have ou := ns _ ((pc _).mp up)
    apply (Finset.map_injective liftV)
    have h := full_mask K col complete ((pc _).mp up)
    obtain ⟨ua,ub⟩ := away ou
    rw [outside_row G ua ub] at h
    rw [Finset.map_map]
    have emb : e.trans liftV=col := Function.Embedding.ext (fun i => ec i)
    rw [emb]; exact h.symm
  have deg (u) (up : u∈P) : G.degree u≤3 := by
    have uc := (pc u).mp up
    obtain ⟨ua,ub⟩ := away (ns _ uc)
    have z := mem_cubes.mp uc
    change (host G a b).degree (liftV u)=3 at z
    rw [← SimpleGraph.card_neighborFinset_eq_degree,outside_row G ua ub,Finset.card_map,G.card_neighborFinset_eq_degree] at z
    exact z.le
  have size (t : Finset (Core cs)) : (slot P kind t).card=s.mass t := by
    have eq : (slot P kind t).map liftV=fiber K col t := by
      ext v; cases v with
      | inl x => change liftV x∈(slot P kind t).map liftV ↔ _; simp only [Finset.mem_map',slot,fiber,Finset.mem_filter,pc,kind]; rfl
      | inr j =>
        have no : Sum.inr j∉cubes K := fun h => ns _ h (inr_mem a b j)
        simp [slot,fiber,no,Finset.mem_map,liftV]
    exact (Finset.card_map _).symm.trans (congrArg Finset.card eq)
  have direct (i j : Core cs) : j∈neighbors s i ↔ G.Adj (e i) (e j) := by
    simp only [neighbors,Finset.mem_filter,Finset.mem_univ,true_and]
    cases i with
    | inl r =>
      cases j with
      | inl t => cases r <;> cases t <;> simp [rel,ea,eb,bare,G.adj_comm b a]
      | inr j =>
        change decide (K.Adj (col (.inl r)) (lab j))=true ↔ _
        rw [decide_eq_true_eq,K.adj_comm,G.adj_comm,← source_adj _ _ (O j),ec,ec]; rfl
    | inr i =>
      cases j with
      | inl t =>
        change decide (K.Adj (col (.inl t)) (lab i))=true ↔ _
        rw [decide_eq_true_eq,K.adj_comm,← source_adj _ _ (O i),ec,ec]; rfl
      | inr j =>
        rw [← source_adj _ _ (O i),ec,ec]
        change contact (fun p q => decide (K.Adj (lab (.owner p)) (lab (.owner q)))=true) i j ↔ K.Adj (lab i) (lab j)
        simpa only [decide_eq_true_eq] using (lay.edges i j).symm
  obtain ⟨C,p,q,red,right,supply,room⟩ := good
  obtain ⟨T,agree,loads,cut⟩ := of_indexed_box G P e C fixed deg kind rows (neighbors s) direct red
    ⟨.inl true,Finset.mem_compl.mpr right⟩ p q (fun t m => (size t).le.trans (supply t m)) (cap C)
    (fun i => by unfold cap; split <;> decide) room
  have aa : a∈T ↔ Sum.inl false∈C := ea ▸ agree (.inl false)
  have bb : b∉T := eb ▸ fun h => right ((agree (.inl true)).mp h)
  refine ⟨T,bb,cut,?_⟩; intro ar
  have ca := aa.mp ar
  have al := loads (.inl false); have bl := loads (.inl true)
  have arow : opp (G.neighborFinset a) (T:Set V) a=G.neighborFinset a \ T := by ext u; simp [opp,ar]
  have brow : opp (G.neighborFinset b) (T:Set V) b=G.neighborFinset b ∩ T := by ext u; simp [opp,bb]
  let cross := fun v : V => (opp (G.neighborFinset v) (T:Set V) v).card
  change cross (e (.inl false))≤_ at al
  change cross (e (.inl true))≤_ at bl
  rw [ea] at al; rw [eb] at bl
  change (opp (G.neighborFinset a) (T:Set V) a).card≤_ at al
  change (opp (G.neighborFinset b) (T:Set V) b).card≤_ at bl
  exact ⟨by simpa [arow,cap,ca,frameIx] using al,by simpa [brow,cap,ca,frameIx] using bl⟩
end RootModel2092
end
open Finset
open scoped Classical
noncomputable section
namespace RootFinite2092
open RootPeel2092
universe u
set_option maxHeartbeats 1500000 in
theorem reduce_bare_orders
    (finiteCase : ∀ {W : Type u} [Fintype W] [DecidableEq W], ∀ (G : SimpleGraph W) (a b : W),
      Fintype.card W∈orders → ¬RootHost2092.attachment G a b → a≠b → ¬G.Adj a b → dominated G a b → locked G a b → cheap G → splitRoot G a b)
    (n : ℕ) : ∀ {W : Type u} [Fintype W] [DecidableEq W], ∀ (G : SimpleGraph W) (a b : W),
      Fintype.card W=n → a≠b → ¬G.Adj a b → dominated G a b → locked G a b → cheap G → splitRoot G a b := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ G a b nsize ab bare dom lock cost
    by_cases attach : RootHost2092.attachment G a b
    swap
    · have h := (RootHost2092.rooted_orders G ab bare dom lock cost).resolve_right attach
      exact finiteCase G a b h attach ab bare dom lock cost
    obtain ⟨C,U,p,root,cOut,uOut,cs,us,rows,leaves⟩ := attach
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

open RootModel2092 RootData2092 RootLayout2092 Domination2092 RootHost2092
open RootLabel2092 RootChildren2092 RootFibers2092
def finite_incidence_cases := ∀ (cs : List ℕ) (shared n : ℕ), n∈orders → shared≤2 →
  cs∈bags 14 0 (14-6*shared) → admitted cs shared n →
  ∀ s : Data cs,Valid s shared → Good s

theorem from_incidence_models (cases : finite_incidence_cases)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a b : V)
    (ab : a≠b) (bare : ¬G.Adj a b) (dom : dominated G a b)
    (lock : locked G a b) (cost : cheap G) : splitRoot G a b := by
  refine reduce_bare_orders ?_ (Fintype.card V) G a b rfl ab bare dom lock cost
  intro W _ _ F l r order none lr non dom lock price
  let K := host F l r; let S := frame l r; let z := repeated K S
  have immune := no_cut F lr lock
  have sz : S.card=5 := frame_size lr
  have hn := Finset.card_le_univ S
  have sub : S⊆(cubes K)ᶜ := by
    intro v m; apply Finset.mem_compl.mpr; intro vc
    have a := core_high F lr m; have b := mem_cubes.mp vc
    change 4≤K.degree v at a; change K.degree v=3 at b; omega
  obtain ⟨f,cs,bag,cap,num,tally,owner⟩ := profile_in_finite_search F lr non dom lock price none
  obtain ⟨lab,lay⟩ := layout K immune (by omega) S sub cs f owner (bag_range bag) tally
  have v := read_model F l r lr immune lab lay
  have q := cases cs z (Fintype.card W) order cap bag num _ v
  obtain ⟨T,blue,cut,loads⟩ := source_cut F l r lr non immune lab lay q
  have red : l∈T := by by_contra h; exact lock T h blue cut
  obtain ⟨a,b⟩ := loads red
  have la : ImmuneMixed2092.opp (F.neighborFinset l) (T:Set W) l=F.neighborFinset l \ T := by
    ext j; simp [ImmuneMixed2092.opp,red]
  have rb : ImmuneMixed2092.opp (F.neighborFinset r) (T:Set W) r=F.neighborFinset r ∩ T := by
    ext j; simp [ImmuneMixed2092.opp,blue]
  exact ⟨T,red,blue,cut,by simpa only [RootPeel2092.cross,la] using a,by simpa only [RootPeel2092.cross,rb] using b⟩

end RootFinite2092
end

open scoped Classical in
open RootFinite2092 in
theorem two_root_balanced_split_follows_from_enumerated_cubic_incidence_data (h : RootFinite2092.finite_incidence_cases)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a b : V)
    (ab : a≠b) (bare : ¬G.Adj a b) (dom : dominated G a b) (lock : locked G a b)
    (price : cheap G) : splitRoot G a b := by
  exact RootFinite2092.from_incidence_models h G a b ab bare dom lock price
