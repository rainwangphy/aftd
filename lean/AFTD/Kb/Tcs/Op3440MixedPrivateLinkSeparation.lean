import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440ExactTrackCharge
import AFTD.Kb.Tcs.Op3440DisjointLinkParity
import AFTD.Kb.Tcs.Op3440ExteriorTourBudget
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.Op3440PinnedTourLayout
import AFTD.Kb.Tcs.Op3440EqualTourContacts
import AFTD.Kb.Tcs.Op3440MixedPermutationCost
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Support

/-!
# op3440_mixed_private_link_separation

Topic: graphs   Node: e11e2f345aa6

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1 and Section 2. Structural obstruction for the union of a longest path and a longest cycle. Uses the parity of pinned Hamilton decompositions from Cycles and edge colourings, Theorem 2.1, https://www.dpmms.cam.ac.uk/~agt2/HC.pdf, with a subdivision at each selected link. Compare op3440_mixed_intersection_connected_cycle_remainder.

Let P be a longest simple path and C a longest simple cycle of a graph, with at least two common vertices. Assume that at most one undirected edge of C has both endpoints on P, and that if such an edge exists then P and C have at least three common vertices. Index a family of pairwise vertex-disjoint simple paths by any finite type. Both endpoints of every indexed path belong to the symmetric difference of the vertex sets of P and C. This includes paths with both endpoints private to P, paths with both endpoints private to C, and paths with one of each. A path may have length zero. Every interior vertex of each indexed path lies outside both walks. There is a Boolean labeling of the vertices constant along each edge of P or C with both ends private to that walk, equal at the two ends of each added path, and equal at the two ends of P if both are outside C. Both labels occur on C outside P.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Cord
open Finset Shade
variable {V : Type*} [Fintype V] [DecidableEq V] {s : Bool → V → V}

lemma third (h : Orders s) (hn : 3 ≤ Fintype.card V) (d : Bool) (x : V) :
    s d (s d x) ≠ x := by
  intro he
  let T : Finset V := {x,s d x}
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card (s := T) (t := univ)
    (by rw [card_univ]; unfold T; rw [card_pair (h.ne d x)]; omega)
  let f (v : V) : ZMod 2 := if v ∈ T then 1 else 0
  have keep (v : V) : v ∈ T ↔ s d v ∈ T := by
    simp only [T,mem_insert,mem_singleton]
    constructor
    · rintro (rfl|rfl)
      · exact .inr rfl
      exact .inl he
    rintro (hh|hh)
    · exact .inr (h.inj d (hh.trans he.symm))
    exact .inl (h.inj d hh)
  have h0 := h.all d f x (fun v _ => by simp only [f,keep v]) z
  have hx : x ∈ T := mem_insert_self _ _
  simp [f,hz,hx] at h0

lemma alternate (h : Orders s) (r : V) (q : Bool → Bool × V) (hq : ∀ d, (q d).1 = d) :
    OP3440.Shade.pair (stars s) r q Prod.fst := by
  have ho := original h r
  have hb : balanced (stars s) q Prod.fst := ⟨hq,ho.1.2⟩
  refine ⟨hb,(tied_iff hb).mpr ?_⟩
  intro B hB e
  have hh := (tied_iff ho.1).mp ho.2 B hB
  exact (hh e).trans (by simpa only [hq] using (hh (q e.1)).symm)

lemma red_contact (h : Orders s) (r : V) (hn : 3 ≤ Fintype.card V) :
    ∃ (a z : V), (false,a) ∈ stars s r ∧ (false,a) ∈ stars s z ∧ z ≠ r ∧ z ≠ s true r := by
  by_cases he : s false r = s true r
  swap
  · exact ⟨r,s false r,first ..,second ..,(h.ne _ _).symm,he⟩
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective (h.inj false) r
  exact ⟨a,a,ha ▸ second s a false,first ..,fun e => h.ne false a (e.trans ha.symm),
    fun hx => third h hn false r (by rw [he,← hx,ha])⟩

lemma guard (h : Orders s) (r₀ : V) (Y : V → Prop)
    (thin : ∀ i, ¬ Y i → 3 ≤ Fintype.card V ∧ ∀ j, ¬ Y j → j = i) :
    ∃ (r : V) (q : Bool → Bool × V), (∀ d, q d ∈ stars s r) ∧
      OP3440.Shade.pair (stars s) r q Prod.fst ∧
      ∀ A, OP3440.Shade.pair (stars s) r q A → A ≠ Prod.fst →
        ∀ d, ∃ i, Y i ∧ decide (A (true,i) ≠ true) = d := by
  classical
  by_cases hy : ∀ i, Y i
  · refine ⟨r₀,pin r₀,first _ _,original h _,?_⟩
    intro A hA hn d
    cases d
    · have : A (true,r₀) = true := hA.1.1 true
      exact ⟨r₀,hy _,by simp [this]⟩
    obtain ⟨i,hi⟩ := blue_diff h A hA hn
    exact ⟨i,hy _,by simp [hi]⟩
  push Not at hy
  obtain ⟨r,hr⟩ := hy
  obtain ⟨h3,only⟩ := thin r hr
  obtain ⟨a,z,ha,hz,hzr,hzs⟩ := red_contact h r h3
  let q : Bool → Bool × V := fun d => (d,if d then r else a)
  have hq : ∀ d, q d ∈ stars s r := by
    intro d
    cases d
    · exact ha
    exact first _ _ _
  refine ⟨r,q,hq,alternate h _ _ (fun _ => rfl),?_⟩
  intro A hA hn d
  have blue : A (true,r) = true := hA.1.1 true
  have red : A (false,a) = false := hA.1.1 false
  cases d
  · let Z := atColor (stars s) Prod.fst z true
    have large : Z.card = 2 := (original h r).1.2 _ _
    obtain ⟨⟨i,v⟩,hv,hv'⟩ := exists_mem_notMem_of_card_lt_card
      (s := (atColor (stars s) A z false).erase (false,a)) (t := Z) (by
        rw [card_erase_of_mem (show (false,a) ∈ atColor (stars s) A z false from mem_filter.mpr ⟨hz,red⟩),large,hA.1.2]
        decide)
    obtain ⟨hv,hc⟩ := mem_filter.mp hv
    change i = true at hc
    subst i
    have hv0 : Y v := by
      by_contra h0
      have : v = r := only v h0
      subst v
      rcases (inc _ _).mp hv with hh|hh
      · exact hzr hh.symm
      exact hzs hh.symm
    have hv1 : A (true,v) ≠ false :=
      fun h0 => hv' (mem_erase.mpr ⟨by simp,mem_filter.mpr ⟨hv,h0⟩⟩)
    exact ⟨v,hv0,by simp [Bool.eq_true_of_not_eq_false hv1]⟩
  have altered : ∃ v, A (true,v) = false := by
    by_contra! h0
    apply hn
    funext e
    have eq : atColor (stars s) Prod.fst e.2 true = atColor (stars s) A e.2 true := by
      apply eq_of_subset_of_card_le
      · rintro ⟨i,v⟩ hi
        obtain ⟨hi,rfl⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi,Bool.eq_true_of_not_eq_false (h0 _)⟩
      rw [hA.1.2,(original h r).1.2]
    have hf : e ∈ stars s e.2 := first s _ _
    exact Bool.eq_iff_iff.mpr (by
      simpa only [atColor,mem_filter,hf,true_and] using
        (show e ∈ atColor (stars s) A e.2 true ↔ e ∈ atColor (stars s) Prod.fst e.2 true by rw [eq]))
  obtain ⟨v,hv⟩ := altered
  have hv0 : Y v := by
    by_contra h0
    rw [only v h0,blue] at hv
    contradiction
  exact ⟨v,hv0,by simp [hv]⟩

end OP3440.Cord

namespace OP3440.Cord
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong Cover Net Shade
variable {W : Type*} [DecidableEq W] {G : SimpleGraph W} {a b : W}
    {Q : G.Walk a b} {k : W → W} {X : Finset W}

lemma direct (hq : Q.IsPath) (t : Rim Q X k) {i : W} (hi : i ∈ X)
    (h : ¬ (strip Q i (k i)).Nonempty) :
    s(i,k i) ∈ Q.edges ∨ i = b ∧ k i = a := by
  apply eq_edge hq (t.mem _ hi) (t.mem _ (t.into _ hi))
  have hx := t.mem _ hi
  have := pos_lt _ hx
  have h1 := (span_pos hx (t.mem _ (t.into _ hi))).1
  by_contra! h0
  apply h
  by_cases he : pos Q i < Q.length
  · refine ⟨Q.getVert (pos Q i + 1),Q.getVert_mem_support _,lt_of_eq_of_lt ?_
      (show 1 < span Q i (k i) by omega)⟩
    rw [span,pos_get hq]
    split <;> omega
  refine ⟨a,Q.start_mem_support,lt_of_eq_of_lt ?_ (show 1 < span Q i (k i) by omega)⟩
  rw [span,pos_first]
  split <;> omega

end OP3440.Cord

namespace OP3440.Net
open SimpleGraph SimpleGraph.Walk Finset Reprice Shade
variable {W V E L : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph W} {p c : ℕ} {s : E → Bool → V}
    {N : Scene G p c V E} {a b : E} {x y : W} {U : Set W}

lemma ambiguity (hc : 2 ≤ c) (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ p)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (S : Finset L) (a b : L → E) (U : L → Set W) (x y : L → W) (H : Links N S a b U x y)
    (D : E → Bool) (hD : OP3440.Shade.pair N.I N.root N.pin D) :
    ∃ A, OP3440.Shade.pair N.I N.root N.pin A ∧ agree a b S A D ∧ A ≠ D := by
  classical
  by_contra! hn
  obtain ⟨T,hT,hm⟩ := isolate a b S D hD hn
  have ht : Links N T a b U x y :=
    ⟨fun j hj => H.link j (hT hj),fun i hi j hj => H.avoid i (hT hi) j (hT hj)⟩
  exact zero_ne_one ((op3440_disjoint_link_parity hc hP hC N T a b U x y ht).symm.trans hm)

lemma comparison [Fintype L] (hc : 2 ≤ c)
    (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ p)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (D : E → Bool) (hD : OP3440.Shade.pair N.I N.root N.pin D)
    (x y : L → W) (Q : ∀ i, G.Walk (x i) (y i)) (hq : ∀ i, (Q i).IsPath)
    (hd : ∀ i j, i ≠ j → (Q i).support.Disjoint (Q j).support)
    (hx : ∀ i, ∃ e, x i ∈ N.body e) (hy : ∀ i, ∃ e, y i ∈ N.body e)
    (hs : ∀ i, ∀ z ∈ (Q i).support, ∀ v, z ∉ N.room v)
    (ht : ∀ i, ∀ z ∈ (Q i).support, ∀ e, z ∈ N.body e → z = x i ∨ z = y i) :
    ∃ (A : E → Bool) (B : W → Bool), OP3440.Shade.pair N.I N.root N.pin A ∧ A ≠ D ∧
      (∀ e, ∀ z ∈ N.body e, B z = decide (A e ≠ D e)) ∧ (∀ i, B (x i) = B (y i)) := by
  classical
  choose a ha using hx
  choose b hb using hy
  let S := univ.filter (fun i => a i ≠ b i)
  let U (i) := {z | z ∈ (Q i).support}
  have H : Links N S a b U x y := by
    refine ⟨fun i hi => ⟨(mem_filter.mp hi).2,ha i,hb i,(Q i).start_mem_support,
      (Q i).end_mem_support,⟨Q i,hq i,fun _ h => h⟩,fun v => ?_,fun e z hz hu => ht i z hu e hz⟩,
      fun i _ j _ hn => Set.disjoint_left.mpr (fun _ h h' => hd _ _ hn h h')⟩
    exact Set.disjoint_left.mpr (fun z hz => hs _ z hz v)
  obtain ⟨A,hA,he,hn⟩ := ambiguity hc hP hC S a b U x y H D hD
  let B (z : W) := decide (∃ e, z ∈ N.body e ∧ A e ≠ D e)
  have claim (e : E) (z : W) (hz : z ∈ N.body e) : B z = decide (A e ≠ D e) := by
    have h : (∃ f, z ∈ N.body f ∧ A f ≠ D f) ↔ A e ≠ D e := by
      refine ⟨?_,fun h => ⟨e,hz,h⟩⟩
      rintro ⟨f,hf,he⟩
      have hf' : f = e := by
        by_contra hn
        exact Set.disjoint_left.mp (N.bodies f e hn) hf hz
      exact hf' ▸ he
    simp only [B,h]
  refine ⟨A,B,hA,hn,claim,?_⟩
  intro i
  rw [claim _ _ (ha i),claim _ _ (hb i)]
  by_cases hi : a i = b i
  · rw [hi]
  have hh := he i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  exact (by decide : ∀ i j l k : Bool, (i = j ↔ l = k) →
    decide (i ≠ l) = decide (j ≠ k)) _ _ _ _ hh

end OP3440.Net

namespace OP3440.Cord
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong Cover Net Shade
variable {W : Type*} [DecidableEq W] {G : SimpleGraph W} {u v w x y z : W}
    {P : G.Walk u v} {R : G.Walk x w} {C : G.Walk w w} {Y : Finset W} {j : W → W}
    {p c : ℕ}
variable {a b : W} {Q : G.Walk a b} {g k : W → W}
    {X : Finset W} (f : Rim P X g) (t : Rim Q X k)

include f in
lemma follows {T : W → Bool}
    (uni : ∀ i ∈ X, ∀ z ∈ strip P i (g i), ∀ w ∈ strip P i (g i), T z = T w)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hx' : x ∉ X) (hy' : y ∉ X)
    (h1 : span P x y = 1 ∨ span P y x = 1) : T x = T y := by
  rcases h1 with h1|h1
  · obtain ⟨i,hi,ha,hb⟩ := adjacent f hx hy hx' hy' h1
    exact uni _ hi _ ha _ hb
  obtain ⟨i,hi,ha,hb⟩ := adjacent f hy hx hy' hx' h1
  exact uni _ hi _ hb _ ha

include f in
lemma closes (hp : P.IsPath) (hu : u ∉ X) (hv : v ∉ X) :
    ∃ i ∈ X, v ∈ strip P i (g i) ∧ u ∈ strip P i (g i) := by
  apply adjacent f P.end_mem_support P.start_mem_support hv hu
  rw [span,pos_first,pos_last hp]
  split <;> omega

end OP3440.Cord

open SimpleGraph OP3440.Cord OP3440.Net Finset in
theorem op3440_mixed_private_link_separation {W L : Type*} [Fintype L] (G : SimpleGraph W)
    {u v w : W} (P : G.Walk u v) (hp : P.IsPath)
    (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hc : C.IsCycle)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ C.length)
    (hcommon : 2 ≤ {z : W | z ∈ P.support ∧ z ∈ C.support}.ncard)
    (hgap : ∀ a b, C.toSubgraph.Adj a b → a ∈ P.support → b ∈ P.support →
      3 ≤ {z : W | z ∈ P.support ∧ z ∈ C.support}.ncard ∧
      ∀ l m, C.toSubgraph.Adj l m → l ∈ P.support → m ∈ P.support → s(l,m) = s(a,b))
    (x y : L → W) (D : ∀ i, G.Walk (x i) (y i))
    (hd : ∀ i, (D i).IsPath)
    (hdis : ∀ i j, i ≠ j → (D i).support.Disjoint (D j).support)
    (hx : ∀ i, (x i ∈ P.support ↔ x i ∉ C.support))
    (hy : ∀ i, (y i ∈ P.support ↔ y i ∉ C.support))
    (hide : ∀ i, ∀ z ∈ (D i).support, z ≠ x i → z ≠ y i → z ∉ P.support ∧ z ∉ C.support) :
    ∃ B : W → Bool,
      (∀ a b, P.toSubgraph.Adj a b → a ∉ C.support → b ∉ C.support → B a = B b) ∧
      (∀ a b, C.toSubgraph.Adj a b → a ∉ P.support → b ∉ P.support → B a = B b) ∧
      (u ∉ C.support → v ∉ C.support → B u = B v) ∧
      (∀ i, B (x i) = B (y i)) ∧
      (∀ d, ∃ z ∈ C.support, z ∉ P.support ∧ B z = d) := by
  classical
  let X := P.support.toFinset ∩ C.support.toFinset
  have mem (z : W) : z ∈ X ↔ z ∈ P.support ∧ z ∈ C.support := by simp [X]
  have eq : {z : W | z ∈ P.support ∧ z ∈ C.support} = (X : Set W) :=
    Set.ext (fun z => (mem z).symm)
  rw [eq,Set.ncard_coe_finset] at hcommon
  obtain ⟨f,r⟩ := build (P := P) (fun z hz => ((mem z).mp hz).1) hcommon
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.card by omega)
  let r₀ : ↥X := ⟨a,ha⟩
  cases C with
  | nil => exact (hc.not_nil .nil).elim
  | cons e Q =>
    rename_i b
    have hq := ((SimpleGraph.Walk.cons_isCycle_iff Q e).mp hc).1
    have same (z : W) : z ∈ (SimpleGraph.Walk.cons e Q).support ↔ z ∈ Q.support := by
      rw [SimpleGraph.Walk.support_cons,List.mem_cons]
      exact ⟨fun h => h.elim (fun he => he.symm ▸ Q.end_mem_support) id,Or.inr⟩
    have sites (z : W) : z ∈ X ↔ z ∈ P.support ∧ z ∈ Q.support := by rw [mem,same]
    have outP (z : W) (hz : z ∉ P.support) : z ∉ X := fun h => hz ((mem _).mp h).1
    have outC (z : W) (hz : z ∉ (SimpleGraph.Walk.cons e Q).support) : z ∉ X :=
      fun h => hz ((mem _).mp h).2
    obtain ⟨g,t⟩ := build (P := Q) (fun z hz => ((sites z).mp hz).2) hcommon
    let Y (i : ↥X) := (OP3440.Cover.strip Q i (g i)).Nonempty
    have step (i : ↥X) (hn : ¬Y i) : (SimpleGraph.Walk.cons e Q).toSubgraph.Adj i (g i) := by
      apply SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr
      rw [SimpleGraph.Walk.edges_cons,List.mem_cons]
      rcases direct hq t i.2 hn with h|⟨h,h'⟩
      · exact Or.inr h
      left
      rw [h',h,Sym2.eq_swap]
    have thin (i : ↥X) (hn : ¬ Y i) : 3 ≤ Fintype.card ↥X ∧ ∀ j, ¬Y j → j = i := by
      obtain ⟨h3,he⟩ := hgap _ _ (step i hn) ((mem _).mp i.2).1
        ((mem _).mp (t.into _ i.2)).1
      rw [eq,Set.ncard_coe_finset] at h3
      have hc3 : 3 ≤ Fintype.card ↥X := by simpa using h3
      refine ⟨hc3,?_⟩
      intro j hj
      have hx := he _ _ (step j hj) ((mem _).mp j.2).1 ((mem _).mp (t.into _ j.2)).1
      rcases Sym2.eq_iff.mp hx with ⟨h,_⟩|⟨h,h'⟩
      · exact Subtype.ext h
      have he' : j = successors r t true i := Subtype.ext h
      have he'' : successors r t true j = i := Subtype.ext h'
      exact (third (orders r t) hc3 true i (he' ▸ he'')).elim
    obtain ⟨root,pin',pins,orig',protect⟩ := OP3440.Cord.guard (orders r t) r₀ Y thin
    obtain ⟨M,hI,_,hr,hbody,hroom⟩ := depict r t hp hq e
      (fun z hz hz' => (sites z).mpr ⟨hz,hz'⟩) hcommon root
    let N := { M with pin := pin', pins := by rw [hr,hI]; exact pins }
    have orig : OP3440.Shade.pair N.I N.root N.pin Prod.fst := by
      change OP3440.Shade.pair M.I M.root pin' Prod.fst
      rw [hI,hr]
      exact orig'
    change N.body = walls r t at hbody
    change ∀ v, N.room v = {v.val} at hroom
    have chooseTrack (z) (hz : z ∈ P.support ↔ z ∉ (SimpleGraph.Walk.cons e Q).support) :
        ∃ i, z ∈ N.body i := by
      rw [hbody]
      by_cases h : z ∈ P.support
      · obtain ⟨i,hi,hs⟩ := contains r h (outC _ (hz.mp h))
        exact ⟨(false,⟨i,hi⟩),hs⟩
      have h' := (same z).mp (of_not_not (fun h0 => h (hz.mpr h0)))
      obtain ⟨i,hi,hs⟩ := contains t h' (outP _ h)
      exact ⟨(true,⟨i,hi⟩),hs⟩
    have atSite (i) (z) (hz : z ∈ (D i).support) (v : ↥X) : z ∉ N.room v := by
      rw [hroom,Set.mem_singleton_iff]
      intro he
      obtain ⟨h1,h2⟩ := (mem z).mp (he.symm ▸ v.2)
      by_cases hx' : z = x i
      · rw [hx'] at h1 h2
        exact ((hx i).mp h1) h2
      by_cases hy' : z = y i
      · rw [hy'] at h1 h2
        exact ((hy i).mp h1) h2
      exact (hide i z hz hx' hy').1 h1
    have clean (i) (z) (hz : z ∈ (D i).support) (l) (hl : z ∈ N.body l) :
        z = x i ∨ z = y i := by
      rw [hbody] at hl
      by_contra! hn
      have h0 := hide i z hz hn.1 hn.2
      exact (clear r t l z hl).2.elim h0.1 (fun h => h0.2 ((same z).mpr h))
    have hc2 : 2 ≤ Q.length+1 := (show 2 ≤ 3 by decide).trans hc.three_le_length
    obtain ⟨A,B,hA,hn,constant,links⟩ := comparison hc2 hP hC _ orig x y D hd hdis
      (fun i => chooseTrack _ (hx i)) (fun i => chooseTrack _ (hy i)) atSite clean
    rw [hbody] at constant
    change OP3440.Shade.pair M.I M.root pin' A at hA
    rw [hI,hr] at hA
    have red (i) (hi : i ∈ X) (z) (hz : z ∈ OP3440.Cover.strip P i (f i))
        (w) (hw : w ∈ OP3440.Cover.strip P i (f i)) : B z = B w :=
      (constant (false,⟨i,hi⟩) _ hz).trans (constant (false,⟨i,hi⟩) _ hw).symm
    have blue (i) (hi : i ∈ X) (z) (hz : z ∈ OP3440.Cover.strip Q i (g i))
        (w) (hw : w ∈ OP3440.Cover.strip Q i (g i)) : B z = B w :=
      (constant (true,⟨i,hi⟩) _ hz).trans (constant (true,⟨i,hi⟩) _ hw).symm
    have ends (hf : b ∉ X) (hg : w ∉ X) : B w = B b := by
      obtain ⟨i,hi,hu,hv⟩ := closes t hq hf hg
      exact blue _ hi _ hu _ hv
    refine ⟨B,?_,?_,?_,links,?_⟩
    · intro l m hlm hl hm
      obtain ⟨h1,h2,h3⟩ := edge hp (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hlm)
      exact follows r red h1 h2 (outC _ hl) (outC _ hm) h3
    · intro l m hlm hl hm
      have hh := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hlm
      rw [SimpleGraph.Walk.edges_cons,List.mem_cons] at hh
      rcases hh with he|he
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ends (outP _ hm) (outP _ hl)
        exact (ends (outP _ hl) (outP _ hm)).symm
      obtain ⟨h1,h2,h3⟩ := edge hq he
      exact follows t blue h1 h2 (outP _ hl) (outP _ hm) h3
    · intro hu hv
      obtain ⟨i,hi,hw,hz⟩ := closes r hp (outC _ hu) (outC _ hv)
      exact red _ hi _ hz _ hw
    intro d
    obtain ⟨i,hy,hi⟩ := protect A hA hn d
    obtain ⟨z,hz⟩ := hy
    have hc' := (same _).mpr hz.1
    refine ⟨z,hc',fun h0 => strip_out t i.property hz ((mem z).mpr ⟨h0,hc'⟩),?_⟩
    exact (constant (true,i) z hz).trans hi
