import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440SwitchingIncidenceTest
import AFTD.Kb.Tcs.Op3440MatchingSupport
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440ExactTrackCharge
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne
import AFTD.Kb.Tcs.Op3440ExteriorTourBudget
import AFTD.Kb.Tcs.Op3440DisjointLinkParity
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Support

/-!
# op3440_blue_twin_reduction

Topic: graphs   Node: 97a0d27c36a3

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1 and Section 2. Clean links between tracks of complementary tours for op3440_detour_cummerbund_common_vertices.

Suppose a finite k-connected graph with k at least eight has a longest path P and longest cycle C with fewer than k common vertices, no two consecutive on C. Then their common set has size at least two. On this set there are two cyclic orders and a simple graph on their directed steps. All blue steps and all red steps parallel to blue ones, allowing reversal, lie in the same connected component. No nonempty matching admits the two-color switching pattern of op3440_switching_incidence_test.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Cord
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong Cover Net Shade
variable {W : Type*} [DecidableEq W] {G : SimpleGraph W} {u v w x y z : W}
    {P : G.Walk u v} {R : G.Walk x w} {C : G.Walk w w} {Y : Finset W} {j : W → W}
    {p c : ℕ}
variable {a b : W} {Q : G.Walk a b} {g k : W → W}
    {X : Finset W} (f : Rim P X g) (t : Rim Q X k)

def required {V : Type*} (s : Bool → V → V) (e : Bool × V) : Prop :=
  e.1 = true ∨ ∃ v, (e.2 = v ∧ s e.1 e.2 = s true v) ∨
    (e.2 = s true v ∧ s e.1 e.2 = v)

def spans {V : Type*} (s : Bool → V → V) (F : SimpleGraph (Bool × V)) : Prop :=
  ∀ e l, required s e → required s l → F.Reachable e l

def immobile {V : Type*} [DecidableEq V] [Fintype V]
    (s : Bool → V → V) (F : SimpleGraph (Bool × V)) : Prop :=
  ∀ S : Finset ((Bool × V) × (Bool × V)), S.Nonempty →
    (∀ i ∈ S, F.Adj i.1 i.2) → matching S →
    ∀ H, ¬ Flag.Turn (stars s) S Prod.fst Prod.snd H

lemma positive_strip (hp : P.IsPath) (hx : x ∈ P.support) (h : 2 ≤ span P x y) :
    (strip P x y).Nonempty := by
  have := pos_lt _ hx
  by_cases he : pos P x < P.length
  · refine ⟨P.getVert (pos P x + 1),P.getVert_mem_support _,lt_of_eq_of_lt ?_ h⟩
    rw [span,pos_get hp]
    split <;> omega
  refine ⟨u,P.start_mem_support,lt_of_eq_of_lt ?_ h⟩
  rw [span,pos_first]
  split <;> omega

lemma step_length {x y z : W} {T : G.Walk x y} (hz : z ∈ runSet T) : 2 ≤ T.length := by
  obtain ⟨ha,hb,hc⟩ := hz
  obtain ⟨l,q,rfl⟩ := mem_support_iff_exists_append.mp ha
  have hl : l.length ≠ 0 := fun he => hb (eq_of_length_eq_zero he).symm
  have hq : q.length ≠ 0 := fun he => hc (eq_of_length_eq_zero he)
  rw [length_append]
  omega

lemma needed (hP : Long P) (hq : Q.IsPath) (adj : G.Adj b a)
    (hm : ∀ x, ∀ T : G.Walk x x, T.IsCycle → T.length ≤ P.length+1)
    (h : ∀ z ∈ P.support, z ∈ Q.support → z ∈ X)
    (hblue : ∀ i ∈ X, (strip Q i (k i)).Nonempty)
    (i : Bool × ↥X) (hi : required (successors f t) i) : (walls f t i).Nonempty := by
  rcases i with ⟨d,i⟩
  cases d
  swap
  · exact hblue i i.2
  obtain ⟨j,hj⟩ := hi.resolve_left (by simp)
  have jump : Jump P j (k j) 0 := by
    have th := blue_step hq adj (t.mem _ j.2) (t.mem _ (t.into _ j.2)) (t.ne _ j.2) P.length
    rcases th with ⟨q,hq',he,_⟩|⟨hh,_⟩
    swap
    · contradiction
    obtain ⟨z,hz⟩ := hblue _ j.2
    rw [← he] at hz
    refine ⟨q,hq',step_length hz,?_⟩
    intro u hu hu'
    by_contra! hn
    have hs : u ∈ strip Q j (k j) := he ▸ (show u ∈ runSet q from ⟨hu,hn.1,hn.2⟩)
    exact strip_out t j.property hs (h u hu' hs.1)
  have hj' : Jump P i (g i) 0 := by
    rcases hj with ⟨ha,hb⟩|⟨ha,hb⟩
    · have ha' : (i : W) = j.val := congrArg Subtype.val ha
      have hb' : g i = k j := congrArg Subtype.val hb
      rw [hb',ha']
      exact jump
    have ha' : (i : W) = k j := congrArg Subtype.val ha
    have hb' : g i = j.val := congrArg Subtype.val hb
    rw [hb',ha']
    exact jump.rev
  exact positive_strip hP.1 (f.mem _ i.2)
    (span_jump hP hm (f.mem _ i.2) (f.mem _ (f.into _ i.2)) (f.ne _ i.2) hj')

lemma traverses [Fintype W] {l : ℕ} (hG : simple_graph_is_k_connected G l)
    (hl : X.card < l) (x y : W) (hx : x ∉ X) (hy : y ∉ X) :
    ∃ q : G.Walk x y, ∀ z ∈ q.support, z ∉ X := by
  let U := (X : Set W)ᶜ
  let g : (G.induce U) →g G := (Embedding.induce U).toHom
  obtain ⟨q⟩ := (hG.2 X hl).preconnected ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨q.map g,?_⟩
  intro z hz
  have hz' : z ∈ List.map g q.support :=
    (congrArg (fun L : List W => z ∈ L) (SimpleGraph.Walk.support_map g q)).mp hz
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hz'
  exact d.2

lemma atLeastTwo [Fintype W] {l : ℕ} (hl : 8 ≤ l)
    (hG : simple_graph_is_k_connected G l)
    (hp : P.IsPath) (hP : ∀ a b, ∀ T : G.Walk a b, T.IsPath → T.length ≤ P.length)
    (hc : C.IsCycle) (hC : ∀ z, ∀ T : G.Walk z z, T.IsCycle → T.length ≤ C.length) :
    2 ≤ {z : W | z ∈ P.support ∧ z ∈ C.support}.ncard := by
  have hl' : 2 ≤ l := by omega
  have h1 := op3440_k_connected_longest_cycle_length_gt G l hl' hG C hc hC
  have h2 := op3440_longest_cycle_length_le_longest_path_length_add_one G P hP C hc
  have ab := op3440_fixed_path_cycle_three_fifths G l hl' hG P hp (hP _ _) (by omega) C hc hC
  let m := {z : W | z ∈ P.support ∧ z ∈ C.support}.ncard
  change 2 ≤ m
  change (l-m) * (l-m - (m+1)) * (l-m-2*(m+1)) ≤ 6*(m+1)^2*m*(m-1)*(m-2) at ab
  by_contra! h
  have hp' : 0 < (l-m) * (l-m - (m+1)) * (l-m-2*(m+1)) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  rw [show m-2=0 by omega,mul_zero] at ab
  omega

end OP3440.Cord

open Finset SimpleGraph OP3440.Cord OP3440.Net in
theorem op3440_blue_twin_reduction {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (k : ℕ) (hk : 8 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : W} (P : G.Walk u v) (hp : P.IsPath)
    (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hc : C.IsCycle)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ C.length)
    (hgap : ∀ a b, C.toSubgraph.Adj a b → a ∈ P.support → b ∉ P.support)
    (hdef : {z : W | z ∈ P.support ∧ z ∈ C.support}.ncard < k) :
    let X := P.support.toFinset ∩ C.support.toFinset
    2 ≤ X.card ∧
      ∃ (s : Bool → ↥X → ↥X) (F : SimpleGraph (Bool × ↥X)),
        Orders s ∧ spans s F ∧ immobile s F := by
  classical
  let X := P.support.toFinset ∩ C.support.toFinset
  have mem (z : W) : z ∈ X ↔ z ∈ P.support ∧ z ∈ C.support := by simp [X]
  have eq : {z : W | z ∈ P.support ∧ z ∈ C.support} = (X : Set W) :=
    Set.ext (fun z => (mem z).symm)
  have hs := atLeastTwo hk hG hp hP hc hC
  rw [eq,Set.ncard_coe_finset] at hdef hs
  refine ⟨hs,?_⟩
  obtain ⟨f,r⟩ := build (P := P) (fun z hz => ((mem z).mp hz).1) hs
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.card by omega)
  let root : ↥X := ⟨a,ha⟩
  have hl := op3440_longest_cycle_length_le_longest_path_length_add_one G P hP C hc
  cases C with
  | nil => exact (hc.not_nil .nil).elim
  | cons e Q =>
    rename_i b
    have hq := ((SimpleGraph.Walk.cons_isCycle_iff Q e).mp hc).1
    have sites (z : W) : z ∈ X ↔ z ∈ P.support ∧ z ∈ Q.support := by
      rw [mem,SimpleGraph.Walk.support_cons,List.mem_cons]
      have he : z = w → z ∈ Q.support := fun he => he.symm ▸ Q.end_mem_support
      tauto
    have common (z) (hz : z ∈ P.support) (hz' : z ∈ Q.support) :=
      (sites z).mpr ⟨hz,hz'⟩
    obtain ⟨g,t⟩ := build (P := Q) (fun z hz => ((sites z).mp hz).2) hs
    obtain ⟨N,hI,_,_,hbody,hroom⟩ := depict r t hp hq e common hs root
    have nogap (z) (hz : z ∈ X) (l) (hl : l ∈ X) : s(z,l) ∉ Q.edges := by
      intro he
      apply hgap z l _ ((mem _).mp hz).1 ((mem _).mp hl).1
      exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr (by
        rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he)
    have headgap (hw : w ∈ X) (hb : b ∈ X) : False := by
      apply hgap w b _ ((mem _).mp hw).1 ((mem _).mp hb).1
      exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr (by simp)
    have blue (i) (hi : i ∈ X) := OP3440.Cord.nonempty hq t nogap headgap hi
    have active (i) (hi : required (successors r t) i) : (N.body i).Nonempty := by
      rw [hbody]
      exact needed r t ⟨hp,hP _ _⟩ hq e (fun z q h => (hC z q h).trans hl) common blue _ hi
    have hc2 : 2 ≤ Q.length+1 := (show 2 ≤ 3 by decide).trans hc.three_le_length
    obtain ⟨F,_,walk,stable⟩ := op3440_matching_support hc2 hP hC N
    refine ⟨successors r t,F,orders r t,?_,?_⟩
    · intro i j hi hj
      obtain ⟨x,hx⟩ := active _ hi
      obtain ⟨y,hy⟩ := active _ hj
      have off (l) (z) (hz : z ∈ N.body l) : z ∉ X := by
        rw [hbody] at hz
        exact (clear r t l z hz).1
      obtain ⟨q,hq'⟩ := traverses hG hdef _ _ (off _ _ hx) (off _ _ hy)
      apply walk i j _ hx _ hy q
      intro z hz i
      rw [hroom,Set.mem_singleton_iff]
      exact fun he => hq' z hz (he.symm ▸ i.property)
    intro S hS hF hM H
    rw [← hI]
    exact op3440_switching_incidence_test _ S Prod.fst Prod.snd hS
      ⟨fun i hi => (hF i hi).ne,hM⟩ (stable S hF hM).2 H
