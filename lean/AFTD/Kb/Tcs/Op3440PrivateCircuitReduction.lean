import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440IncidentParitySpace
import AFTD.Kb.Tcs.Op3440BlueTwinReduction
import AFTD.Kb.Tcs.Op3440SwitchingIncidenceTest
import AFTD.Kb.Tcs.Op3440MatchingSupport
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440ExactTrackCharge
import AFTD.Kb.Tcs.Op3440MixedPermutationCost
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne
import AFTD.Kb.Tcs.Op3440MixedIntersectionConnectedCycleRemainder
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440DisjointLinkParity
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Op3440ExteriorTourBudget
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Support

/-!
# op3440_private_circuit_reduction

Topic: graphs   Node: e2262bb55618

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1 and Section 2. Clean links between tracks of complementary tours for op3440_detour_cummerbund_common_vertices.

Let P be a longest path and C a longest cycle in a finite k-connected graph for k at least eight. Write C as an edge followed by a simple path Q back to its start. Suppose the set X of vertices common to P and C has size less than k. Assume X has at least two sites. Take the respective next-site maps on X in the cyclic orders of P and Q, with P closed by one artificial step and Q closed by the cycle edge. Call a directed step occupied if it contains a private vertex in its open interval. No simple circuit of the resulting multigraph of steps, including a circuit using only some sites or two parallel steps, contains every occupied step. There is a simple graph on all steps with edges only between occupied steps, with every two occupied steps connected, in which no nonempty matching admits a switch as defined in op3440_switching_incidence_test.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Trace
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong Cover Net Shade Cord
variable {W : Type*} [DecidableEq W] {G : SimpleGraph W} {u v a b x y z : W}
    {P : G.Walk u v} {Q : G.Walk a b} {X : Finset W} {j g : W → W}

lemma segment (hp : P.IsPath) (hx : x ∈ runSet P) (hy : y ∈ runSet P)
    (he : pos P x ≤ pos P y) : ∃ q : G.Walk x y, ∀ z ∈ q.support, z ∈ runSet P := by
  obtain ⟨q,_,_,h⟩ := exact_slice hp hx.1 hy.1 he
  refine ⟨q,fun z hz => ?_⟩
  obtain ⟨hz',hl,hu⟩ := (h _).mp hz
  refine ⟨hz',?_,?_⟩
  · rintro rfl
    exact hx.2.1 (idx hx.1 P.start_mem_support (le_antisymm hl (by rw [pos_first]; omega)))
  rintro rfl
  have := pos_lt _ hy.1
  exact hy.2.2 (idx hy.1 P.end_mem_support (le_antisymm (by rw [pos_last hp]; omega) hu))

lemma strip_walk (hq : Q.IsPath) (adj : G.Adj b a) (t : Rim Q X g) {i : W}
    (hi : i ∈ X) (hx : x ∈ strip Q i (g i)) (hy : y ∈ strip Q i (g i)) :
    ∃ q : G.Walk x y, ∀ z ∈ q.support, z ∈ strip Q i (g i) := by
  rcases blue_step hq adj (t.mem _ hi) (t.mem _ (t.into _ hi)) (t.ne _ hi) 0 with
    ⟨T,hT,ht,_⟩|⟨hf,_⟩
  swap
  · contradiction
  rw [← ht] at hx hy ⊢
  rcases le_total (pos T x) (pos T y) with he|he
  · exact segment hT hx hy he
  obtain ⟨q,hq'⟩ := segment hT hy hx he
  exact ⟨q.reverse,fun z hz => hq' z (by simpa using hz)⟩

lemma large (hp : P.IsPath) (r : Rim P X j) (hl : X.card < P.length+1) :
    ∃ i : ↥X, (strip P i (j i)).Nonempty := by
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card (s := X) (t := P.support.toFinset)
    (by rw [List.toFinset_card_of_nodup hp.support_nodup,length_support]; exact hl)
  obtain ⟨i,hi,h⟩ := contains r (List.mem_toFinset.mp hz) hn
  exact ⟨⟨i,hi⟩,z,h⟩

def blanks (P : G.Walk u v) (X : Finset W) (j : W → W) : Finset ↥X :=
  univ.filter fun i => span P i.val (j i) = 1

lemma full (hp : P.IsPath) (r : Rim P X j) (i : ↥X) (hi : i ∉ blanks P X j) :
    (strip P i (j i)).Nonempty := by
  apply positive_strip hp (r.mem _ i.2)
  have := (span_pos (r.mem _ i.2) (r.mem _ (r.into _ i.2))).1
  simp [blanks] at hi
  omega

lemma occupied_nonblank (r : Rim P X j) (i : ↥X) (h : z ∈ strip P i (j i)) : i ∉ blanks P X j := by
  intro hi
  have := (span_pos (r.mem _ i.2) h.1).1
  exact (lt_of_lt_of_eq h.2 (mem_filter.mp hi).2).not_ge this

lemma misses [Fintype W] {k : ℕ} (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    (hp : P.IsPath) (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ P.length)
    (e : G.Adj b a) (hc : (Q.cons e).IsCycle)
    (hC : ∀ a, ∀ R : G.Walk a a, R.IsCycle → R.length ≤ (Q.cons e).length)
    (sites : ∀ z, z ∈ X ↔ z ∈ P.support ∧ z ∈ Q.support)
    (hdef : X.card < k) (t : Rim Q X g) :
    (blanks Q X g).card + 2 ≤ X.card := by
  have eq : {z : W | z ∈ P.support ∧ z ∈ (Q.cons e).support} = (X : Set W) := by
    ext z
    change z ∈ P.support ∧ z ∈ (Q.cons e).support ↔ z ∈ X
    rw [sites,support_cons,List.mem_cons]
    have he : z = b → z ∈ Q.support := fun he => he.symm ▸ Q.end_mem_support
    tauto
  by_contra! hn
  apply hdef.not_ge
  rw [← Set.ncard_coe_finset,← eq]
  apply op3440_mixed_intersection_connected_cycle_remainder G k hk hG P hp hP _ hc hC
  intro x hx hx' y hy hy'
  have inn (z) (hz : z ∈ (Q.cons e).support) (hz' : z ∉ P.support) :
      ∃ i : ↥X, z ∈ strip Q i (g i) := by
    have hzq : z ∈ Q.support := by
      rw [support_cons,List.mem_cons] at hz
      rcases hz with h|h
      · exact h.symm ▸ Q.end_mem_support
      exact h
    obtain ⟨i,hi,h⟩ := contains t hzq (fun hh => hz' ((sites z).mp hh).1)
    exact ⟨⟨i,hi⟩,h⟩
  obtain ⟨i,hi⟩ := inn _ hx hx'
  obtain ⟨l,hl⟩ := inn _ hy hy'
  have he : i = l := by
    by_contra hne
    have hsub : ({i,l} : Finset ↥X) ⊆ univ \ blanks Q X g := by
      intro y hy
      rcases mem_insert.mp hy with h|h
      · subst y; exact mem_sdiff.mpr ⟨mem_univ _,occupied_nonblank t i hi⟩
      obtain rfl := mem_singleton.mp h
      exact mem_sdiff.mpr ⟨mem_univ _,occupied_nonblank t _ hl⟩
    have := card_le_card hsub
    rw [card_pair hne,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe] at this
    omega
  subst l
  obtain ⟨q,hq⟩ := strip_walk ((cons_isCycle_iff Q e).mp hc).1 e t i.2 hi hl
  exact ⟨q,fun z hz hz' => strip_out t i.2 (hq z hz)
    ((sites z).mpr ⟨hz',(hq z hz).1⟩)⟩

end OP3440.Trace

namespace OP3440.Trace
open Finset SimpleGraph Cord Cover Net
lemma expose {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (k : ℕ) (hk : 8 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v a b : W} (P : G.Walk u v) (hp : P.IsPath)
    (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ P.length)
    (e : G.Adj b a) (Q : G.Walk a b) (hc : (Q.cons e).IsCycle)
    (hC : ∀ a, ∀ R : G.Walk a a, R.IsCycle → R.length ≤ (Q.cons e).length)
    (X : Finset W) (sites : ∀ z, z ∈ X ↔ z ∈ P.support ∧ z ∈ Q.support)
    (hdef : X.card < k) {j g : W → W} (r : Rim P X j) (t : Rim Q X g) (z : Bool × ↥X) :
    ∃ N : Scene G P.length (Q.length+1) ↥X (Bool × ↥X),
      N.I = stars (successors r t) ∧ N.body = walls r t ∧ (∀ v, N.room v = {v.val}) ∧
      (∀ d, ∃ i, (N.body (d,i)).Nonempty) ∧
      (∀ i l, (N.body i).Nonempty → (N.body l).Nonempty → (graph N).Reachable i l) := by
  classical
  have h2 : 2 ≤ k := by omega
  have count := atLeastTwo hk hG hp hP hc hC
  have eq : {z : W | z ∈ P.support ∧ z ∈ (Q.cons e).support} = (X : Set W) := by
    ext l
    change l ∈ P.support ∧ l ∈ (Q.cons e).support ↔ l ∈ X
    rw [sites,SimpleGraph.Walk.support_cons,List.mem_cons]
    have he : l = b → l ∈ Q.support := fun he => he.symm ▸ Q.end_mem_support
    tauto
  rw [eq,Set.ncard_coe_finset] at count
  have common (x) (hx : x ∈ P.support) (hy : x ∈ Q.support) := (sites x).mpr ⟨hx,hy⟩
  have hq := ((SimpleGraph.Walk.cons_isCycle_iff Q e).mp hc).1
  obtain ⟨N,hI,_,_,hbody,hroom⟩ := depict r t hp hq e common count z.2
  have hc2 : 2 ≤ Q.length+1 := (show 2 ≤ 3 by decide).trans hc.three_le_length
  have long : k < Q.length+1 := op3440_k_connected_longest_cycle_length_gt G k h2 hG _ hc hC
  have bigger : Q.length+1 ≤ P.length+1 :=
    op3440_longest_cycle_length_le_longest_path_length_add_one G P hP _ hc
  have active : ∀ d, ∃ i, (N.body (d,i)).Nonempty := by
    rw [hbody]
    intro d
    cases d
    · exact large hp r (by omega)
    exact large hq t (by omega)
  have join : ∀ i l, (N.body i).Nonempty → (N.body l).Nonempty →
      (OP3440.Net.graph N).Reachable i l := by
    rintro i l ⟨x,hx⟩ ⟨y,hy⟩
    have off (m) (z) (hz : z ∈ N.body m) : z ∉ X := by
      rw [hbody] at hz
      exact (clear r t m z hz).1
    obtain ⟨q,hq'⟩ := traverses hG hdef _ _ (off _ _ hx) (off _ _ hy)
    rw [← OP3440.Net.ours hx,← OP3440.Net.ours hy]
    apply OP3440.Net.go q
    intro l hl v
    rw [hroom,Set.mem_singleton_iff]
    exact fun he => hq' l hl (he.symm ▸ v.property)
  exact ⟨N,hI,hbody,hroom,active,join⟩
end OP3440.Trace

namespace OP3440.Trace
open Finset SimpleGraph SimpleGraph.Walk Shade Net Cord
variable {V E W : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph W} {p c : ℕ} {I : V → Finset E} {r : V} {q : Bool → E}
    {s : Bool → V → V} {z : E} {N : Scene G p c V E}

def inside (I : V → Finset E) (Z : Set E) : Prop :=
  ∃ n : ℕ, ∃ (x : Fin (n+1) → V) (f : Fin (n+1) → E),
    Function.Injective x ∧ Function.Injective f ∧
    (∀ i, x i ≠ x (i+1)) ∧ (∀ i, f i ∈ I (x i)) ∧
    (∀ i, f i ∈ I (x (i+1))) ∧ ∀ e ∈ Z, ∃ i, f i = e

lemma vacant_charge (hp : c ≤ p+1) (e : E) (hn : ¬(N.body e).Nonempty) : N.cost e ≤ 1 := by
  classical
  obtain ⟨x,y,hne,h⟩ := card_eq_two.mp (N.ends e)
  have hx : e ∈ N.I x := (mem_filter.mp (by rw [h]; simp :
    x ∈ univ.filter (fun v => e ∈ N.I v))).2
  have hy : e ∈ N.I y := (mem_filter.mp (by rw [h]; simp :
    y ∈ univ.filter (fun v => e ∈ N.I v))).2
  rcases N.track _ _ _ hne hx hy with ⟨Q,hQ,hb,hl⟩|⟨_,a,b,L,R,hL,hR,_,hb,hl⟩
  · have hsub : Q.support.toFinset ⊆ {N.tip x e,N.tip y e} := by
      intro u hu
      by_contra hh
      simp only [mem_insert,mem_singleton,not_or] at hh
      exact hn ⟨u,by rw [← hb]; exact ⟨List.mem_toFinset.mp hu,hh.1,hh.2⟩⟩
    have h1 := (card_le_card hsub).trans (card_insert_le _ _)
    rw [List.toFinset_card_of_nodup hQ.support_nodup,length_support,card_singleton] at h1
    omega
  have ha : a = N.tip x e := by
    by_contra hh
    exact hn ⟨a,by rw [← hb]; exact .inl ⟨L.end_mem_support,hh⟩⟩
  have hh : b = N.tip y e := by
    by_contra he
    exact hn ⟨b,by rw [← hb]; exact .inr ⟨R.end_mem_support,he⟩⟩
  subst a b
  rw [isPath_iff_eq_nil.mp hL,isPath_iff_eq_nil.mp hR,length_nil,length_nil] at hl
  omega

lemma not_inside (hc : 2 ≤ c) (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ p)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (hp : c ≤ p+1) (hs : Fintype.card E ≤ c) (y : V → W)
    (hroom : ∀ v, N.room v = {y v}) :
    ¬inside N.I {e | (N.body e).Nonempty} := by
  classical
  rintro ⟨n,x,f,hx,hf,hne,h1,h2,covers⟩
  have tip (v e) (he : e ∈ N.I v) : N.tip v e = y v := by
    have := N.gate _ _ he
    rwa [hroom,Set.mem_singleton_iff] at this
  have gate (v) : y v ∈ N.room v := by rw [hroom]; exact Set.mem_singleton _
  have hinj : Function.Injective (fun i => y (x i)) := by
    intro i j he
    by_contra hn
    change y (x i) = y (x j) at he
    exact Set.disjoint_left.mp (N.rooms _ _ (hx.ne hn)) (gate _) (he.symm ▸ gate (x j))
  have ht (i) := (N.track _ _ _ (hne i) (h1 i) (h2 i)).mix
  have hm := op3440_mixed_permutation_cost hc hP hC _ hinj (fun i => N.body (f i))
    (fun i j => Set.disjoint_left.mp (N.sep _ _) (gate _))
    (fun i j hn => N.bodies _ _ (hf.ne hn)) (fun i => N.cut (f i))
    (fun i j hi hj => hf (N.once _ _ hi hj)) (fun i => N.cost (f i)) (fun i => by
      have t := ht i
      rwa [tip _ _ (h1 i),tip _ _ (h2 i)] at t)
  let A := univ.image f
  have hu : (∑ e ∈ A, N.cost e) ≤ c := by unfold A; rw [sum_image hf.injOn]; exact hm
  have hrest : (∑ e ∈ univ \ A, N.cost e) ≤ ((univ \ A).card : ℤ) := by
    calc
      _ ≤ ∑ _e ∈ univ \ A, (1 : ℤ) := by
        apply sum_le_sum
        intro e he
        exact vacant_charge hp e (fun hn => (mem_sdiff.mp he).2
          (by obtain ⟨i,rfl⟩ := covers e hn; exact mem_image_of_mem _ (mem_univ _)))
      _ = _ := by simp
  have hh : (univ \ A).card < c := by
    have ha : 0 < A.card := card_pos.mpr ⟨f 0,mem_image_of_mem _ (mem_univ _)⟩
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have h0 := Fintype.card_pos_iff.mpr (show Nonempty E from ⟨f 0⟩)
    omega
  have h := N.total
  rw [← sum_sdiff (subset_univ A)] at h
  omega

end OP3440.Trace

open Finset SimpleGraph OP3440.Trace OP3440.Cord OP3440.Cover OP3440.Net in
theorem op3440_private_circuit_reduction {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (k : ℕ) (hk : 8 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v a b : W} (P : G.Walk u v) (hp : P.IsPath)
    (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ P.length)
    (e : G.Adj b a) (Q : G.Walk a b) (hc : (Q.cons e).IsCycle)
    (hC : ∀ a, ∀ R : G.Walk a a, R.IsCycle → R.length ≤ (Q.cons e).length)
    (X : Finset W) (sites : ∀ z, z ∈ X ↔ z ∈ P.support ∧ z ∈ Q.support)
    (hdef : X.card < k) {j g : W → W} (r : Rim P X j) (t : Rim Q X g) :
    let s := successors r t
    let Z := {i | (walls r t i).Nonempty}
    ¬inside (stars s) Z ∧ ∃ F : SimpleGraph (Bool × ↥X),
      (∀ i l, F.Adj i l → i ∈ Z ∧ l ∈ Z) ∧
      (∀ i ∈ Z, ∀ l ∈ Z, F.Reachable i l) ∧ immobile s F := by
  classical
  obtain ⟨l,hl⟩ := r.pos
  let z : Bool × ↥X := (true,⟨l,hl⟩)
  have h2 : 2 ≤ k := by omega
  have hq := ((SimpleGraph.Walk.cons_isCycle_iff Q e).mp hc).1
  have hc2 : 2 ≤ Q.length+1 := (show 2 ≤ 3 by decide).trans hc.three_le_length
  obtain ⟨N,hI,hbody,hroom,active,join⟩ := OP3440.Trace.expose G k hk hG P hp hP e Q hc hC
    X sites hdef r t z
  have bigger : Q.length+1 ≤ P.length+1 :=
    op3440_longest_cycle_length_le_longest_path_length_add_one G P hP _ hc
  obtain ⟨i,x,hx⟩ := active false
  rw [hbody] at hx
  have hxp : x ∈ P.support := (show x ∈ OP3440.Cover.strip P i (j i) from hx).1
  have hxo : x ∉ (Q.cons e).support := by
    intro he
    rw [SimpleGraph.Walk.support_cons,List.mem_cons] at he
    have hxq : x ∈ Q.support := he.elim (fun h => h.symm ▸ Q.end_mem_support) id
    exact (clear r t _ _ hx).1 ((sites _).mpr ⟨hxp,hxq⟩)
  have size : Fintype.card (Bool × ↥X) ≤ Q.length+1 := by
    have hh := op3440_external_path_circumference G k h2 hG _ hc hC
      (SimpleGraph.Walk.nil : G.Walk x x) (by simp) (by simpa using hxo) (by simp; omega)
    simp only [SimpleGraph.Walk.length_nil,SimpleGraph.Walk.length_cons] at hh
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
    omega
  dsimp only
  rw [← hI,← hbody]
  refine ⟨OP3440.Trace.not_inside hc2 hP hC bigger size _ hroom,graph N,?_,?_,?_⟩
  · intro a b h
    obtain ⟨_,x,y,h',_⟩ := realise h
    exact ⟨⟨x,h'.left⟩,⟨y,h'.right⟩⟩
  · exact fun a ha b hb => join a b ha hb
  intro S hS hF hM H
  rw [← hI]
  obtain ⟨U,x,y,h⟩ := realise_many S hF hM
  exact op3440_switching_incidence_test _ S Prod.fst Prod.snd hS
    ⟨fun i hi => (hF i hi).ne,hM⟩ (fixed hc2 hP hC S Prod.fst Prod.snd U x y h _) H
