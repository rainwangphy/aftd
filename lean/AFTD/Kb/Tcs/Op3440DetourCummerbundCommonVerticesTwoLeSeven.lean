import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Op3440ThreeToFiveSiteOrderExchanges
import AFTD.Kb.Tcs.Op3440SixSiteOrderExchanges
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440PrivateCircuitReduction
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440PinnedTourLayout
import AFTD.Kb.Tcs.Op3440DisjointLinkParity
import AFTD.Kb.Tcs.Op3440ExteriorTourBudget
import AFTD.Kb.Tcs.Op3440BlueTwinReduction

/-!
# op3440_detour_cummerbund_common_vertices_two_le_seven

Topic: graphs   Node: e139cfefc889

Provenance: formalization of a published result. Source: arXiv:2612.14683 (Intersection of a longest path and a longest cycle), Theorem 1.

Let 2 ≤ k ≤ 7 and let G be a finite simple graph on a vertex type V such that G is k-connected in the sense of simple_graph_is_k_connected G k: k < |V| and for every finite set s of fewer than k vertices the graph induced on the complement of s is connected. If P is a longest path of G: a walk P : G.Walk u v that is a path (P.IsPath) such that every walk Q : G.Walk x y between any two vertices x, y that is a path has Q.length ≤ P.length, and C is a longest cycle of G: a closed walk C : G.Walk w w that is a cycle (C.IsCycle) such that every closed walk D : G.Walk x x at any vertex x that is a cycle has D.length ≤ C.length, then the number of common vertices, {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard, is at least k.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

namespace OP3440.Short
open Finset SimpleGraph SimpleGraph.Walk Cord Net
variable {V W : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph W}
  {n p c : ℕ} {s : Bool → V → V}

def diagram (s : Bool → V → V) (e : Bool × V) := (e.2,s e.1 e.2)

lemma numbered (ho : Orders s) (hn : Fintype.card V = n+1) (r : V) (d : Bool) :
    ∃ (x : Site n ≃ V) (a : Site n → V), Function.Injective a ∧
      ∀ i, Joins (diagram s (d,a i)) (x i) (x (i+1)) := by
  classical
  obtain ⟨m,x,f,h⟩ := op3440_pinned_tour_layout _ (twice ho) r (pin r) (first s r)
    Prod.fst (original ho r) d
  have fa (i) : (d,(f i).2) = f i := Prod.ext (h.color i).symm rfl
  have bij : Function.Bijective (fun i => (f i).2) := by
    constructor
    · exact fun i j he => h.each (Prod.ext ((h.color i).trans (h.color j).symm) he)
    intro v
    obtain ⟨i,hi⟩ := h.covers (d,v) rfl
    exact ⟨i,congrArg Prod.snd hi⟩
  have eq := Fintype.card_congr (Equiv.ofBijective _ bij)
  rw [Fintype.card_fin,hn] at eq
  obtain rfl : m = n := by omega
  have bx := (Fintype.bijective_iff_injective_and_card x).mpr
    ⟨h.distinct,by rw [Fintype.card_fin,hn]⟩
  refine ⟨Equiv.ofBijective x bx,_,bij.1,fun i => ?_⟩
  rw [fa]
  change Joins ((f i).2,s (f i).1 (f i).2) (x i) (x (i+1))
  rcases (inc _ _).mp (h.start i) with l|l <;>
    rcases (inc _ _).mp (h.last i) with t|t
  · exact (h.ne i (l.symm.trans t)).elim
  · exact .inl (Prod.ext l t)
  · exact .inr (Prod.ext t l)
  exact (h.ne i (l.symm.trans t)).elim

lemma slot_val (n : ℕ) (i : Edge n) :
    (slot n i).val = if i.val < n+1 then i.val else i.val - (n+1) := by
  simp only [slot,Fin.val_ofNat,Nat.mod_mod]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

def renumber (a b : Site n → V) (i : Edge n) : Bool × V :=
  if i.val < n+1 then (false,a (slot n i)) else (true,b (slot n i))

lemma renumber_bij (hn : Fintype.card V = n+1) {a b : Site n → V}
    (ha : Function.Injective a) (hb : Function.Injective b) : Function.Bijective (renumber a b) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [Edge,hn]⟩
  intro i j he
  have si := slot_val n i
  have sj := slot_val n j
  unfold renumber at he
  split at he <;> split at he
  · have := congrArg Fin.val (ha (congrArg Prod.snd he))
    split_ifs at si sj <;> exact Fin.ext (by omega)
  · simp at he
  · simp at he
  have := congrArg Fin.val (hb (congrArg Prod.snd he))
  split_ifs at si sj <;> exact Fin.ext (by omega)

lemma transport (ho : Orders s) (hn : Fintype.card V = n+1) (r : V)
    (B : Board G p c (diagram s)) (heavy : Heavy B)
    (imp : Impossible G p c n) : False := by
  obtain ⟨x,a,ha,rx⟩ := numbered ho hn r false
  obtain ⟨y,b,hb,ry⟩ := numbered ho hn r true
  let shift := Equiv.addRight (y.symm (x 0))
  let pi := (shift.trans y).trans x.symm
  have zero : pi 0 = 0 := by simp [pi,shift]
  have bij := renumber_bij hn ha (hb.comp shift.injective)
  have map (i) : Joins (diagram s (renumber a (b ∘ shift) i))
      (x (model pi i).1) (x (model pi i).2) := by
    unfold renumber model
    dsimp only
    split
    · exact rx _
    have plus (j) : shift (j+1) = shift j+1 := by
      change j+1+_ = j+_+1
      rw [add_right_comm]
    have hv (j) : x (pi j) = y (shift j) := x.apply_symm_apply _
    simp only [hv,plus,Function.comp_apply]
    exact ry _
  obtain ⟨T,ht⟩ := reindex (D' := model pi) B heavy x x.injective _ bij map
  exact imp pi pi.bijective zero T ht

end OP3440.Short

open OP3440.Short

namespace OP3440.Short
open Finset SimpleGraph SimpleGraph.Walk Cord Net
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma place {X : Finset V} {s : Bool → ↥X → ↥X} {p c k : ℕ}
    (hG : simple_graph_is_k_connected G k) (hdef : X.card < k)
    (N : Scene G p c ↥X (Bool × ↥X)) (hI : N.I = stars s) (hO : Orders s)
    (room : ∀ v, N.room v = {v.val}) (hc : 2 ≤ c)
    (hP : ∀ x y, ∀ Q : G.Walk x y, Q.IsPath → Q.length ≤ p)
    (hC : ∀ x, ∀ Q : G.Walk x x, Q.IsCycle → Q.length ≤ c)
    (hl : c ≤ p+1) (hsize : 2 * X.card ≤ c) :
    ∃ B : Board G p c (diagram s), Heavy B := by
  have tip (v e) (he : e ∈ N.I v) : N.tip v e = v.val := by
    have := N.gate _ _ he
    rwa [room,Set.mem_singleton_iff] at this
  have off (v : ↥X) (e) : v.val ∉ N.body e :=
    Set.disjoint_left.mp (N.sep v e) (by rw [room]; exact Set.mem_singleton _)
  have out (e z) (hz : z ∈ N.body e) : z ∉ X := fun h => off ⟨z,h⟩ e hz
  let B : Board G p c (diagram s) :=
    { site := Subtype.val, body := N.body, cost := N.cost, cut := N.cut
      inj := Subtype.val_injective, sep := N.bodies, off := off, once := N.once
      thread := by
        rintro ⟨d,v⟩
        have h1 : (d,v) ∈ N.I v := by rw [hI]; exact first s v d
        have h2 : (d,v) ∈ N.I (s d v) := by rw [hI]; exact second s v d
        have h := N.track _ _ _ (hO.ne d v) h1 h2
        rw [tip _ _ h1,tip _ _ h2] at h
        exact h
      hc := hc, maxP := hP, maxC := hC
      conn := by
        intro e f x hx y hy
        obtain ⟨q,hq⟩ := traverses hG hdef _ _ (out _ _ hx) (out _ _ hy)
        exact ⟨q,fun z hz v eq => hq z hz (eq.symm ▸ v.property)⟩
      vacant := fun e hn => Trace.vacant_charge (N := N) hl e hn }
  exact ⟨B,N.total,by simpa using hsize⟩

lemma small_order (n : ℕ) (l : 2 ≤ n) (h : n ≤ 5) (p c : ℕ) :
    Impossible G p c n := by
  interval_cases n
  · exact op3440_three_to_five_site_order_exchanges.1
  · exact op3440_three_to_five_site_order_exchanges.2.1
  · exact op3440_three_to_five_site_order_exchanges.2.2
  · exact op3440_six_site_order_exchanges

end OP3440.Short

open OP3440.Short OP3440.Cord Finset SimpleGraph

theorem op3440_detour_cummerbund_common_vertices_two_le_seven {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk2 : 2 ≤ k) (hk7 : k ≤ 7) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length) :
    k ≤ {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
  classical
  by_contra! small
  have big := op3440_k_connected_longest_cycle_length_gt G k hk2 hG C hC hCmax
  have long := op3440_longest_cycle_length_le_longest_path_length_add_one G P hPmax C hC
  have sep := op3440_fixed_path_cycle_separator_bound G k hk2 hG P hP (hPmax _ _) (by omega) C hC hCmax
  let X := P.support.toFinset ∩ C.support.toFinset
  have mem (z : V) : z ∈ X ↔ z ∈ P.support ∧ z ∈ C.support := by simp [X]
  have eq : {z : V | z ∈ P.support ∧ z ∈ C.support} = (X : Set V) :=
    Set.ext (fun z => (mem z).symm)
  dsimp only at sep
  rw [eq,Set.ncard_coe_finset] at small sep
  have hs : 3 ≤ X.card := by
    by_contra! t
    rw [Nat.sub_eq_zero_of_le (show X.card ≤ 3 by omega),mul_zero] at sep
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨j,r⟩ := build (P := P) (Y := X) (fun i hi => ((mem i).mp hi).1) (by omega)
  obtain ⟨x,hx⟩ := exists_mem_notMem_of_card_lt_card (s := X) (t := P.support.toFinset)
    (by rw [List.toFinset_card_of_nodup hP.support_nodup,SimpleGraph.Walk.length_support]; omega)
  have hx' : x ∉ C.support := fun hc => hx.2 ((mem x).mpr ⟨List.mem_toFinset.mp hx.1,hc⟩)
  have hsize := op3440_external_path_circumference G k hk2 hG C hC hCmax
    (SimpleGraph.Walk.nil : G.Walk x x) (by simp) (by simpa using hx') (by simp; omega)
  simp only [SimpleGraph.Walk.length_nil] at hsize
  cases C with
  | nil => exact (hC.not_nil .nil).elim
  | cons e Q =>
    have hq := ((SimpleGraph.Walk.cons_isCycle_iff Q e).mp hC).1
    have sites (i : V) : i ∈ X ↔ i ∈ P.support ∧ i ∈ Q.support := by
      rw [mem,SimpleGraph.Walk.support_cons,List.mem_cons]
      have he : i = w → i ∈ Q.support := fun he => he.symm ▸ Q.end_mem_support
      tauto
    obtain ⟨g,t⟩ := build (P := Q) (Y := X) (fun i hi => ((sites i).mp hi).2) (by omega)
    obtain ⟨N,hI,_,_,_,room⟩ := depict r t hP hq e (fun i a b => (sites i).mpr ⟨a,b⟩)
      (by omega) ⟨z,hz⟩
    simp only [SimpleGraph.Walk.length_cons] at big hsize long
    obtain ⟨B,hB⟩ := place hG small N hI (orders r t) room (by omega) hPmax hCmax long (by omega)
    exact transport (orders r t) (n := X.card-1) (by simp; omega) ⟨z,hz⟩ B hB
      (small_order _ (by omega) (by omega) _ _)
