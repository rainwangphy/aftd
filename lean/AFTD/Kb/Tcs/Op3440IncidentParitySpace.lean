import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440BlueTwinReduction
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440DisjointLinkParity
import AFTD.Kb.Tcs.Op3440MatchingSupport
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440EqualTourContacts
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.M

/-!
# op3440_incident_parity_space

Topic: graphs   Node: 3740ba3ea492

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1 and Section 2. Clean links between tracks of complementary tours for op3440_detour_cummerbund_common_vertices.

Consider a scene of tight tracks from two cyclic orders, with at least one occupied step in each order. Assume the occupied tracks are connected in the graph of exterior links. For each root and choice of two incident pins, count modulo two the pinned complementary pairs giving a track a different color from a fixed reference track. Regard these counts as a vector on all tracks. For either cyclic order, the dimension over the binary field of the span of these vectors is at most the cardinality of any set of positions containing the empty steps in that order.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Trace
open Finset SimpleGraph SimpleGraph.Walk Shade Net Cord
variable {V E W : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph W} {p c : ℕ} {I : V → Finset E} {r : V} {q : Bool → E}
    {s : Bool → V → V} {z : E} {N : Scene G p c V E}

open scoped Classical in
noncomputable def probe (I : V → Finset E) (r : V) (q : Bool → E) (z e : E) : ZMod 2 :=
  ∑ A : E → Bool, if OP3440.Shade.pair I r q A ∧ A e ≠ A z then 1 else 0

noncomputable def space (I : V → Finset E) (z : E) : Submodule (ZMod 2) (E → ZMod 2) :=
  Submodule.span (ZMod 2) {F | ∃ r q, (∀ d, q d ∈ I r) ∧ probe I r q z = F}

noncomputable def dimension (s : Bool → V → V) (z : Bool × V) : ℕ :=
  Module.finrank (ZMod 2) (space (stars s) z)

lemma diff (I : V → Finset E) (r : V) (q : Bool → E) (z e f : E) :
    probe I r q z e + probe I r q z f = probe I r q e f := by
  classical
  unfold probe
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases ha : OP3440.Shade.pair I r q A
  · simp only [ha,true_and]
    cases A e <;> cases A f <;> cases A z <;> decide
  simp [ha]

lemma cycle (I : V → Finset E) (r : V) (q : Bool → E) (z : E) (v : V) :
    ∑ e ∈ I v, probe I r q z e = 0 := by
  classical
  unfold probe
  rw [sum_comm]
  apply sum_eq_zero
  intro A _
  by_cases ha : OP3440.Shade.pair I r q A
  swap
  · simp [ha]
  have h : ((I v).filter fun e => OP3440.Shade.pair I r q A ∧ A e ≠ A z) =
      atColor I A v (!A z) := by
    ext e
    simp only [mem_filter,ha,true_and,atColor]
    have he : A e ≠ A z ↔ A e = (!A z) := by cases A e <;> cases A z <;> decide
    rw [he]
  rw [← sum_filter,h,sum_const,ha.1.2,two_nsmul,two_add]

lemma linked_edge (hc : 2 ≤ c) (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ p)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (r : V) (q : Bool → E) (hq : ∀ d, q d ∈ N.I r)
    {e f : E} (h : (graph N).Adj e f) :
    probe N.I r q z e = probe N.I r q z f := by
  classical
  let M := { N with root := r, pin := q, pins := hq }
  obtain ⟨U,x,y,hL,_⟩ := realise h
  have hL' : OP3440.Net.Link M e f U x y :=
    ⟨hL.diff,hL.left,hL.right,hL.inx,hL.iny,hL.path,hL.rooms,hL.rest⟩
  have hh : Links M (univ : Finset Unit) (fun _ => e) (fun _ => f) (fun _ => U)
      (fun _ => x) (fun _ => y) := ⟨fun _ _ => hL',by simp⟩
  have he := op3440_disjoint_link_parity hc hP hC M _ _ _ _ _ _ hh
  have hz : probe M.I M.root M.pin e f = 0 := by
    simpa only [probe,mass,divides,mem_univ,true_implies,forall_const,ne_comm] using he
  exact add_right_cancel (((diff M.I M.root M.pin z e f).trans hz).trans (two_add _).symm)

lemma along (hc : 2 ≤ c) (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ p)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (r : V) (q : Bool → E) (hq : ∀ d, q d ∈ N.I r)
    {e f : E} (h : (graph N).Reachable e f) :
    probe N.I r q z e = probe N.I r q z f := by
  obtain ⟨Q⟩ := h
  induction Q with
  | nil => rfl
  | cons h Q ih => exact (linked_edge (N := N) hc hP hC r q hq h).trans ih

lemma constraints (hc : 2 ≤ c) (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ p)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (F : E → ZMod 2) (h : F ∈ space N.I z) :
    F z = 0 ∧ (∀ v, ∑ e ∈ N.I v, F e = 0) ∧ ∀ e f, (graph N).Reachable e f → F e = F f := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨r,q,hq,rfl⟩ := h
    exact ⟨by simp [probe],cycle _ _ _ _,fun _ _ he => along hc hP hC r q hq he⟩
  | zero => simp
  | add A B _ _ hA hB =>
    refine ⟨by simp [hA.1,hB.1],?_,?_⟩
    · intro v
      simp [sum_add_distrib,hA.2.1,hB.2.1]
    exact fun e f he => congrArg₂ (· + ·) (hA.2.2 e f he) (hB.2.2 e f he)
  | smul a A _ hA =>
    refine ⟨by simp [hA.1],?_,?_⟩
    · intro v
      simp [← mul_sum,hA.2.1]
    exact fun e f he => congrArg (a * ·) (hA.2.2 e f he)

end OP3440.Trace

namespace OP3440.Trace
open Finset SimpleGraph SimpleGraph.Walk Shade Net Cord
variable {V E W : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph W} {p c : ℕ} {I : V → Finset E} {r : V} {q : Bool → E}
    {s : Bool → V → V} {z : E} {N : Scene G p c V E}

lemma side_eq (ho : Orders s) (F : Bool × V → ZMod 2)
    (hz : ∀ v, ∑ e ∈ stars s v, F e = 0) (d : Bool) (b : ZMod 2)
    (same : ∀ x, F (d,x) = b) (a : V) : ∀ x, F (!d,x) = F (!d,a) := by
  apply ho.all (!d) (fun v => F (!d,v)) a
  intro x _
  let v := s (!d) x
  have hl : ∑ e ∈ atColor (stars s) Prod.fst v d, F e = 0 := by
    calc
      _ = ∑ _e ∈ atColor (stars s) Prod.fst v d, b := by
        apply sum_congr rfl
        rintro ⟨i,y⟩ h
        have he : i = d := (mem_filter.mp h).2
        exact he.symm ▸ same y
      _ = 0 := by rw [sum_const,(original ho v).1.2,two_nsmul,two_add]
  have he : atColor (stars s) Prod.fst v (!d) = {(!d,x),(!d,v)} := by
    symm
    apply eq_of_subset_of_card_le
    · intro e h
      rcases mem_insert.mp h with h|h
      · subst e; exact mem_filter.mpr ⟨second s x (!d),rfl⟩
      obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨first _ _ _,rfl⟩
    rw [(original ho v).1.2,card_pair (fun h => ho.ne (!d) x (congrArg Prod.snd h))]
  have ht : (∑ e ∈ atColor (stars s) Prod.fst v d, F e) +
      (∑ e ∈ atColor (stars s) Prod.fst v (!d), F e) = 0 := by
    have hd : Disjoint (atColor (stars s) Prod.fst v d)
        (atColor (stars s) Prod.fst v (!d)) := by
      refine disjoint_left.mpr fun e hl hr => ?_
      have h : d = (!d) := (mem_filter.mp hl).2.symm.trans (mem_filter.mp hr).2
      cases d <;> contradiction
    have hu : atColor (stars s) Prod.fst v d ∪ atColor (stars s) Prod.fst v (!d) =
        stars s v := by
      ext e
      simp only [mem_union,atColor,mem_filter,← and_or_left]
      have : e.1 = d ∨ e.1 = (!d) := by cases d <;> cases e.1 <;> decide
      simp [this]
    rw [← sum_union hd,hu,hz]
  rw [hl,zero_add,he,sum_pair (fun h => ho.ne (!d) x (congrArg Prod.snd h))] at ht
  exact add_right_cancel (ht.trans (two_add _).symm)

noncomputable def readout (s : Bool → V → V) (z : Bool × V)
    (d : Bool) (a : V) (B : Finset V) :
    space (stars s) z →ₗ[ZMod 2] (↥B → ZMod 2) where
  toFun F i := F.val (d,i.val) - F.val (d,a)
  map_add' F H := by ext i; simp [add_sub_add_comm]
  map_smul' u F := by ext i; simp [mul_sub]

end OP3440.Trace

open SimpleGraph OP3440.Net OP3440.Cord OP3440.Trace in
theorem op3440_incident_parity_space {V W : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph W} {p c : ℕ}
    (hc : 2 ≤ c) (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ p)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (N : Scene G p c V (Bool × V)) {s : Bool → V → V} (ho : Orders s) (hI : N.I = stars s)
    (active : ∀ d, ∃ i, (N.body (d,i)).Nonempty)
    (join : ∀ e f, (N.body e).Nonempty → (N.body f).Nonempty → (graph N).Reachable e f)
    (z : Bool × V) (d : Bool) (B : Finset V) (hb : ∀ i, i ∉ B → (N.body (d,i)).Nonempty) :
    dimension s z ≤ B.card := by
  classical
  obtain ⟨a,ha⟩ := active d
  obtain ⟨b,hb'⟩ := active (!d)
  have hi : Function.Injective (readout s z d a B) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro F hF
    have hm : F.val ∈ space N.I z := by rw [hI]; exact F.property
    obtain ⟨hz,hc',he⟩ := constraints (N := N) hc hP hC F.val hm
    rw [hI] at hc'
    have same (x) : F.val (d,x) = F.val (d,a) := by
      by_cases hx : x ∈ B
      · exact sub_eq_zero.mp (congrFun hF ⟨x,hx⟩)
      exact he _ _ (join _ _ (hb _ hx) ha)
    have h1 := side_eq ho F.val hc' d _ same b
    have h2 := he _ _ (join _ _ hb' ha)
    have tot (e) : F.val e = F.val (d,a) := by
      rcases e with ⟨u,x⟩
      rcases (show u = d ∨ u = (!d) by cases u <;> cases d <;> decide) with h|h
      · subst u; exact same x
      subst u
      exact (h1 x).trans h2
    apply Subtype.ext
    exact funext fun e => ((tot e).trans (tot z).symm).trans hz
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_pi,Fintype.card_coe] at hh
