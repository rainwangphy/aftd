import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440DisjointLinkParity
import AFTD.Kb.Tcs.Op3440ExteriorCycleEdgeBudget
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.Op3440PinnedTourLayout
import AFTD.Kb.Tcs.Op3440EqualTourContacts
import AFTD.Kb.Tcs.Op3440MixedPermutationCost
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G

/-!
# op3440_matching_support

Topic: graphs   Node: 45cf48871938

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Parity argument for clean links between tracks of complementary maximum tours, for op3440_detour_cummerbund_common_vertices.

Take a system of tight tracks as in op3440_disjoint_link_parity, permitting a single split track and charging its two free tails their total length plus c minus p. There is a simple graph F on the tracks with edges only between occupied tracks. Two tracks are connected in F whenever a walk joins their private vertices outside all sites. Every matching in F can be realized by pairwise vertex-disjoint clean links. Moreover, successively subdividing the two tracks of each matching edge at one new site is stable in the following recursive sense. Any remaining link may be chosen first. The original track ends can be ordered so that in the refined incidence system every pinned complementary Hamilton pair for any root and pins has the same color on both halves of each track. The remaining links lift to refinements with this same property for the remaining steps.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Net
open SimpleGraph SimpleGraph.Walk Finset Reprice Shade Forest
variable {W V E L : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph W} {p c : ℕ} {s : E → Bool → V}
    {N : Scene G p c V E} {a b : E} {x y : W} {U : Set W}

def outside (N : Scene G p c V E) : Set W := {z | ∀ v, z ∉ N.room v}

def vacant (N : Scene G p c V E) : Set W := {z | z ∈ outside N ∧ ∀ e, z ∉ N.body e}

def options (N : Scene G p c V E) (z : W) : Set E :=
  {e | ∃ v ∈ N.body e, ∃ w ∈ vacant N, G.Adj v w ∧ (keep G (vacant N)).Reachable w z}

noncomputable def select (N : Scene G p c V E) (Z : Set E) : E := by
  classical
  exact if h : Z.Nonempty then h.choose else N.pin false

noncomputable def owner (N : Scene G p c V E) (z : W) : E := by
  classical
  exact if z ∈ vacant N then select N (options N z) else select N {e | z ∈ N.body e}

lemma off (h : x ∈ N.body a) : x ∈ outside N :=
  fun v hv => Set.disjoint_left.mp (N.sep v a) hv h

lemma ours (h : x ∈ N.body a) : owner N x = a := by
  classical
  have hn : x ∉ vacant N := fun hx => hx.2 a h
  have hs : ({e | x ∈ N.body e} : Set E).Nonempty := ⟨a,h⟩
  have he : select N {e | x ∈ N.body e} ∈ {e | x ∈ N.body e} := by
    rw [select,dif_pos hs]; exact hs.choose_spec
  rw [owner,if_neg hn]
  by_contra hne
  exact Set.disjoint_left.mp (N.bodies _ _ hne) he h

lemma through (hx : x ∈ vacant N) (hy : y ∈ vacant N)
    (hr : (keep G (vacant N)).Reachable x y) : owner N x = owner N y := by
  classical
  have eq : options N x = options N y := by
    ext e
    constructor
    · rintro ⟨v,hv,w,hw,ha,hb⟩
      exact ⟨v,hv,w,hw,ha,hb.trans hr⟩
    rintro ⟨v,hv,w,hw,ha,hb⟩
    exact ⟨v,hv,w,hw,ha,hb.trans hr.symm⟩
  rw [owner,owner,if_pos hx,if_pos hy,eq]

lemma plain {R : SimpleGraph W} (P : R.Walk x y) (z) (hz : z ∈ P.support)
    (H : W → Prop) (h : H x) (step : ∀ a b, R.Adj a b → H a → H b) : H z := by
  obtain ⟨q,_,_⟩ := mem_support_iff_exists_append.mp hz
  exact along q h step

lemma arm (hx : x ∈ outside N) (hy : y ∈ outside N) (he : G.Adj x y)
    (hn : owner N x ≠ owner N y) :
    ∃ v ∈ N.body (owner N x), ∃ q : G.Walk v x, ∀ z ∈ q.support,
      z ∈ outside N ∧ owner N z = owner N x ∧ (z = v ∨ z ∈ vacant N) := by
  by_cases hh : ∃ i, x ∈ N.body i
  · obtain ⟨i,hi⟩ := hh
    exact ⟨x,by rw [ours hi]; exact hi,.nil,by simpa using hx⟩
  have hx' : x ∈ vacant N := ⟨hx,fun e h => hh ⟨e,h⟩⟩
  have ht : ∃ i, y ∈ N.body i := by
    by_contra h0
    have hy' : y ∈ vacant N := ⟨hy,fun e h => h0 ⟨e,h⟩⟩
    exact hn (through hx' hy' (show (keep G (vacant N)).Adj x y from ⟨he,hx',hy'⟩).reachable)
  obtain ⟨i,hi⟩ := ht
  have ho : (options N x).Nonempty := ⟨i,_,hi,x,hx',he.symm,.rfl⟩
  have hsel : owner N x ∈ options N x := by
    rw [owner,if_pos hx',select,dif_pos ho]
    exact ho.choose_spec
  obtain ⟨v,hv,w,hw,ha,⟨q⟩⟩ := hsel
  have hsub : keep G (vacant N) ≤ G := fun _ _ h => h.1
  refine ⟨v,hv,.cons ha (q.mapLe hsub),?_⟩
  intro z hz
  rw [support_cons,support_mapLe_eq_support] at hz
  rcases List.mem_cons.mp hz with rfl|h
  · exact ⟨off hv,ours hv,.inl rfl⟩
  have hz' := plain q z h (· ∈ vacant N) hw (fun _ _ h _ => h.2.2)
  obtain ⟨_,l,_⟩ := mem_support_iff_exists_append.mp h
  exact ⟨hz'.1,through hz' hx' ⟨l⟩,.inr hz'⟩

def graph (N : Scene G p c V E) : SimpleGraph E where
  Adj a b := a ≠ b ∧ ∃ x ∈ outside N, ∃ y ∈ outside N,
    G.Adj x y ∧ owner N x = a ∧ owner N y = b
  symm := ⟨by
    rintro a b ⟨hn,x,hx,y,hy,h,rfl,rfl⟩
    exact ⟨hn.symm,_,hy,_,hx,h.symm,rfl,rfl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma realise (h : (graph N).Adj a b) :
    ∃ U x y, Link N a b U x y ∧ (∀ z ∈ U, owner N z = a ∨ owner N z = b) := by
  classical
  obtain ⟨hn,u,hu,v,hv,he,rfl,rfl⟩ := h
  obtain ⟨x,hx,l,hl⟩ := arm hu hv he hn
  obtain ⟨y,hy,q,hq⟩ := arm hv hu he.symm hn.symm
  let P := l.append (cons he q.reverse)
  have sub (z) (hz : z ∈ P.support) : z ∈ outside N ∧
      (owner N z = owner N u ∨ owner N z = owner N v) ∧ (z = x ∨ z = y ∨ z ∈ vacant N) := by
    have h0 : z ∈ l.support ∨ z ∈ q.support := by
      simp only [P,mem_support_append_iff,support_cons,List.mem_cons,support_reverse,
        List.mem_reverse] at hz
      rcases hz with h|rfl|h
      · exact .inl h
      · exact .inl l.end_mem_support
      exact .inr h
    rcases h0 with h|h
    · obtain ⟨h1,h2,h3⟩ := hl _ h
      exact ⟨h1,.inl h2,h3.imp_right Or.inr⟩
    obtain ⟨h1,h2,h3⟩ := hq _ h
    exact ⟨h1,.inr h2,.inr h3⟩
  refine ⟨{z | z ∈ P.support},x,y,⟨hn,hx,hy,P.start_mem_support,P.end_mem_support,
    ⟨P.toPath.val,P.toPath.property,fun _ hz => P.support_toPath_subset_support hz⟩,
    fun v => Set.disjoint_left.mpr (fun z hz => (sub _ hz).1 v),?_⟩,fun _ h => (sub _ h).2.1⟩
  intro e z hz h
  rcases (sub z h).2.2 with h0|h0|h0
  · exact .inl h0
  · exact .inr h0
  exact (h0.2 _ hz).elim

def matching (S : Finset (E × E)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint ({i.1,i.2} : Set E) {j.1,j.2}

lemma realise_many (S : Finset (E × E)) (h : ∀ z ∈ S, (graph N).Adj z.1 z.2)
    (hm : matching S) : ∃ U x y, Links N S Prod.fst Prod.snd U x y := by
  classical
  have pick (z : E × E) : ∃ U x y, z ∈ S →
      Link N z.1 z.2 U x y ∧ (∀ v ∈ U, owner N v = z.1 ∨ owner N v = z.2) := by
    by_cases hz : z ∈ S
    · obtain ⟨U,x,y,hh⟩ := realise (h z hz)
      exact ⟨U,x,y,fun _ => hh⟩
    obtain ⟨v⟩ : Nonempty W := by
      exact ⟨N.tip N.root (N.pin true)⟩
    exact ⟨∅,v,v,fun h => (hz h).elim⟩
  choose U x y hp using pick
  refine ⟨U,x,y,fun z hz => (hp z hz).1,?_⟩
  intro i hi j hj hn
  apply Set.disjoint_left.mpr
  intro z ha hb
  exact Set.disjoint_left.mp (hm i hi j hj hn) ((hp i hi).2 z ha) ((hp j hj).2 z hb)

end OP3440.Net

namespace OP3440.Net
open SimpleGraph SimpleGraph.Walk Finset Reprice Shade Forest
variable {W V E L : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph W} {p c : ℕ} {s : E → Bool → V}
    {N : Scene G p c V E} {a b : E} {x y : W} {U : Set W}

def flat (J : V ⊕ Unit → Finset (New a b)) : Prop :=
  ∀ (r : V ⊕ Unit) (p : Bool → New a b), (∀ d, p d ∈ J r) →
    ∀ A, OP3440.Shade.pair J r p A → ∃ D : E → Bool, D ∘ back = A

def stable [DecidableEq L] (n : ℕ) {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (I : V → Finset E) (S : Finset L)
    (a b : L → E) : Prop :=
  match n with
  | 0 => True
  | m+1 => ∀ i ∈ S, ∃ s, Ends I s ∧
      flat (incidence I s (a i) (b i)) ∧
      ∃ a' b' : L → New (a i) (b i),
        (∀ j ∈ S.erase i, back (a' j) = a j) ∧
        (∀ j ∈ S.erase i, back (b' j) = b j) ∧
        stable m (incidence I s (a i) (b i)) (S.erase i) a' b'
termination_by n

lemma stepped (h : Link N a b U x y) :
    ∃ (s : E → Bool → V) (M : Scene G p c (V ⊕ Unit) (New a b)), Ends N.I s ∧
      M.I = incidence N.I s a b ∧
      Divide N.I M.I N.pin M.pin (fun _ => a) (fun _ => b) back ∧
      (∀ e, M.tip (.inr ()) e = peg a x y (back e)) ∧
      (∀ e, M.body e ⊆ N.body (back e)) ∧
      (∀ e, ∀ z ∈ N.body e, z ∉ U → ∃ f, back f = e ∧ z ∈ M.body f) ∧
      ∀ v, M.room v = U ∨ ∃ w, M.room v = N.room w := by
  obtain ⟨M,hd,hr,ht,sub,cov,room⟩ := step h
  have oldM (e : New a b) (v : V) (he : e ∈ M.I (.inl v)) : back e ∈ N.I v := by
    rw [← hd.image v]; exact mem_image_of_mem _ he
  have newM (e : New a b) : e ∈ M.I (.inr ()) ↔ back e = a ∨ back e = b := by
    refine ⟨hd.labels _ _,fun he => ?_⟩
    let Z := (M.I (.inr ())).filter fun z => back z = back e
    obtain ⟨i,j,hn,eq⟩ := card_eq_two.mp (hd.double () (back e) he)
    have hi := mem_filter.mp (show i ∈ Z by unfold Z; rw [eq]; simp)
    have hj := mem_filter.mp (show j ∈ Z by unfold Z; rw [eq]; simp)
    by_cases hh : side i = side e
    · exact (same _ _ hi.2 hh) ▸ hi.1
    have hx : side j = side e := by
      have h0 : side i ≠ side j := fun he => hn (same _ _ (hi.2.trans hj.2.symm) he)
      exact (by decide : ∀ i j k : Bool, i ≠ j → i ≠ k → j = k) _ _ _ h0 hh
    exact (same _ _ hj.2 hx) ▸ hj.1
  obtain ⟨t,hs⟩ := ends_of N.ends
  have found (e : E) (d : Bool) : ∃ v, e ∈ N.I v ∧
      ((e = a ∨ e = b) → ∀ f : New a b, back f = e → side f = d → f ∈ M.I (.inl v)) := by
    by_cases marked : e = a ∨ e = b
    swap
    · exact ⟨t e false,(hs.mem _ _).mpr (.inl rfl),fun h => (marked h).elim⟩
    have mk : ∃ f : New a b, back f = e ∧ side f = d := by
      cases d
      · exact ⟨.inl e,rfl,rfl⟩
      exact ⟨.inr ⟨e,by simpa using marked⟩,rfl,rfl⟩
    obtain ⟨f,hf,hf'⟩ := mk
    obtain ⟨w,hw,hne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({Sum.inr ()} : Finset (V ⊕ Unit)).card < (univ.filter fun v => f ∈ M.I v).card by
        rw [M.ends,card_singleton]; decide)
    rcases w with v|⟨⟩
    swap
    · simp at hne
    have hv := (mem_filter.mp hw).2
    exact ⟨v,hf ▸ oldM f v hv,fun _ g hg hg' =>
      (same g f (hg.trans hf.symm) (hg'.trans hf'.symm)).symm ▸ hv⟩
  choose d hm hp using found
  let s (e : E) := if e = a ∨ e = b then d e else t e
  have pin' (f : New a b) (he : back f = a ∨ back f = b) :
      f ∈ M.I (.inl (s (back f) (side f))) := by
    rw [show s (back f) = d (back f) by simp [s,he]]
    exact hp _ _ he _ rfl rfl
  have whereAt (f : New a b) (v : V) (hf : f ∈ M.I (.inl v)) (h : back f = a ∨ back f = b) :
      s (back f) (side f) = v := by
    have eq := (Shade.end_pair M.ends (pin' f h) ((newM _).mpr h) (by simp) (.inl v)).mp hf
    exact (Sum.inl.inj (eq.resolve_right (by simp))).symm
  have re (e : E) (v : V) (hv : e ∈ N.I v) :
      ∃ f ∈ M.I (.inl v), back f = e := mem_image.mp (by rw [hd.image]; exact hv)
  have hs' : Ends N.I s := by
    constructor
    · intro e
      by_cases he : e = a ∨ e = b
      swap
      · simpa [s,he] using hs.diff e
      let k : New a b := .inr ⟨e,by simpa using he⟩
      have h1 : Sum.inl e ∈ M.I (.inl (s e false)) := pin' (.inl e) he
      have h2 : k ∈ M.I (.inl (s e true)) := pin' k he
      intro heq
      rw [heq] at h1
      have hx := hd.inj _ h1 h2 rfl
      simp [k] at hx
    intro e v
    by_cases he : e = a ∨ e = b
    swap
    · simp [s,he,hs.mem]
    constructor
    · intro hv
      obtain ⟨f,hf,rfl⟩ := re _ _ hv
      rw [← whereAt _ _ hf he]
      cases side f <;> simp
    simp only [s,if_pos he]
    rintro (rfl|rfl) <;> exact hm _ _
  refine ⟨s,M,hs',?_,hd,ht,sub,cov,room⟩
  funext w
  ext f
  rcases w with v|⟨⟩
  · rw [old]
    refine ⟨fun hf => ⟨oldM _ _ hf,whereAt _ _ hf⟩,fun h => ?_⟩
    by_cases he : back f = a ∨ back f = b
    · rw [← h.2 he]; exact pin' f he
    obtain ⟨g,hg,hg'⟩ := re _ _ h.1
    have hside (u : New a b) (hu : back u = back f) : side u = false :=
      Bool.eq_false_iff.mpr (fun h' => he (hu ▸ right_mem u h'))
    exact (same _ _ hg' ((hside g hg').trans (hside f rfl).symm)) ▸ hg
  rw [newM,fresh]

end OP3440.Net

namespace OP3440.Net
open SimpleGraph SimpleGraph.Walk Finset Reprice Shade Forest
variable {W V E L : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph W} {p c : ℕ} {s : E → Bool → V}
    {N : Scene G p c V E} {a b : E} {x y : W} {U : Set W}

lemma fixed [DecidableEq L] (hc : 2 ≤ c)
    (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ p)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (S : Finset L) (a b : L → E) (U : L → Set W) (x y : L → W) (H : Links N S a b U x y)
    (n : ℕ) : stable n N.I S a b := by
  classical
  induction n generalizing V E S with
  | zero => rw [stable]; trivial
  | succ n ih =>
    rw [stable]
    intro i hi
    have h := H.link i hi
    obtain ⟨s,M,hs,hI,hd,ht,sub,cov,rooms⟩ := stepped h
    have hrest : Links N (insert i (S.erase i)) a b U x y := by rw [insert_erase hi]; exact H
    obtain ⟨a',b',H',ha,hb⟩ := rest_lift hrest (notMem_erase _ _) sub cov rooms
    refine ⟨s,hs,?_⟩
    rw [← hI]
    refine ⟨?_,a',b',ha,hb,ih (N := M) _ a' b' H'⟩
    intro r q hq A hA
    have hh := op3440_equal_tour_contacts M.I M.ends r q hq A hA G p c hc hP hC M.tip
      M.room M.body M.cut M.cost M.pieces M.total
    exact same_color h hd ht A hh

lemma go {x y : W} (Q : G.Walk x y) (h : ∀ z ∈ Q.support, z ∈ outside N) :
    (graph N).Reachable (owner N x) (owner N y) := by
  induction Q with
  | nil => exact .rfl
  | @cons u v w e q ih =>
    have h1 := h _ (cons e q).start_mem_support
    rw [support_cons] at h
    have h2 := h _ (List.mem_cons_of_mem _ q.start_mem_support)
    refine Reachable.trans ?_ (ih (fun z hz => h _ (List.mem_cons_of_mem _ hz)))
    by_cases he : owner N u = owner N v
    · rw [he]
    exact (show (graph N).Adj _ _ from ⟨he,_,h1,_,h2,e,rfl,rfl⟩).reachable

end OP3440.Net

open Finset SimpleGraph OP3440.Net in
theorem op3440_matching_support {V E W : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph W} {p c : ℕ}
    (hc : 2 ≤ c) (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ p)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (N : Scene G p c V E) :
    ∃ F : SimpleGraph E,
      (∀ e f, F.Adj e f → (N.body e).Nonempty ∧ (N.body f).Nonempty) ∧
      (∀ e f, ∀ x ∈ N.body e, ∀ y ∈ N.body f, ∀ Q : G.Walk x y,
        (∀ z ∈ Q.support, z ∈ outside N) → F.Reachable e f) ∧
      (∀ S : Finset (E × E), (∀ i ∈ S, F.Adj i.1 i.2) → matching S →
        (∃ U x y, Links N S Prod.fst Prod.snd U x y) ∧ stable S.card N.I S Prod.fst Prod.snd) := by
  classical
  refine ⟨graph N,?_,?_,?_⟩
  · intro e f h
    obtain ⟨_,x,y,h',_⟩ := realise h
    exact ⟨⟨x,h'.left⟩,⟨y,h'.right⟩⟩
  · intro e f x hx y hy Q h
    simpa only [ours hx,ours hy] using go Q h
  intro S h hm
  obtain ⟨U,x,y,H⟩ := realise_many S h hm
  exact ⟨⟨U,x,y,H⟩,fixed hc hP hC S Prod.fst Prod.snd U x y H _⟩
