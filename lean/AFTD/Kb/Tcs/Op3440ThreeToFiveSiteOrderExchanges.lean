import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440PrivateCircuitReduction
import AFTD.Kb.Tcs.Op3440MixedPermutationCost
import AFTD.Kb.Tcs.Op3440EqualTourContacts
import AFTD.Kb.Tcs.Op3440DisjointLinkParity
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op3440ExteriorTourBudget
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G

/-!
# op3440_three_to_five_site_order_exchanges

Topic: graphs   Node: e2d406d08532

Provenance: helper lemma. OP-3440, arXiv:2612.14683, Section 2, Theorem 1. Internal certificate for op3440_detour_cummerbund_common_vertices_two_le_seven. Experiment 68868.

For three, four or five common sites, close a path by charging its artificial edge the cycle bound minus the path bound. In the resulting two cyclic orders of tracks, suppose all tracks are realized by disjoint interiors off the sites, with at most one broken track, all occupied interiors can reach each other outside the sites, vacant tracks cost at most one, the total cost is at least twice the cycle bound and the number of tracks is at most that bound. These conditions are impossible. Here the two bounds apply to all simple paths and cycles and the cycle bound is at least two. The relative order starts at site zero.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

namespace OP3440.Short
open Finset SimpleGraph SimpleGraph.Walk Net Reprice
variable {W V E : Type*} {p c m : ℕ} {G : SimpleGraph W} {D : E → V × V}

def Joins (q : V × V) (x y : V) : Prop := q = (x,y) ∨ q = (y,x)

instance [DecidableEq V] (q : V × V) (x y : V) : Decidable (Joins q x y) := by
  unfold Joins
  infer_instance

structure Board (G : SimpleGraph W) (p c : ℕ) (D : E → V × V) where
  site : V → W
  body : E → Set W
  cost : E → ℤ
  cut : E → Prop
  inj : Function.Injective site
  sep : ∀ a b, a ≠ b → Disjoint (body a) (body b)
  off : ∀ i e, site i ∉ body e
  once : ∀ e f, cut e → cut f → e = f
  thread : ∀ e, Thread G p c (site (D e).1) (site (D e).2) (body e) (cut e) (cost e)
  hc : 2 ≤ c
  maxP : ∀ x y, ∀ Q : G.Walk x y, Q.IsPath → Q.length ≤ p
  maxC : ∀ x, ∀ Q : G.Walk x x, Q.IsCycle → Q.length ≤ c
  conn : ∀ e f, ∀ x ∈ body e, ∀ y ∈ body f,
    ∃ q : G.Walk x y, ∀ z ∈ q.support, ∀ i, z ≠ site i
  vacant : ∀ e, ¬(body e).Nonempty → cost e ≤ 1

variable (B : Board G p c D)

lemma Board.use {e : E} {i j : V} (h : Joins (D e) i j) :
    Thread G p c (B.site i) (B.site j) (B.body e) (B.cut e) (B.cost e) := by
  have t := B.thread e
  rcases h with u|u <;> rw [u] at t
  · exact t
  · exact t.rev

lemma tour_bound (x : Fin (m+1) → V) (a : Fin (m+1) → E)
    (hx : Function.Injective x) (ha : Function.Injective a)
    (h : ∀ i, Joins (D (a i)) (x i) (x (i+1))) :
    (∑ i, B.cost (a i)) ≤ (c : ℤ) :=
  op3440_mixed_permutation_cost B.hc B.maxP B.maxC _ (B.inj.comp hx)
    (fun i => B.body (a i)) (fun _ _ => B.off _ _) (fun i j ne => B.sep _ _ (ha.ne ne))
    (fun i => B.cut (a i)) (fun _ _ u v => ha (B.once _ _ u v)) _ (fun i => (B.use (h i)).mix)

structure Route (D : E → V × V) (e f : E) (u v : V)
    (x : Fin (m+1) → V) (a : Fin (m+1) → E) : Prop where
  pos : 0 < m
  inj : Function.Injective a
  diff : ∀ i j, i ≠ 0 → j ≠ 0 → x i = x j → i = j
  head : a 0 = e
  tail : a (Fin.last m) = f
  start : x 1 = u
  stop : x (Fin.last m) = v
  joins : ∀ i, i ≠ 0 → i ≠ Fin.last m → Joins (D (a i)) (x i) (x (i+1))

def Half (B : Board G p c D) (e : E) (u : V) (x : W) (A : Set W) (s : ℤ) : Prop :=
  (∃ d, (d → B.cut e) ∧ Thread G p c (B.site u) x A d s) ∧
  ∀ z ∈ A, z ∈ B.body e ∧ z ≠ x

lemma split_cost {e : E} {u v : V} {x : W} (h : Joins (D e) u v) (hx : x ∈ B.body e) :
    ∃ A A' s s', Half B e u x A s ∧ Half B e v x A' s' ∧ s+s'=B.cost e := by
  obtain ⟨A,A',d,d',s,s',l,r,eq,_,t,t',_,sum⟩ := (B.use h).split hx
  exact ⟨A,A',s,s',⟨⟨d,t,l⟩,fun z hz => (eq z).mp (.inl hz)⟩,
    ⟨⟨d',t',r⟩,fun z hz => (eq z).mp (.inr hz)⟩,sum⟩

lemma Half.mix {e : E} {u : V} {x : W} {A : Set W} {s : ℤ} (h : Half B e u x A s) :
    Mixed G p c (B.site u) x A (B.cut e) s := by
  obtain ⟨d,t,h⟩ := h.1
  exact h.mix.imp_right (fun a => ⟨t a.1,a.2⟩)

lemma route_bound [DecidableEq W] {e f : E} {u v : V} {x y : W} {A A' : Set W} {s t : ℤ}
    (l : Half B e u x A s) (r : Half B f v y A' t)
    (q : G.Walk x y) (hq : q.IsPath) (off : ∀ z ∈ q.support, ∀ i, z ≠ B.site i)
    (X : Fin (m+1) → V) (a : Fin (m+1) → E) (h : Route D e f u v X a)
    (avoid : ∀ i, ∀ z ∈ q.support, z ∈ B.body (a i) →
      (a i = e ∧ z = x) ∨ (a i = f ∧ z = y)) :
    (∑ i, B.cost (a i)) + (s + q.length - B.cost e) + (t - B.cost f) ≤ (c : ℤ) := by
  classical
  let k := Fin.last m
  have k0 : k ≠ 0 := by
    have := h.pos
    intro he
    have := congrArg Fin.val he
    simp [k] at this
    omega
  have ef : e ≠ f := by rw [← h.head,← h.tail]; exact h.inj.ne k0.symm
  have kp : k+1=0 := (finRotate_apply _).symm.trans finRotate_last
  have next (i : Fin (m+1)) (hi : i ≠ k) : i+1 ≠ 0 :=
    fun he => hi (add_right_cancel (he.trans kp.symm))
  let U := {z | z ∈ q.support}
  have first : Disjoint U A := by
    apply Set.disjoint_left.mpr
    intro z hz ha
    obtain ⟨hb,hn⟩ := l.2 z ha
    have hh := avoid 0 z hz (by rw [h.head]; exact hb)
    rw [h.head] at hh
    exact hn (hh.resolve_right (fun w => ef w.1)).2
  have last : Disjoint U A' := by
    apply Set.disjoint_left.mpr
    intro z hz ha
    obtain ⟨hb,hn⟩ := r.2 z ha
    have hh := avoid k z hz (by rw [show a k = f from h.tail]; exact hb)
    rw [show a k = f from h.tail] at hh
    exact hn (hh.resolve_left (fun w => ef w.1.symm)).2
  let L (i : Fin (m+1)) := if i = 0 then A else if i = k then A' else B.body (a i)
  let S (i : Fin (m+1)) := if i = 0 then A ∪ (U \ {y}) else L i
  let Y (i : Fin (m+1)) := if i = 0 then y else B.site (X i)
  let M (i : Fin (m+1)) := B.cost (a i) +
    (if i = 0 then s + q.length - B.cost e else 0) +
    (if i = k then t - B.cost f else 0)
  have sub (i) : L i ⊆ B.body (a i) := by
    by_cases hi : i = 0
    · subst i
      rw [h.head]
      simpa only [L,if_pos rfl] using (show A ⊆ B.body e from fun z hz => (l.2 z hz).1)
    by_cases he : i = k
    · subst i
      rw [show a k = f from h.tail]
      simpa [L,k0] using (show A' ⊆ B.body f from fun z hz => (r.2 z hz).1)
    simp [L,hi,he]
  have free (i) : Disjoint U (L i) := by
    by_cases hi : i = 0
    · subst i; simpa [L] using first
    by_cases he : i = k
    · subst i; simpa [L,k0] using last
    apply Set.disjoint_left.mpr
    intro z hz hw
    rcases avoid i z hz (sub i hw) with ⟨h',_⟩|⟨h',_⟩
    · exact hi (h.inj (h'.trans h.head.symm))
    exact he (h.inj (h'.trans h.tail.symm))
  have part (i z) (hz : z ∈ S i) : z ∈ L i ∨ i = 0 ∧ z ∈ U ∧ z ≠ y := by
    by_cases hi : i=0
    · subst i; simpa [L,S] using hz
    exact .inl (by simpa [S,hi] using hz)
  have inj : Function.Injective Y := by
    intro i j he
    unfold Y at he
    split at he <;> split at he
    · exact ‹i=0›.trans ‹j=0›.symm
    · exact (off _ q.end_mem_support _ he).elim
    · exact (off _ q.end_mem_support _ he.symm).elim
    exact h.diff _ _ ‹i≠0› ‹j≠0› (B.inj he)
  have sep (i j) : Y i ∉ S j := by
    intro hz
    rcases part j _ hz with hw|⟨_,hu,hn⟩
    · unfold Y at hw
      split at hw
      · exact Set.disjoint_left.mp (free j) q.end_mem_support hw
      exact B.off _ _ (sub _ hw)
    unfold Y at hu hn
    split at hu <;> rename_i h0
    · exact hn (if_pos h0)
    exact off _ hu _ rfl
  have dis (i j) (ne : i ≠ j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    rcases part i z hz with hi|⟨hi,hz',_⟩ <;> rcases part j z hw with hj|⟨hj,hw',_⟩
    · exact Set.disjoint_left.mp (B.sep _ _ (h.inj.ne ne)) (sub _ hi) (sub _ hj)
    · exact Set.disjoint_left.mp (free _) hw' hi
    · exact Set.disjoint_left.mp (free _) hz' hj
    exact ne (hi.trans hj.symm)
  have real (i) : Mixed G p c (Y i) (Y (i+1)) (S i) (B.cut (a i)) (M i) := by
    by_cases hi : i = 0
    · subst i
      have h1 : (1 : Fin (m+1)) ≠ 0 := by simpa using next 0 k0.symm
      have hm := Cover.mirror (Shade.extend (Half.mix B l) q hq
        (U := U) (fun _ hz => hz) first (fun hz => off _ hz _ rfl))
      simpa [Y,S,M,h.head,h.start,h1,k0.symm] using hm
    by_cases he : i=k
    · subst i
      have ht : a k = f := h.tail
      have hs : X k = v := h.stop
      simpa [Y,S,L,M,k0,kp,ht,hs] using (Half.mix B r)
    simpa [Y,S,L,M,hi,he,next i he] using (B.use (h.joins i hi he)).mix
  have hcost := op3440_mixed_permutation_cost B.hc B.maxP B.maxC Y inj S sep dis
    (fun i => B.cut (a i)) (fun _ _ u v => h.inj (B.once _ _ u v)) M real
  simpa only [M,sum_add_distrib,sum_ite_eq',mem_univ,if_true] using hcost

end OP3440.Short

namespace OP3440.Short
open Finset SimpleGraph SimpleGraph.Walk Net Reprice
variable {W V E : Type*} {p c m : ℕ} {G : SimpleGraph W} {D : E → V × V}

structure Heavy [Fintype E] (B : Board G p c D) : Prop where
  total : 2 * (c : ℤ) ≤ ∑ e, B.cost e
  many : Fintype.card E ≤ c

variable [Fintype E] [DecidableEq E] (B : Board G p c D)

def Active (B : Board G p c D) (K : List E) : Prop :=
  ∀ e, (B.body e).Nonempty → e ∈ K

def touched (B : Board G p c D) {x y : W} (q : G.Walk x y) (i : E) : Prop :=
  ∃ z ∈ q.support, z ∈ B.body i

lemma small_cover (heavy : Heavy B)
    (X : Fin (m+1) → V) (a : Fin (m+1) → E)
    (hx : Function.Injective X) (ha : Function.Injective a)
    (h : ∀ i, Joins (D (a i)) (X i) (X (i+1))) :
    ¬Active B (List.ofFn a) := by
  intro covered
  let U := univ.image a
  have sum : (∑ e ∈ U, B.cost e) ≤ c := by
    unfold U
    rw [sum_image ha.injOn]
    exact tour_bound B X a hx ha h
  have rest : (∑ e ∈ univ \ U, B.cost e) ≤ ((univ \ U).card : ℤ) := by
    calc
      _ ≤ ∑ _e ∈ univ \ U, (1 : ℤ) := by
        apply sum_le_sum
        intro e he
        apply B.vacant
        intro hn
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (covered _ hn)
        exact (mem_sdiff.mp he).2 (mem_image_of_mem _ (mem_univ _))
      _ = _ := by simp
  have hh : (univ \ U).card < c := by
    have ha : 0 < U.card := card_pos.mpr ⟨a 0,mem_image_of_mem _ (mem_univ _)⟩
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have := heavy.many
    have := B.hc
    omega
  have tot := heavy.total
  rw [← sum_sdiff (subset_univ U)] at tot
  omega

def chargeList (B : Board G p c D) (L : List E) := (L.map B.cost).sum

lemma charge_row (a : Fin (m+1) → E) :
    chargeList B (List.ofFn a) = ∑ i, B.cost (a i) := by
  rw [chargeList,List.map_ofFn,List.sum_ofFn]; rfl

lemma combine {e f : E} {u v u' v' : V} {x y : W}
    (hx : x ∈ B.body e) (hy : y ∈ B.body f) (ef : e ≠ f)
    (q : G.Walk x y) (hq : q.IsPath) (off : ∀ z ∈ q.support, ∀ i, z ≠ B.site i)
    (clean : ∀ z ∈ q.support, (z ∈ B.body e → z = x) ∧ (z ∈ B.body f → z = y))
    (X Y : Fin (m+1) → V) (a b : Fin (m+1) → E)
    (h : Route D e f u v X a) (h' : Route D e f u' v' Y b)
    (he : Joins (D e) u u') (hf : Joins (D f) v v')
    (skip : ∀ i ∈ List.ofFn a ++ List.ofFn b, touched B q i → i = e ∨ i = f)
    (cost : 2 * (c : ℤ) + B.cost e + B.cost f ≤ chargeList B (List.ofFn a ++ List.ofFn b)) :
    False := by
  classical
  have qpos : 0 < q.length := by
    by_contra! he
    have hxy := eq_of_length_eq_zero (Nat.eq_zero_of_le_zero he : q.length = 0)
    exact Set.disjoint_left.mp (B.sep _ _ ef) hx (hxy.symm ▸ hy)
  obtain ⟨A,A',s,s',l,l',hl⟩ := split_cost B he hx
  obtain ⟨R,R',t,t',r,r',hr⟩ := split_cost B hf hy
  have ok (i) (hi : i ∈ List.ofFn a ++ List.ofFn b) (z) (hz : z ∈ q.support)
      (hbi : z ∈ B.body i) : (i=e ∧ z=x) ∨ (i=f ∧ z=y) := by
    rcases skip i hi ⟨z,hz,hbi⟩ with rfl|rfl
    · exact .inl ⟨rfl,(clean _ hz).1 hbi⟩
    exact .inr ⟨rfl,(clean _ hz).2 hbi⟩
  have ca := route_bound B l r q hq off X a h (fun i => ok _ (List.mem_append.mpr (.inl
    (List.mem_ofFn.mpr ⟨i,rfl⟩))))
  have cb := route_bound B l' r' q hq off Y b h' (fun i => ok _ (List.mem_append.mpr (.inr
    (List.mem_ofFn.mpr ⟨i,rfl⟩))))
  simp only [chargeList,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,Function.comp_def] at cost
  omega

end OP3440.Short

namespace OP3440.Short
open Finset SimpleGraph SimpleGraph.Walk Net Reprice
abbrev Site (n : ℕ) := Fin (n+1)
abbrev Edge (n : ℕ) := Fin (2*(n+1))
abbrev Diagram (n : ℕ) := Edge n → Site n × Site n
variable {W : Type*} {G : SimpleGraph W} {p c n : ℕ}
-- One byte per step. The high digit specifies the site and the low digit the edge.
def digit (r i : ℕ) := (r >>> (4*i)) % 16
def atV (n r : ℕ) {m : ℕ} (i : Fin m) : Site n := Fin.ofNat _ (digit r (2*i.val+1))
def atE (n r : ℕ) {m : ℕ} (i : Fin m) : Edge n := Fin.ofNat _ (digit r (2*i.val))
def row (n r : ℕ) := List.ofFn (atE n r : Site n → _)
def line (n r : ℕ) := List.ofFn (atE n r : Fin (n+2) → _)

def closedRow (D : Diagram n) (r : ℕ) : Bool :=
  decide ((List.ofFn (atV n r : Site n → _)).Nodup ∧ (row n r).Nodup ∧
    ∀ i : Site n, Joins (D (atE n r i)) (atV n r i) (atV n r (i+1)))

def firstSite (n r : ℕ) := atV n r (1 : Fin (n+2))
def lastSite (n r : ℕ) := atV n r (Fin.last (n+1))
def openRow (D : Diagram n) (e f : Edge n) (r : ℕ) : Bool :=
  decide ((List.ofFn (fun i : Site n => atV n r i.succ)).Nodup ∧ (line n r).Nodup ∧
    atE n r (0 : Fin (n+2)) = e ∧ atE n r (Fin.last (n+1)) = f ∧
    ∀ i : Fin (n+2), i ≠ 0 → i ≠ Fin.last (n+1) →
      Joins (D (atE n r i)) (atV n r i) (atV n r (i+1)))

variable {D : Diagram n} (B : Board G p c D)
lemma closed_ok (heavy : Heavy B) {r : ℕ} (hr : closedRow D r = true) :
    chargeList B (row n r) ≤ (c : ℤ) ∧ ¬ Active B (row n r) := by
  simp only [closedRow,row,decide_eq_true_eq,List.nodup_ofFn] at hr
  rw [row,charge_row]
  exact ⟨tour_bound B _ _ hr.1 hr.2.1 hr.2.2,small_cover B heavy _ _ hr.1 hr.2.1 hr.2.2⟩

lemma open_ok {r : ℕ} {e f : Edge n} (h : openRow D e f r = true) :
    Route D e f (firstSite n r) (lastSite n r) (m := n+1) (atV n r) (atE n r) := by
  simp only [openRow,line,decide_eq_true_eq,List.nodup_ofFn] at h
  refine ⟨by omega,h.2.1,?_,h.2.2.1,h.2.2.2.1,rfl,rfl,h.2.2.2.2⟩
  intro i j hi hj he
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
  exact congrArg Fin.succ (h.1 he)

structure Swap where
  a : ℕ
  b : ℕ
  left : ℕ
  right : ℕ

def allEdges (n : ℕ) := List.finRange (2*(n+1))

def pays (D : Diagram n) (e f : Edge n) (M : List (Edge n)) (w : Swap) : Bool :=
  openRow D e f w.a && openRow D e f w.b &&
  decide (Joins (D e) (firstSite n w.a) (firstSite n w.b) ∧
    Joins (D f) (lastSite n w.a) (lastSite n w.b)) &&
  (line n w.a ++ line n w.b).all (fun i => decide (i=e ∨ i=f ∨ i ∉ M)) &&
  closedRow D w.left && closedRow D w.right &&
  decide (((line n w.a ++ line n w.b) ++ row n w.left ++ row n w.right).Perm
    (e :: f :: (allEdges n ++ allEdges n)))

lemma all_cost : chargeList B (allEdges n) = ∑ i, B.cost i := by
  change ((List.ofFn (id : Edge n → Edge n)).map B.cost).sum = _
  rw [List.map_ofFn,List.sum_ofFn]; rfl

lemma charge_append (L K : List (Edge n)) :
    chargeList B (L ++ K) = chargeList B L + chargeList B K := by simp [chargeList]

lemma pay_false (heavy : Heavy B) {e f : Edge n} (ef : e ≠ f)
    {x y : W} (hx : x ∈ B.body e) (hy : y ∈ B.body f)
    (q : G.Walk x y) (hq : q.IsPath) (off : ∀ z ∈ q.support, ∀ i, z ≠ B.site i)
    (clean : ∀ z ∈ q.support, (z ∈ B.body e → z = x) ∧ (z ∈ B.body f → z = y))
    {M : List (Edge n)} (inc : ∀ i, touched B q i → i = e ∨ i = f ∨ i ∈ M)
    {w : Swap} (hp : pays D e f M w = true) : False := by
  simp only [pays,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨ha,hb⟩,he,hf⟩,skip⟩,hl⟩,hr⟩,perm⟩
  apply combine B hx hy ef q hq off clean _ _ _ _ (open_ok ha) (open_ok hb) he hf
  · intro i hi ht
    have := skip i hi
    have := inc i ht
    tauto
  have left := (closed_ok B heavy hl).1
  have right := (closed_ok B heavy hr).1
  have sum : chargeList B (((line n w.a ++ line n w.b) ++ row n w.left) ++ row n w.right) =
      B.cost e + (B.cost f + chargeList B (allEdges n ++ allEdges n)) := by
    simpa only [chargeList,List.map_cons,List.sum_cons] using (perm.map B.cost).sum_eq
  rw [charge_append,charge_append,charge_append B (allEdges n),all_cost] at sum
  change 2 * (c : ℤ) + B.cost e + B.cost f ≤ chargeList B (line n w.a ++ line n w.b)
  have := heavy.total
  omega

end OP3440.Short

namespace OP3440.Short
open Finset SimpleGraph SimpleGraph.Walk Net Reprice
abbrev Part (E : Type*) := List E × List E

section
variable {E α β : Type*} [DecidableEq E]

-- Delete one side of each part in every possible way.
def remove (K U : List E) := K.filter fun i => decide (i ∉ U)
def choices : List (Part E) → List E → List (List E)
  | [], K => [K]
  | (U,V)::P, K => choices P (remove K U) ++ choices P (remove K V)

lemma choose_side (P : List (Part E)) (K : List E) (T : E → Prop)
    (h : ∀ i, T i → i ∈ K)
    (free : ∀ g ∈ P, ∀ i ∈ g.1, ∀ j ∈ g.2, T i → T j → False) :
    ∃ M ∈ choices P K, ∀ i, T i → i ∈ M := by
  classical
  induction P generalizing K with
  | nil => exact ⟨K,by simp [choices],h⟩
  | cons g P ih =>
    obtain ⟨U,V⟩ := g
    have rest := fun g (hg : g ∈ P) => free g (List.mem_cons_of_mem _ hg)
    by_cases hh : ∃ i ∈ U, T i
    · obtain ⟨i,hi,ti⟩ := hh
      have hn (j) (tj : T j) : j ∉ V := fun hj => free _ (List.mem_cons_self) i hi j hj ti tj
      obtain ⟨M,hm,H⟩ := ih (remove K V)
        (fun j tj => List.mem_filter.mpr ⟨h _ tj,decide_eq_true (hn j tj)⟩) rest
      exact ⟨M,List.mem_append.mpr (.inr hm),H⟩
    have hn (i) (ti : T i) : i ∉ U := fun hi => hh ⟨i,hi,ti⟩
    obtain ⟨M,hm,H⟩ := ih (remove K U)
      (fun i ti => List.mem_filter.mpr ⟨h _ ti,decide_eq_true (hn i ti)⟩) rest
    exact ⟨M,List.mem_append.mpr (.inl hm),H⟩

def pairwiseCheck (f : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, y::ys => f x y && pairwiseCheck f xs ys

lemma pairwise_ok {f : α → β → Bool} {X : List α} {Y : List β}
    (h : pairwiseCheck f X Y = true) {x} (hx : x ∈ X) : ∃ y, f x y = true := by
  induction X generalizing Y with
  | nil => contradiction
  | cons a X ih =>
    cases Y with
    | nil => contradiction
    | cons b Y =>
      rw [pairwiseCheck,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨b,h.1⟩
      exact ih h.2 hx

def separate (P : List (Part E)) : Bool :=
  P.all fun g => P.all fun l => g.1.all fun i => decide (i ∉ l.2)

def tasks (P : List (Part E)) (K : List E) : List (E × E × List E) :=
  P.flatMap fun g => g.1.flatMap fun e => g.2.flatMap fun f =>
    (choices (P.filter (fun l => decide (l ≠ g))) (remove K (g.1 ++ g.2))).map (fun M => (e,f,M))

end

variable {W E V : Type*} {G : SimpleGraph W} {p c : ℕ} {D : E → V × V}
  (B : Board G p c D) [DecidableEq E]

lemma shortest (P : List (Part E)) (K : List E) (ok : Active B K)
    (sep : separate P = true) (bad : ∀ M ∈ choices P K, ¬Active B M) :
    ∃ e f M, (e,f,M) ∈ tasks P K ∧ e ≠ f ∧
    ∃ x ∈ B.body e, ∃ y ∈ B.body f, ∃ q : G.Walk x y, q.IsPath ∧
      (∀ z ∈ q.support, ∀ i, z ≠ B.site i) ∧
      (∀ z ∈ q.support, (z ∈ B.body e → z = x) ∧ (z ∈ B.body f → z = y)) ∧
      (∀ i, touched B q i → i = e ∨ i = f ∨ i ∈ M) := by
  classical
  simp only [separate,List.all_eq_true,decide_eq_true_eq] at sep
  let U (i : Fin P.length) := {x | ∃ e ∈ (P.get i).1, x ∈ B.body e}
  let T (i : Fin P.length) := {y | ∃ f ∈ (P.get i).2, y ∈ B.body f}
  let Z := Set.range B.site
  have hd (i j) (z) (hu : z ∈ U i) (hv : z ∈ T j) : False := by
    obtain ⟨e,he,hx⟩ := hu
    obtain ⟨f,hf,hy⟩ := hv
    exact Set.disjoint_left.mp (B.sep e f (fun eq =>
      sep _ (P.get_mem i) _ (P.get_mem j) _ he (eq.symm ▸ hf))) hx hy
  have hh : ∃ i, ∃ x ∈ U i, ∃ y ∈ T i, ∃ q : G.Walk x y, ∀ z ∈ q.support, z ∉ Z := by
    by_contra no
    suffices H : ∀ g ∈ P, ∀ e ∈ g.1, ∀ f ∈ g.2, (B.body e).Nonempty → (B.body f).Nonempty → False by
      obtain ⟨M,hm,H'⟩ := choose_side P K _ ok H
      exact bad M hm H'
    rintro g hg e he f hf ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨q,hq⟩ := B.conn _ _ _ hx _ hy
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
    exact no ⟨i,x,⟨e,he,hx⟩,y,⟨f,hf,hy⟩,q,fun z hz ⟨a,ha⟩ => hq z hz a ha.symm⟩
  obtain ⟨i,x,⟨e,he,hx⟩,y,⟨f,hf,hy⟩,q,hq,ho,minimal⟩ := OP3440.shortest_pair hd hh
  have ef : e ≠ f := fun eq => sep _ (P.get_mem i) _ (P.get_mem i) _ he (eq.symm ▸ hf)
  have left (j) (hj : j ∈ (P.get i).1) (z) (hz : z ∈ q.support) (hjz : z ∈ B.body j) :
      z = x := (minimal i z hz ⟨j,hj,hjz⟩ _ q.end_mem_support ⟨f,hf,hy⟩).1
  have right (j) (hj : j ∈ (P.get i).2) (z) (hz : z ∈ q.support) (hjz : z ∈ B.body j) :
      z = y := (minimal i _ q.start_mem_support ⟨e,he,hx⟩ z hz ⟨j,hj,hjz⟩).2
  let H (j) := touched B q j ∧ j ≠ e ∧ j ≠ f
  have into (j) (hj : H j) : j ∈ remove K ((P.get i).1 ++ (P.get i).2) := by
    obtain ⟨⟨z,hz,hjz⟩,je,jf⟩ := hj
    apply List.mem_filter.mpr
    refine ⟨ok _ ⟨z,hjz⟩,decide_eq_true ?_⟩
    intro h
    rcases List.mem_append.mp h with h|h
    · exact Set.disjoint_left.mp (B.sep _ _ je) hjz ((left j h z hz hjz).symm ▸ hx)
    exact Set.disjoint_left.mp (B.sep _ _ jf) hjz ((right j h z hz hjz).symm ▸ hy)
  have free : ∀ g ∈ P.filter (fun l => decide (l ≠ P.get i)),
      ∀ j ∈ g.1, ∀ l ∈ g.2, H j → H l → False := by
    rintro g hg j hj l hl ⟨⟨z,hz,hz'⟩,ne,_⟩ ⟨⟨u,hu,hu'⟩,_⟩
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp hg).1
    have eq := (minimal a z hz ⟨j,hj,hz'⟩ u hu ⟨l,hl,hu'⟩).1
    exact Set.disjoint_left.mp (B.sep _ _ ne) hz' (eq.symm ▸ hx)
  obtain ⟨M,hm,hM⟩ := choose_side _ _ H into free
  refine ⟨e,f,M,?_,ef,x,hx,y,hy,q,hq,fun z hz a eq => ho z hz ⟨a,eq.symm⟩,
    fun z hz => ⟨left e he z hz,right f hf z hz⟩,?_⟩
  · exact List.mem_flatMap.mpr ⟨_,P.get_mem i,List.mem_flatMap.mpr ⟨_,he,
      List.mem_flatMap.mpr ⟨_,hf,List.mem_map.mpr ⟨M,hm,rfl⟩⟩⟩⟩
  intro j h
  exact or_iff_not_imp_left.mpr fun h1 => or_iff_not_imp_left.mpr fun h2 => hM j ⟨h,h1,h2⟩

end OP3440.Short

namespace OP3440.Short
open Finset
variable {n : ℕ} {W : Type*} {G : SimpleGraph W} {p c : ℕ} {D : Diagram n}

structure Stage (n : ℕ) where
  scope : List (Edge n)
  parts : List (Part (Edge n))
  covers : List ℕ
  swaps : List Swap

def smaller (L K : List (Edge n)) := L.all fun e => decide (e ∈ K)
def settles (D : Diagram n) (known : List (List (Edge n))) (K : List (Edge n)) (r : ℕ) :=
  (if r = 0 then known.any (smaller K) else closedRow D r && smaller K (row n r))
def stageOK (D : Diagram n) (known : List (List (Edge n))) (s : Stage n) :=
  separate s.parts &&
  pairwiseCheck (settles D known) (choices s.parts s.scope) s.covers &&
  pairwiseCheck (fun t w => pays D t.1 t.2.1 t.2.2 w) (tasks s.parts s.scope) s.swaps

def checkProof (D : Diagram n) : List (Stage n) → List (List (Edge n)) → Bool
  | [], known => known.any (smaller (allEdges n))
  | s::ss, known => stageOK D known s && checkProof D ss (s.scope::known)

lemma closed_diagram (B : Board G p c D) (heavy : Heavy B) (ss : List (Stage n))
    (known : List (List (Edge n))) (bad : ∀ K ∈ known, ¬Active B K)
    (h : checkProof D ss known = true) : False := by
  have sub (K L : List (Edge n)) (ha : Active B K) (hs : smaller K L = true) : Active B L := by
    simp only [smaller,List.all_eq_true,decide_eq_true_eq] at hs
    exact fun i hi => hs i (ha i hi)
  induction ss generalizing known with
  | nil =>
    obtain ⟨L,hl,hs⟩ := List.any_eq_true.mp h
    exact bad L hl (sub _ _ (fun i _ => List.mem_finRange i) hs)
  | cons s ss ih =>
    rw [checkProof,Bool.and_eq_true,stageOK,Bool.and_eq_true,Bool.and_eq_true] at h
    apply ih (s.scope::known) _ h.2
    intro L hl
    rcases List.mem_cons.mp hl with rfl|hl
    swap
    · exact bad _ hl
    intro active
    have residual (K) (hk : K ∈ choices s.parts s.scope) : ¬Active B K := by
      obtain ⟨r,hr⟩ := pairwise_ok h.1.1.2 hk
      intro ha
      unfold settles at hr
      split at hr
      · obtain ⟨T,ht,hs⟩ := List.any_eq_true.mp hr
        exact bad T ht (sub _ _ ha hs)
      rw [Bool.and_eq_true] at hr
      exact (closed_ok B heavy hr.1).2 (sub _ _ ha hr.2)
    obtain ⟨e,f,M,hm,ef,x,hx,y,hy,q,hq,ho,hclean,inc⟩ :=
      shortest B s.parts s.scope active h.1.1.1 residual
    obtain ⟨w,hw⟩ := pairwise_ok h.1.2 hm
    exact pay_false B heavy ef hx hy q hq ho hclean inc hw

def Excluded (D : Diagram n) : Prop :=
  ∃ ss, checkProof D ss [] = true

end OP3440.Short

namespace OP3440.Short
open Finset
variable {n p c : ℕ} {W V E V' E' : Type*} {G : SimpleGraph W}
  {D : E → V × V} {D' : E' → V' × V'}

lemma reindex [Fintype E] [Fintype E'] (B : Board G p c D) (h : Heavy B)
    (v : V' → V) (hv : Function.Injective v) (a : E' → E) (ha : Function.Bijective a)
    (map : ∀ i, Joins (D (a i)) (v (D' i).1) (v (D' i).2)) :
    ∃ B' : Board G p c D', Heavy B' := by
  let B' : Board G p c D' :=
    { site := B.site ∘ v, body := B.body ∘ a, cost := B.cost ∘ a, cut := B.cut ∘ a
      inj := B.inj.comp hv
      sep := fun i j ne => B.sep _ _ (ha.1.ne ne)
      off := fun _ _ => B.off _ _
      once := fun _ _ u w => ha.1 (B.once _ _ u w)
      thread := fun i => B.use (map i)
      hc := B.hc, maxP := B.maxP, maxC := B.maxC
      conn := by
        intro i j x hx y hy
        obtain ⟨q,hq⟩ := B.conn (a i) (a j) x hx y hy
        exact ⟨q,fun z hz t => hq z hz (v t)⟩
      vacant := fun i => B.vacant (a i) }
  have eq : ∑ e, B'.cost e = ∑ e, B.cost e := Fintype.sum_equiv (Equiv.ofBijective a ha) _ _ (fun _ => rfl)
  exact ⟨B',h.total.trans_eq eq.symm,(Fintype.card_congr (Equiv.ofBijective a ha)).le.trans h.many⟩

def slot (n : ℕ) (i : Edge n) : Site n := Fin.ofNat (n+1) (i.val % (n+1))

def model (s : Site n → Site n) : Diagram n := fun i =>
  let j := slot n i
  if i.val < n+1 then (j,j+1) else (s j,s (j+1))

def code (m r : ℕ) [NeZero m] (i : Fin m) : Fin m := Fin.ofNat _ (digit r i.val)
def pattern (n r : ℕ) : Diagram n := model (code (n+1) r)
def readOrder (n : ℕ) (P : List (Site n)) (i : Site n) := P.getD i.val 0

def matchesOrder (n : ℕ) (known : List ℕ) (P : List (Site n)) (z : ℕ × ℕ × ℕ) : Bool :=
  let v := code (n+1) z.2.1
  let a := code (2*(n+1)) z.2.2
  let src := pattern n z.1
  let dst := model (readOrder n (0::P))
  decide (z.1 ∈ known ∧ (List.ofFn v).Nodup ∧ (List.ofFn a).Nodup ∧
    ∀ i, Joins (dst (a i)) (v (src i).1) (v (src i).2))

def allOrders (n : ℕ) := ((List.finRange n).map Fin.succ).permutations'
def catalogue (n : ℕ) (known : List ℕ) (cert : List (ℕ × ℕ × ℕ)) :=
  pairwiseCheck (matchesOrder n known) (allOrders n) cert

lemma contains_order (s : Site n → Site n) (hs : Function.Bijective s) (s0 : s 0 = 0) :
    ∃ L ∈ allOrders n, readOrder n (0::L) = s := by
  let L := List.ofFn fun i : Fin n => s i.succ
  have eq : 0::L = List.ofFn s := by rw [List.ofFn_succ,s0]
  have perm : (List.ofFn s).Perm (List.finRange (n+1)) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hs.1) (List.nodup_finRange _)).mpr
    intro i
    exact iff_of_true (List.mem_ofFn.mpr (hs.2 i)) (List.mem_finRange i)
  rw [← eq,List.finRange_succ] at perm
  refine ⟨L,List.mem_permutations'.mpr perm.cons_inv,?_⟩
  rw [eq]
  funext i
  unfold readOrder
  rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos i.isLt]; rfl

def Impossible (G : SimpleGraph W) (p c n : ℕ) : Prop :=
  ∀ s : Site n → Site n, Function.Bijective s → s 0 = 0 →
    ∀ B : Board G p c (model s), Heavy B → False

lemma finish_table (n : ℕ) (known : List ℕ) (cert : List (ℕ × ℕ × ℕ))
    (ex : ∀ r ∈ known, Excluded (pattern n r)) (checked : catalogue n known cert = true) :
    Impossible G p c n := by
  intro s hs s0 B h
  obtain ⟨L,hL,hLs⟩ := contains_order s hs s0
  obtain ⟨z,hz⟩ := pairwise_ok (show pairwiseCheck _ _ _ = true from checked) hL
  simp only [matchesOrder,decide_eq_true_eq,List.nodup_ofFn,hLs] at hz
  obtain ⟨steps,hsteps⟩ := ex z.1 hz.1
  obtain ⟨T,ht⟩ := reindex (D' := pattern n z.1) B h _ hz.2.1 _
    ⟨hz.2.2.1,Finite.surjective_of_injective hz.2.2.1⟩ hz.2.2.2
  exact closed_diagram T ht steps [] (by simp) hsteps

end OP3440.Short

namespace OP3440.Short

def steps012 : List (Stage 2) := [⟨[0,1,2,3,4,5],[([0],[3]),([1],[4]),([2],[5])],[1254405,1254402,1253637,1253634,1057797,1057794,1057029,1057026],[
    ⟨320930304,52564224,1254405,1057797⟩,
    ⟨320931072,52760832,1254402,1057794⟩,
    ⟨321126912,52564992,1253637,1057029⟩,
    ⟨321127680,52761600,1253634,1057026⟩,
    ⟨604114945,335553025,1254405,1253637⟩,
    ⟨604311553,335553793,1254402,1253634⟩,
    ⟨604115713,335749633,1057797,1057029⟩,
    ⟨604312321,335750401,1057794,1057026⟩,
    ⟨84943106,621871106,1254405,1254402⟩,
    ⟨84943874,622067714,1253637,1253634⟩,
    ⟨85139714,621871874,1057797,1057794⟩,
    ⟨85140482,622068482,1057029,1057026⟩]⟩]

theorem done012 : Excluded (pattern 2 528) :=
  ⟨steps012, by decide +kernel⟩

end OP3440.Short

namespace OP3440.Short

def list3 : List (ℕ × ℕ × ℕ) :=
  [(528,528,2164035),(528,528,2163525)]

lemma table3 : catalogue 2 [528] list3 = true := by decide +kernel

lemma number3 {W : Type*} {G : SimpleGraph W} {p c : ℕ} : Impossible G p c 2 := by
  apply finish_table _ _ _ _ (table3)
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  · exact done012

end OP3440.Short

namespace OP3440.Short

def steps0123 : List (Stage 3) := [⟨[0,1,2,3,4,5,6,7],[([0],[4]),([1],[5]),([2],[6]),([3],[7])],[337982983,337982979,337981959,337981955,337720839,337720835,337719815,337719811,270874119,270874115,270873095,270873091,270611975,270611971,270610951,270610947],[
    ⟨86456271616,18037739776,337982983,270874119⟩,
    ⟨86456272640,18104848640,337982979,270874115⟩,
    ⟨86456533760,18038001920,337981959,270873095⟩,
    ⟨86456534784,18105110784,337981955,270873091⟩,
    ⟨86523380480,18037740800,337720839,270611975⟩,
    ⟨86523381504,18104849664,337720835,270611971⟩,
    ⟨86523642624,18038002944,337719815,270610951⟩,
    ⟨86523643648,18105111808,337719811,270610947⟩,
    ⟨159752851457,90197664257,337982983,337720839⟩,
    ⟨159753113601,90197926401,337982979,337720835⟩,
    ⟨159819960321,90197665281,337981959,337719815⟩,
    ⟨159820222465,90197927425,337981955,337719811⟩,
    ⟨159752852481,90264773121,270874119,270611975⟩,
    ⟨159753114625,90265035265,270874115,270611971⟩,
    ⟨159819961345,90264774145,270873095,270610951⟩,
    ⟨159820223489,90265036289,270873091,270610947⟩,
    ⟨231979622658,163493982978,337982983,337981959⟩,
    ⟨232046731522,163493984002,337982979,337981955⟩,
    ⟨231979623682,163561091842,337720839,337719815⟩,
    ⟨232046732546,163561092866,337720835,337719811⟩,
    ⟨231979884802,163494245122,270874119,270873095⟩,
    ⟨232046993666,163494246146,270874115,270873091⟩,
    ⟨231979885826,163561353986,270611975,270610951⟩,
    ⟨232046994690,163561355010,270611971,270610947⟩,
    ⟨30335382019,236794740739,337982983,337982979⟩,
    ⟨30335383043,236861849603,337981959,337981955⟩,
    ⟨30335644163,236795002883,337720839,337720835⟩,
    ⟨30335645187,236862111747,337719815,337719811⟩,
    ⟨30402490883,236794741763,270874119,270874115⟩,
    ⟨30402491907,236861850627,270873095,270873091⟩,
    ⟨30402753027,236795003907,270611975,270611971⟩,
    ⟨30402754051,236862112771,270610951,270610947⟩]⟩]

theorem done0123 : Excluded (pattern 3 12816) :=
  ⟨steps0123, by decide +kernel⟩

end OP3440.Short

namespace OP3440.Short

def steps0132 : List (Stage 3) := [⟨[0,1,2,3,4,5,6,7],[([0],[4]),([2],[6]),([1,3],[5,7])],[339027463,337720835,339026439,337719811,271918599,270611971,271917575,270610947],[
    ⟨86456271616,18037739776,339027463,271918599⟩,
    ⟨86790768384,17837462784,337720835,270611971⟩,
    ⟨86456533760,18038001920,339026439,271917575⟩,
    ⟨86791030528,17837724928,337719811,270610947⟩,
    ⟨231979622658,163493982978,339027463,339026439⟩,
    ⟨232280565506,163327259906,337720835,337719811⟩,
    ⟨231979884802,163494245122,271918599,271917575⟩,
    ⟨232280827650,163327522050,270611971,270610947⟩,
    ⟨228204154881,90197664257,339027463,337720835⟩,
    ⟨228271263745,90197665281,339026439,337719811⟩,
    ⟨228204155905,90264773121,271918599,270611971⟩,
    ⟨228271264769,90264774145,271917575,270610947⟩,
    ⟨168342786049,30336688641,339027463,337720835⟩,
    ⟨168409894913,30336689665,339026439,337719811⟩,
    ⟨168342787073,30403797505,271918599,270611971⟩,
    ⟨168409895937,30403798529,271917575,270610947⟩,
    ⟨90196881923,228204806147,339027463,337720835⟩,
    ⟨90196882947,228271915011,339026439,337719811⟩,
    ⟨90263990787,228204807171,271918599,270611971⟩,
    ⟨90263991811,228271916035,271917575,270610947⟩,
    ⟨30335382019,168343961603,339027463,337720835⟩,
    ⟨30335383043,168411070467,339026439,337719811⟩,
    ⟨30402490883,168343962627,271918599,270611971⟩,
    ⟨30402491907,168411071491,271917575,270610947⟩]⟩]

theorem done0132 : Excluded (pattern 3 8976) :=
  ⟨steps0132, by decide +kernel⟩

end OP3440.Short

namespace OP3440.Short

def list4 : List (ℕ × ℕ × ℕ) :=
  [(12816,12816,839939668),(8976,8496,19088743),(8976,12816,1113601303),(8976,12816,1917859348),(8976,8496,19101268),(12816,12816,839927143)]

lemma table4 : catalogue 3 [12816,8976] list4 = true := by decide +kernel

lemma number4 {W : Type*} {G : SimpleGraph W} {p c : ℕ} : Impossible G p c 3 := by
  apply finish_table _ _ _ _ (table4)
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact done0123
  · exact done0132

end OP3440.Short

namespace OP3440.Short

def steps01234 : List (Stage 4) := [⟨[0,1,2,3,4,5,6,7,8,9],[([0],[5]),([1],[6]),([2],[7]),([3],[8]),([4],[9])],[90835470345,90835470340,90835469065,90835469060,90835142665,90835142660,90835141385,90835141380,90751584265,90751584260,90751582985,90751582980,90751256585,90751256580,90751255305,90751255300,69360633865,69360633860,69360632585,69360632580,69360306185,69360306180,69360304905,69360304900,69276747785,69276747780,69276746505,69276746500,69276420105,69276420100,69276418825,69276418820],[
    ⟨23232321356800,5790473785600,90835470345,69360633865⟩,
    ⟨23232321358080,5811948622080,90835470340,69360633860⟩,
    ⟨23232321684480,5790557671680,90835469065,69360632585⟩,
    ⟨23232321685760,5812032508160,90835469060,69360632580⟩,
    ⟨23232405242880,5790474113280,90835142665,69360306185⟩,
    ⟨23232405244160,5811948949760,90835142660,69360306180⟩,
    ⟨23232405570560,5790557999360,90835141385,69360304905⟩,
    ⟨23232405571840,5812032835840,90835141380,69360304900⟩,
    ⟨23253796193280,5790473786880,90751584265,69276747785⟩,
    ⟨23253796194560,5811948623360,90751584260,69276747780⟩,
    ⟨23253796520960,5790557672960,90751582985,69276746505⟩,
    ⟨23253796522240,5812032509440,90751582980,69276746500⟩,
    ⟨23253880079360,5790474114560,90751256585,69276420105⟩,
    ⟨23253880080640,5811948951040,90751256580,69276420100⟩,
    ⟨23253880407040,5790558000640,90751255305,69276418825⟩,
    ⟨23253880408320,5812032837120,90751255300,69276418820⟩,
    ⟨41997314560001,24190400012801,90835470345,90751584265⟩,
    ⟨41997314887681,24190483898881,90835470340,90751584260⟩,
    ⟨41997398446081,24190400340481,90835469065,90751582985⟩,
    ⟨41997398773761,24190484226561,90835469060,90751582980⟩,
    ⟨42018789396481,24190400014081,90835142665,90751256585⟩,
    ⟨42018789724161,24190483900161,90835142660,90751256580⟩,
    ⟨42018873282561,24190400341761,90835141385,90751255305⟩,
    ⟨42018873610241,24190484227841,90835141380,90751255300⟩,
    ⟨41997314561281,24211874849281,69360633865,69276747785⟩,
    ⟨41997314888961,24211958735361,69360633860,69276747780⟩,
    ⟨41997398447361,24211875176961,69360632585,69276746505⟩,
    ⟨41997398775041,24211959063041,69360632580,69276746500⟩,
    ⟨42018789397761,24211874850561,69360306185,69276420105⟩,
    ⟨42018789725441,24211958736641,69360306180,69276420100⟩,
    ⟨42018873283841,24211875178241,69360304905,69276418825⟩,
    ⟨42018873611521,24211959064321,69360304900,69276418820⟩,
    ⟨60760970502402,42953972396802,90835470345,90835142665⟩,
    ⟨60761054388482,42953972724482,90835470340,90835142660⟩,
    ⟨60782445338882,42953972398082,90835469065,90835141385⟩,
    ⟨60782529224962,42953972725762,90835469060,90835141380⟩,
    ⟨60760970503682,42975447233282,90751584265,90751256585⟩,
    ⟨60761054389762,42975447560962,90751584260,90751256580⟩,
    ⟨60782445340162,42975447234562,90751582985,90751255305⟩,
    ⟨60782529226242,42975447562242,90751582980,90751255300⟩,
    ⟨60760970830082,42954056282882,69360633865,69360306185⟩,
    ⟨60761054716162,42954056610562,69360633860,69360306180⟩,
    ⟨60782445666562,42954056284162,69360632585,69360304905⟩,
    ⟨60782529552642,42954056611842,69360632580,69360304900⟩,
    ⟨60760970831362,42975531119362,69276747785,69276420105⟩,
    ⟨60761054717442,42975531447042,69276747780,69276420100⟩,
    ⟨60782445667842,42975531120642,69276746505,69276418825⟩,
    ⟨60782529553922,42975531448322,69276746500,69276418820⟩,
    ⟨79182287680003,61718965273603,90835470345,90835469065⟩,
    ⟨79203762516483,61718965274883,90835470340,90835469060⟩,
    ⟨79182287681283,61740440110083,90835142665,90835141385⟩,
    ⟨79203762517763,61740440111363,90835142660,90835141380⟩,
    ⟨79182288007683,61719049159683,90751584265,90751582985⟩,
    ⟨79203762844163,61719049160963,90751584260,90751582980⟩,
    ⟨79182288008963,61740523996163,90751256585,90751255305⟩,
    ⟨79203762845443,61740523997443,90751256580,90751255300⟩,
    ⟨79182371566083,61718965601283,69360633865,69360632585⟩,
    ⟨79203846402563,61718965602563,69360633860,69360632580⟩,
    ⟨79182371567363,61740440437763,69360306185,69360304905⟩,
    ⟨79203846403843,61740440439043,69360306180,69360304900⟩,
    ⟨79182371893763,61719049487363,69276747785,69276746505⟩,
    ⟨79203846730243,61719049488643,69276747780,69276746500⟩,
    ⟨79182371895043,61740524323843,69276420105,69276418825⟩,
    ⟨79203846731523,61740524325123,69276420100,69276418820⟩,
    ⟨9964881068804,80483963699204,90835470345,90835470340⟩,
    ⟨9964881070084,80505438535684,90835469065,90835469060⟩,
    ⟨9964881396484,80484047585284,90835142665,90835142660⟩,
    ⟨9964881397764,80505522421764,90835141385,90835141380⟩,
    ⟨9964964954884,80483964026884,90751584265,90751584260⟩,
    ⟨9964964956164,80505438863364,90751582985,90751582980⟩,
    ⟨9964965282564,80484047912964,90751256585,90751256580⟩,
    ⟨9964965283844,80505522749444,90751255305,90751255300⟩,
    ⟨9986355905284,80483963700484,69360633865,69360633860⟩,
    ⟨9986355906564,80505438536964,69360632585,69360632580⟩,
    ⟨9986356232964,80484047586564,69360306185,69360306180⟩,
    ⟨9986356234244,80505522423044,69360304905,69360304900⟩,
    ⟨9986439791364,80483964028164,69276747785,69276747780⟩,
    ⟨9986439792644,80505438864644,69276746505,69276746500⟩,
    ⟨9986440119044,80484047914244,69276420105,69276420100⟩,
    ⟨9986440120324,80505522750724,69276418825,69276418820⟩]⟩]

theorem done01234 : Excluded (pattern 4 274960) :=
  ⟨steps01234, by decide +kernel⟩

end OP3440.Short

namespace OP3440.Short

def steps01243 : List (Stage 4) := [⟨[0,1,2,3,4,5,6,7,8,9],[([0],[5]),([1],[6]),([3],[8]),([2,4],[7,9])],[90836514825,90835142660,90836513545,90835141380,90752628745,90751256580,90752627465,90751255300,69361678345,69360306180,69361677065,69360304900,69277792265,69276420100,69277790985,69276418820],[
    ⟨23232321356800,5790473785600,90836514825,69361678345⟩,
    ⟨23232672631040,5743497908480,90835142660,69360306180⟩,
    ⟨23232321684480,5790557671680,90836513545,69361677065⟩,
    ⟨23232672958720,5743581794560,90835141380,69360304900⟩,
    ⟨23253796193280,5790473786880,90752628745,69277792265⟩,
    ⟨23254147467520,5743497909760,90751256580,69276420100⟩,
    ⟨23253796520960,5790557672960,90752627465,69277790985⟩,
    ⟨23254147795200,5743581795840,90751255300,69276418820⟩,
    ⟨41997314560001,24190400012801,90836514825,90752628745⟩,
    ⟨42087240765441,24190216513281,90835142660,90751256580⟩,
    ⟨41997398446081,24190400340481,90836513545,90752627465⟩,
    ⟨42087324651521,24190216840961,90835141380,90751255300⟩,
    ⟨41997314561281,24211874849281,69361678345,69277792265⟩,
    ⟨42087240766721,24211691349761,69360306180,69276420100⟩,
    ⟨41997398447361,24211875176961,69361677065,69277790985⟩,
    ⟨42087324652801,24211691677441,69360304900,69276418820⟩,
    ⟨79182287680003,61718965273603,90836514825,90836513545⟩,
    ⟨79332626151683,61611576477443,90835142660,90835141380⟩,
    ⟨79182288007683,61719049159683,90752628745,90752627465⟩,
    ⟨79332710037763,61611576805123,90751256580,90751255300⟩,
    ⟨79182371566083,61718965601283,69361678345,69361677065⟩,
    ⟨79332626479363,61611660363523,69360306180,69360304900⟩,
    ⟨79182371893763,61719049487363,69277792265,69277790985⟩,
    ⟨79332710365443,61611660691203,69276420100,69276418820⟩,
    ⟨78284520956162,42953972396802,90836514825,90835142660⟩,
    ⟨78305995792642,42953972398082,90836513545,90835141380⟩,
    ⟨78284520957442,42975447233282,90752628745,90751256580⟩,
    ⟨78305995793922,42975447234562,90752627465,90751255300⟩,
    ⟨78284521283842,42954056282882,69361678345,69360306180⟩,
    ⟨78305996120322,42954056284162,69361677065,69360304900⟩,
    ⟨78284521285122,42975531119362,69277792265,69276420100⟩,
    ⟨78305996121602,42975531120642,69277790985,69276418820⟩,
    ⟨62959993757954,9964882440962,90836514825,90835142660⟩,
    ⟨62981468594434,9964882442242,90836513545,90835141380⟩,
    ⟨62959993759234,9964966327042,90752628745,90751256580⟩,
    ⟨62981468595714,9964966328322,90752627465,90751255300⟩,
    ⟨62959994085634,9986357277442,69361678345,69360306180⟩,
    ⟨62981468922114,9986357278722,69361677065,69360304900⟩,
    ⟨62959994086914,9986441163522,69277792265,69276420100⟩,
    ⟨62981468923394,9986441164802,69277790985,69276418820⟩,
    ⟨42953971680004,78284940443652,90836514825,90835142660⟩,
    ⟨42953971681284,78306415280132,90836513545,90835141380⟩,
    ⟨42975446516484,78284940771332,90752628745,90751256580⟩,
    ⟨42975446517764,78306415607812,90752627465,90751255300⟩,
    ⟨42954055566084,78284940444932,69361678345,69360306180⟩,
    ⟨42954055567364,78306415281412,69361677065,69360304900⟩,
    ⟨42975530402564,78284940772612,69277792265,69276420100⟩,
    ⟨42975530403844,78306415609092,69277790985,69276418820⟩,
    ⟨9964881068804,62960581017604,90836514825,90835142660⟩,
    ⟨9964881070084,62982055854084,90836513545,90835141380⟩,
    ⟨9964964954884,62960581345284,90752628745,90751256580⟩,
    ⟨9964964956164,62982056181764,90752627465,90751255300⟩,
    ⟨9986355905284,62960581018884,69361678345,69360306180⟩,
    ⟨9986355906564,62982055855364,69361677065,69360304900⟩,
    ⟨9986439791364,62960581346564,69277792265,69276420100⟩,
    ⟨9986439792644,62982056183044,69277790985,69276418820⟩]⟩]

theorem done01243 : Excluded (pattern 4 213520) :=
  ⟨steps01243, by decide +kernel⟩

end OP3440.Short

namespace OP3440.Short

def steps01342 : List (Stage 4) := [⟨[0,1,2,3,4,5,6,7,8,9],[([0],[5]),([3],[7]),([1,2,4],[6,8,9])],[91104946185,90751256324,91104684041,90751255300,69630109705,69276419844,69629847561,69276418820],[
    ⟨23232321356800,5790473785600,91104946185,69630109705⟩,
    ⟨23322799114496,5674863105536,90751256324,69276419844⟩,
    ⟨23232321618944,5790540894464,91104684041,69629847561⟩,
    ⟨23322866223360,5674863367680,90751255300,69276418820⟩,
    ⟨78082776052227,60619453645827,91104946185,91104684041⟩,
    ⟨78237276321283,60567631513603,90751256324,90751255300⟩,
    ⟨78082859938307,60619453973507,69630109705,69629847561⟩,
    ⟨78237276648963,60567715399683,69276419844,69276418820⟩,
    ⟨59662062391297,24190400012801,91104946185,90751256324⟩,
    ⟨59679242260481,24190400274945,91104684041,90751255300⟩,
    ⟨59662062392577,24211874849281,69630109705,69276419844⟩,
    ⟨59679242261761,24211875111425,69629847561,69276418820⟩,
    ⟨44196337815553,79384249641217,91104946185,90751256324⟩,
    ⟨44196404924417,79401429510401,91104684041,90751255300⟩,
    ⟨44196337816833,79384249968897,69630109705,69276419844⟩,
    ⟨44196404925697,79401429838081,69629847561,69276418820⟩,
    ⟨45295849443329,9965234497537,91104946185,90751256324⟩,
    ⟨45295916552193,9965234759681,91104684041,90751255300⟩,
    ⟨45295849444609,9986709334017,69630109705,69276419844⟩,
    ⟨45295916553473,9986709596161,69629847561,69276418820⟩,
    ⟨59661458874626,24189948408578,91104946185,90751256324⟩,
    ⟨59678638743810,24189948409602,91104684041,90751255300⟩,
    ⟨59661459202306,24211423245058,69630109705,69276419844⟩,
    ⟨59678639071490,24211423246082,69629847561,69276418820⟩,
    ⟨79384249641218,44053484024578,91104946185,90751256324⟩,
    ⟨79401429510402,44053484025602,91104684041,90751255300⟩,
    ⟨79384249968898,44053567910658,69630109705,69276419844⟩,
    ⟨79401429838082,44053567911682,69629847561,69276418820⟩,
    ⟨9965234497538,45152995652354,91104946185,90751256324⟩,
    ⟨9965234759682,45152995653378,91104684041,90751255300⟩,
    ⟨9986709334018,45153079538434,69630109705,69276419844⟩,
    ⟨9986709596162,45153079539458,69629847561,69276418820⟩,
    ⟨24189946970884,59662062911492,91104946185,90751256324⟩,
    ⟨24189946971908,59679242780676,91104684041,90751255300⟩,
    ⟨24211421807364,59662062912772,69630109705,69276419844⟩,
    ⟨24211421808388,59679242781956,69629847561,69276418820⟩,
    ⟨44019391808260,79384452071428,91104946185,90751256324⟩,
    ⟨44019391809284,79401631940612,91104684041,90751255300⟩,
    ⟨44019475694340,79384452072708,69630109705,69276419844⟩,
    ⟨44019475695364,79401631941892,69629847561,69276418820⟩,
    ⟨9964881068804,45390071463940,91104946185,90751256324⟩,
    ⟨9964881069828,45390138572804,91104684041,90751255300⟩,
    ⟨9986355905284,45390071465220,69630109705,69276419844⟩,
    ⟨9986355906308,45390138574084,69629847561,69276418820⟩]⟩]

theorem done01342 : Excluded (pattern 4 148240) :=
  ⟨steps01342, by decide +kernel⟩

end OP3440.Short

namespace OP3440.Short

def steps02413 : List (Stage 4) := [⟨[0,1,2,3,4,5,6,7,8,9],[([0,1,2,3,4],[5,6,7,8,9])],[160089716745,69276418820],[
    ⟨40982967486720,5790473785600,245384693508,69663401477⟩,
    ⟨41855650826496,77185010700544,159754241796,69661246980⟩,
    ⟨25530412172544,78284522328320,245384693508,69661246980⟩,
    ⟨26694079612160,61860483502336,245217969668,69913162249⟩,
    ⟨62960313632000,10188520296704,160089716745,69661246980⟩,
    ⟨40983434170369,5790005469697,245384693508,69663401477⟩,
    ⟨41997314560001,77185259939073,245384693508,160089716745⟩,
    ⟨78284939661313,25530409952513,245217969668,69913162249⟩,
    ⟨61861051830273,26694077981953,245384693508,69661246980⟩,
    ⟨62960563458049,10188051980801,245384693508,69663401477⟩,
    ⟨5790473134338,40982963828994,245384693508,69663401477⟩,
    ⟨77185259939074,41855647758594,245384693508,69663401477⟩,
    ⟨78284771566850,25431676041474,245384693508,69663401477⟩,
    ⟨61860799849730,26693859621122,245217969668,69276418820⟩,
    ⟨62960311477506,10188301088770,245384693508,69663401477⟩,
    ⟨5790254577667,40897081263107,159203668745,69913162249⟩,
    ⟨77065152182531,41996592890883,245384693508,69663401477⟩,
    ⟨78228819556611,25529856377859,245384693508,69663401477⟩,
    ⟨26693859621123,61718965273603,245384693508,69663401477⟩,
    ⟨10188301088771,62818476901379,160089716745,69914010117⟩,
    ⟨5742942832388,40983435149316,245384693508,69663401477⟩,
    ⟨41996342281988,77185428815876,160089716745,159202689796⟩,
    ⟨25529439045124,78284940443652,245384693508,69663401477⟩,
    ⟨26389237614084,61861052612612,159754241796,159203668745⟩,
    ⟨10055358891780,62960564240388,245384693508,69663401477⟩]⟩]

theorem done02413 : Excluded (pattern 4 201760) :=
  ⟨steps02413, by decide +kernel⟩

end OP3440.Short

namespace OP3440.Short

def list5 : List (ℕ × ℕ × ℕ) :=
  [(274960,274960,288317081445),(213520,136000,4886718345),(148240,143680,4886718345),(213520,66610,345797399670),(213520,205825,78182250645),(148240,74560,369774064185),(213520,262945,18020341095),(148240,205840,288316811145),(148240,274960,653741290005),(201760,274960,371390165520),(148240,274465,18020263320),(213520,274960,358378398345),(213520,274960,633256313445),(148240,274465,18020272470),(201760,274960,654820258320),(148240,274960,370307002905),(148240,205840,288317081445),(213520,262945,18020194695),(148240,74560,653208351285),(213520,205825,78182381145),(213520,66610,620138419320),(148240,143680,4886988645),(213520,136000,4886988645),(274960,274960,288316811145)]

lemma table5 : catalogue 4 [274960,213520,148240,201760] list5 = true := by decide +kernel

lemma number5 {W : Type*} {G : SimpleGraph W} {p c : ℕ} : Impossible G p c 4 := by
  apply finish_table _ _ _ _ (table5)
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact done01234
  · exact done01243
  · exact done01342
  · exact done02413

end OP3440.Short

open OP3440.Short

theorem op3440_three_to_five_site_order_exchanges {W : Type*} {G : SimpleGraph W} {p c : ℕ} :
    OP3440.Short.Impossible G p c 2 ∧ OP3440.Short.Impossible G p c 3 ∧ OP3440.Short.Impossible G p c 4 := by
  exact ⟨number3, number4, number5⟩
