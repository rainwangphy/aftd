import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440TwoRegionTreeBudget
import AFTD.Kb.Tcs.Op3440MixedPermutationCost
import AFTD.Kb.Tcs.Op3440SharedMarkCutBudget
import AFTD.Kb.Tcs.Op3440MulticomponentCutBudget
import AFTD.Kb.Tcs.Op3440BinaryCutBudget
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ExteriorCycleEdgeBudget
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op3440SuccessiveTailAttachments
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Bit

/-!
# op3440_exterior_tour_budget

Topic: graphs   Node: 5b6091bb7de4

Provenance: helper lemma. OP-3440 campaign, arXiv:2612.14683, Section 2. General tour comparison for op3440_detour_cummerbund_common_vertices, extending op3440_multicomponent_cut_budget with op3440_mixed_permutation_cost.

Let P be a longest simple path and c at least two bound the lengths of all simple cycles. Mark some vertices of P with cyclic successor j, and take a forest T off P with a designated edge set E. Each of d+f rows is a cyclic sequence of distinct marks with at least two entries, all rows of equal size. Between successive entries keep an original step of the marked order in either direction, use a direct edge, or specify a jump by two off-path neighbors of the entries connected in a subgraph of T fixed for the row. In a row use no step twice and take the jumps through distinct components of the chosen subgraph. Each marked step is kept f times. For any binary vertex labeling changing across an odd number of edges of E, at least d jumps have differently labeled neighbors. Then the total number of direct edges plus twice the number of jumps, counted over the rows, plus d times the size of E is at most d times c.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Cover
open SimpleGraph SimpleGraph.Walk Finset Rect Forest Fans Fans.Strong Reprice
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w a b x y : V}
    {P : G.Walk u v} {Y : Finset V} {j : V → V} {c : ℕ}

structure Rim (P : G.Walk u v) (Y : Finset V) (j : V → V) : Prop where
  mem : ∀ x ∈ Y, x ∈ P.support
  pos : Y.Nonempty
  into : ∀ x ∈ Y, j x ∈ Y
  inj : Set.InjOn j ↑Y
  ne : ∀ x ∈ Y, x ≠ j x
  step : ∀ x ∈ Y, ∀ y ∈ Y, span P x (j x) ≤ span P x y

def strip (P : G.Walk u v) (x y : V) := {z | z ∈ P.support ∧ span P x z < span P x y}

def backwards (P : G.Walk u v) (x y : V) := pos P x ≥ pos P y

def due (P : G.Walk u v) (c : ℕ) (x y : V) : ℤ :=
  (pos P y : ℤ) - pos P x + if pos P y ≤ pos P x then (c : ℤ) else 0

lemma wrap_unique (r : Rim P Y j) (hx : x ∈ Y) (hy : y ∈ Y)
    (h : backwards P x (j x)) (h' : backwards P y (j y)) : x = y := by
  have hxy := r.step _ hx _ hy
  have hyx := r.step _ hy _ hx
  have hx' := pos_lt P (r.mem _ hx)
  have hy' := pos_lt P (r.mem _ hy)
  apply idx (r.mem _ hx) (r.mem _ hy)
  unfold backwards at *
  unfold span at *
  split_ifs at * <;> omega

lemma due_sum (r : Rim P Y j) (c : ℕ) : ∑ x ∈ Y, due P c x (j x) = c := by
  obtain ⟨z,hz,hm⟩ := exists_max_image Y (pos P) r.pos
  have hb := hm _ (r.into _ hz)
  have eq : (∑ x ∈ Y, (if pos P (j x) ≤ pos P x then (c : ℤ) else 0)) = c := by
    rw [sum_eq_single_of_mem z hz,if_pos hb]
    intro y hy hn
    exact if_neg (fun h => hn (wrap_unique r hy hz h hb))
  have heq (f : V → ℤ) : (∑ x ∈ Y, f (j x)) = ∑ x ∈ Y, f x := by
    have him : Y.image j = Y := eq_of_subset_of_card_le (image_subset_iff.mpr r.into)
      (card_image_of_injOn r.inj).ge
    rw [← sum_image r.inj,him]
  simp only [due,sum_add_distrib,sum_sub_distrib,eq,heq (fun x => (pos P x : ℤ)),sub_self,zero_add]

lemma strip_sep (r : Rim P Y j) (hx : x ∈ Y) (hy : y ∈ Y) (hn : x ≠ y) :
    Disjoint (strip P x (j x)) (strip P y (j y)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨hz,h⟩ ⟨-,h'⟩
  have hxy := h.trans_le (r.step _ hx _ hy)
  have hyx := h'.trans_le (r.step _ hy _ hx)
  have hx' := pos_lt P (r.mem _ hx)
  have hy' := pos_lt P (r.mem _ hy)
  have hz' := pos_lt P hz
  have hne : pos P x ≠ pos P y := fun e => hn (idx (r.mem _ hx) (r.mem _ hy) e)
  unfold span at hxy hyx
  split_ifs at hxy hyx <;> omega

lemma step_mixed (hp : P.IsPath) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (hne : x ≠ y) (c : ℕ) :
    Mixed G P.length c x y (strip P x y) (backwards P x y) (due P c x y) := by
  have hn : pos P x ≠ pos P y := fun e => hne (idx hx hy e)
  rcases hn.lt_or_gt with h|h
  · obtain ⟨q,hq,hl,hs⟩ := slice hp hx hy h.le
    refine .inl ⟨q,hq,?_,?_⟩
    · rw [due,if_neg (not_le.mpr h)]
      omega
    intro z hz
    obtain ⟨hz',ha,hb⟩ := hs _ hz
    rcases ha.eq_or_lt with e|ha
    · exact .inl (idx hz' hx e.symm)
    rcases hb.eq_or_lt with e|hb
    · exact .inr (.inl (idx hz' hy e))
    exact .inr (.inr ⟨hz',by rw [span,span,if_pos ha,if_pos h]; omega⟩)
  obtain ⟨l,hl,hl1,hl2⟩ := slice hp hx P.end_mem_support
    (by rw [pos_last hp]; have := pos_lt _ hx; omega)
  obtain ⟨q,hq,hq1,hq2⟩ := slice hp P.start_mem_support hy (by rw [pos_first]; omega)
  refine .inr ⟨h.le,_,_,l,q,hl,hq,?_,?_,?_,?_⟩
  · intro z hz hz'
    have := (hl2 _ hz).2.1
    have := (hq2 _ hz').2.2
    omega
  · intro z hz
    obtain ⟨hz',ha,hb⟩ := hl2 _ hz
    rcases ha.eq_or_lt with e|ha
    · exact .inl (idx hz' hx e.symm)
    rw [pos_last hp] at hb
    exact .inr ⟨hz',by rw [span,span,if_pos ha,if_neg (not_lt.mpr h.le)]; omega⟩
  · intro z hz
    obtain ⟨hz',ha,hb⟩ := hq2 _ hz
    rcases hb.eq_or_lt with e|hb
    · exact .inl (idx hz' hy e)
    have := pos_lt _ hx
    exact .inr ⟨hz',by rw [span,span,if_neg (by omega),if_neg (by omega)]; omega⟩
  rw [due,if_pos h.le]
  rw [pos_last hp] at hl1
  rw [pos_first] at hq1
  omega

lemma mirror {S : Set V} {cut : Prop} {p : ℕ} {m : ℤ}
    (h : Mixed G p c x y S cut m) : Mixed G p c y x S cut m := by
  rcases h with ⟨q,hq,he,hs⟩|⟨hc,_,_,l,r,hl,hr,hd,hs,ht,he⟩
  · refine .inl ⟨q.reverse,hq.reverse,by simpa using he,?_⟩
    intro z hz
    rcases hs z (by simpa using hz) with e|e|e
    · exact .inr (.inl e)
    · exact .inl e
    exact .inr (.inr e)
  exact .inr ⟨hc,_,_,r.reverse,l.reverse,hr.reverse,hl.reverse,by simpa using hd.symm,
    fun z hz => ht z (by simpa using hz),fun z hz => hs z (by simpa using hz),
    by rw [length_reverse,length_reverse,add_comm (r.length : ℤ)]; exact he⟩

end OP3440.Cover

namespace OP3440.Cover
open SimpleGraph SimpleGraph.Walk Finset Rect Forest Fans Fans.Strong Reprice
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w x y : V}
    {P : G.Walk u v} {Y : Finset V} {j : V → V} {c : ℕ} {K H T : SimpleGraph V}

abbrev Cell (V : Type*) := V ⊕ Option (V × V)

def valid (P : G.Walk u v) (K : SimpleGraph V) (Y : Finset V) (j : V → V)
    (x y : V) : Cell V → Prop
  | .inl a => a ∈ Y ∧ ((x = a ∧ y = j a) ∨ (y = a ∧ x = j a))
  | .inr none => G.Adj x y
  | .inr (some (a,b)) => G.Adj x a ∧ G.Adj y b ∧ a ∉ P.support ∧ b ∉ P.support ∧ K.Reachable a b

def apart (K : SimpleGraph V) : Cell V → Cell V → Prop
  | .inl a, .inl b => a ≠ b
  | .inr (some (a,_)), .inr (some (b,_)) => ¬K.Reachable a b
  | _,_ => True

def price : Cell V → ℕ
  | .inl _ => 0
  | .inr none => 1
  | .inr (some _) => 2

def pay (L : V → Bool) : Cell V → ℕ
  | .inr (some (a,b)) => OP3440.Forest.bit (L a) (L b)
  | _ => 0

def rent (P : G.Walk u v) (j : V → V) (c : ℕ) : Cell V → ℤ
  | .inl a => due P c a (j a)
  | _ => 0

def space (P : G.Walk u v) (K : SimpleGraph V) (j : V → V) : Cell V → Set V
  | .inl a => strip P a (j a)
  | .inr none => ∅
  | .inr (some (a,_)) => {z | z ∉ P.support ∧ K.Reachable a z}

def torn (P : G.Walk u v) (j : V → V) : Cell V → Prop
  | .inl a => backwards P a (j a)
  | _ => False

lemma empty_mark (r : Rim P Y j) {z : V} (hz : z ∈ Y) {t : Cell V}
    (ht : valid P K Y j x y t) : z ∉ space P K j t := by
  rcases t with a|(_|⟨a,b⟩)
  · exact fun h => (r.step a ht.1 z hz).not_gt h.2
  · exact fun h => h
  · exact fun h => h.1 (r.mem _ hz)

lemma diff_space {w z : V} (r : Rim P Y j) {s t : Cell V}
    (hs : valid P K Y j x y s) (ht : valid P K Y j w z t)
    (hd : apart K s t) : Disjoint (space P K j s) (space P K j t) := by
  rcases s with a|(_|⟨a,b⟩) <;> rcases t with d|(_|⟨d,e⟩) <;>
    try solve | simp [space]
  · exact strip_sep r hs.1 ht.1 hd
  · exact Set.disjoint_left.mpr (fun _ h h' => h'.1 h.1)
  · exact Set.disjoint_left.mpr (fun _ h h' => h.1 h'.1)
  · exact Set.disjoint_left.mpr (fun _ h h' => hd (h.2.trans h'.2.symm))

lemma once {w z : V} (r : Rim P Y j) {s t : Cell V}
    (hs : valid P K Y j x y s) (ht : valid P K Y j w z t)
    (hd : apart K s t) (h : torn P j s) (h' : torn P j t) : False := by
  rcases s with a|a
  · rcases t with b|b
    · exact hd (wrap_unique r hs.1 ht.1 h h')
    exact h'
  exact h

variable [Fintype V] {E : Finset (Sym2 V)}

lemma realize (hp : P.IsPath) (r : Rim P Y j)
    (hT : T ≤ G) (ho : ∀ a b, T.Adj a b → a ∉ P.support)
    (hK : K ≤ T)
    (L : Sym2 V → V → Bool) (hL : ∀ e ∈ E, ∀ a b, (T.deleteEdges {e}).Reachable a b → L e a = L e b)
    (c : ℕ) (hx : x ∈ Y) (hy : y ∈ Y) (hne : x ≠ y)
    {t : Cell V} (ht : valid P K Y j x y t) :
    ∃ m : ℤ, Mixed G P.length c x y (space P K j t) (torn P j t) m ∧
      rent P j c t + ((price t + ∑ e ∈ E, pay (L e) t : ℕ) : ℤ) ≤ m := by
  classical
  rcases t with a|(_|⟨a,b⟩)
  · obtain ⟨ha,h⟩ := ht
    have hm := step_mixed hp (r.mem _ ha) (r.mem _ (r.into _ ha)) (r.ne _ ha) c
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,hm,by simp [price,rent,pay]⟩
    exact ⟨_,mirror hm,by simp [price,rent,pay]⟩
  · have ha : G.Adj x y := ht
    exact ⟨1,.inl ⟨ha.toWalk,by simp [hne],by simp,by simp⟩,by simp [price,rent,pay]⟩
  · obtain ⟨ha,hb,h1,h2,h3⟩ := ht
    have stop (e) (he : e ∈ E) (v w) (hw : (K.deleteEdges {e}).Reachable v w) :
        L e v = L e w := by
      apply hL e he
      exact hw.mono (fun _ _ h => deleteEdges_adj.mpr ⟨hK (deleteEdges_adj.mp h).1, (deleteEdges_adj.mp h).2⟩)
    let col z := decide (K.Reachable a z)
    have hc (z w) (h : K.Adj z w) : col z = col w := by
      have h' := h.reachable
      have e : K.Reachable a z ↔ K.Reachable a w :=
        ⟨fun u => u.trans h',fun u => u.trans h'.symm⟩
      simp only [col,e]
    obtain ⟨Q,hq,hz,hl⟩ := Ports.oneJump (hK.trans hT) (fun _ _ h => ho _ _ (hK h)) col hc L stop (fun e _ => L e a) (fun e _ => L e b)
      (r.mem _ hx) (r.mem _ hy) hne ha h1 hb h2 h3 (fun _ _ => rfl) (fun _ _ => rfl)
    refine ⟨Q.length,.inl ⟨Q,hq.1,rfl,?_⟩,?_⟩
    · intro z h
      by_cases hh : z ∈ P.support
      · exact (hq.2 _ h hh).imp_right Or.inl
      have he := hz z h hh
      exact .inr (.inr ⟨hh,of_decide_eq_true (he.trans (decide_eq_true (SimpleGraph.Reachable.rfl)))⟩)
    simp only [rent,price,pay,zero_add]
    simp only [Forest.cross] at hl
    omega

end OP3440.Cover

namespace OP3440.Cover
open SimpleGraph SimpleGraph.Walk Finset Rect Forest Fans Fans.Strong Reprice
variable {V R : Type*} [DecidableEq V] [Fintype V] [Fintype R]
  {G : SimpleGraph V} {u v w : V} {P : G.Walk u v} {C : G.Walk w w}
  {n c : ℕ} {Y : Finset V} {j : V → V} {K H T : SimpleGraph V} {E : Finset (Sym2 V)}

structure Row (P : G.Walk u v) (K : SimpleGraph V) (Y : Finset V) (j : V → V)
    (x : Fin (n+1) → V) (t : Fin (n+1) → Cell V) : Prop where
  inj : Function.Injective x
  mem : ∀ i, x i ∈ Y
  ne : ∀ i, x i ≠ x (i+1)
  edge : ∀ i, valid P K Y j (x i) (x (i+1)) (t i)
  sep : ∀ i l, i ≠ l → apart K (t i) (t l)

lemma row_upper (hp : P.IsPath) (r : Rim P Y j)
    (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ P.length)
    (hc : 2 ≤ c) (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (hT : T ≤ G) (ho : ∀ a b, T.Adj a b → a ∉ P.support)
    (hK : K ≤ T)
    (L : Sym2 V → V → Bool) (hL : ∀ e ∈ E, ∀ a b, (T.deleteEdges {e}).Reachable a b → L e a = L e b)
    {x : Fin (n+1) → V} {t : Fin (n+1) → Cell V} (h : Row P K Y j x t) :
    (∑ i, rent P j c (t i)) + ((∑ i, (price (t i) + ∑ e ∈ E, pay (L e) (t i)) : ℕ) : ℤ) ≤ c := by
  choose m hm hu using fun i => realize hp r hT ho hK L hL c (h.mem i) (h.mem (i+1))
    (h.ne i) (h.edge i)
  have hx := op3440_mixed_permutation_cost hc hP hC x h.inj
    (fun i => space P K j (t i)) (fun i k => empty_mark r (h.mem i) (h.edge k))
    (fun i k hn => diff_space r (h.edge i) (h.edge k) (h.sep i k hn))
    (fun i => torn P j (t i))
    (fun i k hi hk => by
      by_contra hn
      exact once r (h.edge i) (h.edge k) (h.sep i k hn) hi hk) m hm
  rw [Nat.cast_sum,← sum_add_distrib]
  exact (sum_le_sum (fun i _ => hu i)).trans hx

lemma add_rent (r : Rim P Y j)
    (c d : ℕ) {D : R → SimpleGraph V} (x : R → Fin (n+1) → V) (t : R → Fin (n+1) → Cell V) (h : ∀ i, Row P (D i) Y j (x i) (t i))
    (hkeep : ∀ a ∈ Y, (∑ i, ∑ l, if t i l = .inl a then 1 else 0 : ℕ) = d) :
    (∑ i, ∑ l, rent P j c (t i l)) = (d : ℤ) * c := by
  have pt (i l) : rent P j c (t i l) =
      ∑ a ∈ Y, ((if t i l = .inl a then 1 else 0 : ℕ) : ℤ) * due P c a (j a) := by
    have he := (h i).edge l
    rcases hz : t i l with a|a
    · rw [hz] at he
      have ha : a ∈ Y := he.1
      simp [rent,ha]
    simp [rent]
  simp_rw [pt]
  rw [show (∑ i, ∑ l, ∑ a ∈ Y, ((if t i l = .inl a then 1 else 0 : ℕ) : ℤ) * due P c a (j a)) =
      ∑ a ∈ Y, ∑ i, ∑ l, ((if t i l = .inl a then 1 else 0 : ℕ) : ℤ) * due P c a (j a) from by
        simp_rw [sum_comm (s := univ) (t := Y)]]
  calc
    _ = ∑ a ∈ Y, (d : ℤ) * due P c a (j a) := by
      apply sum_congr rfl
      intro a ha
      simp only [← sum_mul,← Nat.cast_sum,hkeep a ha]
    _ = _ := by rw [← mul_sum,due_sum r]

end OP3440.Cover

open SimpleGraph Finset OP3440.Cover OP3440.Forest in
theorem op3440_exterior_tour_budget {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R]
    {G : SimpleGraph V} {u v : V} (P : G.Walk u v) (hp : P.IsPath)
    (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ P.length)
    (c : ℕ) (hc : 2 ≤ c)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (Y : Finset V) (j : V → V) (r : Rim P Y j)
    (T : SimpleGraph V) (ht : T ≤ G) (ho : ∀ a b, T.Adj a b → a ∉ P.support)
    (hacy : T.IsAcyclic) (E : Finset (Sym2 V)) (he : ∀ e ∈ E, e ∈ T.edgeSet)
    (D : R → SimpleGraph V) (hd : ∀ i, D i ≤ T)
    {n : ℕ} (x : R → Fin (n+1) → V) (t : R → Fin (n+1) → Cell V)
    (h : ∀ i, Row P (D i) Y j (x i) (t i))
    (d f : ℕ) (hdf : d + f = Fintype.card R)
    (hkeep : ∀ a ∈ Y, (∑ i, ∑ l, if t i l = .inl a then 1 else 0 : ℕ) = f)
    (hpay : ∀ L : V → Bool, (∑ e ∈ E, toll L e) % 2 = 1 →
      d ≤ ∑ i, ∑ l, OP3440.Cover.pay L (t i l)) :
    (∑ i, ∑ l, price (t i l)) + d * E.card ≤ d * c := by
  classical
  obtain ⟨_,L,hL⟩ := OP3440.Ports.labels hacy he (fun _ => false) (fun _ _ _ => rfl)
  have hu (i) := row_upper hp r hP hc hC ht ho (hd i) L
    (fun e h => (hL e h).1) (h i)
  have bound := sum_le_sum (s := univ) (fun i _ => hu i)
  rw [sum_add_distrib,add_rent r c f x t h hkeep,sum_const,card_univ,nsmul_eq_mul,
    ← Nat.cast_sum] at bound
  have lo (e) (he : e ∈ E) := hpay (L e) (by rw [(hL e he).2.1])
  have hlow := sum_le_sum lo
  rw [sum_const,smul_eq_mul,Nat.mul_comm E.card,sum_comm] at hlow
  simp_rw [sum_comm (s := E) (t := univ)] at hlow
  simp only [sum_add_distrib] at bound
  rw [← hdf,Nat.cast_add d f,add_mul] at bound
  have h1 : (∑ i, ∑ l, price (t i l)) + (∑ i, ∑ l, ∑ e ∈ E, OP3440.Cover.pay (L e) (t i l)) ≤
      d * c := by
    exact_mod_cast (show ((∑ i, ∑ l, price (t i l) : ℕ) : ℤ) +
      ((∑ i, ∑ l, ∑ e ∈ E, OP3440.Cover.pay (L e) (t i l) : ℕ) : ℤ) ≤ (d : ℤ) * c by
        omega)
  exact (Nat.add_le_add_left hlow _).trans h1
