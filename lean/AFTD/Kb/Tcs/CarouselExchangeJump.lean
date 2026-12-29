import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CarouselLightWalk
import AFTD.Kb.Tcs.CarouselNoTriangle
import AFTD.Kb.Tcs.Op3412SkewSupportPartition
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# carousel_exchange_jump

Topic: combinatorics   Node: 1985a6b32dbc

Provenance: helper lemma. Step toward canonical_carousel_unique_maximizer, OP-4571. Conjecture 3 of arXiv:2103.07047.

Suppose all positive m-supports are carousels in cyclic alternating order and regular (m−2)-sets have imbalance at most one, with m at least five. Replacing any vertex of a regular m-set by a duplicate changes the signed outsider majority count by at most two. The product of the signed counts of outsiders with absolute column sum one and those with larger absolute column sum is nonpositive.
-/

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] {S : V → V → ℤ}
  {X : Finset V} {a b c e u v z : V} {m : ℕ}

omit [DecidableEq V] in
theorem Gap.ne (g : Gap S X a b) (hs : Skew S) : a ≠ b := (hs.ne g.2.2.1).symm

omit [DecidableEq V] in
theorem Gap.out (g : Gap S X a b) (hs : Skew S) {v : V} (hv : v ∈ X)
    (ha : v ≠ a) (hb : v ≠ b) : S a v = -S b v := by
  rw [hs.skew a v, hs.skew b v, g.2.2.2 v hv ha hb]

theorem Gap.unique (g : Gap S X a b) (h : Gap S X a c) (hs : Skew S) : b = c := by
  by_contra hbc
  have hb := h.2.2.2 b g.2.1 (g.ne hs).symm hbc
  have hc := g.2.2.2 c h.2.1 (h.ne hs).symm (Ne.symm hbc)
  rw [g.2.2.1] at hb
  rw [h.2.2.1, hs.skew c b] at hc
  omega

theorem Gap.two (g : Gap S X a b) (h : Gap S X b c) (hs : Skew S) :
    S a c = 1 := by
  have h1 := g.2.2.1
  have h2 := h.2.2.1
  have hac : a ≠ c := by intro h'; subst c; rw [hs.skew] at h1; omega
  rw [g.out hs h.2.1 hac.symm (h.ne hs).symm, hs.skew b c,h2]
  decide

theorem Gap.three (g : Gap S X a b) (h : Gap S X b c) (k : Gap S X c e)
    (hs : Skew S) (h5 : 5 ≤ X.card) : S e a = 1 := by
  have hbe := h.two k hs
  have hae : e ≠ a := by
    intro he
    subst a
    obtain ⟨x,hx,hxa,hxb,hxc⟩ : ∃ x ∈ X, x ≠ e ∧ x ≠ b ∧ x ≠ c := by
      by_contra! hf
      have sub : X ⊆ ({e,b,c} : Finset V) := by
        intro x hx
        simp only [mem_insert, mem_singleton]
        exact or_iff_not_imp_left.mpr (fun hxe =>
          or_iff_not_imp_left.mpr (fun hxb => hf x hx hxe hxb))
      have t := card_le_card sub
      have r := card_insert_le e ({b,c} : Finset V)
      have s := card_insert_le b ({c} : Finset V)
      rw [card_singleton] at s
      omega
    have t := g.2.2.2 x hx hxa hxb
    have r := h.2.2.2 x hx hxb hxc
    have s := k.2.2.2 x hx hxc hxa
    rcases hs.unit x e hxa with l|l <;> omega
  rw [g.2.2.2 e k.2.1 hae (hs.ne hbe).symm, hs.skew e b,hbe]
  decide

theorem Gap.erase (g : Gap S X a b) (hs : Skew S) (hr : Reg S X) :
    Reg S ((X.erase a).erase b) := by
  intro i hi
  obtain ⟨hib,hi⟩ := mem_erase.mp hi
  obtain ⟨hia,hi⟩ := mem_erase.mp hi
  rw [d_erase S (mem_erase.mpr ⟨(g.ne hs).symm,g.2.1⟩), d_erase S g.1,hr i hi,
    g.out hs hi hia hib]
  omega

theorem Gap.card (g : Gap S X a b) (hs : Skew S) :
    ((X.erase a).erase b).card + 2 = X.card := by
  have e := card_erase_add_one (show b ∈ X.erase a from mem_erase.mpr ⟨(g.ne hs).symm,g.2.1⟩)
  have f := card_erase_add_one g.1
  omega

theorem Gap.change (g : Gap S X a b) (hu : Dup S X c u) (hs : Skew S)
    (ha : a ≠ c) (hb : b ≠ c) : Gap S (changeAt X c u) a b := by
  refine ⟨mem_insert_of_mem (mem_erase.mpr ⟨ha,g.1⟩),
    mem_insert_of_mem (mem_erase.mpr ⟨hb,g.2.1⟩), g.2.2.1, ?_⟩
  intro v hv hva hvb
  rcases mem_insert.mp hv with rfl|hv
  · rw [hs.skew v a, hs.skew v b,hu.2.2 a g.1 ha,hu.2.2 b g.2.1 hb,
        g.out hs hu.1 ha.symm hb.symm]
  exact g.2.2.2 _ (mem_of_mem_erase hv) hva hvb

theorem Gap.atLeft (g : Gap S X a b) (hu : Dup S X a u) (hs : Skew S) :
    Gap S (changeAt X a u) u b := by
  refine ⟨mem_insert_self _ _, mem_insert_of_mem (mem_erase.mpr ⟨(g.ne hs).symm,g.2.1⟩),
    (hu.2.2 b g.2.1 (g.ne hs).symm).trans g.2.2.1, ?_⟩
  intro v hv hvu hvb
  obtain ⟨hne,hx⟩ := mem_erase.mp ((mem_insert.mp hv).resolve_left hvu)
  rw [hu.2.2 v hx hne, g.2.2.2 v hx hne hvb]

theorem Dup.unique (h : Dup S X a u) (k : Dup S X b u) (hs : Skew S) (hr : Reg S X) :
    a = b := by
  by_contra hab
  have e := (h.delta hs hr).symm.trans (k.delta hs hr)
  rw [k.2.2 a h.1 hab,h.2.2 b k.1 (Ne.symm hab),hs.skew b a] at e
  rcases hs.unit a b hab with l|l <;> omega

theorem Gap.test (g : Gap S X a b) (hs : Skew S) (hu : Dup S X c u)
    (ht : S a u = S b u) : c = a ∧ S a u = 1 ∨ c = b ∧ S b u = -1 := by
  by_cases ha : c = a
  · subst c
    exact .inl ⟨rfl, ht.trans ((hu.2.2 b g.2.1 (g.ne hs).symm).trans g.2.2.1)⟩
  by_cases hb : c = b
  · subst c
    exact .inr ⟨rfl, by rw [← ht, hu.2.2 a g.1 (Ne.symm ha), hs.skew a b, g.2.2.1]⟩
  rw [hu.2.2 a g.1 (Ne.symm ha),hu.2.2 b g.2.1 (Ne.symm hb),g.out hs hu.1 ha hb] at ht
  rcases hs.unit b c (Ne.symm hb) with l|l <;> omega

theorem Circle.next (h : Circle S X) (ha : a ∈ X) : ∃ b, Gap S X a b := by
  obtain ⟨f,_,he,hg⟩ := h
  have hx : a ∈ (range X.card).image f := by rw [he]; exact ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨_,hg i⟩

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] {S : V → V → ℤ} {X : Finset V} {m : ℕ}

omit [DecidableEq V] in
theorem Skew.real (hs : Skew S) (i j : V) : realS S i j = -realS S j i := by
  unfold realS
  rw [hs.skew i j,Int.cast_neg]

omit [DecidableEq V] in
theorem Skew.one (hs : Skew S) (i j : V) (hi : i ≠ j) :
    realS S i j = 1 ∨ realS S i j = -1 := by
  rcases hs.unit i j hi with h|h <;> simp [realS,h]

theorem Skew.total (hs : Skew S) (X : Finset V) (i : V) :
    (∑ j ∈ X, realS S i j * (1:ℝ)) = -(d S X i : ℝ) := by
  simp only [d,realS,mul_one,Int.cast_sum,← sum_neg_distrib]
  exact sum_congr rfl fun j _ => hs.real i j

theorem Reg.ones (hr : Reg S X) (hs : Skew S) (hne : X.Nonempty) :
    AltGame.Kernel (realS S) X (fun _ => 1) :=
  ⟨hne,fun _ _ => one_pos,fun i hi => by rw [hs.total X i,hr i hi]; simp⟩

theorem Reg.nonzero (hr : Reg S X) (hs : Skew S) (hne : X.Nonempty)
    {i : V} (hi : i ∉ X) : d S X i ≠ 0 := by
  have h := AltGame.strict hs.real hs.one (hr.ones hs hne) hi
  rw [hs.total X i] at h
  intro e
  simp [e] at h

omit [DecidableEq V] in
theorem good_opp (hg : AltGame.Good (realS S) X) : AltGame.Good (realS (-S)) X := by
  obtain ⟨w,he,hp,hk⟩ := hg
  refine ⟨w,he,hp,fun i hi => ?_⟩
  have h (j : V) : realS (-S) i j = -realS S i j := by simp [realS]
  simp only [h,neg_mul,sum_neg_distrib,hk i hi,neg_zero]

omit [DecidableEq V] in
theorem Gap.unopp {a b : V} (g : Gap (-S) X b a) (hs : Skew S) : Gap S X a b := by
  simpa only [neg_neg] using g.opp hs.opp

def Shape (S : V → V → ℤ) (X : Finset V) : Prop := Reg S X ∧ Circle S X ∧ Circle (-S) X

def Full (S : V → V → ℤ) (m : ℕ) : Prop :=
  ∀ X : Finset V, X.card = m → AltGame.Good (realS S) X → Shape S X

theorem Full.opp (h : Full S m) : Full (-S) m := by
  intro X hm g
  obtain ⟨r,c,t⟩ := h X hm (by simpa only [neg_neg] using good_opp g)
  exact ⟨r.opp,t,by simpa only [neg_neg]⟩

theorem Full.shape (h : Full S m) (hs : Skew S) (hm : 5 ≤ m) (hc : X.card = m)
    (hr : Reg S X) : Shape S X :=
  h X hc ⟨_,hr.ones hs (card_pos.mp (by omega))⟩

theorem Full.plus (h : Full S m) (hs : Skew S) (hm : 5 ≤ m) (hc : X.card = m)
    (hr : Reg S X) {u : V} (hu : u ∉ X) (hd : d S X u = 1) : ∃ a, Dup S X a u := by
  have ht := (h.shape hs hm hc hr).2.1
  obtain ⟨a,ha,hg⟩ := carousel_light_walk hs ht (by omega) hu hd
  exact ⟨a,dup_of_change hs hr ha hu (h _ ((card_change ha hu).trans hc) hg).1⟩

variable [Fintype V]

structure Law (S : V → V → ℤ) (m : ℕ) : Prop where
  s : Skew S
  big : 5 ≤ m
  all : Full S m
  small (Y : Finset V) : Y.card + 2 = m → Reg S Y → |H S Y| ≤ 1

theorem Law.opp (h : Law S m) : Law (-S) m := by
  refine ⟨h.s.opp,h.big,h.all.opp,fun Y hy hr => ?_⟩
  have hr' : Reg S Y := by simpa only [neg_neg] using hr.opp
  simpa only [H,d_neg,Int.sign_neg,sum_neg_distrib,abs_neg] using h.small Y hy hr'

variable {a b c u v z : V}

theorem Law.light (h : Law S m) (hc : X.card = m) (hr : Reg S X) (hu : u ∉ X)
    (hd : d S X u = 1 ∨ d S X u = -1) : ∃ a, Dup S X a u := by
  rcases hd with hd|hd
  · exact h.all.plus h.s h.big hc hr hu hd
  obtain ⟨a,ha⟩ := h.all.opp.plus h.s.opp h.big hc hr.opp hu (by rw [d_neg,hd]; decide)
  exact ⟨a, by simpa only [neg_neg] using ha.opp⟩

theorem Law.next (h : Law S m) (hc : X.card = m) (hr : Reg S X) (ha : a ∈ X) :
    ∃ b, Gap S X a b := (h.all.shape h.s h.big hc hr).2.1.next ha

theorem Law.prev (h : Law S m) (hc : X.card = m) (hr : Reg S X) (hb : b ∈ X) :
    ∃ a, Gap S X a b := by
  obtain ⟨a,ha⟩ := h.opp.next hc hr.opp hb
  exact ⟨a,ha.unopp h.s⟩

theorem Law.order (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X a u) (hv : Dup S X a v) (h1 : S a u = 1) (h2 : S v a = 1) :
    S v u = 1 := by
  obtain ⟨b,g⟩ := h.next hc hr hu.1
  obtain ⟨c,k⟩ := h.next hc hr g.2.1
  let Y := (X.erase b).erase c
  have hy : Y.card+2 = m := (k.card h.s).trans hc
  have ay : a ∈ Y := mem_erase.mpr ⟨h.s.ne (g.two k h.s),mem_erase.mpr ⟨g.ne h.s,hu.1⟩⟩
  have sub : Y ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
  have hvu : v ≠ u := by intro e; subst v; rw [h.s.skew,h1] at h2; omega
  rcases h.s.unit v u hvu with l|l
  · exact l
  have hm := h.big
  exact (carousel_no_triangle h.s (k.erase h.s hr) (by change 3 ≤ Y.card; omega)
    (fun Z hz hg => (h.all Z (hz.trans hy) hg).1) ay
    (fun t => hu.2.1 (sub t)) (fun t => hv.2.1 (sub t)) h1 h2
    (by rw [h.s.skew u v,l]; decide) (fun _ hx => hu.2.2 _ (sub hx))
    (fun _ hx => hv.2.2 _ (sub hx))).elim

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X : Finset V} {a b c e u v z : V} {m : ℕ}

def light (k : ℤ) : ℤ := if k = 1 ∨ k = -1 then k else 0

def fee (S : V → V → ℤ) (X : Finset V) (a b z : V) : ℤ :=
  if S a z = S b z then light (d S X z) else 0

def A (S : V → V → ℤ) (X : Finset V) : ℤ := ∑ z : V, light (d S X z)

def heav (k : ℤ) : ℤ := Int.sign k - light k

def volume (S : V → V → ℤ) (X : Finset V) : ℤ := ∑ z : V, heav (d S X z)

omit [DecidableEq V] in
theorem volume_eq (S : V → V → ℤ) (X : Finset V) : volume S X = H S X - A S X := by
  simp only [volume,heav,sum_sub_distrib,H,A]

theorem light_neg (k : ℤ) : light (-k) = -light k := by
  unfold light
  split_ifs <;> omega

omit [DecidableEq V] in
theorem A_neg (S : V → V → ℤ) (X : Finset V) : A (-S) X = -A S X := by
  simp only [A,d_neg,light_neg,sum_neg_distrib]

omit [DecidableEq V] [Fintype V] in
theorem fee_neg (S : V → V → ℤ) (X : Finset V) (a b z : V) :
    fee (-S) X b a z = -fee S X a b z := by
  simp only [fee, Pi.neg_apply,d_neg,light_neg,neg_inj,show (S b z = S a z) ↔ _ from (eq_comm : S b z = S a z ↔ S a z = S b z)]
  split <;> simp

omit [Fintype V] in
theorem Gap.equal (g : Gap S X a b) (hs : Skew S) (hr : Reg S X) (hu : Dup S X c z)
    (ht : S a z = S b z) : d S X z = S a z := by
  rw [hu.delta hs hr]
  rcases g.test hs hu ht with ⟨rfl,_⟩|⟨rfl,_⟩
  · rfl
  · exact ht.symm

theorem sign_cases (t : ℤ) :
    (t < 0 ∧ Int.sign t = -1) ∨ (t = 0 ∧ Int.sign t = 0) ∨ (0 < t ∧ Int.sign t = 1) := by
  rcases lt_trichotomy t 0 with e|e|e
  · exact .inl ⟨e,Int.sign_eq_neg_one_of_neg e⟩
  · exact .inr (.inl ⟨e,e.symm ▸ (rfl : Int.sign 0 = 0)⟩)
  exact .inr (.inr ⟨e,Int.sign_eq_one_of_pos e⟩)

theorem fee_point (h : Law S m) (hc : X.card = m) (hr : Reg S X) (g : Gap S X a b) (z : V) :
    Int.sign (d S ((X.erase a).erase b) z) =
    Int.sign (d S X z) - 2 * fee S X a b z - (if a = z then 1 else 0) +
      (if b = z then 1 else 0) := by
  let Y := (X.erase a).erase b
  have eq : d S Y z = d S X z - S a z - S b z := by
    unfold Y
    rw [d_erase S (mem_erase.mpr ⟨(g.ne h.s).symm,g.2.1⟩),
      d_erase S g.1]
  by_cases ha : a = z
  · subst z
    rw [show d S ((X.erase a).erase b) a = _ from eq,hr a g.1,h.s.diag,g.2.2.1,
        if_pos rfl,if_neg (g.ne h.s).symm]
    simp [fee,hr a g.1,light]
  by_cases hb : b = z
  · subst z
    rw [show d S ((X.erase a).erase b) b = _ from eq,hr b g.2.1,h.s.diag,
      h.s.skew a b,g.2.2.1,if_neg ha,if_pos rfl]
    simp [fee,hr b g.2.1,light]
  rw [if_neg ha,if_neg hb,sub_zero,add_zero]
  by_cases hz : z ∈ X
  · have hz' : z ∈ Y := mem_erase.mpr ⟨Ne.symm hb,mem_erase.mpr ⟨Ne.symm ha,hz⟩⟩
    simp [fee,hr z hz,light,g.erase h.s hr z hz']
  have hm := h.big
  have hy : Y.card + 2 = m := (g.card h.s).trans hc
  have hy' : z ∉ Y := fun t => hz (mem_of_mem_erase (mem_of_mem_erase t))
  have zn : d S Y z ≠ 0 :=
    (g.erase h.s hr).nonzero h.s (card_pos.mp (show 0 < Y.card by omega)) hy'
  have zo := hr.nonzero h.s (card_pos.mp (by omega)) hz
  have ha' := h.s.unit a z ha
  have hb' := h.s.unit b z hb
  have eg (l : d S X z = 1 ∨ d S X z = -1) (p : S a z = S b z) :
      d S X z = S a z := by
    obtain ⟨c,k⟩ := h.light hc hr hz l
    exact g.equal h.s hr k p
  change Int.sign (d S Y z) = _
  have so := sign_cases (d S X z)
  have sn := sign_cases (d S Y z)
  unfold fee light
  split_ifs with p l
  · have := eg l p
    omega
  · omega
  · omega

theorem Law.bound (h : Law S m) (hc : X.card = m) (hr : Reg S X) (g : Gap S X a b) :
    |H S X - 2 * (∑ z : V, fee S X a b z)| ≤ 1 := by
  have hy := h.small _ ((g.card h.s).trans hc) (g.erase h.s hr)
  unfold H at *
  simp_rw [fee_point h hc hr g] at hy
  simpa only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true,
    sub_add_cancel] using hy

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X : Finset V} {a b c e u v z : V} {m : ℕ}

theorem fee_total_one (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (f : V → V) (hf : ∀ a ∈ X, Gap S X a (f a)) (z : V) :
    ∑ a ∈ X, fee S X a (f a) z = light (d S X z) := by
  by_cases hl : d S X z = 1 ∨ d S X z = -1
  · have hz : z ∉ X := fun t => by rw [hr z t] at hl; omega
    obtain ⟨c,hz⟩ := h.light hc hr hz hl
    have e := hz.delta h.s hr
    rcases hl with hp|hn
    · rw [sum_eq_single_of_mem c hz.1]
      · have g := hf c hz.1
        have t := hz.2.2 (f c) g.2.1 (g.ne h.s).symm
        exact if_pos (by rw [t,g.2.2.1,← e,hp])
      · intro a ha hac
        unfold fee
        rw [if_neg]
        intro hh
        rcases (hf a ha).test h.s hz hh with ⟨rfl,_⟩|⟨eq,he⟩
        · contradiction
        · rw [eq] at e
          omega
    · obtain ⟨b,g⟩ := h.prev hc hr hz.1
      have hbc := (hf b g.1).unique g h.s
      rw [sum_eq_single_of_mem b g.1]
      · rw [hbc]
        exact if_pos (by rw [hz.2.2 b g.1 (g.ne h.s),h.s.skew b c,g.2.2.1,← e,hn])
      · intro a ha hab
        unfold fee
        rw [if_neg]
        intro hh
        rcases (hf a ha).test h.s hz hh with ⟨eq,he⟩|⟨eq,_⟩
        · rw [eq] at e
          omega
        · have t : Gap S X a c := by rw [eq]; exact hf a ha
          exact hab ((t.opp h.s).unique (g.opp h.s) h.s.opp)
  have zero : light (d S X z) = 0 := if_neg hl
  simp [fee,zero]

theorem Law.total (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (f : V → V) (hf : ∀ a ∈ X, Gap S X a (f a)) :
    ∑ a ∈ X, (∑ z : V, fee S X a (f a) z) = A S X := by
  rw [sum_comm]
  exact sum_congr rfl fun z _ => fee_total_one h hc hr f hf z

theorem Law.sign_rec (h : Law S m) (hc : X.card = m) (hr : Reg S X) (hp : 0 ≤ H S X) :
    A S X * volume S X ≤ 0 ∧ (A S X * volume S X = 0 → H S X ≤ 1) := by
  have chooseGap : ∀ a, ∃ b, a ∈ X → Gap S X a b := by
    intro a
    by_cases ha : a ∈ X
    · obtain ⟨b,hb⟩ := h.next hc hr ha
      exact ⟨b,fun _ => hb⟩
    exact ⟨a,fun hx => (ha hx).elim⟩
  choose f hf using chooseGap
  have hv := h.total hc hr f hf
  rw [volume_eq]
  by_cases h1 : H S X ≤ 1
  · refine ⟨?_,fun _ => h1⟩
    have hn : 0 ≤ A S X := by
      rw [← hv]
      refine sum_nonneg fun i hi => ?_
      have := abs_le.mp (h.bound hc hr (hf i hi))
      omega
    by_cases he : A S X = 0
    · simp [he]
    exact mul_nonpos_of_nonneg_of_nonpos hn (by omega)
  have lt : H S X < A S X := by
    have hsum : (∑ _i ∈ X, H S X) ≤ 4 * A S X := by
      rw [← hv, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have := abs_le.mp (h.bound hc hr (hf i hi))
      omega
    rw [sum_const,nsmul_eq_mul,hc] at hsum
    have hm : (5:ℤ) ≤ m := by exact_mod_cast h.big
    have := mul_le_mul_of_nonneg_right hm hp
    omega
  have hn := mul_neg_of_pos_of_neg (hp.trans_lt lt) (sub_neg.mpr lt)
  exact ⟨hn.le, fun e => (hn.ne e).elim⟩

theorem Law.sign (h : Law S m) (hc : X.card = m) (hr : Reg S X) :
    A S X * volume S X ≤ 0 ∧ (A S X * volume S X = 0 → |H S X| ≤ 1) := by
  rcases le_total 0 (H S X) with hp|hn
  · rw [abs_of_nonneg hp]
    exact h.sign_rec hc hr hp
  have en : H (-S) X = -H S X := by simp only [H,d_neg,Int.sign_neg,sum_neg_distrib]
  have vn : volume (-S) X = - volume S X := by
    rw [volume_eq,volume_eq,en,A_neg]; ring
  have := h.opp.sign_rec hc hr.opp (by rw [en]; omega)
  rw [en,A_neg,vn,neg_mul_neg] at this
  rw [abs_of_nonpos hn]
  exact this

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X : Finset V} {a b c e u v z : V} {m : ℕ}

theorem Law.fee_kept (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X a u) (g : Gap S X c e) (pc : S a c = 1) (pe : S e a = 1)
    (z : V) (hz : fee S X c e z ≠ 0) :
    fee S (changeAt X a u) c e z = fee S X c e z := by
  have ac := h.s.ne pc
  have ea := h.s.ne pe
  have zz : S c z = S e z := by by_contra t; simp [fee,t] at hz
  have l : d S X z = 1 ∨ d S X z = -1 := by
    by_contra t
    apply hz
    unfold fee Cr.light
    rw [if_neg t,ite_self]
  have zn : z ∉ X := by intro t; rw [hr z t] at l; omega
  obtain ⟨b,db⟩ := h.light hc hr zn l
  have eq := g.equal h.s hr db zz
  have pa : S a z = d S X z := by
    rcases g.test h.s db zz with ⟨hb,hc⟩|⟨hb,he⟩
    · subst b
      rw [db.2.2 a hu.1 ac, pc, eq, hc]
    · subst b
      rw [db.2.2 a hu.1 ea.symm,h.s.skew a e, pe, eq, zz, he]
  have uz : u ≠ z := by
    intro rt
    subst z
    have c1 := hu.2.2 c g.1 ac.symm
    have e1 := hu.2.2 e g.2.1 ea
    rw [h.s.skew c a,pc] at c1
    omega
  have eq' : d S (changeAt X a u) z = S c z := by
    have card := (card_change hu.1 hu.2.1).trans hc
    have rg := hu.reg h.s hr
    have zn' : z ∉ changeAt X a u := by simp [changeAt,uz.symm,zn]
    have ds : d S (changeAt X a u) z = S u z := by rw [d_change S hu.1 hu.2.1,pa]; omega
    obtain ⟨_,du⟩ := h.light card rg zn' (by rw [ds]; exact h.s.unit u z uz)
    exact (g.change hu h.s ac.symm ea).equal h.s rg du zz
  unfold fee
  rw [eq',eq]

theorem Law.jump (h : Law S m) (hc : X.card = m) (hr : Reg S X) (hu : Dup S X a u) :
    |H S (changeAt X a u) - H S X| ≤ 2 := by
  obtain ⟨b,g⟩ := h.next hc hr hu.1
  obtain ⟨c,k⟩ := h.next hc hr g.2.1
  obtain ⟨e,j⟩ := h.next hc hr k.2.1
  have pc := g.two k h.s
  have pe := g.three k j h.s (hc.symm ▸ h.big)
  have j' := j.change hu h.s (h.s.ne pc).symm (h.s.ne pe)
  have pc' : S u c = 1 := by
    rw [h.s.skew u c,hu.2.2 c j.1 (h.s.ne pc).symm,h.s.skew c a,pc]; decide
  have pe' : S e u = 1 := by rw [hu.2.2 e j.2.1 (h.s.ne pe),pe]
  have card := (card_change hu.1 hu.2.1).trans hc
  have rg := hu.reg h.s hr
  have eq : fee S (changeAt X a u) c e = fee S X c e := by
    funext z
    by_cases t : fee S X c e z ≠ 0
    · exact h.fee_kept hc hr hu j pc pe z t
    by_cases t' : fee S (changeAt X a u) c e z ≠ 0
    · have w := h.fee_kept card rg hu.rev j' pc' pe' z t'
      rw [change_back hu.1 hu.2.1] at w
      exact w.symm
    exact (not_ne_iff.mp t').trans (not_ne_iff.mp t).symm
  have h₁ := abs_le.mp (h.bound hc hr j)
  have h₂ := abs_le.mp (h.bound card rg j')
  rw [eq] at h₂
  rw [abs_le]
  omega

end Cr

theorem carousel_exchange_jump {V : Type} [DecidableEq V] [Fintype V]
    {S : V → V → ℤ} {m : ℕ} (h : Cr.Law S m) {X : Finset V}
    (hc : X.card = m) (hr : Cr.Reg S X) {a u : V} (hu : Cr.Dup S X a u) :
    |Cr.H S (Cr.changeAt X a u) - Cr.H S X| ≤ 2 ∧ Cr.A S X * Cr.volume S X ≤ 0 := by
  exact ⟨h.jump hc hr hu, (h.sign hc hr).1⟩
