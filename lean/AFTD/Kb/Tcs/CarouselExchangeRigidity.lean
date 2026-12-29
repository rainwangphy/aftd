import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselExchangeJump
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Op3412SkewSupportPartition

/-!
# carousel_exchange_rigidity

Topic: combinatorics   Node: a48bbf273419

Provenance: helper lemma. Step toward canonical_carousel_unique_maximizer, OP-4571. Conjecture 3 of arXiv:2103.07047.

For an odd carousel family of size equal to the sharp bound, any exchange of one vertex for a duplicate preserves each outsider's heavy status and, when heavy, the sign of its majority. The absolute imbalance at each regular m-set is at most one, and either the light or the heavy outsiders have balanced signs.
-/

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X : Finset V} {a b c e u v z : V} {m : ℕ}

theorem Law.touched (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X a u) (hz : Dup S X b z) (hp : S b z = 1)
    (hn : d S (changeAt X a u) z = -1) : b = a ∨ Gap S X b a := by
  by_cases e : b = a
  · exact .inl e
  right
  obtain ⟨c,g⟩ := h.next hc hr hz.1
  by_cases f : c = a
  · subst c; exact g
  have gr := hu.reg h.s hr
  have t : z ∉ changeAt X a u := by
    intro hx
    have := gr z hx
    omega
  obtain ⟨_,k⟩ := h.light ((card_change hu.1 hu.2.1).trans hc) gr t (.inr hn)
  have d' := (g.change hu h.s e f).equal h.s gr k
    (by rw [hp,hz.2.2 c g.2.1 (g.ne h.s).symm,g.2.2.1])
  omega

theorem Law.compensate (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X a u) (hp : S a u = 1)
    (p : d S X z = 1) (n : d S (changeAt X a u) z = -1) :
    ∃ v, d S X v = -1 ∧ S a v = -1 ∧ S u v = 1 := by
  let Y := changeAt X a u
  have gr : Reg S Y := hu.reg h.s hr
  have cc : Y.card = m := (card_change hu.1 hu.2.1).trans hc
  have hm := h.big
  have da : d S Y a = -1 := by
    unfold Y
    rw [d_change S hu.1 hu.2.1,hr a hu.1, h.s.diag, h.s.skew u a, hp]; decide
  have du := (hu.delta h.s hr).trans hp
  have uz : u ≠ z := by intro t; subst z; have := gr u hu.rev.1; unfold Y at this; omega
  have az : a ≠ z := by intro t; subst z; have := hr a hu.1; omega
  have au := h.s.ne hp
  by_contra! fail
  have point (v : V) :
      (if a = v then (1:ℤ) else 0) + (if u = v then 1 else 0) + (if z = v then 2 else 0) ≤
        Int.sign (d S X v) - Int.sign (d S Y v) := by
    by_cases av : a = v
    · subst v
      rw [hr a hu.1,da,if_pos rfl,if_neg au.symm,if_neg az.symm]; decide
    by_cases uv : u = v
    · subst v
      rw [du,gr u hu.rev.1,if_neg au,if_pos rfl,if_neg uz.symm]; decide
    by_cases zv : z = v
    · subst v
      rw [p,show d S Y z = -1 from n,if_neg az,if_neg uz,if_pos rfl]; decide
    rw [if_neg av,if_neg uv,if_neg zv]
    by_cases vx : v ∈ X
    · have vy : v ∈ Y := mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm av,vx⟩)
      rw [hr v vx, gr v vy]; decide
    have vy : v ∉ Y := by simp [Y,changeAt,vx,Ne.symm uv]
    have nx := hr.nonzero h.s (card_pos.mp (by omega)) vx
    have ny := gr.nonzero h.s (card_pos.mp (by omega)) vy
    have eq : d S Y v = d S X v + S u v - S a v := d_change S hu.1 hu.2.1 v
    have bv := h.s.unit a v av
    have cv := h.s.unit u v uv
    have sx := sign_cases (d S X v)
    have sy := sign_cases (d S Y v)
    specialize fail v
    by_contra hf
    exact fail (by omega) (by omega) (by omega)
  have total := sum_le_sum (s := univ) fun v _ => point v
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,if_true] at total
  change (1:ℤ) + 1 + 2 ≤ H S X - H S Y at total
  have lim := abs_le.mp (h.jump hc hr hu)
  unfold Y at total
  omega

theorem Law.partner (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X b u) (hp : S b u = 1) (g : Gap S X a b)
    (hz : Dup S X a z) (hzp : S a z = 1) (bad : S z u = 1) {c : V} (k : Gap S X b c) :
    ∃ v, Dup S X c v ∧ S v c = 1 ∧ S u v = 1 := by
  have p := (hz.delta h.s hr).trans hzp
  have n : d S (changeAt X b u) z = -1 := by
    rw [d_change S hu.1 hu.2.1,p,h.s.skew u z,bad,
      hz.2.2 b hu.1 (g.ne h.s).symm,g.2.2.1]; decide
  obtain ⟨v,x,l,r⟩ := h.compensate hc hr hu hp p n
  have vx : v ∉ X := fun t => by rw [hr v t] at x; omega
  obtain ⟨e,hv⟩ := h.light hc hr vx (.inr x)
  have ve : S v e = 1 := by rw [h.s.skew v e,← hv.delta h.s hr,x]; decide
  have nn : d (-S) (changeAt X b u) v = -1 := by
    rw [d_neg,d_change S hu.1 hu.2.1,x,r,l]; decide
  have pos : (-S) e v = 1 := by change - S e v = _; rw [h.s.skew e v,ve]; decide
  rcases h.opp.touched hc hr.opp hu.opp hv.opp pos nn with he|he
  · subst e
    have t := h.order hc hr hu hv hp ve
    rw [h.s.skew u v,t] at r
    omega
  have eq := (he.unopp h.s).unique k h.s
  subst e
  exact ⟨v,hv,ve,r⟩

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] {S : V → V → ℤ}
  {X : Finset V} {a b c e f u v z : V} {m : ℕ}

structure Join (S : V → V → ℤ) (X : Finset V) (b c u v : V) : Prop where
  gap : Gap S X b c
  p : Dup S X b u
  n : Dup S X c v
  bu : S b u = 1
  vc : S v c = 1
  uv : S u v = 1

theorem d_plus (S : V → V → ℤ) (hu : u ∉ X) (z : V) :
    d S (insert u X) z = S u z + d S X z := sum_insert hu

theorem Join.uout (j : Join S X b c u v) (hs : Skew S) : u ∉ insert v X := by
  simp [hs.ne j.uv,j.p.2.1]

theorem Join.size (j : Join S X b c u v) (hs : Skew S) :
    (insert u (insert v X)).card = X.card+2 := by
  rw [card_insert_of_notMem (j.uout hs),card_insert_of_notMem j.n.2.1]

omit [DecidableEq V] in
theorem Join.cu (j : Join S X b c u v) (hs : Skew S) : S c u = 1 :=
  (j.p.2.2 c j.n.1 (j.gap.ne hs).symm).trans j.gap.2.2.1

omit [DecidableEq V] in
theorem Join.vb (j : Join S X b c u v) (hs : Skew S) : S v b = 1 := by
  rw [hs.skew v b, j.n.2.2 b j.p.1 (j.gap.ne hs),hs.skew b c,j.gap.2.2.1]; decide

theorem Join.out (j : Join S X b c u v) (hs : Skew S) {z : V} (hz : z ∈ X) :
    S z u = - S z v := by
  by_cases l : z = b
  · subst z
    rw [j.bu,hs.skew b v,j.vb hs]; decide
  by_cases r : z = c
  · subst z
    rw [j.cu hs,hs.skew c v,j.vc]; decide
  rw [j.p.2.2 z hz l,j.n.2.2 z hz r,j.gap.2.2.2 z hz l r]

theorem Join.reg (j : Join S X b c u v) (hs : Skew S) (hr : Reg S X) :
    Reg S (insert u (insert v X)) := by
  intro i hi
  rw [d_plus S (j.uout hs), d_plus S j.n.2.1]
  rcases mem_insert.mp hi with hi|hi
  · subst i
    rw [hs.diag,hs.skew v u,j.uv,j.p.delta hs hr,j.bu]; decide
  rcases mem_insert.mp hi with hi|hi
  · subst i
    rw [hs.diag,j.uv,j.n.delta hs hr,hs.skew c v,j.vc]; decide
  rw [hr i hi,hs.skew u i,hs.skew v i,j.out hs hi]
  omega

theorem Join.middle (j : Join S X b c u v) (hs : Skew S) :
    Gap S (insert u (insert v X)) v u := by
  refine ⟨by simp,by simp,j.uv,?_⟩
  intro i hi iv iu
  have t := (mem_insert.mp ((mem_insert.mp hi).resolve_left iu)).resolve_left iv
  rw [j.out hs t,neg_neg]

theorem Join.right (j : Join S X b c u v) (hs : Skew S) :
    Gap S (insert u (insert v X)) u c := by
  refine ⟨by simp,by simp [j.n.1],j.cu hs,?_⟩
  intro i hi iu ic
  rcases mem_insert.mp ((mem_insert.mp hi).resolve_left iu) with hi|hi
  · subst i
    rw [hs.skew v u,j.uv,j.vc]
  rw [j.out hs hi,j.n.2.2 i hi ic]

theorem Join.left (j : Join S X b c u v) (hs : Skew S) :
    Gap S (insert u (insert v X)) b v := by
  refine ⟨by simp [j.p.1],by simp,j.vb hs,?_⟩
  intro i hi ib iv
  rcases mem_insert.mp hi with hi|hi
  · subst i
    rw [hs.skew u b,j.bu,j.uv]
  have t := (mem_insert.mp hi).resolve_left iv
  rw [← j.p.2.2 i t ib,j.out hs t]

theorem Join.keeps (j : Join S X b c u v) (hs : Skew S) (g : Gap S X e f)
    (t : S e u = -S f u) :
    Gap S (insert u (insert v X)) e f := by
  refine ⟨by simp [g.1],by simp [g.2.1],g.2.2.1,?_⟩
  intro i hi ie ig
  rcases mem_insert.mp hi with hi|hi
  · subst i
    rw [hs.skew u e,hs.skew u f,t]
  rcases mem_insert.mp hi with hi|hi
  · subst i
    rw [hs.skew v e,hs.skew v f]
    have r := j.out hs g.1
    have s := j.out hs g.2.1
    omega
  exact g.2.2.2 _ hi ie ig

omit [DecidableEq V] in
theorem Gap.sub (g : Gap S X a b) {Y : Finset V} (hy : Y ⊆ X)
    (ha : a ∈ Y) (hb : b ∈ Y) : Gap S Y a b :=
  ⟨ha,hb,g.2.2.1,fun v hv => g.2.2.2 v (hy hv)⟩

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X : Finset V} {a b c e f u v z : V} {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem Law.adj (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (g : Gap S X a b) (hz : Dup S X a z) (hzp : S a z = 1)
    (hu : Dup S X b u) (hp : S b u = 1) : S u z = 1 := by
  have s := h.s
  have uz : u ≠ z := by
    intro r
    subst z
    exact g.ne s (hz.unique hu s hr)
  rcases s.unit u z uz with t|t
  · exact t
  have bad : S z u = 1 := by rw [s.skew z u,t]; decide
  obtain ⟨c,k⟩ := h.next hc hr hu.1
  obtain ⟨v,hv,vp,uv⟩ := h.partner hc hr hu hp g hz hzp bad k
  have j : Join S X b c u v := ⟨k,hu,hv,hp,vp,uv⟩
  obtain ⟨e,l⟩ := h.next hc hr hv.1
  obtain ⟨f,r⟩ := h.next hc hr l.2.1
  have size : 5 ≤ X.card := hc.symm ▸ h.big
  have ac := s.ne (g.two k s)
  have ea := s.ne (g.three k l s size)
  have be := s.ne (k.two l s)
  have fb := s.ne (k.three l r s size)
  have fa : f ≠ a := by
    have q := k.three l r s size
    intro af
    rw [af,s.skew a b,g.2.2.1] at q
    omega
  have zv : z ≠ v := by
    intro q
    subst v
    exact ac (hz.unique hv s hr)
  let Z := insert u (insert v X)
  have gr : Gap S Z e f := j.keeps s r (by
    rw [hu.2.2 e r.1 be.symm,hu.2.2 f r.2.1 fb,r.out s hu.1 be fb.symm])
  have gl : Gap S Z a b := j.keeps s g (by
    rw [hu.2.2 a g.1 (g.ne s),hp,s.skew a b,g.2.2.1])
  let Y := (Z.erase e).erase f
  have ry : Reg S Y := gr.erase s (j.reg s hr)
  have sy : Y.card = m := by
    have t1 : Y.card + 2 = Z.card := gr.card s
    have t2 : Z.card = X.card + 2 := j.size s
    omega
  have yz : z ∉ Y := by
    have : z ∉ Z := by simp [Z,uz.symm,zv,hz.2.1]
    exact fun q => this (mem_of_mem_erase (mem_of_mem_erase q))
  have sub : Y ⊆ Z := (erase_subset _ _).trans (erase_subset _ _)
  have keep (i : V) (hi : i ∈ Z) (ei : e ≠ i) (fi : f ≠ i) : i ∈ Y :=
    mem_erase.mpr ⟨fi.symm,mem_erase.mpr ⟨ei.symm,hi⟩⟩
  have g₁ : Gap S Y a b := gl.sub sub (keep a gl.1 ea fa) (keep b gl.2.1 be.symm fb)
  have g₂ : Gap S Y u c := (j.right s).sub sub
    (keep u (j.right s).1 (ne_of_mem_of_not_mem r.1 hu.2.1) (ne_of_mem_of_not_mem r.2.1 hu.2.1))
    (keep c (j.right s).2.1 (l.ne s).symm (s.ne (l.two r s)).symm)
  have dy : d S Y z = S v z := by
    have ef : S e z = - S f z := by
      rw [hz.2.2 e r.1 ea,hz.2.2 f r.2.1 fa,r.out s hz.1 ea.symm fa.symm]
    unfold Y
    rw [d_erase S (mem_erase.mpr ⟨(gr.ne s).symm,gr.2.1⟩),d_erase S gr.1]
    unfold Z
    rw [d_plus S (j.uout s),d_plus S hv.2.1,hz.delta s hr,hzp,t,ef]
    omega
  obtain ⟨_,dup⟩ := h.light sy ry yz (by rw [dy]; exact s.unit v z zv.symm)
  have eq1 := g₁.equal s ry dup (by rw [hzp,hz.2.2 b hu.1 (g.ne s).symm,g.2.2.1])
  have eq2 := g₂.equal s ry dup (by rw [t,hz.2.2 c hv.1 ac.symm,s.skew c a,g.two k s])
  omega

theorem Law.no_gain (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X a u) (hp : S a u = 1) (z : V) (l : d S X z = 1) :
    d S (changeAt X a u) z ≤ 1 := by
  rw [d_change S hu.1 hu.2.1,l]
  have hz : z ∉ X := by intro t; rw [hr z t] at l; omega
  have az := ne_of_mem_of_not_mem hu.1 hz
  by_cases uz : u = z
  · subst z; rw [h.s.diag,hp]; decide
  have au := h.s.unit u z uz
  have bz := h.s.unit a z az
  by_contra! lt
  have uzp : S u z = 1 := by omega
  have zn : S a z = -1 := by omega
  obtain ⟨b,hb⟩ := h.light hc hr hz (.inl l)
  have bp := (hb.delta h.s hr).symm.trans l
  have ab : a ≠ b := by intro e; subst b; omega
  have bu : S b u = 1 := by
    rw [hu.2.2 b hb.1 ab.symm,h.s.skew b a,← hb.2.2 a hu.1 ab,zn]; decide
  have d' : d S (changeAt X b z) u = -1 := by
    rw [d_change S hb.1 hb.2.1,hu.delta h.s hr,hp,h.s.skew z u,uzp,bu]; decide
  have g := (h.touched hc hr hb hu hp d').resolve_left ab
  have := h.adj hc hr g hu hp hb bp
  rw [h.s.skew z u,uzp] at this
  omega

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X : Finset V} {a b c e u v z : V} {m : ℕ}

theorem Law.high (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X a u) (hp : S a u = 1) (z : V)
    (l : 1 < d S (changeAt X a u) z) : 1 < d S X z := by
  by_cases x : z ∈ X
  · by_cases f : z = a
    · subst z
      rw [d_change S hu.1 hu.2.1,hr a hu.1,h.s.skew u a,hp,h.s.diag] at l
      omega
    have := hu.reg h.s hr z (mem_insert_of_mem (mem_erase.mpr ⟨f,x⟩))
    omega
  by_cases eq : d S X z = 1
  · exact (l.not_ge (h.no_gain hc hr hu hp z eq)).elim
  have v := h.s.unit a z (ne_of_mem_of_not_mem hu.1 x)
  have t := h.big
  have w := hr.nonzero h.s (card_pos.mp (by omega)) x
  rw [d_change S hu.1 hu.2.1] at l
  by_cases e : u = z
  · rw [e,h.s.diag] at l
    omega
  have := h.s.unit u z e
  omega

theorem heav_spec (k : ℤ) :
    (k < -1 ∧ heav k = -1) ∨ (-1 ≤ k ∧ k ≤ 1 ∧ heav k = 0) ∨ (1 < k ∧ heav k = 1) := by
  have := sign_cases k
  unfold heav light
  split <;> omega

theorem Law.mono (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X a u) (hp : S a u = 1) (z : V) :
    heav (d S (changeAt X a u) z) ≤ heav (d S X z) := by
  have ht := h.high hc hr hu hp z
  have hn := h.opp.high ((card_change hu.1 hu.2.1).trans hc) (hu.reg h.s hr).opp hu.rev.opp
    (by change -S u a = 1; rw [h.s.skew u a,hp]; decide) z
  rw [change_back hu.1 hu.2.1,d_neg,d_neg] at hn
  have i := heav_spec (d S X z)
  have j := heav_spec (d S (changeAt X a u) z)
  omega

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X : Finset V} {a b c e u v z : V} {m : ℕ}

open scoped Classical in
theorem Law.row (h : Law S m) (hc : X.card = m) (hr : Reg S X) (u : V) :
    (∑ a : V, if Dup S X a u then S a u else 0) = Cr.light (d S X u) := by
  by_cases ex : ∃ a, Dup S X a u
  · obtain ⟨a,hu⟩ := ex
    rw [sum_eq_single a,if_pos hu,hu.delta h.s hr]
    · exact (if_pos (h.s.unit a u (ne_of_mem_of_not_mem hu.1 hu.2.1))).symm
    · intro b _ hba
      exact if_neg fun t => hba (t.unique hu h.s hr)
    simp
  have no (a : V) : ¬Dup S X a u := fun hu => ex ⟨a,hu⟩
  have hl : ¬(d S X u = 1 ∨ d S X u = -1) := by
    intro l
    have t : u ∉ X := by intro t; rw [hr u t] at l; omega
    exact ex (h.light hc hr t l)
  simp [no, Cr.light,hl]

def Edge (S : V → V → ℤ) (m : ℕ) (t : Finset V × V × V) : Prop :=
  t.1.card = m ∧ Reg S t.1 ∧ Dup S t.1 t.2.1 t.2.2

def flip (t : Finset V × V × V) : Finset V × V × V :=
  (changeAt t.1 t.2.1 t.2.2, t.2.2, t.2.1)

omit [Fintype V] in
theorem Edge.rev {t : Finset V × V × V} (ht : Edge S m t) (hs : Skew S) :
    Edge S m (flip t) :=
  ⟨(card_change ht.2.2.1 ht.2.2.2.1).trans ht.1,ht.2.2.reg hs ht.2.1,ht.2.2.rev⟩

omit [Fintype V] in
theorem Edge.back {t : Finset V × V × V} (ht : Edge S m t) :
    flip (flip t) = t := by
  rcases t with ⟨Y,b,v⟩
  change (changeAt (changeAt Y b v) v b,b,v) = _
  rw [change_back ht.2.2.1 ht.2.2.2.1]

def bill (S : V → V → ℤ) (t : Finset V × V × V) : ℤ :=
  S t.2.1 t.2.2 * volume S t.1

open scoped Classical in
theorem Law.total_edge (h : Law S m) :
    (∑ t ∈ univ.filter (Edge S m), bill S t) =
    ∑ X : Finset V, if X.card = m ∧ Reg S X then A S X * volume S X else 0 := by
  rw [sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun X _ => ?_
  rw [Fintype.sum_prod_type, sum_comm]
  by_cases p : X.card = m ∧ Reg S X
  · rw [if_pos p]
    unfold A
    rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← h.row p.1 p.2 u,sum_mul]
    exact sum_congr rfl fun a _ => by simp [Edge,bill,p.1,p.2,ite_mul]
  rw [if_neg p]
  exact sum_eq_zero fun u _ => sum_eq_zero fun a _ =>
    if_neg fun h' => p ⟨h'.1,h'.2.1⟩

end Cr

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X : Finset V} {a b c e u v z : V} {m : ℕ}

theorem Law.drop (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X a u) (hp : S a u = 1) :
    volume S (changeAt X a u) ≤ volume S X :=
  sum_le_sum fun z _ => h.mono hc hr hu hp z

theorem Law.edge_sign (h : Law S m) {t : Finset V × V × V} (ht : Edge S m t) :
    0 ≤ bill S t + bill S (flip t) := by
  rcases t with ⟨Y,b,v⟩
  change Y.card = m ∧ Reg S Y ∧ Dup S Y b v at ht
  obtain ⟨hc,hr,hu⟩ := ht
  change 0 ≤ S b v * volume S Y + S v b * volume S (changeAt Y b v)
  rcases h.s.unit b v (ne_of_mem_of_not_mem hu.1 hu.2.1) with p|p
  · have := h.drop hc hr hu p
    rw [h.s.skew v b,p]; omega
  have ps : S v b = 1 := by rw [h.s.skew v b,p]; decide
  have := h.drop ((card_change hu.1 hu.2.1).trans hc) (hu.reg h.s hr) hu.rev ps
  rw [change_back hu.1 hu.2.1] at this
  rw [p,ps]; omega

theorem Law.balance (h : Law S m) :
    (∀ X : Finset V, X.card = m → Reg S X → A S X * volume S X = 0) ∧
    (∀ t, Edge S m t → bill S t + bill S (flip t) = 0) := by
  classical
  let E := univ.filter (Edge S m)
  let g (X : Finset V) := if X.card = m ∧ Reg S X then A S X * volume S X else 0
  have mem (t : Finset V × V × V) : t ∈ E ↔ Edge S m t := by simp [E]
  have rev (t : Finset V × V × V) (ht : t ∈ E) : flip t ∈ E :=
    (mem _).mpr (((mem t).mp ht).rev h.s)
  have back (t : Finset V × V × V) (ht : t ∈ E) := ((mem t).mp ht).back
  have hs : (∑ t ∈ E, (bill S t + bill S (flip t))) = 2 * ∑ X : Finset V, g X := by
    have hf : (∑ t ∈ E, bill S (flip t)) = ∑ t ∈ E, bill S t :=
      sum_bij' (fun t _ => flip t) (fun t _ => flip t) rev rev back back (fun _ _ => rfl)
    have hg : (∑ t ∈ E, bill S t) = ∑ X : Finset V, g X := h.total_edge
    rw [sum_add_distrib,hf,hg,two_mul]
  have ng (X : Finset V) (_ : X ∈ univ) : g X ≤ 0 := by
    unfold g
    split
    · rename_i p
      exact (h.sign p.1 p.2).1
    exact le_rfl
  have ns (t) (ht : t ∈ E) : 0 ≤ bill S t + bill S (flip t) :=
    h.edge_sign ((mem t).mp ht)
  have nl := sum_nonpos ng
  have nr := sum_nonneg ns
  have eg : (∑ X : Finset V, g X) = ∑ _X : Finset V, (0:ℤ) := by rw [sum_const_zero]; omega
  have es : (∑ _t ∈ E, (0:ℤ)) = ∑ t ∈ E, (bill S t + bill S (flip t)) := by
    rw [sum_const_zero]; omega
  constructor
  · intro X hc hr
    have hx := (sum_eq_sum_iff_of_le ng).mp eg X (mem_univ X)
    simpa only [g,if_pos (And.intro hc hr)] using hx
  intro t ht
  exact ((sum_eq_sum_iff_of_le ns).mp es t ((mem t).mpr ht)).symm

theorem Law.flat (h : Law S m) (hc : X.card = m) (hr : Reg S X) (hu : Dup S X a u) :
    volume S (changeAt X a u) = volume S X := by
  have he := h.balance.2 (X,a,u) ⟨hc,hr,hu⟩
  change S a u * volume S X + S u a * volume S (changeAt X a u) = 0 at he
  rw [h.s.skew u a] at he
  rcases h.s.unit a u (ne_of_mem_of_not_mem hu.1 hu.2.1) with p|p <;> rw [p] at he <;> omega

theorem Law.fix_plus (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X a u) (hp : S a u = 1) (z : V) :
    heav (d S (changeAt X a u) z) = heav (d S X z) :=
  (sum_eq_sum_iff_of_le (s := univ) (fun y _ => h.mono hc hr hu hp y)).mp
    (h.flat hc hr hu) z (mem_univ z)

theorem Law.fix (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X a u) (z : V) :
    heav (d S (changeAt X a u) z) = heav (d S X z) := by
  rcases h.s.unit a u (ne_of_mem_of_not_mem hu.1 hu.2.1) with p|p
  · exact h.fix_plus hc hr hu p z
  have hp : S u a = 1 := by rw [h.s.skew u a,p]; decide
  have he := h.fix_plus ((card_change hu.1 hu.2.1).trans hc) (hu.reg h.s hr) hu.rev hp z
  rw [change_back hu.1 hu.2.1] at he
  exact he.symm

theorem Law.sharp (h : Law S m) (hc : X.card = m) (hr : Reg S X) :
    |H S X| ≤ 1 := (h.sign hc hr).2 (h.balance.1 X hc hr)

def pool (S : V → V → ℤ) (X : Finset V) : Finset V :=
  univ.filter fun z => heav (d S X z) = 0

theorem Law.same (h : Law S m) (hc : X.card = m) (hr : Reg S X) (hu : Dup S X a u) :
    pool S (changeAt X a u) = pool S X := by
  ext z
  simp only [pool,mem_filter,h.fix hc hr hu z]

theorem Law.of_sharp (hs : Skew S) (hm : Odd m) (hb : 5 ≤ m)
    (F : Finset (Finset V)) (hf : ∀ X ∈ F, X.card = m ∧ Shape S X)
    (he : F.card = ((Fintype.card V + m)/2).choose m +
      ((Fintype.card V + m - 1)/2).choose m) : Law S m := by
  obtain ⟨h,t⟩ := carousel_support_equality hs hm hb F
    (fun X hx => ⟨(hf X hx).1,(hf X hx).2.1⟩) he
  exact ⟨hs,hb,fun X hc hg => (hf X (h X hc hg)).2,t⟩

end Cr

theorem carousel_exchange_rigidity {V : Type} [DecidableEq V] [Fintype V]
    {S : V → V → ℤ} (hs : Cr.Skew S) {m : ℕ} (hm : Odd m) (hb : 5 ≤ m)
    (F : Finset (Finset V)) (hf : ∀ X ∈ F, X.card = m ∧ Cr.Shape S X)
    (he : F.card = ((Fintype.card V + m)/2).choose m +
      ((Fintype.card V + m - 1)/2).choose m) (X : Finset V) (hc : X.card = m)
    (hr : Cr.Reg S X) :
    |Cr.H S X| ≤ 1 ∧ (Cr.A S X = 0 ∨ Cr.volume S X = 0) ∧
    ∀ a u : V, Cr.Dup S X a u →
      ∀ z : V, Cr.heav (Cr.d S (Cr.changeAt X a u) z) = Cr.heav (Cr.d S X z) := by
  have h := Cr.Law.of_sharp hs hm hb F hf he
  exact ⟨h.sharp hc hr, mul_eq_zero.mp (h.balance.1 X hc hr), fun _ _ hu => h.fix hc hr hu⟩
