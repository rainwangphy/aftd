import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselExchangeRigidity
import AFTD.Kb.Tcs.CarouselExchangeJump
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CarouselNoTriangle
import AFTD.Kb.Tcs.Op3412SkewSupportPartition
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# carousel_exchange_jump_error

Topic: combinatorics   Node: 29cb36425803

Provenance: helper lemma. Step toward odd_carousel_limit_forcing, OP-4575, arXiv:1503.04124 Conjecture 5.5. Uses the equilibrium support and carousel exchange methods of OP-3410 and OP-4571.

When all positive supports of size m at least five have the cyclic regular shape, replacing one vertex of a regular m-set by a duplicate changes the signed majority total by at most the sum of the absolute smaller regular majorities inside both sets.
-/

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X : Finset V} {a b c e f u v z : V} {m : ℕ}

structure Almost (S : V → V → ℤ) (m : ℕ) : Prop where
  s : Skew S
  big : 5 ≤ m
  all : Full S m

theorem Almost.opp (h : Almost S m) : Almost (-S) m := ⟨h.s.opp,h.big,h.all.opp⟩

open scoped Classical in
noncomputable def err (S : V → V → ℤ) (X : Finset V) : ℤ :=
  ∑ Y ∈ (X.powersetCard (X.card-2)).filter (Reg S), |H S Y|

theorem err_nn (S : V → V → ℤ) (X : Finset V) : 0 ≤ err S X :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem err_neg (S : V → V → ℤ) (X : Finset V) : err (-S) X = err S X := by
  classical
  have eq : Reg (-S) = Reg S := by
    funext Y
    simp [Reg,d_neg]
  unfold err
  simp only [eq,H,d_neg,Int.sign_neg,sum_neg_distrib,abs_neg]

theorem Almost.light (h : Almost S m) (hc : X.card = m) (hr : Reg S X) (hu : u ∉ X)
    (hd : d S X u = 1 ∨ d S X u = -1) : ∃ a, Dup S X a u := by
  rcases hd with hd|hd
  · exact h.all.plus h.s h.big hc hr hu hd
  obtain ⟨a,ha⟩ := h.all.opp.plus h.s.opp h.big hc hr.opp hu (by rw [d_neg,hd]; decide)
  exact ⟨a, by simpa only [neg_neg] using ha.opp⟩

theorem Almost.next (h : Almost S m) (hc : X.card = m) (hr : Reg S X) (ha : a ∈ X) :
    ∃ b, Gap S X a b := (h.all.shape h.s h.big hc hr).2.1.next ha

theorem Almost.prev (h : Almost S m) (hc : X.card = m) (hr : Reg S X) (hb : b ∈ X) :
    ∃ a, Gap S X a b := by
  obtain ⟨a,ha⟩ := h.opp.next hc hr.opp hb
  exact ⟨a,ha.unopp h.s⟩

theorem Almost.order (h : Almost S m) (hc : X.card = m) (hr : Reg S X)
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

theorem fee_point_err (h : Almost S m) (hc : X.card = m) (hr : Reg S X) (g : Gap S X a b) (z : V) :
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

theorem Almost.bound (h : Almost S m) (hc : X.card = m) (hr : Reg S X) (g : Gap S X a b) :
    |H S X - 2 * (∑ z : V, fee S X a b z)| ≤ err S X := by
  classical
  have mem : (X.erase a).erase b ∈ (X.powersetCard (X.card-2)).filter (Reg S) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans (erase_subset _ _),
      by have := g.card h.s; omega⟩,g.erase h.s hr⟩
  have hy : |H S ((X.erase a).erase b)| ≤ err S X :=
    single_le_sum (fun Y _ => abs_nonneg (H S Y)) mem
  unfold H at *
  simp_rw [fee_point_err h hc hr g] at hy
  simpa only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true,
    sub_add_cancel] using hy

theorem fee_total_one_err (h : Almost S m) (hc : X.card = m) (hr : Reg S X)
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

theorem Almost.total (h : Almost S m) (hc : X.card = m) (hr : Reg S X)
    (f : V → V) (hf : ∀ a ∈ X, Gap S X a (f a)) :
    ∑ a ∈ X, (∑ z : V, fee S X a (f a) z) = A S X := by
  rw [sum_comm]
  exact sum_congr rfl fun z _ => fee_total_one_err h hc hr f hf z

theorem Almost.fee_kept (h : Almost S m) (hc : X.card = m) (hr : Reg S X)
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

theorem Almost.jump (h : Almost S m) (hc : X.card = m) (hr : Reg S X) (hu : Dup S X a u) :
    |H S (changeAt X a u) - H S X| ≤ err S X + err S (changeAt X a u) := by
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

theorem Almost.touched (h : Almost S m) (hc : X.card = m) (hr : Reg S X)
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

theorem Almost.partner (h : Almost S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X b u) (hp : S b u = 1) (g : Gap S X a b)
    (hz : Dup S X a z) (hzp : S a z = 1) (bad : S z u = 1) {c : V} (k : Gap S X b c)
    (ex : ∃ v, d S X v = -1 ∧ S b v = -1 ∧ S u v = 1) :
    ∃ v, Dup S X c v ∧ S v c = 1 ∧ S u v = 1 := by
  have p := (hz.delta h.s hr).trans hzp
  have n : d S (changeAt X b u) z = -1 := by
    rw [d_change S hu.1 hu.2.1,p,h.s.skew u z,bad,
      hz.2.2 b hu.1 (g.ne h.s).symm,g.2.2.1]; decide
  obtain ⟨v,x,l,r⟩ := ex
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

set_option maxHeartbeats 1000000 in
theorem Almost.adj (h : Almost S m) (hc : X.card = m) (hr : Reg S X)
    (g : Gap S X a b) (hz : Dup S X a z) (hzp : S a z = 1)
    (hu : Dup S X b u) (hp : S b u = 1)
    (ex : ∃ v, d S X v = -1 ∧ S b v = -1 ∧ S u v = 1) : S u z = 1 := by
  have s := h.s
  have uz : u ≠ z := by
    intro r
    subst z
    exact g.ne s (hz.unique hu s hr)
  rcases s.unit u z uz with t|t
  · exact t
  have bad : S z u = 1 := by rw [s.skew z u,t]; decide
  obtain ⟨c,k⟩ := h.next hc hr hu.1
  obtain ⟨v,hv,vp,uv⟩ := h.partner hc hr hu hp g hz hzp bad k ex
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

theorem Almost.no_gain (h : Almost S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X a u) (hp : S a u = 1) (z : V) (l : d S X z = 1)
    (ex : ∃ v, d S X v = -1 ∧ S b v = -1 ∧ S z v = 1) (hb : Dup S X b z) :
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
  have bp := (hb.delta h.s hr).symm.trans l
  have ab : a ≠ b := by intro e; subst b; omega
  have bu : S b u = 1 := by
    rw [hu.2.2 b hb.1 ab.symm,h.s.skew b a,← hb.2.2 a hu.1 ab,zn]; decide
  have d' : d S (changeAt X b z) u = -1 := by
    rw [d_change S hb.1 hb.2.1,hu.delta h.s hr,hp,h.s.skew z u,uzp,bu]; decide
  have g := (h.touched hc hr hb hu hp d').resolve_left ab
  have := h.adj hc hr g hu hp hb bp ex
  rw [h.s.skew z u,uzp] at this
  omega


end Cr

theorem carousel_exchange_jump_error {V : Type} [DecidableEq V] [Fintype V]
    {S : V → V → ℤ} {m : ℕ} (h : Cr.Almost S m) {X : Finset V}
    (hc : X.card = m) (hr : Cr.Reg S X) {a u : V} (hu : Cr.Dup S X a u) :
    |Cr.H S (Cr.changeAt X a u) - Cr.H S X| ≤ Cr.err S X + Cr.err S (Cr.changeAt X a u) :=
  h.jump hc hr hu
