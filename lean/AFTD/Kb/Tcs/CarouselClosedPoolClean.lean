import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselOddRigidity
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CarouselExchangeRigidity
import AFTD.Kb.Tcs.CarouselExchangeJump
import AFTD.Kb.Tcs.CarouselCanonicalEvenStep
import AFTD.Kb.Tcs.CarouselPoolLine
import AFTD.Kb.Tcs.CarouselNoTriangle
import AFTD.Kb.Tcs.Op3412SkewSupportPartition
import AFTD.Kb.Tcs.CarouselPoolStandard

/-!
# carousel_closed_pool_clean

Topic: combinatorics   Node: dbe99585d084

Provenance: helper lemma. Step toward odd_carousel_limit_forcing, OP-4575, arXiv:1503.04124 Conjecture 5.5. Uses the equilibrium support and carousel exchange methods of OP-3410 and OP-4571.

Assume the odd regular supports of the target size are clean, every positive support of that size has cyclic regular shape, and each exchange preserves every heavy contribution. Then each regular set of that size together with its light outsiders is clean.
-/

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X Y U W Z : Finset V} {a b c e u v z : V} {m : ℕ}

/-- The local conditions left after removing failures of exchange invariance. -/
structure Closed (S : V → V → ℤ) (m : ℕ) : Prop where
  s : Skew S
  big : 5 ≤ m
  odd : Odd m
  all : Full S m
  cls (X : Finset V) : X.card = m → Reg S X → Clean S X
  fix {X : Finset V} {a u : V} : X.card = m → Reg S X → Dup S X a u →
    ∀ z, heav (d S (changeAt X a u) z) = heav (d S X z)

theorem Closed.same (h : Closed S m) (hc : X.card = m) (hr : Reg S X) (hu : Dup S X a u) :
    pool S (changeAt X a u) = pool S X := by
  ext z
  simp only [pool,mem_filter,h.fix hc hr hu z]

theorem Closed.root (h : Closed S m) (hc : X.card = m) (hr : Reg S X)
    (hu : u ∈ pool S X) (hx : u ∉ X) : ∃ a, Dup S X a u := by
  have hm := h.big
  have nz := hr.nonzero h.s (card_pos.mp (by omega)) hx
  have := mem_pool.mp hu
  rcases (show d S X u = 1 ∨ d S X u = -1 by omega) with hd|hd
  · exact h.all.plus h.s h.big hc hr hx hd
  obtain ⟨a,ha⟩ := h.all.opp.plus h.s.opp h.big hc hr.opp hx (by rw [d_neg,hd]; decide)
  exact ⟨a, by simpa only [neg_neg] using ha.opp⟩

theorem Closed.order (h : Closed S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X a u) (hv : Dup S X a v) (h1 : S a u = 1) (h2 : S v a = 1) :
    S v u = 1 := by
  have circle := (h.all.shape h.s h.big hc hr).2.1
  obtain ⟨b,g⟩ := circle.next hu.1
  obtain ⟨c,k⟩ := circle.next g.2.1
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

theorem Closed.align (h : Closed S m) (hc : X.card = m) (hr : Reg S X) (hu : Dup S X a u)
    (hv : Dup S X b v) (hab : a ≠ b) (he : S a u = S b v) : S u v = S a b := by
  have uv : u ≠ v := by
    intro t
    subst v
    exact hab (hu.unique hv h.s hr)
  have u1 := h.s.unit u v uv
  have u2 := h.s.unit a b hab
  have u3 := h.s.unit b v (ne_of_mem_of_not_mem hv.1 hv.2.1)
  have i : v ∈ pool S (changeAt X a u) := by
    rw [h.same hc hr hu,mem_pool,hv.delta h.s hr]
    omega
  have j : u ∈ pool S (changeAt X b v) := by
    rw [h.same hc hr hv,mem_pool,hu.delta h.s hr,he]
    omega
  rw [mem_pool,d_change S hu.1 hu.2.1,hv.delta h.s hr,hv.2.2 a hu.1 hab] at i
  rw [mem_pool,d_change S hv.1 hv.2.1,hu.delta h.s hr,hu.2.2 b hv.1 hab.symm,
    h.s.skew b a,h.s.skew v u,he] at j
  omega

theorem Closed.trans (h : Closed S m) (hc : X.card = m) (hr : Reg S X)
    (hv : Slot S X a v) (hu : Slot S X a u) (hz : Slot S X a z)
    (vu : S v u = 1) (uz : S u z = 1) : S v z = 1 := by
  rcases hu with rfl|hu
  · exact h.order hc hr (Or.resolve_left hz (h.s.ne uz).symm)
      (Or.resolve_left hv (h.s.ne vu)) uz vu
  exact h.order ((card_change hu.1 hu.2.1).trans hc) (hu.reg h.s hr)
    (hz.change hu (h.s.ne uz).symm) (hv.change hu (h.s.ne vu)) uz vu

theorem Closed.slot_rule (h : Closed S m) (hc : X.card = m) (hr : Reg S X)
    (hv : Slot S X a v) (hu : Slot S X a u) (hz : Slot S X a z)
    (vu : v ≠ u) (_vz : v ≠ z) (_uz : u ≠ z) (t : S v u = S u z) : S v z = S v u := by
  rcases h.s.unit v u vu with e|e
  · exact (h.trans hc hr hv hu hz e (t.symm.trans e)).trans e.symm
  have f := h.trans hc hr hz hu hv (by rw [h.s.skew z u,← t,e]; decide)
    (by rw [h.s.skew u v,e]; decide)
  rw [h.s.skew v z,f,e]

theorem Closed.change (h : Closed S m) (hx : On S m U X) (hu : Dup S X a u) :
    On S m U (changeAt X a u) :=
  ⟨(card_change hu.1 hu.2.1).trans hx.1, hu.reg h.s hx.2.1,
    (h.same hx.1 hx.2.1 hu).trans hx.2.2⟩

theorem Closed.hit (h : Closed S m) (hx : On S m U X) (hu : u ∈ U) :
    ∃ Y, On S m U Y ∧ u ∈ Y := by
  by_cases t : u ∈ X
  · exact ⟨X,hx,t⟩
  obtain ⟨_,dup⟩ := h.root hx.1 hx.2.1 (by rw [hx.2.2]; exact hu) t
  exact ⟨_,h.change hx dup,dup.rev.1⟩

theorem Closed.cover (h : Closed S m) (hx : On S m U X) {Q : Finset V} (hq : Q ⊆ U) :
    ∃ Y, On S m U Y ∧ ∀ z ∈ Q, z ∉ Y → ∃ a ∈ Q, Dup S Y a z := by
  classical
  let F := univ.filter (On S m U)
  have hf (Y : Finset V) : Y ∈ F ↔ On S m U Y := by simp [F]
  obtain ⟨Y,hy,hi⟩ := exists_max_image F (fun Y => (Q ∩ Y).card) ⟨X,(hf X).mpr hx⟩
  have yy := (hf Y).mp hy
  refine ⟨Y,yy,?_⟩
  intro z hz zo
  obtain ⟨a,hu⟩ := h.root yy.1 yy.2.1 (by rw [yy.2.2]; exact hq hz) zo
  refine ⟨a,?_,hu⟩
  by_contra ao
  have lt : Q ∩ Y ⊂ Q ∩ changeAt Y a z := by
    refine ⟨?_,fun e => zo (mem_inter.mp (e (mem_inter.mpr ⟨hz,hu.rev.1⟩))).2⟩
    intro i hi
    obtain ⟨q,y⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨q,mem_insert_of_mem (mem_erase.mpr ⟨ne_of_mem_of_not_mem q ao,y⟩)⟩
  exact (card_lt_card lt).not_ge (hi _ ((hf _).mpr (h.change yy hu)))

theorem Closed.one_root (h : Closed S m) (hc : X.card = m) (hr : Reg S X)
    (q : Bad S a u v b) (hu : Dup S X a u) (hv : Dup S X a v)
    (df : S a v ≠ S u v) (hb : b ∈ X ∨ Dup S X a b) : False := by
  have s := h.s
  have vu : S v u = S a v := by
    rw [s.skew v u]
    have i := s.unit a v q.ac
    have j := s.unit u v q.bc
    omega
  have au := h.slot_rule hc hr (.inl (rfl : a = a)) (.inr hv) (.inr hu)
    q.ac q.ab q.bc.symm vu.symm
  have vb (t : S a b = S u b) : S v b = S a b := by
    rcases hb with hb|hb
    · rw [s.skew v b,hv.2.2 b hb q.ae.symm,s.skew b a,neg_neg]
    rcases s.unit a b q.ae with e|e
    · rcases s.unit a v q.ac with f|f
      · rw [e]
        exact h.trans hc hr (.inr hv) (.inr hu) (.inr hb) (vu.trans f) (t.symm.trans e)
      · rw [e]
        exact h.trans hc hr (.inr hv) (.inl rfl) (.inr hb)
          (by rw [s.skew v a,f]; decide) e
    rw [s.skew v b,e]
    have ba : S b a = 1 := by rw [s.skew b a,e]; decide
    have bu : S b u = 1 := by rw [s.skew b u,← t,e]; decide
    rcases s.unit a v q.ac with f|f
    · rw [h.trans hc hr (.inr hb) (.inl rfl) (.inr hv) ba f]
    · rw [h.trans hc hr (.inr hb) (.inr hu) (.inr hv) bu (by rw [s.skew u v,vu,f]; decide)]
  apply q.fail
  by_cases t : S a b = S u b
  · have eq : pf S a u v b = -(S a b * S a v) := by
      unfold pf
      rw [s.skew u v,vu,au,vb t,← t]
      ring
    rw [eq,abs_neg,abs_mul,s.abs q.ae,s.abs q.ac,one_mul]
  have t' : S u b = - S a b := by
    have i := s.unit a b q.ae
    have j := s.unit u b q.be
    omega
  have eq : pf S a u v b = S a v * S v b := by
    unfold pf
    rw [s.skew u v,vu,au,t']
    ring
  rw [eq,abs_mul,s.abs q.ac,s.abs q.ce,one_mul]

theorem Closed.two_roots (h : Closed S m) (hc : X.card = m) (hr : Reg S X)
    (q : Bad S a u v b) (hu : Dup S X a u) (hv : Dup S X b v)
    (df : S a v ≠ S u v) : False := by
  have s := h.s
  have av := hv.2.2 a hu.1 q.ae
  have ub : S u b = S a b := by
    rw [s.skew u b,hu.2.2 b hv.1 q.ae.symm,s.skew b a,neg_neg]
  have ne : S a u ≠ S b v := fun t => df (av.trans (h.align hc hr hu hv q.ae t).symm)
  have e : S v b = S a u := by
    rw [s.skew v b]
    have i := s.unit a u q.ab
    have j := s.unit b v q.ce.symm
    omega
  apply q.fail
  have eq : pf S a u v b = S a b * S u v := by
    unfold pf
    rw [e,ub,av]
    rcases s.unit a u q.ab with p|p <;> rcases s.unit a b q.ae with r|r <;> rw [p,r] <;> ring
  rw [eq,abs_mul,s.abs q.ae,s.abs q.bc,one_mul]

theorem Closed.two_out (h : Closed S m) (hc : X.card = m) (hr : Reg S X)
    (q : Bad S a u v b) (hu : Dup S X a u) (df : S a v ≠ S u v)
    (cover : ∀ z ∈ four a u v b, z ∉ X → ∃ i ∈ four a u v b, Dup S X i z) : False := by
  have tv : v ∉ X := by
    intro vx
    apply df
    rw [h.s.skew u v,hu.2.2 v vx q.ac.symm,h.s.skew v a,neg_neg]
  obtain ⟨i,hi,vi⟩ := cover v (by simp [four]) tv
  simp only [four,mem_insert,mem_singleton] at hi
  have iu := ne_of_mem_of_not_mem vi.1 hu.2.1
  have iv := ne_of_mem_of_not_mem vi.1 tv
  rcases hi with e|e|e|e
  · subst i
    apply h.one_root hc hr q hu vi df
    by_cases bx : b ∈ X
    · exact .inl bx
    right
    obtain ⟨k,hk,bk⟩ := cover b (by simp [four]) bx
    simp only [four,mem_insert,mem_singleton] at hk
    have ku := ne_of_mem_of_not_mem bk.1 hu.2.1
    have kv := ne_of_mem_of_not_mem bk.1 tv
    have kb := ne_of_mem_of_not_mem bk.1 bx
    have ka : k = a := by tauto
    subst k
    exact bk
  · contradiction
  · contradiction
  · subst i
    exact h.two_roots hc hr q hu vi df

theorem Closed.clean (h : Closed S m)
    (hx : On S m U X) : Clean S U := by
  intro a ha b hb c hc e he ab ac ae bc be ce
  by_contra t
  have q : Bad S a b c e := ⟨ab,ac,ae,bc,be,ce,t⟩
  have sub : four a b c e ⊆ U := by
    intro z hz
    simp only [four,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨Y,hy,cover⟩ := h.cover hx sub
  have nsub : ¬four a b c e ⊆ Y := by
    intro hsub
    exact t (h.cls _ hy.1 hy.2.1 _ (hsub (by simp [four] : a ∈ four a b c e))
      _ (hsub (by simp [four] : b ∈ four a b c e))
      _ (hsub (by simp [four] : c ∈ four a b c e))
      _ (hsub (by simp [four] : e ∈ four a b c e)) ab ac ae bc be ce)
  obtain ⟨z,hz,zy⟩ := not_subset.mp nsub
  obtain ⟨i,hi,iz⟩ := cover z hz zy
  obtain ⟨v,w,Q,hQ⟩ := q.pair h.s hi hz (ne_of_mem_of_not_mem iz.1 zy)
  rcases Q.diff h.s with df|df
  · exact h.two_out hy.1 hy.2.1 Q iz df (by rw [hQ]; exact cover)
  have eq : four i z w v = four i z v w := by ext; simp only [four,mem_insert,mem_singleton]; tauto
  exact h.two_out hy.1 hy.2.1 (Q.three h.s) iz df (by rw [eq,hQ]; exact cover)

theorem Closed.includes (h : Closed S m) (hx : On S m U X)
    (hy : On S m W Y) (yu : Y ⊆ U) : U ⊆ W := by
  have cl := h.clean hx
  rw [← hy.2.2]
  intro z hz
  by_cases zy : z ∈ Y
  · exact hy.2.1.sub zy
  have hb := h.big
  have hc := hy.1
  obtain ⟨a,ha⟩ := hy.2.1.plus_dup h.s (hc.symm ▸ h.odd) (by omega)
    (cl.sub (insert_subset hz yu)) zy
  rw [mem_pool,ha.delta h.s hy.2.1]
  rcases h.s.unit a z (ne_of_mem_of_not_mem ha.1 zy) with e|e <;> omega

theorem Closed.eq (h : Closed S m) (hx : On S m U X)
    (hy : On S m W Y) (yu : Y ⊆ U) : U = W := by
  have l := h.includes hx hy yu
  exact Subset.antisymm l (h.includes hy hx (hx.sub.trans l))

variable {p q x y : V}

theorem Closed.contain (h : Closed S m) (w : Wing S Y X p q) (r : Wing S Y Z x y) (hy : Reg S Y)
    (hc : X.card = m) (xl : x ∈ pool S X) : Z ⊆ pool S X := by
  have hs := h.s
  have yl : y ∈ pool S X := by
    by_contra no
    have notin : y ∉ X := fun hy => no (w.reg.sub hy)
    have a := hs.unit p y (ne_of_mem_of_not_mem (w.mem.mpr (.inl rfl)) notin)
    have b' := hs.unit q y (ne_of_mem_of_not_mem (w.mem.mpr (.inr (.inl rfl))) notin)
    rw [mem_pool,w.col hs,(r.totals hs).2] at no
    have l := hs.lim p y
    have k := hs.lim q y
    have dy : d S X y = -3 := by rw [w.col hs,(r.totals hs).2]; omega
    have rule (b : V) (hb : b ∈ X)
        (hu : ∀ i ∈ Y, i ≠ b → S i x = S i b) : S b y = -1 := by
      rcases w.mem.mp hb with e|e|by'
      · subst b; omega
      · subst b; omega
      have t : d S (Y.erase b) x = d S (Y.erase b) b := by
        refine sum_congr rfl (fun i hi => hu i (mem_of_mem_erase hi) (mem_erase.mp hi).1)
      rw [d_erase S by',d_erase S by',hy b by',hs.diag,(r.totals hs).1,
        r.opposite hs hy by'] at t
      omega
    by_cases xx : x ∈ X
    · have j := rule x xx (fun _ _ _ => rfl)
      have := r.win
      omega
    obtain ⟨b,hu⟩ := h.root hc w.reg xl xx
    have j := rule b hu.1 (fun i hi => hu.2.2 i (w.mem.mpr (.inr (.inr hi))))
    have eq := h.fix hc w.reg hu y
    rw [d_change S hu.1 hu.2.1,dy,j,r.win] at eq
    revert eq
    decide
  intro i hi
  rcases r.mem.mp hi with rfl|rfl|t
  · exact xl
  · exact yl
  exact w.reg.sub (w.mem.mpr (.inr (.inr t)))

theorem Closed.unique (h : Closed S m) (hx : On S m U X) (hz : On S m W Z)
    (cy : Y.card + 2 = m) (ry : Reg S Y) (yx : Y ⊆ X) (yz : Y ⊆ Z) : U = W := by
  obtain ⟨p,q,u⟩ := wing h.s hx.2.1 yx (cy.trans hx.1.symm)
  obtain ⟨x,y,v⟩ := wing h.s hz.2.1 yz (cy.trans hz.1.symm)
  rcases u.both v h.s with bx|dp
  · exact h.eq hx hz ((h.contain u v ry hx.1 bx).trans (by rw [hx.2.2]))
  exact (h.eq hz hx ((h.contain v u ry hz.1 dp).trans (by rw [hz.2.2]))).symm

end Cr

theorem carousel_closed_pool_clean {V : Type} [DecidableEq V] [Fintype V]
    {S : V → V → ℤ} {m : ℕ} (h : Cr.Closed S m) {U X : Finset V}
    (hx : Cr.On S m U X) : Cr.Clean S U := by
  exact h.clean hx
