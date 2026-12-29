import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselExchangeRigidity
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CarouselExchangeJump

/-!
# carousel_pool_line

Topic: combinatorics   Node: 43ccdf095109

Provenance: helper lemma. Step toward canonical_carousel_unique_maximizer, OP-4571. Conjecture 3 of arXiv:2103.07047.

At the support equality conditions, if every regular m-set has all four by four principal Pfaffians of absolute value one, each regular m-set together with its light outsiders admits an order in which earlier vertices beat later ones exactly at equal signs.
-/

/-
Root the switching at one vertex of U. Its row supplies the signs that
make it a source after switching. A directed triangle in the switched
orientation would then give a Pfaffian of absolute value three on the
triangle together with the source. Thus the switched orientation is
transitive. Counting predecessors gives the desired ranks.
-/

namespace Cr

def pf {V : Type} (S : V → V → ℤ) (a b c d : V) : ℤ :=
  S a b * S c d - S a c * S b d + S a d * S b c

def Clean {V : Type} (S : V → V → ℤ) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → |pf S a b c d| = 1

def Line {V : Type} [DecidableEq V] (S : V → V → ℤ) (U : Finset V) : Prop :=
  ∃ (f : V → ℕ) (s : V → ℤ), U.image f = Finset.range U.card ∧
    (∀ i ∈ U, s i = 1 ∨ s i = -1) ∧
    ∀ i ∈ U, ∀ j ∈ U, f i < f j → S i j = s i * s j

end Cr

namespace CrLine
open Finset

lemma ranks {V : Type} (U : Finset V) (R : V → V → Prop)
    (ir : ∀ i ∈ U, ¬ R i i)
    (cmp : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → R i j ∨ R j i)
    (tr : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, R i j → R j k → R i k) :
    ∃ f : V → ℕ, U.image f = range U.card ∧
      ∀ i ∈ U, ∀ j ∈ U, f i < f j → R i j := by
  classical
  let pred := fun i => U.filter fun j => R j i
  let f := fun i => (pred i).card
  have lt (i) (hi : i ∈ U) (j) (hj : j ∈ U) (e : R i j) : f i < f j := by
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro k hk
      obtain ⟨ku,ki⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨ku,tr k ku i hi j hj ki e⟩
    · intro back
      have ii : i ∈ pred i := back (mem_filter.mpr ⟨hi,e⟩)
      exact ir i hi (mem_filter.mp ii).2
  have inj : Set.InjOn f (↑U : Set V) := by
    intro i hi j hj eq
    by_contra ne
    rcases cmp i hi j hj ne with e|e
    · exact (lt i hi j hj e).ne eq
    · exact (lt j hj i hi e).ne eq.symm
  refine ⟨f,eq_of_subset_of_card_le ?_ ?_,?_⟩
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    apply mem_range.mpr
    apply card_lt_card
    refine ⟨filter_subset _ _,?_⟩
    intro back
    exact ir i hi (mem_filter.mp (back hi)).2
  · rw [card_range,card_image_iff.mpr inj]
  · intro i hi j hj l
    have ne : i ≠ j := fun h => l.ne (congrArg f h)
    exact (cmp i hi j hj ne).resolve_right fun e => (not_lt.mpr l.le) (lt j hj i hi e)

lemma through_source {V : Type} {S : V → V → ℤ} (hs : Cr.Skew S)
    {U : Finset V} (hc : Cr.Clean S U) {a : V} (ha : a ∈ U)
    (s : V → ℤ) (sa : s a = 1) (row : ∀ i, a ≠ i → S a i = s i)
    (sign : ∀ i, s i = 1 ∨ s i = -1) :
    ∃ f : V → ℕ, U.image f = range U.card ∧
      ∀ i ∈ U, ∀ j ∈ U, f i < f j → S i j = s i * s j := by
  let R := fun i j => S i j = s i * s j
  have anti (i j) (ij : R i j) (ji : R j i) : False := by
    have e := hs.skew i j
    unfold R at ij ji
    rw [ij,ji,mul_comm (s j) (s i)] at e
    rcases sign i with x|x <;> rcases sign j with y|y <;> norm_num [x,y] at e
  have ne (i j) (ij : R i j) : i ≠ j := by
    intro eq
    subst j
    exact anti i i ij ij
  have cmp (i j) (ij : i ≠ j) : R i j ∨ R j i := by
    unfold R
    rw [hs.skew j i]
    rcases hs.unit i j ij with e|e <;> rcases sign i with x|x <;>
      rcases sign j with y|y <;> norm_num [e,x,y]
  have away (i j) (ij : R i j) : a ≠ j := by
    intro eq
    subst j
    apply anti i a ij
    unfold R
    rw [sa,one_mul]
    exact row i (ne i a ij).symm
  have mag (i) : |s i| = 1 := by
    rcases sign i with e|e <;> simp [e]
  refine ranks U R (fun i _ h => anti i i h h) (fun i _ j _ => cmp i j) ?_
  intro i hi j hj k hk ij jk
  have ik : i ≠ k := by
    intro eq
    subst k
    exact anti i j ij jk
  rcases cmp i k ik with h|ki
  · exact h
  have ai := away k i ki
  have aj := away i j ij
  have ak := away j k jk
  have bound := hc a ha i hi j hj k hk ai aj ak (ne i j ij) ik (ne j k jk)
  have value : Cr.pf S a i j k = 3 * s i * s j * s k := by
    unfold R at ij jk ki
    rw [Cr.pf,row i ai,row j aj,row k ak,hs.skew i k,ij,jk,ki]
    ring
  rw [value,abs_mul,abs_mul,abs_mul,mag i,mag j,mag k] at bound
  norm_num at bound

end CrLine

open Finset in
theorem carousel_clean_line {V : Type} [DecidableEq V] {S : V → V → ℤ}
    (hs : Cr.Skew S) {U : Finset V} (hc : Cr.Clean S U) : Cr.Line S U := by
  rcases U.eq_empty_or_nonempty with empty|⟨a,ha⟩
  · subst U
    exact ⟨fun _ => 0,fun _ => 1,by simp,by simp,by simp⟩
  let s := fun i => if i = a then (1:ℤ) else S a i
  have sa : s a = 1 := if_pos rfl
  have row (i) (h : a ≠ i) : S a i = s i := (if_neg h.symm).symm
  have sign (i) : s i = 1 ∨ s i = -1 := by
    by_cases e : i = a
    · exact .inl (by rw [e,sa])
    rw [← row i (Ne.symm e)]
    exact hs.unit a i (Ne.symm e)
  obtain ⟨f,rangef,edges⟩ := CrLine.through_source hs hc ha s sa row sign
  exact ⟨f,s,rangef,fun i _ => sign i,edges⟩

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X Y U : Finset V} {a b c e u v z : V} {m : ℕ}

omit [DecidableEq V] in
theorem mem_pool : u ∈ pool S X ↔ -1 ≤ d S X u ∧ d S X u ≤ 1 := by
  simp only [pool,mem_filter,mem_univ,true_and]
  have := heav_spec (d S X u)
  omega

omit [DecidableEq V] in
theorem Reg.sub (hr : Reg S X) : X ⊆ pool S X := by
  intro x hx
  rw [mem_pool,hr x hx]
  decide

theorem Law.root (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hu : u ∈ pool S X) (hx : u ∉ X) : ∃ a, Dup S X a u := by
  have hm := h.big
  have nz := hr.nonzero h.s (card_pos.mp (by omega)) hx
  have := mem_pool.mp hu
  exact h.light hc hr hx (by omega)

theorem Law.align_pos (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hu : Dup S X a u) (hv : Dup S X b v) (hab : a ≠ b) (hua : S a u = 1)
    (hvb : S b v = 1) (hp : S a b = -1) : S u v = -1 := by
  have uv : u ≠ v := by
    intro t
    subst v
    exact hab (hu.unique hv h.s hr)
  have := h.no_gain hc hr hu hua v ((hv.delta h.s hr).trans hvb)
  rw [d_change S hu.1 hu.2.1,hv.delta h.s hr,hvb,hv.2.2 a hu.1 hab,hp] at this
  rcases h.s.unit u v uv with t|t <;> omega

theorem Law.align (h : Law S m) (hc : X.card = m) (hr : Reg S X) (hu : Dup S X a u)
    (hv : Dup S X b v) (hab : a ≠ b) (he : S a u = S b v) : S u v = S a b := by
  have step {S : V → V → ℤ} (h : Law S m) (hr : Reg S X) (hu : Dup S X a u)
      (hv : Dup S X b v) (pa : S a u = 1) (pb : S b v = 1) : S u v = S a b := by
    rcases h.s.unit a b hab with t|t
    · have t' : S b a = -1 := by rw [h.s.skew b a,t]
      rw [h.s.skew u v,h.align_pos hc hr hv hu hab.symm pb pa t',t]; decide
    exact (h.align_pos hc hr hu hv hab pa pb t).trans t.symm
  rcases h.s.unit a u (ne_of_mem_of_not_mem hu.1 hu.2.1) with t|t
  · exact step h hr hu hv t (he.symm.trans t)
  have := step h.opp hr.opp hu.opp hv.opp (by change - S a u = _; omega)
    (by change - S b v = _; omega)
  change -S u v = -S a b at this
  exact neg_inj.mp this

def Slot (S : V → V → ℤ) (X : Finset V) (a u : V) : Prop := u = a ∨ Dup S X a u

omit [Fintype V] in
theorem Slot.change (hx : Slot S X a v) (hu : Dup S X a u) (hvu : v ≠ u) :
    Dup S (changeAt X a u) u v := by
  rcases hx with rfl | hv
  · exact hu.rev
  refine ⟨hu.rev.1, by simp [changeAt,hvu,hv.2.1], ?_⟩
  intro b hb hbu
  obtain ⟨ba,bx⟩ := mem_erase.mp ((mem_insert.mp hb).resolve_left hbu)
  rw [hu.2.2 b bx ba,hv.2.2 b bx ba]

theorem Law.trans (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hv : Slot S X a v) (hu : Slot S X a u) (hz : Slot S X a z)
    (vu : S v u = 1) (uz : S u z = 1) : S v z = 1 := by
  rcases hu with rfl|hu
  · exact h.order hc hr (Or.resolve_left hz (h.s.ne uz).symm)
      (Or.resolve_left hv (h.s.ne vu)) uz vu
  exact h.order ((card_change hu.1 hu.2.1).trans hc) (hu.reg h.s hr)
    (hz.change hu (h.s.ne uz).symm) (hv.change hu (h.s.ne vu)) uz vu

theorem Law.slot_rule (h : Law S m) (hc : X.card = m) (hr : Reg S X)
    (hv : Slot S X a v) (hu : Slot S X a u) (hz : Slot S X a z)
    (vu : v ≠ u) (_vz : v ≠ z) (_uz : u ≠ z) (t : S v u = S u z) : S v z = S v u := by
  rcases h.s.unit v u vu with e|e
  · exact (h.trans hc hr hv hu hz e (t.symm.trans e)).trans e.symm
  have f := h.trans hc hr hz hu hv (by rw [h.s.skew z u,← t,e]; decide)
    (by rw [h.s.skew u v,e]; decide)
  rw [h.s.skew v z,f,e]

def On (S : V → V → ℤ) (m : ℕ) (U X : Finset V) : Prop :=
  X.card = m ∧ Reg S X ∧ pool S X = U

omit [DecidableEq V] in
theorem On.sub (h : On S m U X) : X ⊆ U := h.2.2 ▸ h.2.1.sub

theorem On.change (hx : On S m U X) (h : Law S m) (hu : Dup S X a u) :
    On S m U (changeAt X a u) :=
  ⟨(card_change hu.1 hu.2.1).trans hx.1, hu.reg h.s hx.2.1,
    (h.same hx.1 hx.2.1 hu).trans hx.2.2⟩

theorem On.root (hx : On S m U X) (h : Law S m) (hu : u ∈ U) (ht : u ∉ X) :
    ∃ a, Dup S X a u :=
  h.root hx.1 hx.2.1 (by rw [hx.2.2]; exact hu) ht

theorem Law.hit (h : Law S m) (hx : On S m U X) (hu : u ∈ U) :
    ∃ Y, On S m U Y ∧ u ∈ Y := by
  by_cases t : u ∈ X
  · exact ⟨X,hx,t⟩
  obtain ⟨_,dup⟩ := hx.root h hu t
  exact ⟨_,hx.change h dup,dup.rev.1⟩

theorem Law.cover (h : Law S m) (hx : On S m U X) {Q : Finset V} (hq : Q ⊆ U) :
    ∃ Y, On S m U Y ∧ ∀ z ∈ Q, z ∉ Y → ∃ a ∈ Q, Dup S Y a z := by
  classical
  let F := univ.filter (On S m U)
  have hf (Y : Finset V) : Y ∈ F ↔ On S m U Y := by simp [F]
  obtain ⟨Y,hy,hi⟩ := exists_max_image F (fun Y => (Q ∩ Y).card) ⟨X,(hf X).mpr hx⟩
  have yy := (hf Y).mp hy
  refine ⟨Y,yy,?_⟩
  intro z hz zo
  obtain ⟨a,hu⟩ := yy.root h (hq hz) zo
  refine ⟨a,?_,hu⟩
  by_contra ao
  have lt : Q ∩ Y ⊂ Q ∩ changeAt Y a z := by
    refine ⟨?_,fun e => zo (mem_inter.mp (e (mem_inter.mpr ⟨hz,hu.rev.1⟩))).2⟩
    intro i hi
    obtain ⟨q,y⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨q,mem_insert_of_mem (mem_erase.mpr ⟨ne_of_mem_of_not_mem q ao,y⟩)⟩
  exact (card_lt_card lt).not_ge (hi _ ((hf _).mpr (yy.change h hu)))

end Cr

namespace Cr
open Finset
variable {V : Type} {S : V → V → ℤ}
  {X Y U : Finset V} {a b c e u v z : V} {m : ℕ}

structure Bad (S : V → V → ℤ) (a b c e : V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ae : a ≠ e
  bc : b ≠ c
  be : b ≠ e
  ce : c ≠ e
  fail : |pf S a b c e| ≠ 1

theorem Bad.one (q : Bad S a b c e) (hs : Skew S) : Bad S b a c e := by
  refine ⟨q.ab.symm,q.bc,q.be,q.ac,q.ae,q.ce,?_⟩
  have h : pf S b a c e = - pf S a b c e := by unfold pf; rw [hs.skew b a]; ring
  rw [h,abs_neg]
  exact q.fail

theorem Bad.two (q : Bad S a b c e) (hs : Skew S) : Bad S a c b e := by
  refine ⟨q.ac,q.ab,q.ae,q.bc.symm,q.ce,q.be,?_⟩
  have h : pf S a c b e = - pf S a b c e := by unfold pf; rw [hs.skew c b]; ring
  rw [h,abs_neg]
  exact q.fail

theorem Bad.three (q : Bad S a b c e) (hs : Skew S) : Bad S a b e c := by
  refine ⟨q.ab,q.ae,q.ac,q.be,q.bc,q.ce.symm,?_⟩
  have h : pf S a b e c = - pf S a b c e := by unfold pf; rw [hs.skew e c]; ring
  rw [h,abs_neg]
  exact q.fail

theorem Skew.abs (hs : Skew S) (hab : a ≠ b) : |S a b| = 1 := by
  rcases hs.unit a b hab with t|t <;> rw [t] <;> decide

theorem Bad.diff (q : Bad S a b c e) (hs : Skew S) :
    S a c ≠ S b c ∨ S a e ≠ S b e := by
  by_contra! hf
  apply q.fail
  have eq : pf S a b c e = S a b * S c e := by unfold pf; rw [hf.1,hf.2]; ring
  rw [eq,abs_mul,hs.abs q.ab,hs.abs q.ce,one_mul]

variable [DecidableEq V]

def four (a b c e : V) : Finset V := {a,b,c,e}

theorem Bad.front (q : Bad S a b c e) (hs : Skew S) (hu : u ∈ four a b c e) :
    ∃ r s t, Bad S u r s t ∧ four u r s t = four a b c e := by
  simp only [four,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,q,rfl⟩
  · exact ⟨_,_,_,q.one hs,by ext; simp only [four,mem_insert,mem_singleton]; tauto⟩
  · exact ⟨_,_,_,(q.two hs).one hs,by ext; simp only [four,mem_insert,mem_singleton]; tauto⟩
  exact ⟨_,_,_,((q.three hs).two hs).one hs,by ext; simp only [four,mem_insert,mem_singleton]; tauto⟩

theorem Bad.pair (q : Bad S a b c e) (hs : Skew S) (hu : u ∈ four a b c e)
    (hv : v ∈ four a b c e) (huv : u ≠ v) :
    ∃ r s, Bad S u v r s ∧ four u v r s = four a b c e := by
  obtain ⟨i,j,k,q',he⟩ := q.front hs hu
  rw [← he] at hv ⊢
  simp only [four,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · contradiction
  · exact ⟨_,_,q',rfl⟩
  · exact ⟨_,_,q'.two hs,by ext; simp only [four,mem_insert,mem_singleton]; tauto⟩
  exact ⟨_,_,(q'.three hs).two hs,by ext; simp only [four,mem_insert,mem_singleton]; tauto⟩

variable [Fintype V]

theorem Law.one_root (h : Law S m) (hc : X.card = m) (hr : Reg S X)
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

theorem Law.two_roots (h : Law S m) (hc : X.card = m) (hr : Reg S X)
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

theorem Law.two_out (h : Law S m) (hc : X.card = m) (hr : Reg S X)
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

theorem Law.clean (h : Law S m) (cl : ∀ X : Finset V, X.card = m → Reg S X → Clean S X)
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
    exact t (cl _ hy.1 hy.2.1 _ (hsub (by simp [four] : a ∈ four a b c e))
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

end Cr

theorem carousel_pool_line {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
    {m : ℕ} (h : Cr.Law S m) (cl : ∀ X : Finset V, X.card = m → Cr.Reg S X → Cr.Clean S X)
    {X : Finset V} (hc : X.card = m) (hr : Cr.Reg S X) : Cr.Line S (Cr.pool S X) := by
  exact carousel_clean_line h.s (h.clean cl (X := X) ⟨hc,hr,rfl⟩)
