import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourNestedReservations
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity

/-!
# ef1_four_compatible_majorities

Topic: fair_division   Node: fd83e3167554

Provenance: helper lemma. Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Compatibility for two different majority votes. Three voters have a strict majority once some two agree.

Use a strict ranking of slots for each observer extending its bundle values, with a score depending only on the slot and its bundle. Suppose no complete assignment admits an injection of the three observers into four slots satisfying EF1 against every slot. On a board missing three items, place either of two distinct pending items in its prescribed slot. If the respective majority favorites a,b differ, a majority favorite after making both placements must be a or b.
-/

namespace EfSeats

abbrev Col := Fin 4

def Many (P : Fin 3 → Prop) := ∃ i j, i ≠ j ∧ P i ∧ P j

variable {P Q : Fin 3 → Prop}

lemma Many.mono (h : Many P) (f : ∀ i, P i → Q i) : Many Q := by
  obtain ⟨i,j,ne,hi,hj⟩ := h
  exact ⟨i,j,ne,f i hi,f j hj⟩

lemma Many.avoid (h : Many P) (i : Fin 3) : ∃ j, j ≠ i ∧ P j := by
  obtain ⟨j,k,n,hj,hk⟩ := h
  by_cases e : j = i
  · subst j
    exact ⟨k,n.symm,hk⟩
  exact ⟨j,e,hj⟩

lemma three {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k :=
  (show ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z → ∀ w, w = x ∨ w = y ∨ w = z
    by decide +kernel) i j k ij ik jk l

lemma Many.meet (p : Many P) (q : Many Q) : ∃ i, P i ∧ Q i := by
  obtain ⟨i,j,ij,hi,hj⟩ := p
  obtain ⟨k,l,kl,hk,hl⟩ := q
  by_cases ik : i = k
  · subst k
    exact ⟨i,hi,hk⟩
  by_cases jk : j = k
  · subst k
    exact ⟨j,hj,hk⟩
  rcases three ij ik jk l with e|e|e
  · subst l
    exact ⟨i,hi,hl⟩
  · subst l
    exact ⟨j,hj,hl⟩
  exact (kl e.symm).elim

lemma seat {ok : Fin 3 → Col → Prop} {i j k : Fin 3} {a b c : Col}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b)
    (hi : ok i a) (hj : ok j b) (hk : ok k c) :
    ∃ s : Fin 3 → Col, Function.Injective s ∧ ∀ x, ok x (s x) := by
  let s (x : Fin 3) := if x = i then a else if x = j then b else c
  have si : s i = a := if_pos rfl
  have sj : s j = b := by simp [s,ij.symm]
  have sk : s k = c := by simp [s,ik.symm,jk.symm]
  refine ⟨s,?_,?_⟩
  · intro x y
    rcases three ij ik jk x with rfl|rfl|rfl <;>
      rcases three ij ik jk y with rfl|rfl|rfl <;>
      simp [si,sj,sk,ab,ab.symm,ca,ca.symm,cb,cb.symm]
  intro x
  rcases three ij ik jk x with rfl|rfl|rfl
  · rwa [si]
  · rwa [sj]
  · rwa [sk]

lemma squeeze (ok : Fin 3 → Col → Prop) (alive : ∀ i, ∃ t, ok i t)
    (fail : ¬ ∃ s : Fin 3 → Col, Function.Injective s ∧ ∀ i, ok i (s i))
    {a b : Col} (d : a ≠ b) (ha : Many (fun i => ok i a)) (hb : Many (fun i => ok i b))
    (i : Fin 3) (c : Col) (hc : ok i c) : c = a ∨ c = b := by
  by_contra outside
  obtain ⟨ca,cb⟩ := not_or.mp outside
  obtain ⟨j,ji,ja⟩ := ha.avoid i
  obtain ⟨k,ki,kb⟩ := hb.avoid i
  by_cases jk : j = k
  · subst k
    obtain ⟨l,li,lj⟩ := (show ∀ x y : Fin 3, ∃ z, z ≠ x ∧ z ≠ y by decide +kernel) i j
    obtain ⟨t,lt⟩ := alive l
    by_cases ta : t = a
    · subst t
      exact fail (seat lj li ji d ca cb lt kb hc)
    by_cases tb : t = b
    · subst t
      exact fail (seat lj.symm ji li d ca cb ja lt hc)
    obtain ⟨x,xj,xa⟩ := ha.avoid j
    by_cases xl : x = l
    · subst x
      exact fail (seat lj li ji d ca cb xa kb hc)
    exact fail (seat xj xl lj.symm d ta tb xa kb lt)
  exact fail (seat jk ji ki d ca cb ja kb hc)

end EfSeats

namespace EfPoll
open EfWalk EfBox Finset
open EfSeats (Many)
set_option maxHeartbeats 1100000
variable {m : ℕ} {α : Type} [LinearOrder α]

def Accept (v : Values m) (p : Board m) (i : Fin 3) (a : Col) : Prop :=
  ∀ b, v i (bag p b) ≤ v i (bag p a) ∨
    ∃ g ∈ bag p a ∪ bag p b, v i ((bag p b).erase g) ≤ v i ((bag p a).erase g)

def Lost (v : Values m) : Prop :=
  ∀ p : Board m, Complete p →
    ¬ ∃ s : Fin 3 → Col, Function.Injective s ∧ ∀ i, Accept v p i (s i)

structure Rule (m : ℕ) (α : Type) [LinearOrder α] where
  v : Values m
  rate : Board m → Fin 3 → Col → α
  inj : ∀ p i, Function.Injective (rate p i)
  localize : ∀ {p q i s}, bag p s = bag q s → rate p i s = rate q i s
  weak : ∀ {p i s t}, rate p i s ≤ rate p i t → v i (bag p s) ≤ v i (bag p t)
  lost : Lost v

def Top (e : Rule m α) (p : Board m) (i : Fin 3) (a : Col) :=
  ∀ b, e.rate p i b ≤ e.rate p i a

def Win (e : Rule m α) (p : Board m) (a : Col) := Many (fun i => Top e p i a)

def Pop (v : Values m) (p : Board m) (a : Col) := Many (fun i => Accept v p i a)

def put (p : Board m) (g : Fin m) (a : Col) : Board m :=
  fun x => if x = g then some a else p x

variable {e : Rule m α} {p q : Board m} {i : Fin 3} {a b c : Col} {g h : Fin m}

lemma put_here : put p g a g = some a := by simp [put]

lemma put_there (ne : h ≠ g) : put p g a h = p h := if_neg ne

lemma swap (p : Board m) (ne : g ≠ h) (a b : Col) :
    put (put p g a) h b = put (put p h b) g a := by
  funext x
  by_cases hx : x = h
  · subst x
    simp [put,ne.symm]
  simp [put,hx]

lemma put_bag (hg : p g = none) (d : b ≠ a) : bag (put p g a) b = bag p b := by
  ext x
  by_cases hx : x = g
  · subst x
    simp [mem_bag,put_here,hg,d.symm]
  simp [mem_bag,put_there hx]

lemma put_rate (e : Rule m α) (i : Fin 3) (hg : p g = none) (d : b ≠ a) :
    e.rate (put p g a) i b = e.rate p i b := e.localize (put_bag hg d)

lemma put_erase (hg : p g = none) (a b : Col) :
    (bag (put p g a) b).erase g = bag p b := by
  ext x
  by_cases hx : x = g
  · subst x
    simp [mem_bag,hg]
  simp [mem_bag,put_there hx,hx]

lemma put_pending (p : Board m) (g : Fin m) (a : Col) :
    pending (put p g a) = (pending p).erase g := by
  ext x
  by_cases hx : x = g
  · subst x
    simp [mem_pending,put_here]
  simp [mem_pending,put_there hx,hx]

lemma put_size (hg : p g = none) (a : Col) :
    (pending (put p g a)).card = (pending p).card - 1 := by
  rw [put_pending,card_erase_of_mem (mem_pending.mpr hg)]

lemma complete (h : (pending p).card = 0) : Complete p := by
  intro g
  cases hg : p g with
  | some a => exact ⟨a,rfl⟩
  | none =>
    have bad := mem_pending.mpr hg
    rw [card_eq_zero.mp h] at bad
    exact (notMem_empty _ bad).elim

lemma top_exists (e : Rule m α) (p : Board m) (i : Fin 3) : ∃ a, Top e p i a := by
  obtain ⟨a,_,h⟩ := exists_max_image univ (e.rate p i) univ_nonempty
  exact ⟨a,fun b => h b (mem_univ _)⟩

lemma Top.lt (t : Top e p i a) (ne : b ≠ a) : e.rate p i b < e.rate p i a :=
  lt_of_le_of_ne (t b) (fun h => ne (e.inj p i h))

lemma Top.unique (t : Top e p i a) (u : Top e p i b) : a = b :=
  e.inj p i (le_antisymm (u _) (t _))

lemma Win.unique (t : Win e p a) (u : Win e p b) : a = b := by
  obtain ⟨_,h,k⟩ := Many.meet t u
  exact h.unique k

lemma Top.accept (t : Top e p i a) : Accept e.v p i a :=
  fun b => .inl (e.weak (t b))

lemma Win.pop (w : Win e p a) : Pop e.v p a :=
  Many.mono w fun _ h => h.accept

lemma approve (hg : p g = none) (d : Col) (v : Values m) (i : Fin 3) (a b : Col)
    (h : v i (bag p b) ≤ v i (bag p a)) :
    v i (bag (put p g d) b) ≤ v i (bag (put p g d) a) ∨
    ∃ x ∈ bag (put p g d) a ∪ bag (put p g d) b,
      v i ((bag (put p g d) b).erase x) ≤ v i ((bag (put p g d) a).erase x) := by
  by_cases hit : a = d ∨ b = d
  · right
    refine ⟨g,mem_union.mpr ?_,?_⟩
    · simp only [mem_bag,put_here,Option.some.injEq]
      exact hit.imp Eq.symm Eq.symm
    rwa [put_erase hg,put_erase hg]
  left
  obtain ⟨ha,hb⟩ := not_or.mp hit
  rwa [put_bag hg ha,put_bag hg hb]

lemma Top.one (t : Top e p i a) (hg : p g = none) (d : Col) :
    Accept e.v (put p g d) i a := fun b => approve hg d _ _ _ _ (e.weak (t b))

lemma Win.one (w : Win e p a) (hg : p g = none) (d : Col) :
    Pop e.v (put p g d) a := Many.mono w fun _ t => t.one hg d

lemma away (hg : p g = none) (d : h ≠ g) (a : Col) (hh : p h = none) :
    put p g a h = none := (put_there d).trans hh

lemma weak_two {v : Values m} (t : ∀ s, v i (bag p s) ≤ v i (bag p a))
    (hg : p g = none) (hh : p h = none) (d : g ≠ h)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Accept v (put (put p g b) h c) i a := by
  intro s
  by_cases sb : s = b
  · rw [swap p d]
    apply approve (away hh d c hg)
    rw [put_bag hh ac,put_bag hh (show s ≠ c by rw [sb]; exact bc)]
    exact t s
  apply approve (away hg d.symm b hh)
  rw [put_bag hg ab,put_bag hg sb]
  exact t s

lemma Top.two (t : Top e p i a) (hg : p g = none) (hh : p h = none) (d : g ≠ h)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Accept e.v (put (put p g b) h c) i a :=
  weak_two (fun s => e.weak (t s)) hg hh d ab ac bc

lemma Win.two (w : Win e p a) (hg : p g = none) (hh : p h = none) (d : g ≠ h)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Pop e.v (put (put p g b) h c) a :=
  Many.mono w fun _ t => t.two hg hh d ab ac bc

lemma block {v : Values m} (lost : Lost v) (cp : Complete p) (ab : a ≠ b)
    (wa : Pop v p a) (wb : Pop v p b) (t : Accept v p i c) : c = a ∨ c = b := by
  have alive (i : Fin 3) : ∃ a, Accept v p i a := by
    obtain ⟨s,_,hs⟩ := exists_max_image univ (fun a => v i (bag p a)) univ_nonempty
    exact ⟨s,fun b => .inl (hs b (mem_univ _))⟩
  exact EfSeats.squeeze _ alive (lost p cp) ab wa wb i c t

lemma two_only {v : Values m} (lost : Lost v) (cp : Complete p) (ab : a ≠ b)
    (wa : Pop v p a) (wb : Pop v p b) (wc : Pop v p c) : c = a ∨ c = b := by
  obtain ⟨_,_,_,t,_⟩ := wc
  exact block lost cp ab wa wb t

lemma Win.fixed (ha : Win e p a) (hb : Win e q b)
    (ea : bag p a = bag q a) (eb : bag p b = bag q b) : a = b := by
  obtain ⟨i,x,y⟩ := Many.meet ha hb
  exact e.inj p i (le_antisymm (by rw [e.localize ea,e.localize eb]; exact y a) (x b))

lemma Win.step (w : Win e p a) (w' : Win e (put p g c) b) (hg : p g = none)
    (ac : a ≠ c) : b = a ∨ b = c := by
  by_cases bc : b = c
  · exact .inr bc
  exact .inl (w'.fixed w (put_bag hg bc) (put_bag hg ac))

lemma Win.dest (w : Win e p a) (w' : Win e (put p g c) b) (hg : p g = none)
    (ab : a ≠ b) : c = a ∨ c = b := by
  by_cases ac : a = c
  · exact .inl ac.symm
  exact .inr ((w.step w' hg ac).resolve_left ab.symm).symm

lemma inject_if_none (no : ¬ ∃ a, Win e p a) (f : Fin 3 → Col)
    (hf : ∀ i, Top e p i (f i)) : Function.Injective f := by
  intro i j h
  by_contra ne
  exact no ⟨_,i,j,ne,hf i,h.symm ▸ hf j⟩

lemma win_zero (e : Rule m α) (hp : Complete p) : ∃ a, Win e p a := by
  by_contra no
  choose f hf using top_exists e p
  exact e.lost p hp ⟨f,inject_if_none no f hf,fun i => (hf i).accept⟩

lemma win_one (e : Rule m α) (hp : (pending p).card = 1) : ∃ a, Win e p a := by
  by_contra no
  choose f hf using top_exists e p
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (pending p).card by omega)
  have g := mem_pending.mp hx
  exact e.lost (put p x 0) (complete (by rw [put_size g,hp])) ⟨f,inject_if_none no f hf,
    fun i => (hf i).one g 0⟩

lemma unused (f : Fin 3 → Col) : ∃ d, ∀ i, f i ≠ d := by
  have h : ¬Function.Surjective f := by
    intro hh
    have := Fintype.card_le_of_surjective f hh
    simp [EfBox.Col] at this
  simpa only [Function.Surjective,not_forall,not_exists] using h

lemma win_two (e : Rule m α) (hp : (pending p).card = 2) : ∃ a, Win e p a := by
  by_contra no
  choose f hf using top_exists e p
  have inj := inject_if_none no f hf
  obtain ⟨d,hd⟩ := unused f
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (pending p).card by omega)
  have gx := mem_pending.mp hx
  let r := put p x d
  have hr : (pending r).card = 1 := by simp [r,put_size gx,hp]
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (pending r).card by omega)
  rw [show r = put p x d from rfl,put_pending,mem_erase] at hy
  have gy := mem_pending.mp hy.2
  have cp (b : Col) : Complete (put r y b) :=
    complete (by simp [r,put_size (away gx hy.1 d gy),put_size gx,hp])
  let F := put r y (f 0)
  have h1 : Accept e.v F 1 (f 1) :=
    (hf 1).two gx gy hy.1.symm (hd 1) (inj.ne (by decide)) (hd 0).symm
  have h2 : Accept e.v F 2 (f 2) :=
    (hf 2).two gx gy hy.1.symm (hd 2) (inj.ne (by decide)) (hd 0).symm
  have a0 : Accept e.v F 0 (f 0) ∨ Accept e.v F 0 d := by
    by_cases hv : e.v 0 (bag F d) ≤ e.v 0 (bag p (f 0))
    · left
      intro s
      by_cases sd : s = d
      · subst s
        right
        refine ⟨y,mem_union_left _ (mem_bag.mpr put_here),?_⟩
        have hy' := away gx hy.1 d gy
        change e.v 0 ((bag (put (put p x d) y (f 0)) d).erase y) ≤ _
        rw [put_erase hy',put_erase hy',put_bag gx (hd 0)]
        simpa [F,r,put_bag hy' (hd 0).symm] using hv
      apply approve (away gx hy.1 d gy)
      rw [put_bag gx sd,put_bag gx (hd 0)]
      exact e.weak (hf 0 s)
    right
    intro s
    by_cases sd : s = d
    · subst s; exact .inl le_rfl
    apply approve (away gx hy.1 d gy)
    rw [put_bag gx sd]
    have h : e.v 0 (bag p (f 0)) ≤ e.v 0 (bag (put p x d) d) := by
      simpa [F,r,put_bag (away gx hy.1 d gy) (hd 0).symm] using le_of_not_ge hv
    exact (e.weak (hf 0 s)).trans h
  rcases a0 with a0|a0
  · exact e.lost F (cp _) (EfSeats.seat (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2)
      (by decide) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) a0 h1 h2)
  exact e.lost F (cp _) (EfSeats.seat (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2)
    (by decide) (hd 1).symm (hd 2) (inj.ne (by decide)) a0 h1 h2)

end EfPoll

namespace EfPoll
open EfWalk EfBox Finset
open EfSeats (Many)
set_option maxHeartbeats 1500000
variable {m : ℕ} {α : Type} [LinearOrder α]

structure Trio (p : Board m) (x y z : Fin m) : Prop where
  hp : (pending p).card = 3
  hx : p x = none
  hy : p y = none
  hz : p z = none
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

variable {e : Rule m α} {p : Board m} {x y z : Fin m} {s t a b c d : Col}

lemma Trio.yxz (r : Trio p x y z) : Trio p y x z :=
  ⟨r.hp,r.hy,r.hx,r.hz,r.xy.symm,r.yz,r.xz⟩

lemma Trio.xzy (r : Trio p x y z) : Trio p x z y :=
  ⟨r.hp,r.hx,r.hz,r.hy,r.xz,r.xy,r.yz.symm⟩

lemma Trio.zyx (r : Trio p x y z) : Trio p z y x := r.yxz.xzy.yxz

lemma Trio.ymiss (r : Trio p x y z) (s : Col) : put p x s y = none :=
  away r.hx r.xy.symm s r.hy

lemma Trio.zmiss (r : Trio p x y z) (s t : Col) : put (put p x s) y t z = none :=
  away (r.ymiss s) r.yz.symm t (r.xzy.ymiss s)

lemma Trio.q (r : Trio p x y z) (e : Rule m α) (s : Col) :
    ∃ a, Win e (put p x s) a := win_two e (by rw [put_size r.hx,r.hp])

lemma Trio.pair (r : Trio p x y z) (e : Rule m α) (s t : Col) :
    ∃ a, Win e (put (put p x s) y t) a :=
  win_one e (by rw [put_size (r.ymiss _),put_size r.hx,r.hp])

lemma Trio.done (r : Trio p x y z) (s t u : Col) :
    Complete (put (put (put p x s) y t) z u) :=
  complete (by rw [put_size (r.zmiss _ _),put_size (r.ymiss _),put_size r.hx,r.hp])

lemma fourth (a b c : Col) : ∃ d : Col, a ≠ d ∧ b ≠ d ∧ c ≠ d :=
  (show ∀ a b c : Col, ∃ d : Col, a ≠ d ∧ b ≠ d ∧ c ≠ d by decide +kernel) a b c

lemma exhaust {u : Col} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : u = a ∨ u = b ∨ u = c ∨ u = d :=
  (show ∀ a b c d u : Col, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    u = a ∨ u = b ∨ u = c ∨ u = d by decide +kernel) a b c d u ab ac ad bc bd cd

/-- If the placements of two items change two distinct majorities
to a third, one cannot be a promotion while the other is a demotion. -/
lemma mixed (r : Trio p x y z) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u : Win e (put p x c) a) (v : Win e (put p y a) b)
    (w : Win e (put (put p x c) y a) c) : False := by
  obtain ⟨d,ad,bd,cd⟩ := fourth a b c
  obtain ⟨l,wl⟩ := r.xzy.pair e c d
  have bl : Pop e.v (put (put (put p x c) y a) z d) b := by
    rw [swap p r.xy]
    exact v.two (r.yxz.ymiss _) (r.yxz.xzy.ymiss _) r.xz bc bd cd
  have cl := w.one (r.zmiss _ _) d
  have ll : Pop e.v (put (put (put p x c) y a) z d) l := by
    rw [swap _ r.yz]
    exact wl.one (r.xzy.zmiss _ _) a
  have h := two_only e.lost (r.done c a d) bc bl cl ll
  rcases u.step wl (r.xzy.ymiss _) ad with h'|h' <;>
    subst l <;> first | exact (ac (h.resolve_left ab)).elim | exact (cd.symm (h.resolve_left bd.symm)).elim

structure Cross (e : Rule m α) (p : Board m) (x y : Fin m) (a b c : Col) : Prop where
  u : Win e (put p x b) a
  v : Win e (put p y a) b
  w : Win e (put (put p x b) y a) c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

variable {r : Trio p x y z}

lemma Cross.rev (h : Cross e p x y a b c) (xy : x ≠ y) : Cross e p y x b a c := by
  refine ⟨h.v,h.u,?_,h.ab.symm,h.bc,h.ac⟩
  rw [swap p xy.symm]
  exact h.w

/-- Putting the last item on either remaining slot must promote it.
The argument treats the two slots in turn. -/
lemma Cross.lastD (h : Cross e p x y a b c) (r : Trio p x y z)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) : Win e (put p z d) d := by
  obtain ⟨i,hi⟩ := r.xzy.pair e b d
  obtain ⟨j,hj⟩ := r.yxz.xzy.pair e a d
  have pi : Pop e.v (put (put (put p x b) y a) z d) i := by
    rw [swap _ r.yz]
    exact hi.one (r.xzy.zmiss _ _) _
  have pj : Pop e.v (put (put (put p x b) y a) z d) j := by
    rw [swap p r.xy,swap _ r.xz]
    exact hj.one (r.yxz.xzy.zmiss _ _) _
  have pc := h.w.one (r.zmiss _ _) d
  have ii := h.u.step hi (r.xzy.ymiss _) ad
  have jj := h.v.step hj (r.yxz.xzy.ymiss _) bd
  have ic : i ≠ c := by rcases ii with e'|e' <;> subst i; exact h.ac; exact cd.symm
  have ji := (two_only e.lost (r.done b a d) ic pi pc pj).resolve_right
    (by rcases jj with e'|e' <;> subst j; exact h.bc; exact cd.symm)
  subst j
  have id : i = d := by
    rcases ii with f|f
    · subst i; exact jj.resolve_left h.ab
    exact f
  subst i
  obtain ⟨k,hk⟩ := r.zyx.q e d
  rw [swap p r.xz] at hi
  rw [swap p r.yz] at hj
  by_cases kb : k = b
  · subst k
    have l := hk.step hj (r.zyx.ymiss _) h.ab.symm
    exact (ad.symm (l.resolve_left bd.symm)).elim
  rw [← (hk.step hi (r.zyx.xzy.ymiss _) kb).resolve_right bd.symm] at hk
  exact hk

lemma Cross.forceC (h : Cross e p x y a b c) (r : Trio p x y z)
    (w : Win e (put (put p x b) z c) c) : Win e (put p z c) c := by
  obtain ⟨t,ht⟩ := r.zyx.q e c
  have tb : t ≠ b := by
    intro u
    subst t
    exact mixed r.zyx.xzy h.ab.symm h.bc h.ac ht h.u (by rw [swap p r.xz.symm]; exact w)
  rw [swap p r.xz] at w
  have ct := (ht.step w (r.zyx.xzy.ymiss _) tb).resolve_right h.bc.symm
  rw [← ct] at ht
  exact ht

lemma Cross.lastC (h : Cross e p x y a b c) (r : Trio p x y z) :
    Win e (put p z c) c := by
  obtain ⟨i,hi⟩ := r.xzy.pair e b c
  obtain ⟨j,hj⟩ := r.yxz.xzy.pair e a c
  rcases h.u.step hi (r.xzy.ymiss _) h.ac with u|u
  · subst i
    rcases h.v.step hj (r.yxz.xzy.ymiss _) h.bc with v|v
    · subst j
      have pa : Pop e.v (put (put (put p x b) y a) z c) a := by
        rw [swap _ r.yz]
        exact hi.one (r.xzy.zmiss _ _) _
      have pb : Pop e.v (put (put (put p x b) y a) z c) b := by
        rw [swap p r.xy,swap _ r.xz]
        exact hj.one (r.yxz.xzy.zmiss _ _) _
      have bad := two_only e.lost (r.done b a c) h.ab pa pb (h.w.one (r.zmiss _ _) c)
      exact (h.bc.symm (bad.resolve_left h.ac.symm)).elim
    subst j
    exact (h.rev r.xy).forceC r.yxz hj
  subst i
  exact h.forceC r hi

/-- The observer common to both majorities can keep the preferred
of the two modified slots when the other receives the third item. -/
lemma Cross.move (h : Cross e p x y a b c) (r : Trio p x y z)
    (i : Fin 3) (ua : Top e (put p x b) i a)
    (pref : e.v i (bag (put p x b) b) ≤ e.v i (bag (put p y a) a)) :
    Cross e p z y a b c := by
  let F := put (put (put p x b) y a) z b
  have aa : Accept e.v F i a := by
    intro k
    by_cases kb : k = b
    · subst k
      apply approve (r.zmiss _ _)
      rw [put_bag (r.ymiss b) h.ab.symm,swap p r.xy,put_bag (r.yxz.ymiss a) h.ab]
      exact pref
    unfold F
    rw [swap _ r.yz]
    apply approve (r.xzy.zmiss _ _)
    rw [put_bag (r.xzy.ymiss b) kb,put_bag (r.xzy.ymiss b) h.ab]
    exact e.weak (ua k)
  obtain ⟨k,hk⟩ := r.yxz.xzy.pair e a b
  have kb : k ≠ b := by
    intro hit
    subst k
    have pb : Pop e.v F b := by
      unfold F
      rw [swap p r.xy,swap _ r.xz]
      exact hk.one (r.yxz.xzy.zmiss _ _) b
    have bad := block e.lost (r.done b a b) h.bc pb (h.w.one (r.zmiss _ _) b) aa
    exact h.ac (bad.resolve_left h.ab)
  have kc : k = c := by
    have ww := h.w
    rw [swap p r.xy] at ww
    exact hk.fixed ww
      ((put_bag (r.yxz.xzy.ymiss _) kb).trans (put_bag (r.yxz.ymiss _) kb).symm)
      ((put_bag (r.yxz.xzy.ymiss _) h.bc.symm).trans (put_bag (r.yxz.ymiss _) h.bc.symm).symm)
  subst k
  rw [swap p r.yz] at hk
  obtain ⟨q,hq⟩ := r.zyx.q e b
  have qa : q = a := by
    by_contra qa
    have cq := (hq.step hk (r.zyx.ymiss _) qa).resolve_right h.ac.symm
    subst q
    exact h.ac (h.u.fixed hq
      ((put_bag r.hx h.ab).trans (put_bag r.hz h.ab).symm)
      ((put_bag r.hx h.bc.symm).trans (put_bag r.hz h.bc.symm).symm))
  subst q
  exact ⟨hq,h.v,hk,h.ab,h.ac,h.bc⟩

lemma Cross.impossibleAux (h : Cross e p x y a b c) (r : Trio p x y z)
    (k : Cross e p z y a b c) : False := by
  obtain ⟨d,ad,bd,cd⟩ := fourth a b c
  have qc := k.lastC r.zyx
  have qd := h.lastD r ad bd cd
  have pc := qc.two (r.ymiss _) (r.xzy.ymiss _) r.yz h.ac.symm cd ad
  have pb : Pop e.v (put (put (put p x c) y a) z d) b := by
    rw [swap p r.xy]
    exact h.v.two (r.yxz.ymiss _) (r.yxz.xzy.ymiss _) r.xz h.bc bd cd
  have pd : Pop e.v (put (put (put p x c) y a) z d) d := by
    rw [swap _ r.yz,swap p r.xz]
    exact qd.two (r.zyx.xzy.ymiss _) (r.zyx.ymiss _) r.xy cd.symm ad.symm h.ac.symm
  have bad := two_only e.lost (r.done c a d) h.bc pb pc pd
  exact cd.symm (bad.resolve_left bd.symm)

lemma Cross.impossible (h : Cross e p x y a b c) (r : Trio p x y z) : False := by
  obtain ⟨i,u,v⟩ := Many.meet h.u h.v
  rcases le_total (e.v i (bag (put p x b) b)) (e.v i (bag (put p y a) a)) with l|l
  · exact h.impossibleAux r (h.move r i u l)
  have k := h.rev r.xy
  exact k.impossibleAux r.yxz (k.move r.yxz i v l)

lemma trio_exists (hp : (pending p).card = 3) (hx : p x = none) (hy : p y = none)
    (xy : x ≠ y) : ∃ z, Trio p x y z := by
  have lt : ({x,y} : Finset (Fin m)).card < (pending p).card := by
    rw [hp]
    exact lt_of_le_of_lt card_le_two (by decide)
  obtain ⟨z,hz,ne⟩ := exists_mem_notMem_of_card_lt_card lt
  simp at ne
  exact ⟨z,hp,hx,hy,mem_pending.mp hz,xy,Ne.symm ne.1,Ne.symm ne.2⟩

end EfPoll

open EfWalk EfPoll EfBox in
theorem ef1_four_compatible_majorities {m : ℕ} {α : Type} [LinearOrder α]
    {e : Rule m α} {p : Board m} {x y : Fin m} {s t a b c : Col}
    (hp : (pending p).card = 3) (hx : p x = none) (hy : p y = none)
    (xy : x ≠ y) (wx : Win e (put p x s) a) (wy : Win e (put p y t) b)
    (w : Win e (put (put p x s) y t) c) (ab : a ≠ b) : c = a ∨ c = b := by
  by_contra no
  have ⟨ca,cb⟩ : c ≠ a ∧ c ≠ b := not_or.mp no
  obtain ⟨z,r⟩ := trio_exists hp hx hy xy
  have w' := w
  rw [swap p xy] at w'
  rcases wx.dest w (r.ymiss _) (Ne.symm ca) with d|d <;> subst t <;>
    rcases wy.dest w' (r.yxz.ymiss _) (Ne.symm cb) with l|l <;> subst s
  · exact (Cross.mk wx wy w ab (Ne.symm ca) (Ne.symm cb)).impossible r
  · exact mixed r ab (Ne.symm ca) (Ne.symm cb) wx wy w
  · exact mixed r.yxz ab.symm (Ne.symm cb) (Ne.symm ca) wy wx w'
  exact ab (wx.fixed wy ((put_bag hx (Ne.symm ca)).trans (put_bag hy (Ne.symm ca)).symm)
    ((put_bag hx (Ne.symm cb)).trans (put_bag hy (Ne.symm cb)).symm))
