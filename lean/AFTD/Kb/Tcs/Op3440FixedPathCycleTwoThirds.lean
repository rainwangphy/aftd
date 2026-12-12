import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G

/-!
# op3440_fixed_path_cycle_two_thirds

Topic: graphs   Node: 0a7773fa75af

Provenance: original. Related work: OP-3440, arXiv:2612.14683. Related two-cycle order method in arXiv:2508.17438. This bound uses a one-sided four-break exchange to control pairs of rows with five common columns.

In a finite simple k-connected graph with k ≥ 2 let P be a simple path of maximum length between its own endpoints and having at least k vertices. Let C be a simple cycle of maximum length among all cycles, over all basepoints. Write t for their number of common vertices and r for max(k−t,0). Then r² ≤ (t+1)(5r + 4t(t−1)), where the subtraction t−1 is also truncated at zero.
-/

namespace OP3440.Rect
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {a b c d x y z w : V}
  {P : G.Walk a b} [DecidableEq V]

def RangeOf (P : G.Walk a b) (x y : V) (i : ℕ) : Prop := pos P x ≤ i ∧ i ≤ pos P y

structure Chain (P : G.Walk a b) (p : G.Walk c x) (E : ℕ → Prop) (U : V → Prop) : Prop where
  path : p.IsPath
  inside : ∀ v ∈ p.support, v ∈ P.support → E (pos P v)
  outside : ∀ v ∈ p.support, v ∉ P.support → U v

lemma Slice.chain {m : G.Walk c x} (h : Slice P m) :
    Chain P m (RangeOf P c x) (fun _ => False) :=
  ⟨h.1,fun _ hv _ => (h.2.2 _ hv).2,fun _ hv hw => hw (h.2.2 _ hv).1⟩

lemma Chain.step {p : G.Walk c x} {E : ℕ → Prop} {U : V → Prop}
    (hp : Chain P p E U) {L : G.Walk x y} {m : G.Walk y z}
    (hL : Shortcut P L) (hm : Slice P m)
    (hi : ∀ i, E i → RangeOf P y z i → False)
    (hu : ∀ v, U v → v ∉ L.support) :
    Chain P ((p.append L).append m) (fun i => E i ∨ RangeOf P y z i)
      (fun v => U v ∨ v ∈ L.support) := by
  have sep : ∀ v ∈ p.support, v ∉ m.support := by
    intro v hv hw
    obtain ⟨h0,h1⟩ := hm.2.2 _ hw
    exact hi _ (hp.inside _ hv h0) h1
  have h1 : (p.append L).IsPath := by
    apply join hp.path hL.1
    intro v hv hw
    by_cases h : v ∈ P.support
    · exact (hL.2 _ hw h).resolve_right (by rintro rfl; exact sep _ hv m.start_mem_support)
    exact (hu _ (hp.outside _ hv h) hw).elim
  refine ⟨join h1 hm.1 ?_,?_,?_⟩
  · intro v hv hw
    rcases (mem_support_append_iff _ _).mp hv with h|h
    · exact (sep _ h hw).elim
    exact (hL.2 _ h (hm.2.2 _ hw).1).resolve_left
      (by rintro rfl; exact sep _ p.end_mem_support hw)
  · intro v hv hw
    simp only [mem_support_append_iff] at hv
    rcases hv with (h|h)|h
    · exact .inl (hp.inside _ h hw)
    · rcases hL.2 _ h hw with rfl|rfl
      · exact .inl (hp.inside _ p.end_mem_support hw)
      · exact .inr (hm.2.2 _ m.start_mem_support).2
    · exact .inr (hm.2.2 _ h).2
  · intro v hv hw
    simp only [mem_support_append_iff] at hv
    rcases hv with (h|h)|h
    · exact .inl (hp.outside _ h hw)
    · exact .inr h
    · exact (hw (hm.2.2 _ h).1).elim

lemma weave {x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : V}
    (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (hx₁ : x₁ ∈ P.support) (hy₁ : y₁ ∈ P.support)
    (hx₂ : x₂ ∈ P.support) (hy₂ : y₂ ∈ P.support)
    (hx₃ : x₃ ∈ P.support) (hy₃ : y₃ ∈ P.support)
    (hx₄ : x₄ ∈ P.support) (hy₄ : y₄ ∈ P.support)
    (a₁ : pos P x₁ < pos P y₁) (a₂ : pos P x₂ < pos P y₂)
    (a₃ : pos P x₃ < pos P y₃) (a₄ : pos P x₄ < pos P y₄)
    (b₁ : pos P y₁ < pos P x₂) (b₂ : pos P y₂ < pos P x₃) (b₃ : pos P y₃ < pos P x₄)
    {L : G.Walk x₁ y₃} {M : G.Walk y₁ x₃} {N : G.Walk x₂ y₄} {O : G.Walk y₂ x₄}
    (hl : Shortcut P L) (hg : Shortcut P M) (hn : Shortcut P N) (ho : Shortcut P O)
    (hlg : L.support.Disjoint M.support) (hln : L.support.Disjoint N.support)
    (hlo : L.support.Disjoint O.support) (hgn : M.support.Disjoint N.support)
    (hgo : M.support.Disjoint O.support) (hno : N.support.Disjoint O.support) :
    L.length + M.length + N.length + O.length ≤
      dist P x₁ y₁ + dist P x₃ y₃ + dist P x₂ y₂ + dist P x₄ y₄ := by
  obtain ⟨p,hp⟩ := slice h P.start_mem_support hx₁ (by rw [pos_first]; omega)
  obtain ⟨q,hq⟩ := slice h hy₁ hx₂ b₁.le
  obtain ⟨r,hr⟩ := slice h hy₂ hx₃ b₂.le
  obtain ⟨s,hs⟩ := slice h hy₃ hx₄ b₃.le
  obtain ⟨t,ht⟩ := slice h hy₄ P.end_mem_support (by
    rw [pos_last h,pos,← length_takeUntil _ hy₄]
    exact length_takeUntil_le_length _ _)
  have h1 := hp.chain.step hl hs (by unfold RangeOf; intros; omega) (fun _ hf => hf.elim)
  have h2 := h1.step ho.rev hr (by unfold RangeOf; intros; omega) (by
    intro v hv hw
    rw [support_reverse,List.mem_reverse] at hw
    exact hlo (hv.resolve_left id) hw)
  have h3 := h2.step hg.rev hq (by unfold RangeOf; intros; omega) (by
    intro v hv hw
    rw [support_reverse,List.mem_reverse] at hw
    rcases hv with (hf|hl')|ho'
    · exact hf
    · exact hlg hl' hw
    · exact hgo hw (by simpa using ho'))
  have h4 := h3.step hn ht (by unfold RangeOf; intros; omega) (by
    intro v hv hw
    rcases hv with ((hf|hl')|ho')|hg'
    · exact hf
    · exact hln hl' hw
    · exact hno hw (by simpa using ho')
    · exact hgn (by simpa using hg') hw)
  have hh := hm _ h4.path
  simp only [length_append,length_reverse] at hh
  have i₁ := hp.2.1
  have i₂ := hq.2.1
  have i₃ := hr.2.1
  have i₄ := hs.2.1
  have i₅ := ht.2.1
  rw [pos_first] at i₁
  rw [pos_last h] at i₅
  unfold dist
  omega
end OP3440.Rect

namespace OP3440.Rect
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*} {G : SimpleGraph V} {a b c d x y : V} {m n : ℕ}
  {P : G.Walk a b} {R : G.Walk c d} [DecidableEq V] {S : Finset V}
  {N : Fin n → Finset (Fin m)}

structure Board (P : G.Walk a b) (R : G.Walk c d) (S : Finset V)
    (N : Fin n → Finset (Fin m)) where
  edge : ∀ j i, i ∈ N j → Bridge P R S (i.val+1) j.val
  sep : ∀ j i hi l a ha, i ≠ a ∨ j ≠ l →
      (edge j i hi).p.support.Disjoint (edge l a ha).p.support

def Board.Uses (T : Board P R S N) (j : Fin n) (v : V) : Prop :=
  Site R S j.val v ∨ ∃ i hi, v ∈ (T.edge j i hi).p.support

lemma Board.unique (T : Board P R S N) {j l : Fin n} {v : V}
    (h : T.Uses j v) (g : T.Uses l v) : j = l := by
  rcases h with h|⟨i,hi,h⟩ <;> rcases g with g|⟨a,ha,g⟩
  · exact Fin.ext ((h.eq h.mem).symm.trans (g.eq g.mem))
  · exact Fin.ext ((T.edge l a ha).end_site g h).symm
  · exact Fin.ext ((T.edge j i hi).end_site h g)
  · by_contra hn
    exact T.sep _ _ _ _ _ _ (.inr hn) h g

structure Gain (T : Board P R S N) (u v : Fin m) where
  x : V
  y : V
  z : V
  w : V
  hx : Site P S (u.val+1) x
  hy : Site P S (u.val+1) y
  hz : Site P S (v.val+1) z
  hw : Site P S (v.val+1) w
  xy : pos P x < pos P y
  zw : pos P z < pos P w
  L : G.Walk x w
  M : G.Walk y z
  hL : Shortcut P L
  hM : Shortcut P M
  gain : dist P x y + dist P z w < L.length + M.length
  j : Fin n
  l : Fin n
  ne : j ≠ l
  left : ∀ q ∈ L.support, T.Uses j q
  right : ∀ q ∈ M.support, T.Uses l q

variable {T : Board P R S N} {u v u' v' : Fin m}

def eligible (N : Fin n → Finset (Fin m)) (u v : Fin m) : Finset (Fin n) :=
  univ.filter fun j => u ∈ N j ∧ v ∈ N j

def Possible (T : Board P R S N) (u v : Fin m) (F : Finset (Fin n)) : Prop :=
  ∃ g : Gain T u v, g.j ∉ F ∧ g.l ∉ F

lemma gain_ordered (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (g : R.IsPath) (gm : ∀ D : G.Walk c d, D.IsPath → D.length ≤ R.length)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S)
    (T : Board P R S N) (huv : u ≠ v)
    {j l : Fin n} (hj : j ≠ l) {F : Finset (Fin n)} (hjf : j ∉ F) (hlf : l ∉ F)
    (ha : u ∈ N j) (hb : u ∈ N l) (hc : v ∈ N j) (hd : v ∈ N l)
    (hX : pos P (T.edge j u ha).x < pos P (T.edge l u hb).x)
    (hY : pos R (T.edge j u ha).y < pos R (T.edge j v hc).y ↔
          pos R (T.edge l u hb).y < pos R (T.edge l v hd).y) : Possible T u v F := by
  let A := T.edge j u ha
  let B := T.edge l u hb
  let C := T.edge j v hc
  let D := T.edge l v hd
  have hab := T.sep j u ha l u hb (.inr hj)
  have hac := T.sep j u ha j v hc (.inl huv)
  have had := T.sep j u ha l v hd (.inl huv)
  have hbc := T.sep l u hb j v hc (.inl huv)
  have hbd := T.sep l u hb l v hd (.inl huv)
  have hcd := T.sep j v hc l v hd (.inr hj)
  have hi : u.val+1 ≠ v.val+1 := fun e => huv (Fin.ext (Nat.add_right_cancel e))
  have hj' : j.val ≠ l.val := fun e => hj (Fin.ext e)
  have hl : dist P A.x B.x + dist P C.x D.x < dist R A.y C.y + dist R B.y D.y :=
    cross g gm h (fun v a b => hs v b a) A.flip C.flip B.flip D.flip hj' hi
      (by simpa [Bridge.flip,A,C] using hac) (by simpa [Bridge.flip,A,B] using hab)
      (by simpa [Bridge.flip,A,D] using had) (by simpa [Bridge.flip,C,B] using hbc.symm)
      (by simpa [Bridge.flip,C,D] using hcd) (by simpa [Bridge.flip,B,D] using hbd) hY
  have hrev : pos P D.x < pos P C.x := by
    by_contra! hn
    have he : pos P C.x < pos P D.x := lt_of_le_of_ne hn (fun he => by
      have h0 := idx C.left.mem D.left.mem he
      exact hcd C.p.start_mem_support (h0.symm ▸ D.p.start_mem_support))
    exact hl.asymm (cross h hm g hs A B C D hi hj' hab hac had hbc hbd hcd
      (iff_of_true hX he))
  obtain ⟨L,hL,hl',hlc⟩ := connect g hs A C hac
  obtain ⟨M,hM,hm',hmc⟩ := connect g hs B D hbd
  refine ⟨⟨A.x,B.x,D.x,C.x,A.left,B.left,D.left,C.left,hX,hrev,
    L,M,hL,hM,?_,j,l,hj,?_,?_⟩,hjf,hlf⟩
  · rw [dist_comm P D.x C.x]
    exact hl.trans (Nat.add_lt_add hl' hm')
  · intro q hq
    rcases hlc _ hq with h|h|h
    · exact .inr ⟨_,ha,h⟩
    · exact .inr ⟨_,hc,h⟩
    · exact .inl h
  · intro q hq
    rcases hmc _ hq with h|h|h
    · exact .inr ⟨_,hb,h⟩
    · exact .inr ⟨_,hd,h⟩
    · exact .inl h

lemma gain_possible (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (g : R.IsPath) (gm : ∀ D : G.Walk c d, D.IsPath → D.length ≤ R.length)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S)
    (T : Board P R S N) (huv : u ≠ v)
    (F : Finset (Fin n)) (hsize : 2 < (eligible N u v \ F).card) : Possible T u v F := by
  let f := fun j => if ha : u ∈ N j then if hb : v ∈ N j then
    decide (pos R (T.edge j u ha).y < pos R (T.edge j v hb).y) else false else false
  obtain ⟨j,hj,l,hl,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := eligible N u v \ F) (t := (univ : Finset Bool)) (f := f)
    (by simpa using hsize) (fun _ _ => mem_univ _)
  obtain ⟨hj,hjf⟩ := mem_sdiff.mp hj
  obtain ⟨hl,hlf⟩ := mem_sdiff.mp hl
  obtain ⟨ha,hc⟩ := (mem_filter.mp hj).2
  obtain ⟨hb,hd⟩ := (mem_filter.mp hl).2
  have hY : pos R (T.edge j u ha).y < pos R (T.edge j v hc).y ↔
          pos R (T.edge l u hb).y < pos R (T.edge l v hd).y := by
    simpa [f,ha,hb,hc,hd] using he
  rcases lt_or_ge (pos P (T.edge j u ha).x) (pos P (T.edge l u hb).x) with hh|hh
  · exact gain_ordered h hm g gm hs T huv hn hjf hlf ha hb hc hd hh hY
  have hne : pos P (T.edge l u hb).x ≠ pos P (T.edge j u ha).x := by
    intro he
    have he' := idx (T.edge l u hb).left.mem (T.edge j u ha).left.mem he
    exact T.sep l u hb j u ha (.inr hn.symm) (T.edge l u hb).p.start_mem_support
      (he'.symm ▸ (T.edge j u ha).p.start_mem_support)
  exact gain_ordered h hm g gm hs T huv hn.symm hlf hjf hb ha hd hc
    (lt_of_le_of_ne hh hne) hY.symm

lemma no_interlace (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (g : R.IsPath) (gm : ∀ D : G.Walk c d, D.IsPath → D.length ≤ R.length)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S)
    (T : Board P R S N)
    (h₁ : u < u') (h₂ : u' < v) (h₃ : v < v')
    (hv : 2 < (eligible N u v).card) (hv' : 4 < (eligible N u' v').card) : False := by
  obtain ⟨A,-⟩ := gain_possible h hm g gm hs T (h₁.trans h₂).ne ∅ (by simpa using hv)
  have hcard : 2 < (eligible N u' v' \ {A.j,A.l}).card := by
    have h0 := card_le_card_sdiff_add_card (s := eligible N u' v') (t := {A.j,A.l})
    rw [card_pair A.ne] at h0
    omega
  obtain ⟨B,hj,hl⟩ := gain_possible h hm g gm hs T (h₂.trans h₃).ne _ hcard
  simp only [mem_insert,mem_singleton,not_or] at hj hl
  have hl₁ : u.val+1 < u'.val+1 := Nat.add_lt_add_right h₁ 1
  have hl₂ : u'.val+1 < v.val+1 := Nat.add_lt_add_right h₂ 1
  have hl₃ : v.val+1 < v'.val+1 := Nat.add_lt_add_right h₃ 1
  have hh := weave h hm A.hx.mem A.hy.mem B.hx.mem B.hy.mem A.hz.mem A.hw.mem
    B.hz.mem B.hw.mem A.xy B.xy A.zw B.zw (A.hy.before B.hx h hl₁)
    (B.hy.before A.hz h hl₂) (A.hw.before B.hz h hl₃) A.hL A.hM B.hL B.hM
    (fun _ x y => A.ne (T.unique (A.left _ x) (A.right _ y)))
    (fun _ x y => hj.1 (T.unique (B.left _ y) (A.left _ x)))
    (fun _ x y => hl.1 (T.unique (B.right _ y) (A.left _ x)))
    (fun _ x y => hj.2 (T.unique (B.left _ y) (A.right _ x)))
    (fun _ x y => hl.2 (T.unique (B.right _ y) (A.right _ x)))
    (fun _ x y => B.ne (T.unique (B.left _ x) (B.right _ y)))
  have := A.gain
  have := B.gain
  omega
end OP3440.Rect

namespace OP3440.Rect
open Finset
variable {m n : ℕ}

def plane (E : Fin m → Fin m → Prop) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → E a c → E b d → False

lemma low (E : Fin m → Fin m → Prop) (he : ∀ i j, E i j → E j i)
    (hp : plane E) (I : Finset (Fin m)) (hI : I.Nonempty) :
    ∃ x ∈ I, ∀ y ∈ I, E x y → ∀ z ∈ I, ¬ (x < z ∧ z < y ∨ y < z ∧ z < x) := by
  classical
  let F := (I ×ˢ I).filter (fun e => E e.1 e.2 ∧ ∃ z ∈ I, e.1 < z ∧ z < e.2)
  by_cases hf : F.Nonempty
  · obtain ⟨⟨a,b⟩,hab,hl⟩ := exists_min_image F (fun e => e.2.val - e.1.val) hf
    obtain ⟨hmem,he',x,hx,hax,hxb⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hmem
    change a < x at hax
    change x < b at hxb
    refine ⟨x,hx,?_⟩
    intro y hy hxy z hz hn
    rcases hn with ⟨h1,h2⟩|⟨h1,h2⟩
    · by_cases hby : b < y
      · exact hp a x b y hax hxb hby he' hxy
      have h0 := hl (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy,z,hz,h1,h2⟩)
      dsimp only at h0
      omega
    · by_cases hya : y < a
      · exact hp y a x b hya hax hxb (he _ _ hxy) he'
      have h0 := hl (y,x) (mem_filter.mpr
        ⟨mem_product.mpr ⟨hy,hx⟩,he _ _ hxy,z,hz,h1,h2⟩)
      dsimp only at h0
      omega
  obtain ⟨x,hx⟩ := hI
  refine ⟨x,hx,?_⟩
  intro y hy hxy z hz hn
  rcases hn with h|h
  · exact hf ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy,z,hz,h⟩⟩
  · exact hf ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,he _ _ hxy,z,hz,h⟩⟩

lemma plane_delete (E : Fin m → Fin m → Prop) [DecidableRel E]
    (hs : ∀ i, ¬ E i i) (he : ∀ i j, E i j → E j i)
    (hp : plane E) (I : Finset (Fin m)) (hI : I.Nonempty) :
    ∃ x ∈ I, (I.filter (E x)).card ≤ 2 := by
  obtain ⟨x,hx,h⟩ := low E he hp I hI
  let f := fun y => decide (x < y)
  have hi : Set.InjOn f ↑(I.filter (E x)) := by
    intro a ha b hb hf
    obtain ⟨ha,hea⟩ := mem_filter.mp ha
    obtain ⟨hb,heb⟩ := mem_filter.mp hb
    have h1 := h _ ha hea _ hb
    have h2 := h _ hb heb _ ha
    have h3 : x ≠ a := by rintro rfl; exact hs _ hea
    have h4 : x ≠ b := by rintro rfl; exact hs _ heb
    have h5 : x < a ↔ x < b := by simpa [f] using hf
    omega
  refine ⟨x,hx,?_⟩
  rw [← card_image_of_injOn hi]
  simpa using card_le_univ (image f (I.filter (E x)))

lemma plane_size (E : Fin m → Fin m → Prop) [DecidableRel E]
    (hs : ∀ i, ¬ E i i) (he : ∀ i j, E i j → E j i)
    (hp : plane E) (I : Finset (Fin m)) :
    ∑ x ∈ I, (I.filter (E x)).card ≤ 4 * I.card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with he'|hne
    · simp [he']
    obtain ⟨x,hx,h⟩ := plane_delete E hs he hp I hne
    have hle := ih _ (erase_ssubset hx)
    let J := I.erase x
    have heq (y) : (I.filter (E y)).card =
        (J.filter (E y)).card + if E x y then 1 else 0 := by
      have h0 : insert x J = I := insert_erase hx
      conv_lhs => rw [← h0,filter_insert]
      by_cases hy : E x y
      · rw [if_pos (he _ _ hy),if_pos hy,card_insert_of_notMem]
        simp [J]
      · rw [if_neg (fun h => hy (he _ _ h)),if_neg hy,add_zero]
    have hone : ∑ y ∈ J, (if E x y then 1 else 0) ≤ 2 := by
      rw [← card_filter]
      exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans h
    rw [← add_sum_erase _ _ hx]
    have h2 : ∑ y ∈ J, (I.filter (E y)).card =
        (∑ y ∈ J, (J.filter (E y)).card) + ∑ y ∈ J, (if E x y then 1 else 0) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => heq _)
    change _ + (∑ y ∈ J, (I.filter (E y)).card) ≤ _
    rw [h2]
    unfold J at *
    rw [card_erase_of_mem hx] at hle
    have := card_pos.mpr hne
    omega
end OP3440.Rect

namespace OP3440.Rect
open Finset
variable {m n s : ℕ} {N : Fin n → Finset (Fin m)}

lemma pair_count (N : Fin n → Finset (Fin m)) (E : Fin m → Fin m → Prop) [DecidableRel E] :
    (∑ u, ∑ v, if E u v then (eligible N u v).card else 0) =
      ∑ j, ∑ u ∈ N j, ((N j).filter (E u)).card := by
  let w := fun u v j => if u ∈ N j ∧ v ∈ N j ∧ E u v then 1 else (0 : ℕ)
  have h1 (u v) : (if E u v then (eligible N u v).card else 0) = ∑ j, w u v j := by
    by_cases he : E u v
    · simp only [w,he,and_true,if_true,eligible,card_filter]
    · simp [w,he]
  calc
    _ = ∑ u, ∑ v, ∑ j, w u v j :=
      sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => h1 u v))
    _ = ∑ u, ∑ j, ∑ v, w u v j := sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro j _
      have he : N j = univ.filter (fun u => u ∈ N j) := by ext; simp
      conv_rhs => lhs; rw [he]
      rw [sum_filter]
      refine sum_congr rfl ?_
      intro u _
      by_cases hu : u ∈ N j
      · rw [if_pos hu]
        have hh : (N j).filter (E u) = univ.filter (fun v => v ∈ N j ∧ E u v) := by ext; simp
        rw [hh,card_filter]
        simp only [w,hu,true_and]
      · simp [w,hu]

lemma off_budget (m : ℕ) :
    (∑ u : Fin m, ∑ v : Fin m, if u = v then 0 else 4) = 4*m*(m-1) := by
  have he (u : Fin m) : (∑ v : Fin m, if u = v then 0 else 4) = 4*(m-1) := by
    have hx : (univ.erase u) = univ.filter (fun v => u ≠ v) := by ext; simp [ne_comm]
    calc
      _ = ∑ _v ∈ univ.erase u, 4 := by rw [hx,sum_filter]; simp
      _ = _ := by simp [card_erase_of_mem (mem_univ u),mul_comm]
  simp only [he,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring

lemma sparse_count (N : Fin n → Finset (Fin m)) (hc : ∑ j, (N j).card = s)
    (hp : ∀ a b c d, a < b → b < c → c < d →
        4 < (eligible N a c).card → 4 < (eligible N b d).card → False) :
    s^2 ≤ n * (5*s + 4*m*(m-1)) := by
  classical
  let E := fun u v => u ≠ v ∧ 4 < (eligible N u v).card
  have h E' [DecidableRel E'] (hs : ∀ i, ¬ E' i i)
      (he : ∀ i j, E' i j → E' j i) (hp : plane E') :
      (∑ u, ∑ v, if E' u v then (eligible N u v).card else 0) ≤ 4*s := by
    rw [pair_count,← hc,mul_sum]
    exact sum_le_sum (fun j _ => plane_size E' hs he hp (N j))
  have hE : (∑ u, ∑ v, if E u v then (eligible N u v).card else 0) ≤ 4*s := by
    apply h E (fun i h => h.1 rfl)
    · intro i j h
      have he : eligible N j i = eligible N i j := by ext; simp [eligible,and_comm]
      exact ⟨h.1.symm,he.symm ▸ h.2⟩
    exact fun a b c d h1 h2 h3 h4 h5 => hp a b c d h1 h2 h3 h4.2 h5.2
  have hdiag : (∑ u, ∑ v, if u = v then (eligible N u v).card else 0) = s := by
    rw [pair_count N Eq,← hc]
    refine sum_congr rfl ?_
    intro j _
    have he (u) (hu : u ∈ N j) : ((N j).filter (Eq u)).card = 1 := by
      have he : (N j).filter (Eq u) = {u} := by ext; simp; grind
      rw [he,card_singleton]
    rw [sum_congr rfl he]
    simp
  have hall : (∑ u, ∑ v, (eligible N u v).card) = ∑ j, (N j).card^2 := by
    simpa [sq] using pair_count N (fun _ _ => True)
  have ht : (∑ j, (N j).card^2) ≤ 5*s + 4*m*(m-1) := by
    rw [← hall]
    calc
      _ ≤ ∑ u, ∑ v, ((if u = v then (eligible N u v).card else 0) +
          (if E u v then (eligible N u v).card else 0) + (if u = v then 0 else 4)) := by
        refine sum_le_sum (fun u _ => sum_le_sum (fun v _ => ?_))
        unfold E
        split_ifs <;> omega
      _ ≤ _ := by
        simp only [sum_add_distrib,hdiag,off_budget]
        omega
  have h0 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => (N j).card)
  rw [hc,card_univ,Fintype.card_fin,Nat.cast_id] at h0
  exact h0.trans (Nat.mul_le_mul_left _ ht)
end OP3440.Rect

namespace OP3440.Rect
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*} {G : SimpleGraph V} {a b c d : V}
  {P : G.Walk a b} {R : G.Walk c d} [DecidableEq V] {S : Finset V} {i j k l m n s : ℕ}

lemma strong_table (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (g : R.IsPath) (gm : ∀ D : G.Walk c d, D.IsPath → D.length ≤ R.length)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S)
    (row : Fin s → Fin m) (col : Fin s → Fin n)
    (e : ∀ u, Bridge P R S ((row u).val+1) (col u).val)
    (hd : ∀ u v, u ≠ v → (e u).p.support.Disjoint (e v).p.support) :
    s^2 ≤ n*(5*s + 4*m*(m-1)) := by
  classical
  let T := fun j => univ.filter fun u => col u = j
  let N := fun j => (T j).image row
  have hinj (j) : Set.InjOn row ↑(T j) := by
    intro u hu v hv he
    have hc := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    by_contra hn
    exact no_two h hm g gm hs (e u).left.in_zone (he.symm ▸ (e v).left.in_zone)
      (e u).right.in_zone (hc.symm ▸ (e v).right.in_zone)
      (e u).clean (e v).clean (hd _ _ hn) ((e u).ne hs)
  have hcard : ∑ j, (N j).card = s := by
    calc
      _ = ∑ j, ∑ u, if col u = j then 1 else 0 := by
        refine sum_congr rfl ?_
        intro j _
        rw [← card_filter]
        exact card_image_of_injOn (hinj j)
      _ = s := by rw [sum_comm]; simp
  have hex : ∀ j, ∀ i ∈ N j, ∃ u, row u = i ∧ col u = j := by
    intro j i hi
    obtain ⟨u,hu,he⟩ := mem_image.mp hi
    exact ⟨_,he,(mem_filter.mp hu).2⟩
  choose f hf using hex
  let A := fun j i (hi : i ∈ N j) =>
    (e (f j i hi)).relabel (congrArg (fun r : Fin m => r.val+1) (hf j i hi).1)
      (congrArg Fin.val (hf j i hi).2)
  have sep : ∀ j i hi l a ha, i ≠ a ∨ j ≠ l →
      (A j i hi).p.support.Disjoint (A l a ha).p.support := by
    intro j i hi l a ha hn
    apply hd
    intro he
    have h1 := (hf j i hi).1.symm.trans ((congrArg row he).trans (hf l a ha).1)
    have h2 := (hf j i hi).2.symm.trans ((congrArg col he).trans (hf l a ha).2)
    exact hn.elim (fun h => h h1) (fun h => h h2)
  let T : Board P R S N := ⟨A,sep⟩
  apply sparse_count N hcard
  intro a b c d h1 h2 h3 h4 h5
  exact no_interlace h hm g gm hs T h1 h2 h3 (by omega) h5
end OP3440.Rect

namespace OP3440.Rect
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {a b c d : V}
  {P : G.Walk a b} {R : G.Walk c d} [DecidableEq V] {S : Finset V} {k : ℕ}

lemma strong_collect (hG : simple_graph_is_k_connected G k)
    (h : P.IsPath) (hm : ∀ D : G.Walk a b, D.IsPath → D.length ≤ P.length)
    (g : R.IsPath) (gm : ∀ D : G.Walk c d, D.IsPath → D.length ≤ R.length)
    (hp : k ≤ P.support.toFinset.card) (hr : k ≤ R.support.toFinset.card)
    (hs : ∀ v, v ∈ P.support → v ∈ R.support → v ∈ S) (ha : a ∈ S) :
    let m := S.card
    let s := k - m
    s^2 ≤ (m+1) * (5*s + 4*m*(m-1)) := by
  obtain ⟨x,y,p,hp,hd⟩ := link_family hG hp hr hs
  have hpos (i) : 1 ≤ (marks P S (x i) (hp i).1).card := by
    have hh := rank_mem P.start_mem_support ha
    have hle : pos P a ≤ pos P (x i) := by rw [pos_first]; omega
    exact Finset.card_pos.mpr ⟨a,mono h P.start_mem_support (hp i).1 hle S hh⟩
  let row : Fin (k - S.card) → Fin S.card := fun i =>
    ⟨(marks P S (x i) (hp i).1).card - 1,by
      have := hpos i
      have := rank_bound (hp i).1 S
      omega⟩
  let col : Fin (k - S.card) → Fin (S.card+1) := fun i =>
    ⟨(marks R S (y i) (hp i).2.1).card,Nat.lt_succ_of_le (rank_bound _ _)⟩
  have hrow (i) : Site P S ((row i).val+1) (x i) :=
    ⟨(hp i).1,(hp i).2.2.1,(Nat.sub_add_cancel (hpos i)).symm⟩
  have hcol (i) : Site R S (col i).val (y i) :=
    ⟨(hp i).2.1,(hp i).2.2.2.1,rfl⟩
  exact strong_table h hm g gm hs row col
    (fun i => ⟨_,_,p i,hrow i,hcol i,(hp i).2.2.2.2⟩) hd

end OP3440.Rect

theorem op3440_fixed_path_cycle_two_thirds {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ D : G.Walk u v, D.IsPath → D.length ≤ P.length)
    (hp : k ≤ P.length + 1)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length) :
    let t := {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard
    let r := k - t
    r^2 ≤ (t+1)*(5*r + 4*t*(t-1)) := by
  classical
  let S : Finset V := P.support.toFinset ∩ C.support.toFinset
  have hs : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have heq : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [hs]
  have hl := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hCmax
  have hp' : k ≤ P.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hP.support_nodup,SimpleGraph.Walk.length_support]
    exact hp
  have hc' : k ≤ C.support.toFinset.card := by
    have he : C.support.toFinset = C.dropLast.support.toFinset := by
      ext x
      simp only [List.mem_toFinset,OP3440.mem_dl hC]
    rw [he,List.toFinset_card_of_nodup hC.isPath_dropLast.support_nodup,
      SimpleGraph.Walk.length_support,SimpleGraph.Walk.length_dropLast_add_one hC.not_nil]
    omega
  have ht := OP3440.not_empty hk hG hp' hc' hP hPmax hC hCmax (by omega) hs

  obtain ⟨z,hz⟩ := Finset.card_pos.mp ht
  have hzc := ((hs z).mp hz).2
  let Q := C.rotate z hzc
  have hq : Q.IsCycle := hC.rotate hzc
  have eq : Q.length = C.length := SimpleGraph.Walk.length_rotate _ _ _
  have hmem : ∀ v, v ∈ Q.dropLast.support ↔ v ∈ C.support := fun v =>
    (OP3440.mem_dl hq v).trans (SimpleGraph.Walk.mem_support_rotate_iff _ _ _)
  have hql : k ≤ Q.dropLast.support.toFinset.card := by
    have he : Q.dropLast.support.toFinset = C.support.toFinset := by ext v; simp [hmem]
    rw [he]
    exact hc'
  have hm := OP3440.edge_max (SimpleGraph.Walk.adj_penultimate hq.not_nil)
    (SimpleGraph.Walk.length_dropLast_add_one hq.not_nil) (by omega)
    (fun x D hd => (hCmax x D hd).trans_eq eq.symm)
  dsimp only
  rw [heq]
  exact OP3440.Rect.strong_collect hG hq.isPath_dropLast hm hP hPmax hql hp'
    (fun v ha hb => (hs v).mpr ⟨hb,(hmem _).mp ha⟩) hz
