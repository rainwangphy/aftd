import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedSet
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Support

/-!
# op3440_weighted_two_legs

Topic: graphs   Node: b9bfdb4f6a74

Provenance: helper lemma. For OP-3440, arXiv:2612.14683, Conjecture 1. Extend op3440_mixed_intersection_graded_set to arbitrary integral endpoint scores.

In a finite simple graph let R be a walk and T be disjoint from its support, with A,B subsets of T. Give vertices nonnegative integer scores W, at least l on A and n on B. Suppose distinct vertices a,b of T have a simple path inside T of length at least s+W(a)+W(b). Let x,y lie on R. No single vertex blocks all walks from A to either x or y that avoid T minus A and meet the support of R only at the final vertex. Suppose some walk from B to x or y avoids T minus B and meets R only at its final vertex. Then a simple path from x to y of length at least s+l+n+2 has all internal vertices off R.
-/

namespace OP3440.Fans.Strong.Paired.Layer.Tower
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V]
  {a b c d u v w x y z : V} {R : G.Walk c d} {C : G.Walk c c} {P : G.Walk a b}
  {s k n m h t l : ℕ} {T A B D X Y : Finset V} {f g j : V → V} {W : V → ℕ}


structure Leg (T : Finset V) (R : G.Walk c d) (p : G.Walk a x) : Prop where
  start : a ∈ T
  stop : x ∈ R.support
  path : p.IsPath
  left : ∀ z ∈ p.support, z ∈ T → z = a
  right : ∀ z ∈ p.support, z ∈ R.support → z = x

lemma make_leg (ht : ∀ v ∈ T, v ∉ R.support) (ha : a ∈ T) (hx : x ∈ R.support)
    {p : G.Walk a x} (hp : p.IsPath)
    (hi : ∀ v ∈ p.support, v = a ∨ v = x ∨ v ∈ Free T R) : Leg T R p := by
  refine ⟨ha,hx,hp,?_,?_⟩
  · intro v hv h
    exact (hi _ hv).resolve_right (fun e => e.elim (fun e => ht v h (e.symm ▸ hx))
      (fun h' => (mem_filter.mp h').2.1 h))
  intro v hv h
  exact ((hi _ hv).resolve_left (fun e => ht _ ha (e ▸ h))).resolve_right
    (fun h' => (mem_filter.mp h').2.2 h)

omit [Fintype V] in
lemma Leg.lands {p : G.Walk a x} (hp : Leg T R p) (ha : a ∈ A) :
    Lands A (T \ A) R p := by
  refine ⟨ha,hp.right,?_⟩
  intro z hz h
  have e := hp.left z hz (mem_sdiff.mp h).1
  exact (mem_sdiff.mp h).2 (e.symm ▸ ha)

omit [Fintype V] in
lemma Leg.outer {p : G.Walk a x} (hp : Leg T R p) :
    Lands T ∅ R p := ⟨hp.start,hp.right,fun _ _ => notMem_empty _⟩

lemma reach (ht : ∀ v ∈ T, v ∉ R.support) (ha : A ⊆ T)
    (hx : x ∈ Gates A (T \ A) R) :
    ∃ a ∈ A, ∃ p : G.Walk a x, Leg T R p := by
  obtain ⟨hx,a,p,hp⟩ := gate_iff.mp hx
  obtain ⟨u,hu,q,-,hi⟩ := trim hp (B := T) (fun _ h h' => mem_sdiff.mpr ⟨h,h'⟩)
  exact ⟨u,hu,q.bypass,make_leg ht (ha hu) hx q.bypass_isPath
    (fun _ hw => hi _ (q.support_bypass_subset_support hw))⟩

omit [Fintype V] in
lemma graft {p : G.Walk a x} (hp : Leg T R p)
    (hv : v ∈ p.support) {r : G.Walk u v} (hu : u ∈ T)
    (hi : ∀ z ∈ r.support, z ∈ T → z = u)
    (hj : ∀ z ∈ r.support, z ∈ R.support → z = v) :
    ∃ q : G.Walk u x, Leg T R q ∧ ∀ z ∈ q.support, z ∈ r.support ∨ z ∈ p.support := by
  obtain ⟨l,t,e⟩ := mem_support_iff_exists_append.mp hv
  subst p
  let q := r.append t
  have sub (z) (hz : z ∈ q.bypass.support) :=
    (mem_support_append_iff ..).mp (q.support_bypass_subset_support hz)
  refine ⟨q.bypass,⟨hu,hp.stop,q.bypass_isPath,?_,?_⟩,?_⟩
  · intro z hz hz'
    rcases sub z hz with h|h
    · exact hi _ h hz'
    have he := hp.left _ (support_subset_support_append_right _ _ h) hz'
    have he' : z = v := by
      by_contra hn
      exact hp.path.ne_of_mem_support_of_append hn (he.symm ▸ l.start_mem_support) h rfl
    exact hi _ (he'.symm ▸ r.end_mem_support) hz'
  · intro z hz hz'
    apply hp.right _ _ hz'
    rcases sub z hz with h|h
    · exact (hj _ h hz').symm ▸ hv
    exact support_subset_support_append_right _ _ h
  intro z hz
  exact (sub z hz).imp_right (fun h => support_subset_support_append_right _ _ h)

lemma same_gate (ht : ∀ v ∈ T, v ∉ R.support) (ha : A ⊆ T)
    (hx : x ∈ Gates A (T \ A) R) (hy : y ∈ Gates T ∅ R)
    (h1 : Stops T ∅ R z x) (h2 : Stops T ∅ R z y) :
    y ∈ Gates A (T \ A) R := by
  by_cases hn : x = y
  · exact hn ▸ hx
  obtain ⟨a,ha',p,hp⟩ := reach ht ha hx
  obtain ⟨b,_,q,hq⟩ := reach ht (Subset.refl T)
    (show y ∈ Gates T (T \ T) R by simpa using hy)
  have hz := h2 _ hq.outer
  obtain ⟨r,t,rfl⟩ := mem_support_iff_exists_append.mp (h1 _ hp.outer)
  have hi (w) (hw : w ∈ r.support) := hp.left w (support_subset_support_append_left _ _ hw)
  have hj (w) (hw : w ∈ r.support) (hw' : w ∈ R.support) : w = z := by
    have he := hp.right w (support_subset_support_append_left _ _ hw) hw'
    by_contra h
    exact hp.path.ne_of_mem_support_of_append h hw (he.symm ▸ t.end_mem_support) rfl
  obtain ⟨l,hl,-⟩ := graft hq hz hp.start hi hj
  exact gate_iff.mpr ⟨hq.stop,a,l,hl.lands ha'⟩

omit [Fintype V] in
lemma augment {p : G.Walk a x} {q : G.Walk b y} {r : G.Walk u v}
    (hp : Leg T R p) (hq : Leg T R q) (hr : Leg T R r)
    (hd : p.support.Disjoint q.support) (hv : v = x ∨ v = y) :
    (∃ l : G.Walk u x, Leg T R l ∧ l.support.Disjoint q.support) ∨
    (∃ l : G.Walk u y, Leg T R l ∧ l.support.Disjoint p.support) := by
  let S : Set V := {z | z ∈ p.support ∨ z ∈ q.support}
  have hv' : v ∈ S := hv.elim (fun e => Or.inl (e.symm ▸ p.end_mem_support))
    (fun e => Or.inr (e.symm ▸ q.end_mem_support))
  obtain ⟨w,hw,t,l,rfl,hi⟩ := prefix_hit (p := r) S ⟨_,r.end_mem_support,hv'⟩
  have h1 (z) (hz : z ∈ t.support) := hr.left z (support_subset_support_append_left _ _ hz)
  have h2 (z) (hz : z ∈ t.support) (hz' : z ∈ R.support) : z = w := by
    have he := hr.right z (support_subset_support_append_left _ _ hz) hz'
    exact hi _ hz (he.symm ▸ hv')
  rcases hw with hw|hw
  · obtain ⟨m,hm,hs⟩ := graft hp hw hr.start h1 h2
    left
    refine ⟨m,hm,?_⟩
    intro z hz hz'
    rcases hs z hz with h|h
    · exact hd hw ((hi _ h (.inr hz')) ▸ hz')
    exact hd h hz'
  obtain ⟨m,hm,hs⟩ := graft hq hw hr.start h1 h2
  right
  refine ⟨m,hm,?_⟩
  intro z hz hz'
  rcases hs z hz with h|h
  · exact hd ((hi _ h (.inl hz')) ▸ hz') hw
  exact hd hz' h

def Scores (G : SimpleGraph V) (T : Finset V) (W : V → ℕ) (s : ℕ) :=
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
    ∃ r : G.Walk a b, r.IsPath ∧ (∀ z ∈ r.support, z ∈ T) ∧ s + W a + W b ≤ r.length

omit [Fintype V] in
lemma scored (ht : ∀ v ∈ T, v ∉ R.support) (hl : Scores G T W s)
    {p : G.Walk a x} {q : G.Walk b y} (hp : Leg T R p) (hq : Leg T R q)
    (hd : p.support.Disjoint q.support) {i : ℕ} (hi : i ≤ W a + W b) :
    Jump R x y (s+i) := by
  have hn : a ≠ b := fun e => hd p.start_mem_support (e.symm ▸ q.start_mem_support)
  obtain ⟨r,hr,hw,hL⟩ := hl _ hp.start _ hq.start hn
  have h1 := join hp.path.reverse hr (fun v hv h => hp.left _ (by simpa using hv) (hw _ h))
  refine ⟨(p.reverse.append r).append q,?_,?_,?_⟩
  · apply join h1 hq.path
    intro v hv h
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    exact hq.left _ h (hw _ (hv.resolve_left (fun h' => hd h' h)))
  · have h2 : p.length ≠ 0 := fun he => ht a hp.start
      ((eq_of_length_eq_zero (p := p) he).symm ▸ hp.stop)
    have h3 : q.length ≠ 0 := fun he => ht b hq.start
      ((eq_of_length_eq_zero (p := q) he).symm ▸ hq.stop)
    rw [length_append,length_append,length_reverse]
    omega
  intro v hv h
  rw [mem_support_append_iff,mem_support_append_iff,support_reverse,List.mem_reverse] at hv
  rcases hv with (hv|hv)|hv
  · exact .inl (hp.right _ hv h)
  · exact (ht _ (hw _ hv) h).elim
  exact .inr (hq.right _ hv h)


def Duo (T : Finset V) (R : G.Walk c d) (x y a b : V) :=
  ∃ (p : G.Walk a x) (q : G.Walk b y), Leg T R p ∧ Leg T R q ∧ p.support.Disjoint q.support

def Solo (T : Finset V) (R : G.Walk c d) (x y u : V) :=
  ∃ v, (v = x ∨ v = y) ∧ ∃ p : G.Walk u v, Leg T R p

lemma duo_of_switch (ht : ∀ v ∈ T, v ∉ R.support) (ha : A ⊆ T)
    (hx : x ∈ R.support) (hy : y ∈ R.support)
    (hf : ∀ z, Stops A (T \ A) R z x → Stops A (T \ A) R z y → False) :
    ∃ a ∈ A, ∃ b ∈ A, Duo T R x y a b := by
  obtain ⟨a,ha',b,hb,p,q,hp,hq,hi,hj,hd⟩ := two_legs (B := T)
    (fun _ h h' => mem_sdiff.mpr ⟨h,h'⟩) hf
  exact ⟨a,ha',b,hb,p,q,make_leg ht (ha ha') hx hp hi,make_leg ht (ha hb) hy hq hj,hd⟩

omit [Fintype V] in
lemma combined (ht : ∀ v ∈ T, v ∉ R.support) (hl : Scores G T W s)
    (h0 : Solo T R x y u) (h1 : Duo T R x y a b)
    (hi : n ≤ W u + min (W a) (W b)) : Jump R x y (s+n) := by
  obtain ⟨v,hv,r,hr⟩ := h0
  obtain ⟨p,q,hp,hq,hd⟩ := h1
  rcases augment hp hq hr hd hv with ⟨l,hp',hd'⟩|⟨l,hq',hd'⟩
  · exact scored ht hl hp' hq hd' (by omega)
  exact scored ht hl hp hq' hd'.symm (by omega)

def tier (T : Finset V) (W : V → ℕ) (i : ℕ) : Finset V := T.filter (fun u => i < W u)

noncomputable def high (T : Finset V) (R : G.Walk c d) (W : V → ℕ) (i : ℕ) :=
  Gates (tier T W i) (T \ tier T W i) R

noncomputable def fee (X Y : Finset V) (g j : V → V) (x : V) : ℕ :=
  (if j x ∈ Y then 1 else 0) + (if x ∈ switches X Y g j then 1 else 0)

lemma available (ht : ∀ v ∈ T, v ∉ R.support)
    (hx : x ∈ R.support) (hy : j x ∈ R.support)
    (i : ℕ) (hg : x ∈ high T R W i → j x ∈ high T R W i →
      ∀ z, Stops (tier T W i) (T \ tier T W i) R z x →
        Stops (tier T W i) (T \ tier T W i) R z (j x) → g x = g (j x)) :
    let r := fee X (high T R W i) g j x
    r ≤ 2 ∧ (1 ≤ r → ∃ u, Solo T R x (j x) u ∧ i < W u) ∧
      (2 ≤ r → ∃ a b, Duo T R x (j x) a b ∧ i < min (W a) (W b)) := by
  let A := tier T W i
  let Y := high T R W i
  have ha : A ⊆ T := filter_subset _ _
  have h1 : x ∈ Y ∨ j x ∈ Y → ∃ u, Solo T R x (j x) u ∧ i < W u := by
    intro h
    rcases h with h|h
    · obtain ⟨a,hu,p,hp⟩ := reach ht ha h
      exact ⟨a,⟨x,.inl rfl,p,hp⟩,(mem_filter.mp hu).2⟩
    obtain ⟨a,hu,p,hp⟩ := reach ht ha h
    exact ⟨a,⟨j x,.inr rfl,p,hp⟩,(mem_filter.mp hu).2⟩
  have hes : x ∈ switches X Y g j ↔ x ∈ Y ∧ (j x ∉ Y ∨ g x ≠ g (j x)) := mem_filter
  dsimp only [fee]
  change ((if j x ∈ Y then 1 else 0 : ℕ) + (if x ∈ switches X Y g j then 1 else 0) ≤ 2) ∧ _
  constructor
  · split_ifs <;> omega
  change (1 ≤ fee X Y g j x → _) ∧ (2 ≤ fee X Y g j x → _)
  unfold fee
  constructor
  · intro h
    apply h1
    by_cases h' : j x ∈ Y
    · exact .inr h'
    rw [if_neg h'] at h
    split at h
    next hsx => exact .inl (hes.mp hsx).1
    omega
  intro h
  have hy' : j x ∈ Y := by by_contra hh; rw [if_neg hh] at h; split at h <;> omega
  have hs : x ∈ switches X Y g j := by
    by_contra hh
    rw [if_neg hh,if_pos hy'] at h
    omega
  obtain ⟨hx',hn⟩ := hes.mp hs
  have hn' := hn.resolve_left (not_not.mpr hy')
  obtain ⟨a,ha',b,hb,h⟩ := duo_of_switch ht ha hx hy
    (fun z h1 h2 => hn' (hg hx' hy' z h1 h2))
  exact ⟨a,b,h,lt_min (mem_filter.mp ha').2 (mem_filter.mp hb).2⟩

end OP3440.Fans.Strong.Paired.Layer.Tower

open OP3440.Fans OP3440.Fans.Strong.Paired.Layer in
theorem op3440_weighted_two_legs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {c d : V} (R : G.Walk c d)
    (T A B : Finset V) (ha : A ⊆ T) (hb : B ⊆ T)
    (ht : ∀ v ∈ T, v ∉ R.support) (W : V → ℕ) (s l n : ℕ)
    (hl : ∀ u ∈ A, l ≤ W u) (hn : ∀ u ∈ B, n ≤ W u)
    (hs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      ∃ r : G.Walk a b, r.IsPath ∧ (∀ z ∈ r.support, z ∈ T) ∧ s + W a + W b ≤ r.length)
    (x y : V) (hx : x ∈ R.support) (hy : y ∈ R.support)
    (hf : ∀ z, Stops A (T \ A) R z x → Stops A (T \ A) R z y → False)
    (hg : x ∈ Gates B (T \ B) R ∨ y ∈ Gates B (T \ B) R) :
    ∃ p : G.Walk x y, p.IsPath ∧ s + (l+n) + 2 ≤ p.length ∧
      ∀ z ∈ p.support, z ∈ R.support → z = x ∨ z = y := by
  obtain ⟨a,ha',b,hb',hd⟩ := Tower.duo_of_switch ht ha hx hy hf
  have h1 := hl _ ha'
  have h2 := hl _ hb'
  rcases hg with h|h
  · obtain ⟨u,hu,p,hp⟩ := Tower.reach ht hb h
    have h3 := hn _ hu
    exact Tower.combined ht hs (u := u) ⟨x,.inl rfl,p,hp⟩ hd (by omega)
  obtain ⟨u,hu,p,hp⟩ := Tower.reach ht hb h
  have h3 := hn _ hu
  exact Tower.combined ht hs (u := u) ⟨y,.inr rfl,p,hp⟩ hd (by omega)
