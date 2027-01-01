import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# epistemic_blocked_pair

Topic: fair_division   Node: 980414cfcd58

Provenance: helper lemma. OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. For reefx_with_one_possible_envy. Adapt the two acceptable bundles of arXiv:2611.37774 Section 4 and the critical cut of arXiv:2604.18216 Theorem 5.7. Only b needs to accept the third bundle in the maximization.

For three monotone rows a,b,c with no ordinary EFX assignment, there is a partition P,Q,C with a accepting both P and Q under all deletions, b accepting C and c preferring a deletion of C to P and Q. The a-value of P is at most that of Q. Outside Q a split exists in which b accepts both sides against one another and Q. In every split H,K outside Q with b accepting K against H and Q, a values H at most as highly as P.
-/

namespace EpistemicTriple
open Finset
open scoped Classical
variable {m : ℕ}
abbrev Bag (m : ℕ) := Finset (Fin m)
abbrev Row (m : ℕ) := Bag m → ℝ

def Split (P Q C : Bag m) : Prop :=
  ∀ g : Fin m, (g ∈ P ∨ g ∈ Q ∨ g ∈ C) ∧
    (g ∈ P → g ∉ Q) ∧ (g ∈ P → g ∉ C) ∧ (g ∈ Q → g ∉ C)
def Safe (a : Row m) (P Q : Bag m) : Prop := ∀ g ∈ Q, a (Q.erase g) ≤ a P
def Seat (a : Row m) (P Q C : Bag m) : Prop := Safe a P Q ∧ Safe a P C
def Exact (a b c : Row m) : Prop :=
  ∃ P Q C, Split P Q C ∧ Seat a P Q C ∧ Seat b Q P C ∧ Seat c C P Q
def Dominates (a : Row m) (C P Q : Bag m) : Prop :=
  ∃ g ∈ C, a P < a (C.erase g) ∧ a Q < a (C.erase g)

variable {a b c : Row m} {P Q C : Bag m}
lemma Split.swap (s : Split P Q C) : Split Q P C := by
  intro g
  have := s g
  tauto
lemma Split.last (s : Split P Q C) : Split P C Q := by
  intro g
  have := s g
  tauto
lemma Split.shift (s : Split P Q C) {g} (hg : g ∈ C) :
    Split (insert g P) Q (C.erase g) := by
  intro h
  have := s h
  have := s g
  simp only [mem_insert,mem_erase]
  grind
lemma Split.free (s : Split P Q C) {g} (hg : g ∈ C) : g ∉ P :=
  fun h => (s g).2.2.1 h hg
lemma Safe.of_ge (ha : is_monotone_valuation a) (h : a Q ≤ a P) : Safe a P Q :=
  fun g _ => (ha.2 _ _ (erase_subset g _)).trans h
lemma Safe.smaller (ha : is_monotone_valuation a) (h : Safe a P Q) {R : Bag m} (s : R ⊆ Q) :
    Safe a P R := fun g hg => (ha.2 _ _ (erase_subset_erase g s)).trans (h g (s hg))
lemma Seat.flip (h : Seat a P Q C) : Seat a P C Q := h.symm
lemma Seat.top (ha : is_monotone_valuation a) (p : a Q ≤ a P) (q : a C ≤ a P) :
    Seat a P Q C := ⟨Safe.of_ge ha p,Safe.of_ge ha q⟩
lemma Exact.flip (h : Exact a b c) : Exact a c b := by
  obtain ⟨P,Q,C,s,p,q,w⟩ := h
  exact ⟨P,C,Q,s.last,p.flip,w,q⟩

lemma no_second (hb : is_monotone_valuation b) (no : ¬ Exact a b c)
    (s : Split P Q C) (p : Seat a P Q C) (q : Seat a Q P C)
    (w : Seat c C P Q) : Dominates b C P Q := by
  by_contra h
  unfold Dominates at h
  push Not at h
  rcases le_total (b P) (b Q) with e|e
  · exact no ⟨P,Q,C,s,p,⟨Safe.of_ge hb e,fun g hg => by
      by_contra! gt
      exact gt.not_ge (h g hg (e.trans_lt gt))⟩,w⟩
  · exact no ⟨Q,P,C,s.swap,q,⟨Safe.of_ge hb e,fun g hg => by
      by_contra! gt
      exact (e.trans_lt gt).not_ge (h g hg gt)⟩,w.flip⟩

lemma Dominates.top (ha : is_monotone_valuation a) (h : Dominates a C P Q) :
    Seat a C P Q := by
  obtain ⟨g,_,u,v⟩ := h
  have le := ha.2 (C.erase g) C (erase_subset _ _)
  exact Seat.top ha (u.le.trans le) (v.le.trans le)

lemma block (hb : is_monotone_valuation b) (hc : is_monotone_valuation c)
    (no : ¬ Exact a b c) (s : Split P Q C) (p : Seat a P Q C) (q : Seat a Q P C)
    (w : Seat b C P Q ∨ Seat c C P Q) : Dominates b C P Q ∧ Dominates c C P Q := by
  have no' : ¬ Exact a c b := fun h => no h.flip
  rcases w with w|w
  · have z := no_second hc no' s p q w
    exact ⟨no_second hb no s p q (z.top hc), z⟩
  · have z := no_second hb no s p q w
    exact ⟨z,no_second hc no' s p q (z.top hb)⟩

noncomputable def score (a : Row m) (S : Bag m) :=
  toLex (a S, toLex (S.card, (Fintype.equivFin (Bag m)) S))
lemma strict (ha : is_monotone_valuation a) (h : P ⊂ Q) : score a P < score a Q :=
  Prod.Lex.toLex_lt_toLex.mpr (by
    rcases (ha.2 _ _ h.1).eq_or_lt with e|e
    · exact Or.inr ⟨e,Prod.Lex.toLex_lt_toLex.mpr (Or.inl (card_lt_card h))⟩
    · exact Or.inl e)
lemma value (h : score a P ≤ score a Q) : a P ≤ a Q := (Prod.Lex.toLex_le_toLex'.mp h).1
lemma higher (h : a P < a Q) : score a P < score a Q :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
lemma same (h : score a P = score a Q) : P = Q := by
  apply (Fintype.equivFin (Bag m)).injective
  exact congrArg (fun z => (ofLex (ofLex z).2).2) h

lemma balanced (ha : is_monotone_valuation a) (s : Split P Q C) (t : ℝ)
    (hp : t ≤ a P) (hq : t ≤ a Q) :
    ∃ H K, Split H K C ∧ Safe a H K ∧ Safe a K H ∧ t ≤ a H ∧ t ≤ a K := by
  let T := (univ : Finset (Bag m × Bag m)).filter fun z => Split z.1 z.2 C
  let f (z : Bag m × Bag m) := min (score a z.1) (score a z.2)
  obtain ⟨⟨H,K⟩,h,top⟩ := exists_max_image T f
    ⟨(P,Q),mem_filter.mpr ⟨mem_univ _,s⟩⟩
  have d : Split H K C := (mem_filter.mp h).2
  have best (U V) (e : Split U V C) :
      min (score a U) (score a V) ≤ min (score a H) (score a K) :=
    top (U,V) (mem_filter.mpr ⟨mem_univ _,e⟩)
  have lo (Z) (hz : min (score a H) (score a K) ≤ score a Z) : t ≤ a Z := by
    rcases min_le_iff.mp ((best P Q s).trans hz) with h|h
    · exact hp.trans (value h)
    · exact hq.trans (value h)
  refine ⟨H,K,d,?_,?_,lo _ (min_le_left _ _),lo _ (min_le_right _ _)⟩
  · intro g hg
    by_contra! gt
    have j := d.last.shift hg
    exact (best _ _ j.last).not_gt (lt_min
      ((min_le_left _ _).trans_lt (strict ha (ssubset_insert (d.last.free hg))))
      ((min_le_left _ _).trans_lt (higher gt)))
  · intro g hg
    by_contra! gt
    have j := d.swap.last.shift hg
    exact (best _ _ j.last).not_gt (lt_min
      ((min_le_right _ _).trans_lt (strict ha (ssubset_insert (d.swap.last.free hg))))
      ((min_le_right _ _).trans_lt (higher gt)))


lemma high_rest (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (s : Split P Q C) (p : score a P < score a Q)
    (dom : Dominates b C P Q)
    (best : ∀ U V W, Split U V W → Seat b W U V →
      min (score a U) (score a V) ≤ score a P) :
    ∃ H K, Split H K Q ∧ Seat b H K Q ∧ Seat b K H Q := by
  obtain ⟨g,hg,_,hi⟩ := dom
  have big : b (C.erase g) ≤ b (insert g P) := by
    by_contra! h
    exact (best _ _ _ (s.shift hg) (Seat.top hb h.le hi.le)).not_gt
      (lt_min (strict ha (ssubset_insert (s.free hg))) p)
  obtain ⟨H,K,d,h,k,u,v⟩ := balanced hb (s.shift hg).last _ big le_rfl
  exact ⟨H,K,d,⟨h,Safe.of_ge hb (hi.le.trans u)⟩,⟨k,Safe.of_ge hb (hi.le.trans v)⟩⟩

lemma any_favorite (a b : Row m) (hb : is_monotone_valuation b)
    (s : Split P Q C) {t : Lex (ℝ × Lex (ℕ × Fin (Fintype.card (Bag m))))}
    (p : t < score a P) (q : t < score a Q) (c : t < score a C) :
    ∃ U V W, Split U V W ∧ Seat b W U V ∧ t < min (score a U) (score a V) := by
  rcases le_total (b P) (b Q) with h|h
  · rcases le_total (b Q) (b C) with g|g
    · exact ⟨P,Q,C,s,Seat.top hb (h.trans g) g,lt_min p q⟩
    · exact ⟨P,C,Q,s.last,Seat.top hb h g,lt_min p c⟩
  · rcases le_total (b P) (b C) with g|g
    · exact ⟨P,Q,C,s,Seat.top hb g (h.trans g),lt_min p q⟩
    · exact ⟨Q,C,P,s.swap.last,Seat.top hb h g,lt_min q c⟩

lemma optimum (a b : Row m) (hb : is_monotone_valuation b) :
    ∃ P Q C, Split P Q C ∧ Seat b C P Q ∧ score a P ≤ score a Q ∧
      (∀ U V W, Split U V W → Seat b W U V →
        min (score a U) (score a V) ≤ score a P) ∧
      (∀ U V W, Split U V W → Seat b W U V →
        score a P ≤ min (score a U) (score a V) → P.card + Q.card ≤ U.card + V.card) := by
  let T := (univ : Finset (Bag m × Bag m × Bag m)).filter fun z =>
    Split z.1 z.2.1 z.2.2 ∧ Seat b z.2.2 z.1 z.2.1 ∧ score a z.1 ≤ score a z.2.1
  let f (z : Bag m × Bag m × Bag m) := toLex (score a z.1, OrderDual.toDual (z.1.card + z.2.1.card))
  have seed : T.Nonempty := by
    refine ⟨(∅,∅,univ),mem_filter.mpr ⟨mem_univ _,?_,?_,le_rfl⟩⟩
    · intro g
      simp
    · exact Seat.top hb (hb.2 _ _ (empty_subset _)) (hb.2 _ _ (empty_subset _))
  obtain ⟨⟨P,Q,C⟩,h,top⟩ := exists_max_image T f seed
  obtain ⟨s,z,le⟩ := (mem_filter.mp h).2
  have bound (U V W) (d : Split U V W) (e : Seat b W U V) :
      toLex (min (score a U) (score a V), OrderDual.toDual (U.card + V.card)) ≤ f (P,Q,C) := by
    rcases le_total (score a U) (score a V) with h|h
    · rw [min_eq_left h]
      exact top (U,V,W) (mem_filter.mpr ⟨mem_univ _,d,e,h⟩)
    · rw [min_eq_right h, Nat.add_comm]
      exact top (V,U,W) (mem_filter.mpr ⟨mem_univ _,d.swap,e.flip,h⟩)
  refine ⟨P,Q,C,s,z,le,fun U V W d e => (Prod.Lex.toLex_le_toLex'.mp (bound U V W d e)).1,?_⟩
  intro U V W d e g
  have h := Prod.Lex.toLex_le_toLex'.mp (bound U V W d e)
  exact h.2 (le_antisymm h.1 g)

end EpistemicTriple

open EpistemicTriple Finset

theorem epistemic_blocked_pair {m : ℕ} (a b c : Finset (Fin m) → ℝ)
    (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c) (no : ¬ Exact a b c) :
    ∃ P Q C, Split P Q C ∧ Seat a P Q C ∧ Seat a Q P C ∧ Seat b C P Q ∧
      Dominates c C P Q ∧ a P ≤ a Q ∧
      (∃ H K, Split H K Q ∧ Seat b H K Q ∧ Seat b K H Q) ∧
      (∀ H K, Split H K Q → Seat b K H Q → a H ≤ a P) := by
  obtain ⟨P,Q,C,s,w,le,best,small⟩ := optimum a b hb
  have pq : Safe a P Q := by
    intro g hg
    by_contra! gt
    have d := s.last.swap.shift hg
    have sub := erase_subset g Q
    have z : Seat b (insert g C) P (Q.erase g) := by
      have inc := hb.2 _ _ (subset_insert g C)
      exact ⟨fun x hx => (w.1 x hx).trans inc,
        fun x hx => (Safe.smaller hb w.2 sub x hx).trans inc⟩
    have bound := small _ _ _ d.swap.last z (le_min le_rfl (higher gt).le)
    exact (Nat.add_lt_add_left (card_erase_lt_of_mem hg) _).not_ge bound
  have lt : score a P < score a Q := by
    apply lt_of_le_of_ne le
    intro eq
    have h := same eq
    subst Q
    have em : P = ∅ := eq_empty_of_forall_notMem (fun x hx => (s x).2.1 hx hx)
    subst P
    have empty (u : Row m) (T : Bag m) : Safe u T ∅ := by simp [Safe]
    have single (u : Row m) (hu : is_monotone_valuation u) (T : Bag m) (g : Fin m) :
        Safe u T (insert g ∅) := by
      simpa [Safe] using (hu.2 _ T (empty_subset _))
    by_cases n : C.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp n] at s
      exact no ⟨_,_,_,s,⟨empty _ _,empty _ _⟩,⟨empty _ _,empty _ _⟩,⟨empty _ _,empty _ _⟩⟩
    obtain ⟨g,hg⟩ := n
    have s1 := s.shift hg
    by_cases n : (C.erase g).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp n] at s1
      exact no ⟨_,_,_,s1,⟨empty _ _,empty _ _⟩,⟨single _ hb _ _,empty _ _⟩,⟨single _ hc _ _,empty _ _⟩⟩
    obtain ⟨h,hh⟩ := n
    have s2 := s1.swap.shift hh
    by_cases n : ((C.erase g).erase h).Nonempty
    · obtain ⟨U,V,W,d,e,t⟩ := any_favorite a b hb s2
        (strict ha (ssubset_insert (s1.swap.free hh))) (strict ha (ssubset_insert (s.free hg)))
        (strict ha (empty_ssubset.mpr n))
      exact (best _ _ _ d e).not_gt t
    · rw [not_nonempty_iff_eq_empty.mp n] at s2
      exact no ⟨_,_,_,s2,⟨single _ ha _ _,empty _ _⟩,⟨single _ hb _ _,empty _ _⟩,
        ⟨single _ hc _ _,single _ hc _ _⟩⟩
  have pc : Safe a P C := by
    intro g hg
    by_contra! gt
    obtain ⟨U,V,W,d,z,t⟩ := any_favorite a b hb (s.shift hg)
      (strict ha (ssubset_insert (s.free hg))) lt (higher gt)
    exact (best _ _ _ d z).not_gt t
  have p : Seat a P Q C := ⟨pq,pc⟩
  have q : Seat a Q P C := ⟨Safe.of_ge ha (value le),fun g hg => (pc g hg).trans (value le)⟩
  obtain ⟨bdom,cdom⟩ := block hb hc no s p q (Or.inl w)
  refine ⟨P,Q,C,s,p,q,w,cdom,value le,high_rest ha hb s lt bdom best,?_⟩
  intro H K d z
  have h := best _ _ _ d.last z
  exact value ((min_le_iff.mp h).resolve_right lt.not_ge)
