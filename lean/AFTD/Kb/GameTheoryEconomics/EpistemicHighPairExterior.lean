import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicAllCriticalDeletions
import AFTD.Kb.GameTheoryEconomics.EpistemicDirectedOfRemovableSupport
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.EpistemicEssentialPivot
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# epistemic_high_pair_exterior

Topic: fair_division   Node: d735b8b48561

Provenance: helper lemma. IN-3936, OP-4721. Joint epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Compare arXiv:2604.18216 Section 5. See state/campaigns/monotone_goods_eefx_and_reefx/levels-3936.md

For three nonnegative monotone valuations a,b,c without ordinary EFX, call p an upper bound for a if in every three-part partition where b or c accepts the last part, at least one of the first two parts has a-value at most p. Define q for b likewise. If X,Y,Z partition all goods with a(X),a(Y)>p, then b(Z)≤q and the complement of Z can be divided between a and c so they each pass all EFX comparisons, including against Z.
-/

namespace EpistemicLevel
open EpistemicTriple EpistemicSupport PivotChoice Finset
open scoped Classical
variable {m : ℕ} {a b c : Row m} {X Y Z : Bag m} {p q : ℝ}

def Bound (a b c : Row m) (p : ℝ) : Prop :=
  ∀ U V W, Split U V W → (Seat b W U V ∨ Seat c W U V) → a U ≤ p ∨ a V ≤ p

def Level (a b c : Row m) (p : ℝ) : Prop :=
  Bound a b c p ∧ ∃ U V W, Split U V W ∧ a U = p ∧ p ≤ a V ∧ Seat b W U V ∧ Seat c W U V

lemma threshold (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c) (no : ¬ Exact a b c) : ∃ p, Level a b c p := by
  obtain ⟨P,Q,C,s,_,_,lt,e,f,h,k⟩ := both_top ha hb hc no
  refine ⟨a P,?_,P,Q,C,s,rfl,respect ha (value lt.le),e.top hb,f.top hc⟩
  intro U V W t ok
  have small : min (score (rank a) U) (score (rank a) V) ≤ score (rank a) P :=
    ok.elim (h _ _ _ t) (k _ _ _ t)
  exact (min_le_iff.mp small).imp (fun u => respect ha (value u)) (fun v => respect ha (value v))

lemma Bound.symm (l : Bound a b c p) : Bound a c b p :=
  fun U V W s ok => l U V W s ok.symm

lemma low (hb : is_monotone_valuation b)
    (l : Bound a b c p) (s : Split X Y Z) (x : p < a X) (y : p < a Y) :
    a Z ≤ p := by
  by_contra! z
  rcases le_total (b X) (b Y) with w|w
  · rcases le_total (b Y) (b Z) with t|t
    · exact (l X Y Z s (.inl (Seat.top hb (w.trans t) t))).elim x.not_ge y.not_ge
    · exact (l X Z Y s.last (.inl (Seat.top hb w t))).elim x.not_ge z.not_ge
  · rcases le_total (b X) (b Z) with t|t
    · exact (l X Y Z s (.inl (Seat.top hb t (w.trans t)))).elim x.not_ge y.not_ge
    · exact (l Y Z X s.swap.last (.inl (Seat.top hb w t))).elim y.not_ge z.not_ge

lemma against (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (l : Bound a b c p) (s : Split X Y Z) (x : p < a X) (y : p < a Y) :
    ∃ U V, Split U V Z ∧ Seat a U V Z ∧ Seat a V U Z ∧ p < a U ∧ p < a V := by
  obtain ⟨U,V,d,h,k,u,v⟩ := balanced ha s (min (a X) (a Y)) (min_le_left _ _) (min_le_right _ _)
  have small := low hb l s x y
  have w := lt_min x y
  exact ⟨U,V,d,⟨h,Safe.of_ge ha (small.trans (w.le.trans u))⟩,
    ⟨k,Safe.of_ge ha (small.trans (w.le.trans v))⟩,w.trans_le u,w.trans_le v⟩

lemma exterior_low (hb : is_monotone_valuation b) (no : ¬ Exact a b c) (l : Bound b a c q)
    (s : Split X Y Z) (h : Seat a X Y Z) (k : Seat c Y X Z) : b Z ≤ q := by
  by_contra! z
  have u := (l X Z Y s.last (.inr k)).resolve_right z.not_ge
  have v := (l Y Z X s.swap.last (.inl h)).resolve_right z.not_ge
  exact no ⟨X,Z,Y,s.last,h.flip,Seat.top hb (u.trans z.le) (v.trans z.le),k⟩

lemma high_forward (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (l : Bound a b c p) (x : p < a X) : is_alpha_eefx_bundle a 3 1 X := by
  have d : Split (univ \ X) ∅ X := by intro g; simp; tauto
  obtain ⟨U,V,s,h,k,_,_⟩ := balanced ha d (a ∅) (ha.2 _ _ (empty_subset _)) le_rfl
  rcases le_or_gt (a U) p with u|u
  · exact cert s.last.swap ⟨Safe.of_ge ha (u.trans x.le),fun g hg => (h g hg).trans (u.trans x.le)⟩
  · have v := low hb l s.last u x
    exact cert s.last.swap ⟨fun g hg => (k g hg).trans (v.trans x.le),Safe.of_ge ha (v.trans x.le)⟩

end EpistemicLevel

open EpistemicLevel EpistemicTriple

theorem epistemic_high_pair_exterior {m : ℕ} {a b c : Row m} {p q : ℝ}
    (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c) (no : ¬ Exact a b c)
    (la : Bound a b c p) (lb : Bound b a c q)
    {X Y Z : Bag m} (s : Split X Y Z) (x : p < a X) (y : p < a Y) :
    b Z ≤ q ∧ ∃ U V, Split U V Z ∧ Seat a U V Z ∧ Seat c V U Z := by
  obtain ⟨U,V,d,h,k,u,v⟩ := against ha hb la s x y
  have n : ¬ Seat c Z U V := fun e =>
    (la U V Z d (.inr e)).elim u.not_ge v.not_ge
  rcases le_total (c U) (c V) with w|w
  · have z : c Z ≤ c V := le_of_not_gt fun z => n (Seat.top hc (w.trans z.le) z.le)
    have t := Seat.top hc w z
    exact ⟨exterior_low hb no lb d h t,U,V,d,h,t⟩
  · have z : c Z ≤ c U := le_of_not_gt fun z => n (Seat.top hc z.le (w.trans z.le))
    have t := Seat.top hc w z
    exact ⟨exterior_low hb no lb d.swap k t,V,U,d.swap,k,t⟩
