import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePricePairInterpolation
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact

/-!
# half_bundle_price_split_certificate

Topic: fair_division   Node: 30c8c4e5a73a

Provenance: helper lemma. Helper for the two exceptional menus price estimate for OP-4146. Recovered from the earlier IN-2954 scratch proof.

For two lotteries with item caps b,d, suppose both orders of the split strategy hold with nonnegative base E, separate deductions vanishing at the empty request and nonnegative joint cost L vanishing for either empty request. Assume the cover property, zero allocation price for the empty set and the rectangle inequality with K. Then total expected bids are at most 7E/6 plus expected deductions and K times expected L on independent draws.
-/

open scoped Classical
set_option maxHeartbeats 2400000
noncomputable section
namespace HalfTrace
open Finset HalfMenus

variable {m : ℕ} {g h u v : Price m}

/-- Only the number of goods lost in a forward step matters. -/
def step (C : Bundle m → Prop) (X Z : Bundle m) : Prop :=
  C X ∧ C Z ∧ (X \ Z).card ≤ 1

lemma forced (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (S : Bundle m) (C fit : Bundle m → Prop) (R : Bundle m → Bundle m → Bundle m → Prop)
    (hne : ∃ X, C X) (hc : ∀ X, C X → C (S \ X))
    (path : ∀ X, C X → Relation.ReflTransGen (step C) X (S \ X))
    (accept : ∀ T X Y, C X → u S ≤ g X → Y ⊆ T → Disjoint X Y →
      R T X Y → v T ≤ h Y → fit T)
    (split : ∀ T X Z, step C X Z → Disjoint T (X ∩ (S \ Z)) →
      ∃ Y Y', Y ⊆ T ∧ Y' ⊆ T ∧ T ⊆ Y ∪ Y' ∧ Disjoint X Y ∧
        Disjoint (S \ Z) Y' ∧ R T X Y ∧ R T (S \ Z) Y')
    (hex : ∃ T, ¬ fit T) :
    ∃ e ∈ S, ∀ T, ¬ fit T → e ∈ T := by
  classical
  have side (X : Bundle m) : u S ≤ g X ∨ u S ≤ g (S \ X) := by
    apply hs S X (S \ X)
    intro e he
    by_cases eh : e ∈ X
    · exact mem_union_left _ eh
    · exact mem_union_right _ (mem_sdiff.mpr ⟨he, eh⟩)
  obtain ⟨U, hU⟩ := hne
  have start : ∃ X, C X ∧ u S ≤ g X := by
    rcases side U with w | w
    · exact ⟨U, hU, w⟩
    · exact ⟨S \ U, hc U hU, w⟩
  -- Unless such a step exists, winning propagates to the complementary side.
  have crossing : ∃ X Z, step C X Z ∧ u S ≤ g X ∧ u S ≤ g (S \ Z) := by
    obtain ⟨X, hX, win⟩ := start
    by_contra no
    have along : ∀ Y, Relation.ReflTransGen (step C) X Y → u S ≤ g Y := by
      intro Y hy
      induction hy with
      | refl => exact win
      | tail _ hstep ih =>
        exact (side _).resolve_right (fun w => no ⟨_, _, hstep, ih, w⟩)
    have self : step C X X := ⟨hX, hX, by simp⟩
    exact no ⟨X, X, self, win, along _ (path X hX)⟩
  obtain ⟨X, Z, adj, left, right⟩ := crossing
  have hit (T : Bundle m) (bad : ¬ fit T) :
      ∃ e, e ∈ T ∧ e ∈ S ∧ e ∈ X \ Z := by
    have clash : ¬ Disjoint T (X ∩ (S \ Z)) := by
      intro miss
      obtain ⟨Y, Y', sub, sub', cover, dis, dis', ok, ok'⟩ := split T X Z adj miss
      rcases ht T Y Y' cover with w | w
      · exact bad (accept T X Y adj.1 left sub dis ok w)
      · exact bad (accept T (S \ Z) Y' (hc Z adj.2.1) right sub' dis' ok' w)
    obtain ⟨e, et, ex⟩ := Finset.not_disjoint_iff.mp clash
    obtain ⟨eX, es⟩ := mem_inter.mp ex
    obtain ⟨eS, nz⟩ := mem_sdiff.mp es
    exact ⟨e, et, eS, mem_sdiff.mpr ⟨eX, nz⟩⟩
  obtain ⟨T₀, bad₀⟩ := hex
  obtain ⟨e, _, eS, eD⟩ := hit T₀ bad₀
  refine ⟨e, eS, ?_⟩
  intro T bad
  obtain ⟨f, ft, _, fD⟩ := hit T bad
  have fe : f = e := Finset.card_le_one.mp adj.2.2 f fD e eD
  exact fe ▸ ft


open scoped Classical

def strategy (loss : Bundle m → Bundle m → Bundle m → Bundle m → Prop) : Prop :=
  ∀ S, ∃ C : Bundle m → Prop, (∃ X, C X) ∧ (∀ X, C X → C (S \ X)) ∧
    (∀ X, C X → Relation.ReflTransGen (step C) X (S \ X)) ∧
    ∀ T X Z, step C X Z → Disjoint T (X ∩ (S \ Z)) →
      ∃ Y Y', Y ⊆ T ∧ Y' ⊆ T ∧ T ⊆ Y ∪ Y' ∧ Disjoint X Y ∧
        Disjoint (S \ Z) Y' ∧ loss S T X Y ∧ loss S T (S \ Z) Y'

variable {p q a r : Price m} {b d E : ℝ} {L : Bundle m → Bundle m → ℝ}

def bound (g h a r : Price m) (L : Bundle m → Bundle m → ℝ) (E : ℝ) :=
  strategy (fun S T X Y => g X + h Y ≤ E + a S + r T + L S T)

lemma alone (hs : ∀ S, under g (u S) S) (hh : h ∅ = 0)
    (hr : r ∅ = 0) (hl : ∀ S, L S ∅ = 0) (hb : bound g h a r L E) (S) :
    u S - a S ≤ E := by
  obtain ⟨C,⟨X,hX⟩,_,_,ext⟩ := hb S
  obtain ⟨Y,Y',hy,hy',_,_,_,l,l'⟩ :=
    ext ∅ X X ⟨hX,hX,by simp⟩ (by simp)
  rw [subset_empty.mp hy,hh,hr,hl] at l
  rw [subset_empty.mp hy',hh,hr,hl] at l'
  have hc : S ⊆ X ∪ (S \ X) := by
    intro e he
    by_cases h : e ∈ X
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
  rcases hs S X (S \ X) hc with hw|hw <;> linarith only [l,l',hw]

lemma bad (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (hq : q ∈ Lottery ℝ (Bundle m)) (hd : 0 ≤ d)
    (hq' : ∀ e, (∑ T, if e ∈ T then q T else 0) ≤ d) (hb : bound g h a r L E) (S) :
    (∑ T, if ¬ (u S - a S + (v T - r T) ≤ E + L S T) then q T else 0) ≤ d := by
  let ok (T) := u S - a S + (v T - r T) ≤ E + L S T
  by_cases hbad : ∃ T, ¬ ok T
  · obtain ⟨C,hne,hc,path,ext⟩ := hb S
    obtain ⟨e,_,he⟩ := forced hs ht S C ok
      (fun T X Y => g X + h Y ≤ E + a S + r T + L S T) hne hc path
      (by
        intro T X Y _ hw _ _ hc' hw'
        unfold ok
        linarith only [hw,hw',hc']) ext hbad
    refine le_trans (sum_le_sum fun T _ => ?_) (hq' e)
    split
    · rename_i h'
      rw [if_pos (he T h')]
    split; exact hq.1 _; exact le_rfl
  push Not at hbad
  unfold ok at hbad
  simpa [hbad] using hd

end HalfTrace
end

open Finset HalfMenus
open scoped Classical
set_option maxHeartbeats 1600000

theorem half_bundle_price_split_certificate
    {m : ℕ} (b d E K : ℝ) (p q g h u v a r : Price m) (L : Bundle m → Bundle m → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ E) (hk : HalfScale.permits b d K)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (ha : a ∅ = 0) (hr : r ∅ = 0) (hl : ∀ S T, 0 ≤ L S T)
    (hl1 : ∀ S, L S ∅ = 0) (hl2 : ∀ T, L ∅ T = 0)
    (h1 : HalfTrace.bound g h a r L E)
    (h2 : HalfTrace.bound h g r a (fun T S => L S T) E) :
    (∑ S, u S*p S) + (∑ T, v T*q T) ≤ 7/6*E +
      (∑ S, a S*p S) + (∑ T, r T*q T) + K*(∑ S, ∑ T, L S T * (p S * q T)) := by
  let k := fun S T => u S - a S + (v T - r T) ≤ E + L S T
  have hr' (T) : (∑ S, if ¬ k S T then p S else 0) ≤ b := by
    have eq (S) : k S T ↔ v T - r T + (u S - a S) ≤ E + L S T := by
      unfold k
      rw [add_comm (u S - a S)]
    simp_rw [eq]
    exact HalfTrace.bad ht hs hp hb hp' h2 T
  have hh := HalfScale.product (k:=k) hp hq hk (HalfTrace.bad hs ht hq hd hq' h1) hr' he
    (u:=fun S => u S - a S) (v:=fun T => v T - r T)
    (HalfTrace.alone hs hh0 hr hl1 h1) (HalfTrace.alone ht hg0 ha hl2 h2) L hl
    (fun _ _ h => h)
  simp only [sub_mul,sum_sub_distrib] at hh
  linarith only [hh]
