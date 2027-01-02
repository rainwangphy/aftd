import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPeelMatching
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamDecreasingChoice
import AFTD.Kb.Tcs.UlamAnchorGapCoupling
import AFTD.Kb.Tcs.UlamBloomTwo
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.Endpoints
import AFTD.Kb.Tcs.UlamBloomPlace

/-!
# ulam_gap_choice

Topic: combinatorics   Node: 055faca952c0

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Uses the two-color variance bound ulam_trace_isoperimetry, the path lemma ulam_cut_average and colored matching from ulam_peel_matching. See state/campaigns/ulam_anticode_conjecture/swap-4048.md

Color the labels of C in at least two colors so that the orders p and w are opposite within each color. There is an injective matching of the |C|+1 source gaps to target gaps with a color per source gap, complementary prefix counts for the assigned color and strictly decreasing targets within each color. The color at any one gap may be prescribed. If that gap is an endpoint its destination may also be made the opposite endpoint.
-/

set_option maxHeartbeats 1800000
set_option maxHeartbeats 1400000
open Finset UBound UPeel

namespace USwap
variable {n d : ℕ}

structure Map {n : ℕ} (p w : Word n) (C : Pool n) (r : Fin n → ℕ) (d : ℕ) where
  f : ℕ → ℕ
  c : ℕ → ℕ
  inj : ∀ i ≤ C.card, ∀ j ≤ C.card, f i = f j → i = j
  ok : ∀ i ≤ C.card, f i ≤ C.card ∧ c i < d ∧ edge p w C r i (f i) (c i)
  dec : ∀ i ≤ C.card, ∀ j ≤ C.card, i < j → c i = c j → f j < f i

private lemma pre_mono (a : Word n) (C : Pool n) {i j : ℕ} (le : i ≤ j) :
    pre a C i ⊆ pre a C j := by
  intro x hx
  obtain ⟨xc, lt⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨xc, lt.trans_le le⟩

-- A prefix can gain at most one member of T in a single step.
private lemma pre_hit (a : Word n) (C T : Pool n) (k s : ℕ) (sc : s ≤ C.card)
    (le : k ≤ (pre a C s ∩ T).card) :
    ∃ j ≤ s, (pre a C j ∩ T).card = k := by
  induction s with
  | zero =>
    have e : (pre a C 0 ∩ T).card = 0 := by simp [pre]
    exact ⟨0, le_rfl, by omega⟩
  | succ s ih =>
    by_cases prev : k ≤ (pre a C s ∩ T).card
    · obtain ⟨j, js, eq⟩ := ih (by omega) prev
      exact ⟨j, js.trans (Nat.le_succ _), eq⟩
    have inc := pre_mono a C (Nat.le_succ s)
    have small : (pre a C (s+1) ∩ T) \ (pre a C s ∩ T) ⊆
        pre a C (s+1) \ pre a C s := by
      intro x hx
      obtain ⟨xin, xout⟩ := mem_sdiff.mp hx
      obtain ⟨xp, xt⟩ := mem_inter.mp xin
      exact mem_sdiff.mpr ⟨xp, fun h => xout (mem_inter.mpr ⟨h, xt⟩)⟩
    have diff := (le_card_sdiff _ _).trans (card_le_card small)
    have ca : (pre a C s).card = s := UBloom.initial_count a C s (by omega)
    have cb : (pre a C (s+1)).card = s+1 := UBloom.initial_count a C (s+1) sc
    rw [card_sdiff_of_subset inc, ca, cb] at diff
    exact ⟨s+1, le_rfl, by omega⟩

private lemma prescribed (p w : Word n) (C : Pool n) (r : Fin n → ℕ) (i h : ℕ) :
    ∃ j ≤ C.card, edge p w C r i j h ∧
      (i = 0 → j = C.card) ∧ (i = C.card → j = 0) := by
  let T := cls C r h
  have sub : T ⊆ C := filter_subset _ _
  have full (a : Word n) : (pre a C C.card ∩ T).card = T.card := by
    have eq : pre a C C.card = C :=
      eq_of_subset_of_card_le (filter_subset _ _) (UBloom.initial_count a C C.card le_rfl).ge
    rw [eq, inter_eq_right.mpr sub]
  have empty (a : Word n) : (pre a C 0 ∩ T).card = 0 := by simp [pre]
  have comp (j : ℕ) (eq : (pre p C i ∩ T).card + (pre w C j ∩ T).card = T.card) :
      edge p w C r i j h := eq
  by_cases z : i = 0
  · refine ⟨C.card, le_rfl, comp _ ?_, fun _ => rfl, by omega⟩
    rw [z, empty, full, zero_add]
  by_cases last : i = C.card
  · refine ⟨0, Nat.zero_le _, comp _ ?_, by omega, fun _ => rfl⟩
    rw [last, full, empty, add_zero]
  have le : (pre p C i ∩ T).card ≤ T.card := card_le_card inter_subset_right
  obtain ⟨j, jc, hit⟩ := pre_hit w C T (T.card - (pre p C i ∩ T).card)
    C.card le_rfl (by rw [full]; exact Nat.sub_le _ _)
  exact ⟨j, jc, comp _ (by omega), by omega, by omega⟩

-- The strict rectangle bound lets the matching use any prescribed edge.
private lemma through (hd : 2 ≤ d) (p w : Word n) (C : Pool n) (r : Fin n → ℕ)
    (hr : ranked p w C d r) (i j h : ℕ) (ic : i ≤ C.card) (jc : j ≤ C.card)
    (hh : h < d) (e : edge p w C r i j h) :
    ∃ f : ℕ → ℕ, f i = j ∧ Set.InjOn f ↑(range (C.card+1)) ∧
      ∀ x ∈ range (C.card+1), f x ≤ C.card ∧ ∃ b < d, edge p w C r x (f x) b := by
  classical
  let R (x y : Fin (C.card+1)) := ∃ b < d, edge p w C r x.val y.val b
  have hall (I J : Finset (Fin (C.card+1))) (hi : I.Nonempty) (hj : J.Nonempty)
      (miss : ∀ x ∈ I, ∀ y ∈ J, ¬ R x y) :
      I.card + J.card < Fintype.card (Fin (C.card+1)) := by
    have lim (K : Finset (Fin (C.card+1))) : ∀ x ∈ K.image Fin.val, x ≤ C.card := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact Nat.le_of_lt_succ a.isLt
    have no : ∀ x ∈ I.image Fin.val, ∀ y ∈ J.image Fin.val, ∀ b < d,
        ¬ edge p w C r x y b := by
      intro x hx y hy b hb ok
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      exact miss a ha v hv ⟨b, hb, ok⟩
    have bound := match_pack p w C r hr _ _ (hi.image Fin.val) (hj.image Fin.val)
      (lim I) (lim J) no
    rw [card_image_of_injective _ Fin.val_injective,
      card_image_of_injective _ Fin.val_injective] at bound
    rw [Fintype.card_fin]
    omega
  let key (x : ℕ) : Fin (C.card+1) := ⟨min x C.card, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have val (x : ℕ) (xc : x ≤ C.card) : (key x).val = x := min_eq_left xc
  have useEdge : R (key i) (key j) := by
    refine ⟨h, hh, ?_⟩
    rw [val i ic, val j jc]
    exact e
  obtain ⟨σ, hit, ok⟩ := UGap.match_through R hall (key i) (key j) useEdge
  let f (x : ℕ) := (σ (key x)).val
  refine ⟨f, (congrArg Fin.val hit).trans (val j jc), ?_, ?_⟩
  · intro x hx y hy eq
    have xe := val x (Nat.le_of_lt_succ (mem_range.mp hx))
    have ye := val y (Nat.le_of_lt_succ (mem_range.mp hy))
    have keyEq : key x = key y := σ.injective (Fin.ext eq)
    exact xe.symm.trans ((congrArg Fin.val keyEq).trans ye)
  intro x hx
  obtain ⟨b, hb, xb⟩ := ok (key x)
  rw [val x (Nat.le_of_lt_succ (mem_range.mp hx))] at xb
  exact ⟨Nat.le_of_lt_succ (σ (key x)).isLt, b, hb, xb⟩

end USwap

open USwap

theorem ulam_gap_choice {n d : ℕ} (hd : 2 ≤ d) (p w : Word n) (C : Pool n)
    (r : Fin n → ℕ) (hr : ranked p w C d r) (i h : ℕ) (ic : i ≤ C.card)
    (hh : h < d) : ∃ M : USwap.Map p w C r d, M.c i = h ∧
      (i = 0 → M.f i = C.card) ∧ (i = C.card → M.f i = 0) := by
  classical
  obtain ⟨j, jc, e, first, last⟩ := USwap.prescribed p w C r i h
  obtain ⟨f, fij, inj, haveEdge⟩ := USwap.through hd p w C r hr i j h ic jc hh e
  let K := range (C.card+1)
  have mem (x : ℕ) (xc : x ≤ C.card) : x ∈ K := mem_range.mpr (Nat.lt_succ_of_le xc)
  -- Requiring the extreme destinations at the two endpoints is stable
  -- under uncrossing, since neither can participate in an increasing pair.
  let P (u x b : ℕ) := x ≤ C.card ∧ b < d ∧ edge p w C r u x b ∧
    (u = i → (i = 0 → x = C.card) ∧ (i = C.card → x = 0))
  have col (u : ℕ) : ∃ b, (u = i → b = h) ∧ (u ∈ K → P u (f u) b) := by
    by_cases eq : u = i
    · subst u
      refine ⟨h, fun _ => rfl, fun _ => ?_⟩
      rw [fij]
      exact ⟨jc, hh, e, fun _ => ⟨first, last⟩⟩
    by_cases uk : u ∈ K
    · obtain ⟨le, b, bd, eb⟩ := haveEdge u uk
      exact ⟨b, fun z => (eq z).elim, fun _ => ⟨le, bd, eb, fun z => (eq z).elim⟩⟩
    exact ⟨0, fun z => (eq z).elim, fun z => (uk z).elim⟩
  choose c ci ok using col
  have swap : ∀ u ∈ K, ∀ v ∈ K, u < v → ∀ x y b : ℕ,
      x < y → P u x b → P v y b → P u y b ∧ P v x b := by
    intro u _ v hv uv x y b xy ux vy
    have vc := Nat.le_of_lt_succ (mem_range.mp hv)
    have src : (pre p C u ∩ cls C r b).card ≤ (pre p C v ∩ cls C r b).card :=
      card_le_card (inter_subset_inter_right (USwap.pre_mono p C uv.le))
    have tgt : (pre w C x ∩ cls C r b).card ≤ (pre w C y ∩ cls C r b).card :=
      card_le_card (inter_subset_inter_right (USwap.pre_mono w C xy.le))
    obtain ⟨xc, bd, ex, left⟩ := ux
    obtain ⟨yc, _, ey, right⟩ := vy
    have flip : edge p w C r u y b ∧ edge p w C r v x b := by
      unfold edge at ex ey ⊢
      constructor <;> omega
    refine ⟨⟨yc, bd, flip.1, ?_⟩, ⟨xc, bd, flip.2, ?_⟩⟩
    · intro ui
      constructor
      · intro z
        have := (left ui).1 z
        omega
      · intro z
        omega
    · intro vi
      constructor
      · intro z
        omega
      · intro z
        have := (right vi).2 z
        omega
  obtain ⟨g, gi, go, dec⟩ := ulam_decreasing_choice K P f c inj ok swap
  have valid (u : ℕ) (uc : u ≤ C.card) := go u (mem u uc)
  let M : USwap.Map p w C r d := {
    f := g
    c := c
    inj := fun u uc v vc eq => gi (mem u uc) (mem v vc) eq
    ok := fun u uc => ⟨(valid u uc).1, (valid u uc).2.1, (valid u uc).2.2.1⟩
    dec := fun u uc v vc => dec u (mem u uc) v (mem v vc)
  }
  have ends := (valid i ic).2.2.2 rfl
  exact ⟨M, ci i rfl, ends.1, ends.2⟩
