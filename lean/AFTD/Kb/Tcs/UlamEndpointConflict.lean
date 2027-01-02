import AFTD.Prelude
import AFTD.Kb.Tcs.UlamGapChoice
import AFTD.Kb.Tcs.UlamPeelOpposite
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_endpoint_conflict

Topic: combinatorics   Node: 26adb2b99594

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Uses the two-color variance bound ulam_trace_isoperimetry, the path lemma ulam_cut_average and colored matching from ulam_peel_matching. See state/campaigns/ulam_anticode_conjecture/swap-4048.md

Consider the reversal transport of ordinary letters between two prescribed anchor orders, using a matching of gaps colored with d≥2 colors and complementary prefix counts. Suppose gap j maps to the opposite endpoint from one endpoint. If a third source word keeps the anchor order, every ordinary gap rank and the order within each gap, except that in gap j it need only keep the two suborders of a given two-coloring, then the third word and the transported target have maximum common subsequence length at most d.
-/

set_option maxHeartbeats 1800000
set_option maxHeartbeats 1200000
open Finset UBound UPeel UPacket

namespace USwap

lemma opposed {n d : ℕ} {p w a b u : Word n} {C : Pool n} {r : Fin n → ℕ}
    (M : Map p w C r d) (hr : ranked p w C d r) (ap : Same a p C)
    (bw : Same b w C) (up : Same u p C) (ord : Same u a (univ \ C))
    (move : ∀ x ∈ C, ∀ y ∉ C, M.c (rk a C y) = r x →
      (pos u x < pos u y ↔ pos a x < pos a y))
    (sent : Sends C M.f a b) :
    ranked u b univ d (fun x => if x ∈ C then r x else M.c (rk a C x)) := by
  let z (x : Fin n) := if x ∈ C then r x else M.c (rk a C x)
  have inside (x) (hx : x ∈ C) : z x = r x := if_pos hx
  have outside (x) (hx : x ∉ C) : z x = M.c (rk a C x) := if_neg hx
  have mixed (x) (hx : x ∈ C) (y) (hy : y ∉ C) (eq : z x = z y) :
      pos u x < pos u y ↔ ¬ pos b x < pos b y := by
    rw [inside x hx,outside y hy] at eq
    rw [move x hx y hy eq.symm,before hx a y,before hx b y,
      rank_eq ap Subset.rfl hx,rank_eq bw Subset.rfl hx,sent.1 y hy]
    exact UPeel.flip hr (M.ok _ (rk_bound a C y)).2.2 x hx eq
  change ranked u b univ d z
  constructor
  · intro x _
    by_cases xc : x ∈ C
    · rw [inside x xc]
      exact hr.1 x xc
    rw [outside x xc]
    exact (M.ok _ (rk_bound a C x)).2.1
  intro x _ y _ e lt
  by_cases xc : x ∈ C
  · by_cases yc : y ∈ C
    · rw [inside x xc,inside y yc] at e
      exact (bw y yc x xc).mpr (hr.2 x xc y yc e ((up x xc y yc).mp lt))
    exact lt_of_le_of_ne (le_of_not_gt ((mixed x xc y yc e).mp lt))
      fun h => lt.ne (congrArg (pos u) (pos_inj b h.symm))
  by_cases yc : y ∈ C
  · by_contra h
    exact lt.asymm ((mixed y yc x xc e.symm).mpr h)
  rw [outside x xc,outside y yc] at e
  have xy := (ord x (mem_sdiff.mpr ⟨mem_univ _,xc⟩) y (mem_sdiff.mpr ⟨mem_univ _,yc⟩)).mp lt
  rcases (rk_mono (S := C) xy.le).eq_or_lt with h|h
  · exact sent.2 x xc y yc h xy
  apply pos_of_rk (S := C)
  rw [sent.1 y yc,sent.1 x xc]
  exact M.dec _ (rk_bound a C x) _ (rk_bound a C y) h e

end USwap

open USwap

lemma ulam_gap_conflict {n d : ℕ} {p w a b u : Word n} {C : Pool n} {r : Fin n → ℕ}
    (M : Map p w C r d) (hr : ranked p w C d r) (ap : Same a p C)
    (bw : Same b w C) (up : Same u p C) (ord : Same u a (univ \ C))
    (move : ∀ x ∈ C, ∀ y ∉ C, M.c (rk a C y) = r x →
      (pos u x < pos u y ↔ pos a x < pos a y))
    (sent : Sends C M.f a b) : ulam_lcs n u b ≤ d := by
  have small := UPeel.short (USwap.opposed M hr ap bw up ord move sent)
  rw [card_univ,Fintype.card_fin,dist_univ] at small
  have bound : ulam_lcs n u b ≤ n := by
    apply Finset.sup_le
    intro S _
    simpa using card_le_univ S
  omega

set_option maxHeartbeats 1200000
open Finset UBound UPeel UPacket

namespace USwap

-- An extreme gap lies entirely on one side of every other label.
private lemma extreme_pair {n : ℕ} (v : Word n) (C : Pool n) (x y : Fin n)
    (hx : x ∉ C) (miss : y ∉ C → rk v C y ≠ rk v C x) :
    (rk v C x = 0 → pos v x < pos v y) ∧
    (rk v C x = C.card → pos v y < pos v x) := by
  by_cases hy : y ∈ C
  · have ne : pos v x ≠ pos v y := fun e => hx (pos_inj v e ▸ hy)
    have side := before hy v x
    have lt : rk v C y < C.card := by
      have sub := filter_subset (fun z => pos v z < pos v y) C
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨y,hy,by simp⟩)
    omega
  have neq := miss hy
  have cap := rk_bound v C y
  constructor
  · intro h
    exact pos_of_rk (by omega : rk v C x < rk v C y)
  intro h
  exact pos_of_rk (by omega : rk v C y < rk v C x)

end USwap

theorem ulam_endpoint_conflict {n d : ℕ} {p w a b u : Word n} {C : Pool n}
    {r : Fin n → ℕ} (hd : 2 ≤ d) (M : USwap.Map p w C r d) (hr : ranked p w C d r)
    (ap : Same a p C) (bw : Same b w C) (up : Same u p C) (sent : Sends C M.f a b)
    (j : ℕ) (endpoint : j = 0 ∧ M.f j = C.card ∨ j = C.card ∧ M.f j = 0)
    (ranks : ∀ x ∉ C, rk a C x = rk u C x) (c : Fin n → Fin 2)
    (agree : ∀ x ∉ C, ∀ y ∉ C, rk a C x = rk a C y → (rk a C x = j → c x = c y) →
      (pos a x < pos a y ↔ pos u x < pos u y)) : ulam_lcs n u b ≤ d := by
  classical
  let hit (x : Fin n) := x ∉ C ∧ rk a C x = j
  let old (x : Fin n) := if x ∈ C then r x else M.c (rk a C x)
  let z (x : Fin n) := if hit x then (c x).val else old x
  have base : ranked a b univ d old :=
    USwap.opposed M hr ap bw ap (Same.refl _ _) (fun _ _ _ _ _ => Iff.rfl) sent
  have rank (x : Fin n) : rk a C x = rk u C x := by
    by_cases xc : x ∈ C
    · exact rank_eq (ap.trans up.symm) Subset.rfl xc
    exact ranks x xc
  -- Away from the selected gap, the order is unchanged.
  have stable (x : Fin n) (nx : ¬ hit x) (y : Fin n) (lt : pos u x < pos u y) :
      pos a x < pos a y := by
    rcases (rk_mono (S := C) lt.le).eq_or_lt with e|h
    · have xc : x ∉ C := fun hx => (rk_strict hx lt).ne e
      have eq : rk a C x = rk a C y := (rank x).trans (e.trans (rank y).symm)
      by_contra! ge
      have gt : pos a y < pos a x := lt_of_le_of_ne ge
        fun same => lt.ne (congrArg (pos u) (pos_inj a same).symm)
      have yc : y ∉ C := fun hy => (rk_strict hy gt).ne eq.symm
      exact gt.asymm ((agree x xc y yc eq (fun h => (nx ⟨xc,h⟩).elim)).mpr lt)
    apply pos_of_rk (S := C)
    rw [rank x,rank y]
    exact h
  -- Crossing the selected gap reverses the comparison regardless of color.
  have cross (x : Fin n) (hx : hit x) (y : Fin n) (ny : ¬ hit y) :
      (pos u x < pos u y ∧ pos b y < pos b x) ∨
      (pos u y < pos u x ∧ pos b x < pos b y) := by
    have ux : rk u C x = j := (rank x).symm.trans hx.2
    have bx : rk b C x = M.f j := (sent.1 x hx.1).trans (congrArg M.f hx.2)
    have s := USwap.extreme_pair u C x y hx.1 (by
      intro yc e
      exact ny ⟨yc,(rank y).trans (e.trans ux)⟩)
    have t := USwap.extreme_pair b C x y hx.1 (by
      intro yc e
      have same := (sent.1 y yc).symm.trans (e.trans (sent.1 x hx.1))
      exact ny ⟨yc,(M.inj _ (rk_bound a C y) _ (rk_bound a C x) same).trans hx.2⟩)
    rcases endpoint with ⟨zero,last⟩|⟨last,zero⟩
    · exact Or.inl ⟨s.1 (ux.trans zero),t.2 (bx.trans last)⟩
    exact Or.inr ⟨s.2 (ux.trans last),t.1 (bx.trans zero)⟩
  have all : ranked u b univ d z := by
    constructor
    · intro x hx
      by_cases sx : hit x
      · rw [show z x = (c x).val from if_pos sx]
        exact (c x).isLt.trans_le hd
      rw [show z x = old x from if_neg sx]
      exact base.1 x hx
    intro x hx y hy e lt
    unfold z at e
    by_cases sx : hit x
    · by_cases sy : hit y
      · rw [if_pos sx,if_pos sy] at e
        have eq := sx.2.trans sy.2.symm
        exact sent.2 x sx.1 y sy.1 eq ((agree x sx.1 y sy.1 eq (fun _ => Fin.ext e)).mpr lt)
      rcases cross x sx y sy with h|h
      · exact h.2
      exact (lt.asymm h.1).elim
    by_cases sy : hit y
    · rcases cross y sy x sx with h|h
      · exact (lt.asymm h.1).elim
      exact h.2
    rw [if_neg sx,if_neg sy] at e
    exact base.2 x hx y hy e (stable x sx y lt)
  have small := UPeel.short all
  rw [card_univ,Fintype.card_fin,dist_univ] at small
  have bound : ulam_lcs n u b ≤ n := by
    apply Finset.sup_le
    intro S _
    simpa using card_le_univ S
  omega
