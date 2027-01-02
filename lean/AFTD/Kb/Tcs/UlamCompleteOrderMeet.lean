import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_complete_order_meet

Topic: combinatorics   Node: 57b224e3d7e2

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let 2 ≤ t ≤ n and F be a family of words on Fin n satisfying UBound.Anti F (n−t). For arbitrary pools S,T in Fin n and words a,b, assume both UBound.cylinder a (Finset.univ ∖ S) and UBound.cylinder b (Finset.univ ∖ T) are subsets of F. Then there is a pool U contained in S ∩ T with t ≤ U.card and UBound.Same a b U.
-/

set_option maxHeartbeats 900000

namespace UForced
open Finset UBound
variable {n : ℕ} {S T R : Pool n} {a b : Word n}

-- Merge the reverse of a on R with b on T. The gap of each symbol
-- counts earlier shared symbols. Within a gap the T-only symbols go
-- first, followed by the R symbols in reverse order.
lemma extend_reverse
    (ok : ∀ x ∈ R ∩ T, ∀ y ∈ R ∩ T, pos a x < pos a y ↔ pos b y < pos b x) :
    ∃ c : Word n, Same c b T ∧
      ∀ x ∈ R, ∀ y ∈ R, pos a x < pos a y → pos c y < pos c x := by
  let A (x : Fin n) := (R ∩ T).filter fun z => pos a x < pos a z
  let B (x : Fin n) := (R ∩ T).filter fun z => pos b z < pos b x
  let gap (x : Fin n) := if x ∈ R then (A x).card else (B x).card
  let within (x : Fin n) := if x ∈ R then n + (n - pos a x) else pos b x
  have gapT (x : Fin n) (hx : x ∈ T) : gap x = (B x).card := by
    by_cases hr : x ∈ R
    · simp only [gap, if_pos hr]
      exact congrArg card (filter_congr fun z hz => ok x (mem_inter.mpr ⟨hr,hx⟩) z hz)
    simp only [gap, if_neg hr]
  have pa (x : Fin n) : pos a x < n := (a.symm x).isLt
  have pb (x : Fin n) : pos b x < n := (b.symm x).isLt
  have bound (x : Fin n) : within x < 2*n+1 := by
    have := pb x
    unfold within
    split <;> omega
  obtain ⟨c,hc⟩ := UChart.realizing (fun x => gap x * (2*n+1) + within x)
  have rise (x y : Fin n) (le : gap x ≤ gap y)
      (tie : gap x = gap y → within x < within y) : pos c x < pos c y := by
    apply hc
    rcases le.eq_or_lt with e|lt
    · rw [e]
      exact Nat.add_lt_add_left (tie e) _
    have mul := Nat.mul_le_mul_right (2*n+1) (show gap x + 1 ≤ gap y from lt)
    rw [Nat.succ_mul] at mul
    have := bound x
    omega
  have inc (x : Fin n) (hx : x ∈ T) (y : Fin n) (hy : y ∈ T)
      (lt : pos b x < pos b y) : pos c x < pos c y := by
    have sub : B x ⊆ B y := by
      intro z hz
      obtain ⟨mem,h⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem,h.trans lt⟩
    apply rise
    · rw [gapT x hx, gapT y hy]
      exact card_le_card sub
    intro e
    by_cases xr : x ∈ R
    · have strict : (B x).card < (B y).card :=
        card_lt_card ((ssubset_iff_of_subset sub).mpr
          ⟨x, mem_filter.mpr ⟨mem_inter.mpr ⟨xr,hx⟩,lt⟩, by simp [B]⟩)
      rw [gapT x hx, gapT y hy] at e
      exact (strict.ne e).elim
    have := pb x
    by_cases yr : y ∈ R <;> simp only [within, xr, yr, if_false, if_true] <;> omega
  refine ⟨c,?_,?_⟩
  · intro x hx y hy
    refine ⟨fun lt => ?_, inc x hx y hy⟩
    rcases lt_trichotomy (pos b x) (pos b y) with h|h|h
    · exact h
    · exact (lt.ne (congrArg (pos c) (pos_inj b h))).elim
    exact (lt_asymm lt (inc y hy x hx h)).elim
  intro x hx y hy lt
  apply rise
  · simp only [gap, if_pos hx, if_pos hy]
    apply card_le_card
    intro z hz
    obtain ⟨mem,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem,lt.trans h⟩
  intro _
  simp only [within, if_pos hx, if_pos hy]
  have := pa y
  omega


-- The minimal elements of the common order form a reversed set.
-- Extend the reversal to all the free letters of S, then recover the
-- lost letter of a common subsequence by prepending a predecessor.
lemma restrict_order {t : ℕ} (ht : 2 ≤ t)
    (allc : ∀ c : Word n, Same c b T → ∃ U ⊆ S, t ≤ U.card ∧ Same a c U) :
    ∃ U ⊆ S ∩ T, t ≤ U.card ∧ Same a b U := by
  classical
  let earlier (x : Fin n) := ∃ y ∈ S ∩ T, pos a y < pos a x ∧ pos b y < pos b x
  let W := (S ∩ T).filter earlier
  let R := S \ W
  have opp (x : Fin n) (hx : x ∈ R ∩ T) (y : Fin n) (hy : y ∈ R ∩ T)
      (lt : pos a x < pos a y) : pos b y < pos b x := by
    obtain ⟨yr,yt⟩ := mem_inter.mp hy
    obtain ⟨ys,yw⟩ := mem_sdiff.mp yr
    obtain ⟨xr,xt⟩ := mem_inter.mp hx
    have ne : pos b y ≠ pos b x := fun e => lt.ne (congrArg (pos a) (pos_inj b e).symm)
    refine lt_of_le_of_ne (le_of_not_gt fun h => yw ?_) ne
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨ys,yt⟩,x,mem_inter.mpr ⟨(mem_sdiff.mp xr).1,xt⟩,lt,h⟩
  have rev : ∀ x ∈ R ∩ T, ∀ y ∈ R ∩ T, pos a x < pos a y ↔ pos b y < pos b x := by
    intro x hx y hy
    refine ⟨opp x hx y hy,fun h => ?_⟩
    have ne : pos a x ≠ pos a y := fun e => h.ne (congrArg (pos b) (pos_inj a e).symm)
    exact lt_of_le_of_ne (le_of_not_gt fun g => lt_asymm h (opp y hy x hx g)) ne
  obtain ⟨c,cb,back⟩ := extend_reverse rev
  obtain ⟨U,us,tu,ac⟩ := allc c cb
  have few : (U \ W).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xu,xw⟩ := mem_sdiff.mp hx
    obtain ⟨yu,yw⟩ := mem_sdiff.mp hy
    have xr : x ∈ R := mem_sdiff.mpr ⟨us xu,xw⟩
    have yr : y ∈ R := mem_sdiff.mpr ⟨us yu,yw⟩
    rcases lt_trichotomy (pos a x) (pos a y) with h|h|h
    · exact (lt_asymm ((ac x xu y yu).mp h) (back x xr y yr h)).elim
    · exact pos_inj a h
    exact (lt_asymm ((ac y yu x xu).mp h) (back y yr x xr h)).elim
  let V := U ∩ W
  have vs : V ⊆ S ∩ T := inter_subset_right.trans (filter_subset _ _)
  have same : Same a b V :=
    (ac.mono inter_subset_left).trans (cb.mono (vs.trans inter_subset_right))
  have cnt : (U \ W).card + V.card = U.card := card_sdiff_add_card_inter U W
  obtain ⟨x,hx,small⟩ := exists_min_image V (pos a) (card_pos.mp (by omega))
  have ex : earlier x := (mem_filter.mp (mem_inter.mp hx).2).2
  obtain ⟨z,zst,za,zb⟩ := ex
  have first (y) (hy : y ∈ V) : pos a z < pos a y ∧ pos b z < pos b y := by
    have xy := small y hy
    have yx := mt (same y hy x hx).mpr (not_lt_of_ge xy)
    exact ⟨za.trans_le xy,zb.trans_le (le_of_not_gt yx)⟩
  have nz : z ∉ V := fun h => lt_irrefl _ (first _ h).1
  refine ⟨insert z V,insert_subset zst vs,by rw [card_insert_of_notMem nz]; omega,?_⟩
  intro i hi j hj
  rcases mem_insert.mp hi with h|h <;> rcases mem_insert.mp hj with k|k
  · subst i; subst j; simp
  · subst i; exact iff_of_true (first j k).1 (first j k).2
  · subst j; exact iff_of_false (first i h).1.asymm (first i h).2.asymm
  exact same i h j k

end UForced

open Finset UBound

theorem ulam_complete_order_meet {n t : ℕ} (ht : 2 ≤ t) (tn : t ≤ n)
    (F : Fam n) (ha : Anti F (n-t)) (S T : Pool n) (a b : Word n)
    (one : cylinder a (univ \ S) ⊆ F) (two : cylinder b (univ \ T) ⊆ F) :
    ∃ U ⊆ S ∩ T, t ≤ U.card ∧ Same a b U := by
  apply UForced.restrict_order ht
  intro c cb
  have cf : c ∈ F := two (mem_cylinder.mpr (by simpa using cb))
  have inner : ∃ U ⊆ univ ∩ S, t ≤ U.card ∧ Same c a U := by
    apply UForced.restrict_order ht
    intro d da
    have df : d ∈ F := one (mem_cylinder.mpr (by simpa using da))
    obtain ⟨D,sub,sz,same⟩ := deletion c d univ
    have le := dist_of_lcs (ha c cf d df)
    exact ⟨univ \ D,sdiff_subset,by
      rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]; omega,same⟩
  obtain ⟨U,us,tu,ca⟩ := inner
  exact ⟨U,us.trans inter_subset_right,tu,ca.symm⟩
