import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_short_orders_meet

Topic: combinatorics   Node: 1789f249c5ea

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. For the small-support approach to the local step. Uses the order realization in ulam_transitive_chart_count and reverses exterior labels as in the partition argument of arXiv:2612.40620 Section 2.

Let n=d+t. An anticode of Ulam diameter at most d contains all extensions of a fixed order on a set A and all extensions of another on B. If each of A and B has at most 2t−3 labels, the orders have a common subsequence of length t on their intersection.
-/

namespace ULocal
open UBound Finset
variable {n t : ℕ}

/-- For a short prescribed order, insert each extra letter at one of the two ends,
in reverse order throughout. No match of size t with b can use an extra. -/
lemma away (a b : Word n) (S : Pool n) (hs : S.card+3 ≤ 2*t) :
    ∃ c : Word n, Same a c S ∧ ∀ L : Pool n, t ≤ L.card → Same c b L → L ⊆ S := by
  classical
  let P (x : Fin n) := S.filter fun z => pos b z < pos b x
  let key (x : Fin n) :=
    if x ∈ S then n + pos a x
    else if t ≤ (P x).card + 1 then n - 1 - pos b x else 3*n - 1 - pos b x
  have pa (x : Fin n) : pos a x < n := (a.symm x).isLt
  have pb (x : Fin n) : pos b x < n := (b.symm x).isLt
  have mono {x y : Fin n} (h : pos b x < pos b y) : (P x).card ≤ (P y).card :=
    card_le_card fun z hz =>
      mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_trans (mem_filter.mp hz).2 h⟩
  have rev (x : Fin n) (hx : x ∉ S) (y : Fin n) (hy : y ∉ S)
      (h : pos b x < pos b y) : key y < key x := by
    have := mono h
    have bx := pb x
    have by' := pb y
    simp only [key,if_neg hx,if_neg hy]
    split_ifs <;> omega
  have inj : Function.Injective key := by
    intro x y eq
    have ex := pa x
    have ey := pa y
    have fx := pb x
    have fy := pb y
    unfold key at eq
    split_ifs at eq
    all_goals first | exact pos_inj a (by omega) | exact pos_inj b (by omega)
  obtain ⟨c,hc⟩ := UChart.order_of_positions key inj
  refine ⟨c,?_,?_⟩
  · intro x hx y hy
    rw [hc]
    simp [key,hx,hy]
  intro L big same x hx
  by_contra nx
  have rest : L.erase x ⊆ S := by
    intro y hy
    obtain ⟨ne,yl⟩ := mem_erase.mp hy
    by_contra ny
    have diff : pos b x ≠ pos b y := fun e => ne (pos_inj b e).symm
    rcases lt_or_gt_of_ne diff with h|h
    · exact (rev x nx y ny h).not_ge ((hc x y).mp ((same x hx y yl).mpr h)).le
    exact (rev y ny x nx h).not_ge ((hc y x).mp ((same y yl x hx).mpr h)).le
  have bx := pb x
  have size := card_erase_add_one hx
  by_cases tall : t ≤ (P x).card + 1
  · have sub : L.erase x ⊆ S \ P x := by
      intro y hy
      have ys := rest hy
      have ex : key x < key y := by
        simp only [key,if_neg nx,if_pos tall,if_pos ys]
        omega
      have lt := (same x hx y (mem_erase.mp hy).2).mp ((hc x y).mpr ex)
      exact mem_sdiff.mpr ⟨ys,fun h => lt.not_ge (mem_filter.mp h).2.le⟩
    have bd := card_le_card sub
    have := card_sdiff_add_card_eq_card (show P x ⊆ S from filter_subset _ _)
    omega
  have sub : L.erase x ⊆ P x := by
    intro y hy
    have ys := rest hy
    have ay := pa y
    have ex : key y < key x := by
      simp only [key,if_neg nx,if_neg tall,if_pos ys]
      omega
    exact mem_filter.mpr ⟨ys,(same y (mem_erase.mp hy).2 x hx).mp ((hc y x).mpr ex)⟩
  have := card_le_card sub
  omega

end ULocal
open UBound Finset

theorem ulam_short_orders_meet {n d t : ℕ} (size : n = d+t) (F : Fam n)
    (hf : Anti F d) (a b : Word n) (A B : Pool n)
    (ha : A.card+3 ≤ 2*t) (hb : B.card+3 ≤ 2*t)
    (ca : ∀ c, Same a c A → c ∈ F) (cb : ∀ c, Same b c B → c ∈ F) :
    ∃ L ⊆ A ∩ B, t ≤ L.card ∧ Same a b L := by
  classical
  obtain ⟨v,bv,onlyB⟩ := ULocal.away b a B hb
  obtain ⟨w,aw,onlyA⟩ := ULocal.away a v A ha
  have maxd := dist_of_lcs (hf w (ca w aw) v (cb v bv))
  obtain ⟨D,sub,dc,s⟩ := deletion w v univ
  let L := univ \ D
  have tl : t ≤ L.card := by
    unfold L
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]
    omega
  have la := onlyA L tl s
  have av := (aw.mono la).trans s
  have lb := onlyB L tl av.symm
  exact ⟨L,subset_inter la lb,tl,av.trans (bv.mono lb).symm⟩
