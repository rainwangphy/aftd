import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges

/-!
# matching_retention_triple_section

Topic: combinatorics   Node: 8d4fe1bc75fc

Provenance: helper lemma. OP-4566, three-point step for matching_retention_one_triple. The singleton section estimate uses the reflected inequality in arXiv:1801.05471 Lemma 6. Experiment 86720.

Let u, v, w be distinct points outside a finite set W. All edges are nonempty. Suppose W contains no two disjoint edges and W together with the three points contains no three disjoint edges. At most one quarter of the subsets of the enlarged ground set contain two disjoint edges.
-/

namespace Retain.Triple
open Finset
variable {V : Type} [DecidableEq V] {H : Finset (Finset V)} {X Y W : Finset V}
  {u v w : V}

abbrev hit (H : Finset (Finset V)) (v : V) (X : Finset V) := Pack H (insert v X) 1
abbrev two (H : Finset (Finset V)) (u v : V) (X : Finset V) := Pack H (insert u (insert v X)) 2
abbrev three (H : Finset (Finset V)) (u v w : V) (X : Finset V) :=
  Pack H (insert u (insert v (insert w X))) 2

lemma one_trace (hne : ∀ e ∈ H, e.Nonempty) (h0 : ¬Pack H W 2) (v : V) :
    cnt W (fun X => Pack H (insert v X) 2) ≤
    cnt W (fun X => Pack H X 1 ∧ hit H v (W \ X)) := by
  have hA : ∀ ⦃X Y⦄, X ⊆ Y → Pack H X 1 → Pack H Y 1 := fun _ _ hs h => grow h hs
  have hB : ∀ ⦃X Y⦄, X ⊆ Y → hit H v X → hit H v Y :=
    fun _ _ hs h => grow h (insert_subset_insert _ hs)
  refine le_trans ?_ (cube W (fun X => Pack H X 1) (hit H v) hA hB)
  apply cnt_le
  intro X hx h
  obtain ⟨a, ha, _, hax, hr⟩ := peel h (fun hb => h0 (grow hb hx))
  refine ⟨X \ a, mem_powerset.mpr sdiff_subset, hr, extend ha (hne a ha) ?_ pack_zero⟩
  intro i hi
  have := hax hi
  simp only [mem_insert, mem_sdiff]
  exact (mem_insert.mp this).imp_right fun h => ⟨h, fun ht => ht.2 hi⟩

lemma hit_pair (h : two H u v X) : hit H u X ∧ hit H v X := by
  refine ⟨?_, drop h⟩
  unfold two at h
  rw [insert_comm] at h
  exact drop h

lemma hit_three (h : three H u v w X) : hit H u X ∨ hit H v X ∨ hit H w X := by
  by_cases h' : two H v w X
  · exact Or.inr (Or.inl (hit_pair h').1)
  obtain ⟨a,ha,hua,hax,hr⟩ := peel h h'
  by_cases hv : v ∈ a
  · right; right
    apply grow hr
    intro i hi
    obtain ⟨hi, hia⟩ := mem_sdiff.mp hi
    exact (mem_insert.mp hi).resolve_left fun he => hia (he ▸ hv)
  by_cases hw : w ∈ a
  · right; left
    apply grow hr
    intro i hi
    obtain ⟨hi, hia⟩ := mem_sdiff.mp hi
    rcases mem_insert.mp hi with hi | hi
    · exact mem_insert.mpr (Or.inl hi)
    · exact mem_insert.mpr (Or.inr ((mem_insert.mp hi).resolve_left fun he => hia (he ▸ hw)))
  left
  refine extend ha ⟨u,hua⟩ ?_ pack_zero
  intro i hi
  have hi' := hax hi
  simp only [mem_insert] at hi' ⊢
  grind

abbrev val (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

def hits (H : Finset (Finset V)) (u v w : V) (X : Finset V) :=
  val (hit H u X) + val (hit H v X) + val (hit H w X)

def cost (H : Finset (Finset V)) (u v w : V) (X Y : Finset V) :=
  val (two H v w X) + val (two H u w X) + val (two H u v X) + val (three H u v w X) +
    val (Pack H X 1 ∧ hit H u Y) + val (Pack H X 1 ∧ hit H v Y) +
    val (Pack H X 1 ∧ hit H w Y)

lemma val_le (p : Prop) [Decidable p] : val p ≤ 1 := by unfold val; split <;> omega

lemma val_of {p : Prop} [Decidable p] (hp : p) : val p = 1 := if_pos hp

lemma val_not {p : Prop} [Decidable p] (hp : ¬p) : val p = 0 := if_neg hp

lemma opposite (hne : ∀ e ∈ H, e.Nonempty)
    (h : ¬Pack H (insert u (insert v (insert w W))) 3)
    (hu : u ∉ W) (hv : v ∉ W) (hw : w ∉ W) (huv : u ≠ v) (huw : u ≠ w)
    (hx : X ⊆ W) (hy : Y ⊆ W) (hd : Disjoint X Y) :
    ¬ (two H v w X ∧ hit H u Y) := by
  rintro ⟨ht,hs⟩
  have huX : u ∉ X := fun hh => hu (hx hh)
  have hvY : v ∉ Y := fun hh => hv (hy hh)
  have hwY : w ∉ Y := fun hh => hw (hy hh)
  have hd' : Disjoint (insert v (insert w X)) (insert u Y) := by
    simp [disjoint_insert_left, disjoint_insert_right, huv, huw, hvY, hwY, huX, hd]
  exact h (grow (join_pack hne ht hs hd')
    (union_subset ((insert_subset_insert v (insert_subset_insert w hx)).trans (subset_insert _ _))
      (insert_subset_insert u (hy.trans ((subset_insert w W).trans (subset_insert v _))))))


lemma le_one_pair {p q : Prop} [Decidable p] [Decidable q] (h : ¬(p ∧ q)) :
    val p + val q ≤ 1 := by
  by_cases hp : p
  · rw [val_not (fun hq => h ⟨hp,hq⟩), add_zero]
    exact val_le _
  · rw [val_not hp, zero_add]
    exact val_le _

lemma cost_bounds (hne : ∀ e ∈ H, e.Nonempty)
    (h : ¬Pack H (insert u (insert v (insert w W))) 3)
    (hu : u ∉ W) (hv : v ∉ W) (hw : w ∉ W) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hx : X ⊆ W) (hy : Y ⊆ W) (hd : Disjoint X Y) :
    cost H u v w X Y ≤ 4 ∧
      (¬Pack H X 1 → cost H u v w X Y + hits H u v w Y ≤ 4) := by
  have hu' := opposite hne h hu hv hw huv huw hx hy hd
  have hv' := opposite hne (u := v) (v := u) (w := w)
    (by rwa [insert_comm v u]) hv hu hw huv.symm hvw hx hy hd
  have hw' := opposite hne (u := w) (v := u) (w := v)
    (by rwa [insert_comm w u, insert_comm w v]) hw hu hv huw.symm hvw.symm hx hy hd
  have hl := le_one_pair hu'
  have hm := le_one_pair hv'
  have hn := le_one_pair hw'
  have hd' := val_le (three H u v w X)
  unfold cost hits
  by_cases hf : Pack H X 1
  · simp only [hf, true_and, not_true_eq_false, false_implies, and_true]
    omega
  · have hz : val False = 0 := rfl
    simp only [hf, false_and, hz, not_false_eq_true, true_implies]
    omega

lemma cost_zero (hne : ∀ e ∈ H, e.Nonempty)
    (h : ¬Pack H (insert u (insert v (insert w W))) 3)
    (h0 : ¬Pack H W 2)
    (hu : u ∉ W) (hv : v ∉ W) (hw : w ∉ W)
    (hx : X ⊆ W) (hy : Y ⊆ W) (hd : Disjoint X Y) (hf : Pack H Y 1) :
    cost H u v w X Y = 0 := by
  have hn : ¬Pack H X 1 :=
    fun hh => h0 (grow (join_pack hne hh hf hd) (union_subset hx hy))
  have h3 : ¬three H u v w X := by
    intro hh
    have hd' : Disjoint (insert u (insert v (insert w X))) Y := by
      simp only [disjoint_insert_left]
      exact ⟨fun ht => hu (hy ht), fun ht => hv (hy ht), fun ht => hw (hy ht), hd⟩
    exact h (grow (join_pack hne hh hf hd') (union_subset
      (insert_subset_insert _ (insert_subset_insert _ (insert_subset_insert _ hx)))
      (hy.trans ((subset_insert w W).trans ((subset_insert v _).trans (subset_insert u _))))))
  have h1 : ¬two H v w X := fun ht => h3 (grow ht (subset_insert _ _))
  have h2 : ¬two H u w X :=
    fun ht => h3 (grow ht (insert_subset_insert _ (subset_insert _ _)))
  have h4 : ¬two H u v X := fun ht =>
    h3 (grow ht (insert_subset_insert _ (insert_subset_insert _ (subset_insert _ _))))
  simp [cost, val, h1, h2, h3, h4, hn]

lemma cost_small (hf : ¬Pack H X 1) :
    (cost H u v w X Y = 0 ∨ 1 ≤ hits H u v w X) ∧
    (cost H u v w X Y ≤ 2 ∨ hits H u v w X = 3) := by
  have h0 : ¬three H u v w X → cost H u v w X Y = 0 := by
    intro h
    have h1 : ¬two H v w X := fun ht => h (grow ht (subset_insert _ _))
    have h2 : ¬two H u w X :=
      fun ht => h (grow ht (insert_subset_insert _ (subset_insert _ _)))
    have h4 : ¬two H u v X := fun ht =>
      h (grow ht (insert_subset_insert _ (insert_subset_insert _ (subset_insert _ _))))
    simp [cost, val, h1, h2, h, h4, hf]
  by_cases ht : three H u v w X
  · constructor
    · right
      unfold hits
      rcases hit_three ht with hi | hi | hi
      · rw [val_of hi]; omega
      · rw [val_of hi]; omega
      · rw [val_of hi]; omega
    · have h1 := val_le (two H v w X)
      have h2 := val_le (two H u w X)
      have h3 := val_le (two H u v X)
      have hz : val False = 0 := rfl
      simp only [cost, hf, false_and, hz, val_of ht, add_zero]
      by_cases hu : hit H u X
      · by_cases hv : hit H v X
        · by_cases hw : hit H w X
          · right; simp [hits,val_of hu,val_of hv,val_of hw]
          · left
            rw [val_not (show ¬two H v w X from fun h => hw (hit_pair h).2),
              val_not (show ¬two H u w X from fun h => hw (hit_pair h).2)]
            omega
        · left
          rw [val_not (show ¬two H v w X from fun h => hv (hit_pair h).1),
            val_not (show ¬two H u v X from fun h => hv (hit_pair h).2)]
          omega
      · left
        rw [val_not (show ¬two H u w X from fun h => hu (hit_pair h).1),
          val_not (show ¬two H u v X from fun h => hu (hit_pair h).1)]
        omega
  · simp [h0 ht]

lemma pair_cost (hne : ∀ e ∈ H, e.Nonempty)
    (h : ¬Pack H (insert u (insert v (insert w W))) 3)
    (h0 : ¬Pack H W 2)
    (hu : u ∉ W) (hv : v ∉ W) (hw : w ∉ W) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hx : X ⊆ W) (hy : Y ⊆ W) (hd : Disjoint X Y) :
    cost H u v w X Y + cost H u v w Y X ≤ 4 := by
  have h1 := cost_bounds hne h hu hv hw huv huw hvw hx hy hd
  have h2 := cost_bounds hne h hu hv hw huv huw hvw hy hx hd.symm
  by_cases ha : Pack H X 1
  · rw [cost_zero hne h h0 hu hv hw hy hx hd.symm ha, add_zero]
    exact h1.1
  by_cases hb : Pack H Y 1
  · rw [cost_zero hne h h0 hu hv hw hx hy hd hb, zero_add]
    exact h2.1
  have ha' := cost_small (Y := Y) (u := u) (v := v) (w := w) ha
  have hb' := cost_small (Y := X) (u := u) (v := v) (w := w) hb
  have hx' := h1.2 ha
  have hy' := h2.2 hb
  omega


lemma tally (hne : ∀ e ∈ H, e.Nonempty)
    (h : ¬Pack H (insert u (insert v (insert w W))) 3)
    (h0 : ¬Pack H W 2)
    (hu : u ∉ W) (hv : v ∉ W) (hw : w ∉ W) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (∑ X ∈ W.powerset, cost H u v w X (W \ X)) ≤ 2 * 2 ^ W.card := by
  have heq : (∑ X ∈ W.powerset, cost H u v w X (W \ X)) =
      ∑ X ∈ W.powerset, cost H u v w (W \ X) X := by
    refine sum_bij' (fun X _ => W \ X) (fun X _ => W \ X)
      (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ hx => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx))
      (fun _ hx => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx)) ?_
    intro X hx
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx)]
  have hc : (∑ X ∈ W.powerset, (cost H u v w X (W \ X) + cost H u v w (W \ X) X)) ≤
      ∑ _X ∈ W.powerset, (4 : ℕ) :=
    sum_le_sum fun X hx => pair_cost hne h h0 hu hv hw huv huw hvw
      (mem_powerset.mp hx) sdiff_subset disjoint_sdiff_self_right
  rw [sum_add_distrib, ← heq, sum_const, card_powerset, smul_eq_mul] at hc
  omega

end Retain.Triple

open Finset Retain Retain.Triple in
theorem matching_retention_triple_section {V : Type} [DecidableEq V] (H : Finset (Finset V))
    (W : Finset V) (u v w : V)
    (hu : u ∉ W) (hv : v ∉ W) (hw : w ∉ W) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hne : ∀ e ∈ H, e.Nonempty)
    (h : ¬Pack H (insert u (insert v (insert w W))) 3)
    (h0 : ¬Pack H W 2) :
    4 * total H (insert u (insert v (insert w W))) 2 ≤ 2 ^ (insert u (insert v (insert w W))).card := by
  have hu' : u ∉ insert v (insert w W) := by simp [huv,huw,hu]
  have hv' : v ∉ insert w W := by simp [hvw,hv]
  have t := tally hne h h0 hu hv hw huv huw hvw
  have t1 := one_trace hne h0 u
  have t2 := one_trace hne h0 v
  have t3 := one_trace hne h0 w
  have z := cnt_no h0
  unfold total at z ⊢
  rw [cnt_insert hu', cnt_insert hv', cnt_insert hv', cnt_insert hw, cnt_insert hw,
    cnt_insert hw, cnt_insert hw, card_insert_of_notMem hu', card_insert_of_notMem hv',
    card_insert_of_notMem hw, pow_succ, pow_succ, pow_succ]
  simp only [cost, two, three, Retain.Triple.val, cnt, card_filter, sum_add_distrib] at t t1 t2 t3 z ⊢
  omega
