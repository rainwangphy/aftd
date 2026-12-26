import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIndepTradeoffFlow
import AFTD.Kb.Tcs.GraphIndepTradeoffRadius
import AFTD.Kb.Tcs.GraphIndepTradeoffBranchMono
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# graph_indep_tradeoff_ordered_bound

Topic: graphs   Node: ad0eee6e5682

Provenance: helper lemma. Step toward graph_indep_complement_growth_tradeoff (OP-4254), motivated by arXiv:1808.03932, §8.2 and final Problem 13.7.

Suppose every edge jk of a graph on Fin n can be shifted to ik for i < j and i ≠ k, where n ≥ 1. Suppose it and its complement have nonnegative deletion families vanishing on the full set at positive parameters at most r and s respectively. For nonnegative X = 1/r − 1 and Y = 1/s − 1, min{X+Y exp(−X/Y), Y+X exp(−Y/X)} ≤ n−1.
-/

namespace ComplementTrade
open Finset
variable {n : ℕ}

lemma bridge_cut {G : SimpleGraph (Fin n)} (ho : Ordered G)
    (T : Finset (Fin n)) (ht : T.Nonempty) :
    ∃ x ∈ T, (∀ y ∈ T.erase x, G.Adj x y) ∨ (∀ y ∈ T.erase x, Gᶜ.Adj x y) := by
  let i := T.min' ht
  let j := T.max' ht
  by_cases hij : G.Adj i j
  · refine ⟨i, T.min'_mem ht, Or.inl ?_⟩
    intro y hy
    obtain ⟨hne,hyT⟩ := mem_erase.mp hy
    rcases (show y ≤ j from T.le_max' y hyT).eq_or_lt with rfl|hlt
    · exact hij
    exact (ho y j i hlt hne hij.symm).symm
  · refine ⟨j, T.max'_mem ht, Or.inr ?_⟩
    intro y hy
    obtain ⟨hne,hyT⟩ := mem_erase.mp hy
    refine (G.compl_adj j y).mpr ⟨hne.symm,fun he => hij ?_⟩
    rcases (show i ≤ y from T.min'_le y hyT).eq_or_lt with rfl|hlt
    · exact he.symm
    have hij' : i ≠ j := (hlt.trans_le (T.le_max' y hyT)).ne
    exact ho i y j hlt hij' he.symm

lemma bridge_sub {G : SimpleGraph (Fin n)} {r u : ℝ} {W : Finset (Fin n) → ℝ}
    (hr : 0 < r) (hw : Rec G r W) {T : Finset (Fin n)} {x : Fin n} (hx : x ∉ T)
    (ha : ∀ y ∈ T, G.Adj x y) (hu : u ≤ W T / r) :
    u - 1 ≤ W (insert x T) / r := by
  classical
  have he : T \ hood G x = ∅ := sdiff_eq_empty_iff_subset.mpr (fun y hy =>
    mem_filter.mpr ⟨mem_univ _, Or.inr (ha y hy)⟩)
  rw [hw.2 T x hx, he, hw.1, mul_one, sub_div, div_self hr.ne']
  exact sub_le_sub_right hu _

lemma bridge_mul {G : SimpleGraph (Fin n)} {r u : ℝ} {W : Finset (Fin n) → ℝ}
    (hr : 0 < r) (hp : 0 < r⁻¹ - 1) (hw : Rec G r W) (hnw : ∀ T, 0 ≤ W T)
    {T : Finset (Fin n)} {x : Fin n} (hx : x ∉ T)
    (ha : ∀ y ∈ T, Gᶜ.Adj x y) (hu : u ≤ W T / r) :
    u * Real.exp (-(1 / (r⁻¹ - 1))) ≤ W (insert x T) / r := by
  classical
  have he : T \ hood G x = T := by
    apply sdiff_eq_self_of_disjoint
    refine disjoint_left.mpr ?_
    intro y hy h
    obtain ⟨hne,hno⟩ := (G.compl_adj x y).mp (ha y hy)
    exact hno ((mem_filter.mp h).2.resolve_left hne)
  let X := r⁻¹ - 1
  have hX : 0 < X := hp
  have hrel : (X + 1) * r = 1 := by simp [X,hr.ne']
  have hprod : X * r = 1 - r := by linarith only [hrel]
  have he' : Real.exp (-(1 / X)) ≤ 1 - r := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), ← hprod]
    calc
      (1 : ℝ) = X * r * (1 / X + 1) := by
        conv => lhs; rw [← hrel]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_nonneg hX.le hr.le)
  rw [hw.2 T x hx, he]
  calc
    _ ≤ W T / r * Real.exp (-(1 / X)) := mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
    _ ≤ W T / r * (1 - r) := mul_le_mul_of_nonneg_left he' (div_nonneg (hnw T) hr.le)
    _ = _ := by ring

lemma bridge {G : SimpleGraph (Fin n)} (hn : 1 ≤ n) (ho : Ordered G) {r s : ℝ}
    {W V : Finset (Fin n) → ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < r⁻¹ - 1) (hy : 0 < s⁻¹ - 1) (hw : Rec G r W) (hv : Rec Gᶜ s V)
    (hnw : ∀ T, 0 ≤ W T) (hnv : ∀ T, 0 ≤ V T) (hew : W univ = 0) (hev : V univ = 0) :
    ∃ w : List (Bool × ℝ), (∀ d ∈ w, 0 ≤ d.2) ∧ cost w = (n : ℝ) - 1 ∧
      run (r⁻¹ - 1) (s⁻¹ - 1) (r⁻¹ - 1, s⁻¹ - 1) w ≤ (0,0) := by
  let X := r⁻¹ - 1
  let Y := s⁻¹ - 1
  have aux (A : Finset (Fin n)) (ha : A.Nonempty) :
      ∃ w : List (Bool × ℝ), (∀ d ∈ w, 0 ≤ d.2) ∧ cost w = (A.card : ℝ) - 1 ∧
        run X Y (X,Y) w ≤ (W A / r, V A / s) := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      obtain ⟨x,hxA,had⟩ := bridge_cut ho A ha
      have hno := notMem_erase x A
      rcases (A.erase x).eq_empty_or_nonempty with he|hne
      · rw [← insert_erase hxA, he]
        refine ⟨[],by simp,by simp [cost],?_⟩
        change (X,Y) ≤ (W (insert x ∅) / r, V (insert x ∅) / s)
        rw [hw.2 ∅ x (notMem_empty _), hv.2 ∅ x (notMem_empty _)]
        simp only [empty_sdiff, hw.1, hv.1, mul_one, sub_div, div_self hr.ne', div_self hs.ne',
          one_div]
        exact le_rfl
      obtain ⟨w,hwpos,hc,hu⟩ := ih _ (erase_ssubset hxA) hne
      have next (d : Bool) (hd : step X Y (run X Y (X,Y) w) (d,1) ≤
          (W (insert x (A.erase x)) / r, V (insert x (A.erase x)) / s)) :
          ∃ v : List (Bool × ℝ), (∀ b ∈ v, 0 ≤ b.2) ∧ cost v = (A.card : ℝ) - 1 ∧
            run X Y (X,Y) v ≤ (W A / r,V A / s) := by
        refine ⟨w ++ [(d,1)],?_,?_,?_⟩
        · intro b hb
          rcases List.mem_append.mp hb with hb|hb
          · exact hwpos b hb
          rw [List.mem_singleton.mp hb]
          exact zero_le_one
        · have hcard : ((A.erase x).card : ℝ) + 1 = A.card := by
            exact_mod_cast card_erase_add_one hxA
          rw [cost, List.map_append, List.sum_append]
          change cost w + [1].sum = _
          rw [hc,List.sum_singleton]
          linarith only [hcard]
        · rw [insert_erase hxA] at hd
          simpa only [run, List.foldl_append, List.foldl_cons, List.foldl_nil] using hd
      rcases had with h|h
      · apply next true
        have h' : ∀ y ∈ A.erase x, Gᶜᶜ.Adj x y := by simpa only [compl_compl] using h
        exact ⟨bridge_sub hr hw hno h hu.1,bridge_mul hs hy hv hnv hno h' hu.2⟩
      · apply next false
        exact ⟨bridge_mul hr hx hw hnw hno h hu.1,bridge_sub hs hv hno h hu.2⟩
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  simpa only [card_univ,Fintype.card_fin,hew,hev,zero_div] using aux univ hu
end ComplementTrade

open ComplementTrade in
theorem graph_indep_tradeoff_ordered_bound {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)}
    (ho : Ordered G) {r s : ℝ} (hr : Good G r) (hs : Good Gᶜ s)
    (hX : 0 ≤ r⁻¹ - 1) (hY : 0 ≤ s⁻¹ - 1) :
    let X := r⁻¹ - 1
    let Y := s⁻¹ - 1
    min (X + Y * Real.exp (-(X / Y))) (Y + X * Real.exp (-(Y / X))) ≤ (n : ℝ) - 1 := by
  obtain ⟨u,W,hu,hur,hw,hew,hnw⟩ := hr
  obtain ⟨v,V,hv,hvs,ht,hev,hnv⟩ := hs
  obtain ⟨hx,hxn⟩ := bounds hn hu hw hew hnw
  obtain ⟨hy,hyn⟩ := bounds hn hv ht hev hnv
  have hx' : r⁻¹ - 1 ≤ u⁻¹ - 1 := sub_le_sub_right (by simpa only [one_div] using one_div_le_one_div_of_le hu hur) _
  have hy' : s⁻¹ - 1 ≤ v⁻¹ - 1 := sub_le_sub_right (by simpa only [one_div] using one_div_le_one_div_of_le hv hvs) _
  refine (min_le_min (graph_indep_tradeoff_branch_mono hX hY hx' hy')
    (graph_indep_tradeoff_branch_mono hY hX hy' hx')).trans ?_
  rcases hx.eq_or_lt with h|hx
  · apply min_le_of_right_le
    rwa [← h,zero_mul,add_zero]
  rcases hy.eq_or_lt with h|hy
  · apply min_le_of_left_le
    rwa [← h,zero_mul,add_zero]
  obtain ⟨w,hwpos,hc,hf⟩ := bridge hn ho hu hv hx hy hw ht hnw hnv hew hev
  exact (graph_indep_tradeoff_flow hx hy w hwpos hf).trans_eq hc
