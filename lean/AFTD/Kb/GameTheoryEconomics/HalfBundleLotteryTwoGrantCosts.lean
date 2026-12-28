import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOfDeadlineSelection
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# half_bundle_lottery_two_grant_costs

Topic: fair_division   Node: 2c87f6737452

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1 on unconditional success, and half_bundle_lottery_of_deadline_selection and half_bundle_lottery_symmetric_costs for earlier cost-based criteria. This uses integer price ranks and a common random rounding of starting times.

Let n be positive. There are exactly n agents and m goods for some natural m. Each of these n agents has a monotone nonnegative valuation and exactly n equally likely request labels. Fix a request map req assigning a set of goods to each pair of an agent and a label. For each agent i let p_i be a probability distribution on sets of goods with p_i(S) equal to the number of labels j with req(i,j)=S, divided by n. A good appears with probability at most 1/n for each agent. Give goods common nonnegative costs and each agent a threshold equal to one or K, where K is any real number at least one. In every supported request, deleting any subset costing strictly less than the agent’s threshold leaves a subset costing at most the threshold that achieves at least half the original value. Then there is a joint lottery preserving the request distributions and assigning pairwise disjoint subsets of the requests, with conditional probability of half value at least 6/7 on every supported request.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

namespace HalfSlots
open Finset
open scoped Classical
noncomputable section

variable {a b n : ℕ}

def before (K : ℝ) (m : Fin (7*n)) (i : Fin a) (j : Fin b) : Prop :=
  7*n*(j.val+1) ≤ 6*b*(⌊((i.val+1 : ℕ) : ℝ)/K⌋₊ + j.val) + m.val

def start (K : ℝ) (m : Fin (7*n)) : Fin a ⊕ Fin b → ℝ :=
  Sum.elim
    (fun i => (i.val : ℝ) + K * (((univ : Finset (Fin b)).filter (before K m i)).card : ℝ))
    (fun j => K * j.val +
      (((univ : Finset (Fin a)).filter (fun i => ¬ before K m i j)).card : ℝ))

lemma before_left {K : ℝ} (hk : 1 ≤ K) {m : Fin (7*n)}
    {i i' : Fin a} {j : Fin b} (hi : i ≤ i') (h : before K m i j) :
    before K m i' j := by
  have hi' : ((i.val+1 : ℕ) : ℝ) ≤ ((i'.val+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (show i.val ≤ i'.val from hi) 1
  unfold before at *
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right hi'
      (zero_le_one.trans hk))) _)) _)

lemma before_right {K : ℝ} (hn : a+b=n) {m : Fin (7*n)}
    {i : Fin a} {j j' : Fin b} (hj : j ≤ j') (h : before K m i j') :
    before K m i j := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show j.val ≤ j'.val from hj)
  unfold before at h ⊢
  rw [hd] at h
  nlinarith only [h, Nat.mul_le_mul_right d (show 6*b ≤ 7*n by omega)]

lemma length_bound {K : ℝ} (hk : 1 ≤ K)
    (D : Finset (Fin a ⊕ Fin b)) (S : Finset (Fin a)) (T : Finset (Fin b))
    (left : ∀ i, Sum.inl i ∈ D → i ∈ S) (right : ∀ j, Sum.inr j ∈ D → j ∈ T) :
    (∑ y ∈ D, Sum.elim (fun _ => (1:ℝ)) (fun _ => K) y) ≤
      (S.card : ℝ) + K * T.card := by
  let f : Fin a ⊕ Fin b → ℝ :=
    Sum.elim (fun i => if i ∈ S then (1:ℝ) else 0) (fun j => if j ∈ T then K else 0)
  calc
    _ = ∑ y ∈ D, f y := by
      refine sum_congr rfl ?_
      rintro (i|j) hy
      · simp [f, left i hy]
      · simp [f, right j hy]
    _ ≤ ∑ y, f y := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ D)
      rintro (i|j) _ _
      · simp only [f, Sum.elim_inl]
        split <;> norm_num
      · simp only [f, Sum.elim_inr]
        split <;> linarith
    _ = _ := by
      simp [f, Fintype.sum_sum_type, ← sum_filter, filter_mem_eq_inter, mul_comm]

lemma start_order {K : ℝ} (hk : 1 ≤ K) (hn : a+b=n) (m : Fin (7*n))
    (Q : Finset (Fin a ⊕ Fin b)) (hne : Q.Nonempty) :
    ∃ x ∈ Q, (∑ y ∈ Q.erase x, Sum.elim (fun _ => (1:ℝ)) (fun _ => K) y) ≤
      start K m x := by
  let R := univ.filter (fun j : Fin b => Sum.inr j ∈ Q)
  let S := univ.filter (fun i : Fin a => Sum.inl i ∈ Q)
  by_cases late : ∃ j : Fin b, Sum.inr j ∈ Q ∧
      ∀ i : Fin a, Sum.inl i ∈ Q → ¬ before K m i j
  · obtain ⟨j,hj,after⟩ := late
    have jr : j ∈ R := mem_filter.mpr ⟨mem_univ _, hj⟩
    have rn : R.Nonempty := ⟨j,jr⟩
    let t := R.max' rn
    have ht : Sum.inr t ∈ Q := (mem_filter.mp (R.max'_mem rn)).2
    have dl (i) (h : Sum.inl i ∈ Q.erase (Sum.inr t)) :
        i ∈ univ.filter (fun i : Fin a => ¬ before K m i t) := by
      refine mem_filter.mpr ⟨mem_univ _,fun hi => ?_⟩
      exact after i (mem_erase.mp h).2 (before_right hn (R.le_max' j jr) hi)
    have dr (k) (h : Sum.inr k ∈ Q.erase (Sum.inr t)) : k ∈ Iio t := by
      have kr : k ∈ R := mem_filter.mpr ⟨mem_univ _, (mem_erase.mp h).2⟩
      apply mem_Iio.mpr
      exact lt_of_le_of_ne (R.le_max' k kr) (fun e => (mem_erase.mp h).1 (by rw [e]))
    refine ⟨Sum.inr t, ht, ?_⟩
    simpa only [start, Sum.elim_inr, Fin.card_Iio, add_comm] using
      length_bound hk (Q.erase (Sum.inr t)) _ _ dl dr
  · have prev (j : Fin b) (hj : Sum.inr j ∈ Q) :
        ∃ i : Fin a, Sum.inl i ∈ Q ∧ before K m i j := by
      by_contra no
      exact late ⟨j,hj,fun i hi hb => no ⟨i,hi,hb⟩⟩
    have sn : S.Nonempty := by
      obtain ⟨x,h⟩ := hne
      rcases x with i | j
      · exact ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      · obtain ⟨i,hi,_⟩ := prev j h
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    let t := S.max' sn
    have ht : Sum.inl t ∈ Q := (mem_filter.mp (S.max'_mem sn)).2
    have dl (i) (h : Sum.inl i ∈ Q.erase (Sum.inl t)) : i ∈ Iio t := by
      have is : i ∈ S := mem_filter.mpr ⟨mem_univ _, (mem_erase.mp h).2⟩
      apply mem_Iio.mpr
      exact lt_of_le_of_ne (S.le_max' i is) (fun e => (mem_erase.mp h).1 (by rw [e]))
    have dr (j) (h : Sum.inr j ∈ Q.erase (Sum.inl t)) :
        j ∈ univ.filter (before (b:=b) K m t) := by
      obtain ⟨i,hi,hb⟩ := prev j (mem_erase.mp h).2
      have is : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi⟩
      exact mem_filter.mpr ⟨mem_univ _, before_left hk (S.le_max' i is) hb⟩
    refine ⟨Sum.inl t, ht, ?_⟩
    simpa only [start, Sum.elim_inl, Fin.card_Iio] using
      length_bound hk (Q.erase (Sum.inl t)) _ _ dl dr

lemma long_early {K : ℝ} (hk : 1 ≤ K) (hn : a+b=n)
    (m : Fin (7*n)) (j : Fin b) (t : ℕ)
    (hit : 7*n*(j.val+1) ≤ 6*b*t + m.val) :
    start (a:=a) K m (Sum.inr j) < K * t := by
  have hp : 0 < K := lt_of_lt_of_le zero_lt_one hk
  have jt : j.val < t := by
    by_contra! ge
    have bound := Nat.mul_le_mul (show 6*b ≤ 7*n by omega) ge
    rw [Nat.mul_add, Nat.mul_one] at hit
    have hm := m.isLt
    omega
  let D := univ.filter (fun i : Fin a => ¬ before K m i j)
  have early (i : Fin a) (h : i ∈ D) :
      ((i.val+1 : ℕ) : ℝ) < K * ((t:ℝ) - j.val) := by
    let z := ((i.val+1 : ℕ) : ℝ)/K
    have bound : ⌊z⌋₊ + j.val < t := by
      by_contra! ge
      exact (mem_filter.mp h).2 (hit.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ ge) _))
    have br : (⌊z⌋₊ : ℝ) + (j.val:ℝ) + 1 ≤ (t:ℝ) := by
      exact_mod_cast (show ⌊z⌋₊ + j.val + 1 ≤ t from bound)
    have zz : z < (t:ℝ) - j.val := by linarith only [br, Nat.lt_floor_add_one z]
    rw [mul_comm]
    exact (div_lt_iff₀ hp).mp zz
  have dc : (D.card : ℝ) < K * ((t:ℝ) - j.val) := by
    by_cases ne : D.Nonempty
    · let i := D.max' ne
      have card : D.card ≤ i.val+1 := by
        refine le_trans ?_ (card_range (i.val+1)).le
        refine card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
        exact fun k hk' => mem_range.mpr (Nat.lt_succ_of_le (D.le_max' k hk'))
      have hc : (D.card : ℝ) ≤ ((i.val+1 : ℕ) : ℝ) := by exact_mod_cast card
      exact lt_of_le_of_lt hc (early i (D.max'_mem ne))
    · rw [not_nonempty_iff_eq_empty.mp ne, card_empty, Nat.cast_zero]
      exact mul_pos hp (sub_pos.mpr (by exact_mod_cast jt))
  change K * (j.val:ℝ) + (D.card:ℝ) < K * t
  linarith only [dc]

lemma grid_count (b N M : ℕ) (hm : M ≤ b*N) :
    M = ∑ j : Fin b, (univ.filter (fun m : Fin N => N*(j.val+1) ≤ M + m.val)).card := by
  let e : Fin b × Fin N ≃ Fin (b*N) :=
    (Equiv.prodCongr (Equiv.refl _) Fin.revPerm).trans finProdFinEquiv
  have idx (j : Fin b) (m : Fin N) :
      (e (j,m)).val < M ↔ N*(j.val+1) ≤ M + m.val := by
    change (Fin.rev m).val + N*j.val < M ↔ _
    rw [Fin.val_rev, Nat.mul_add, Nat.mul_one]
    have h := m.isLt
    omega
  calc
    M = (univ.filter (fun u : Fin (b*N) => u.val < M)).card := by
      rw [Fin.card_filter_val_lt, min_eq_right hm]
    _ = _ := by
      rw [Finset.card_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [idx, Finset.card_filter]

lemma long_slots {K : ℝ} (hk : 1 ≤ K) (hn : a+b=n) (t : ℕ) (ht : t ≤ n) :
    (6:ℝ)*b*t*Fintype.card (Fin (7*n)) ≤
      7*n*(∑ j : Fin b, ((univ.filter
        (fun m : Fin (7*n) => start (a:=a) K m (Sum.inr j) < K * t)).card : ℝ)) := by
  have cap : 6*b*t ≤ b*(7*n) := by
    nlinarith only [Nat.mul_le_mul_left (6*b) ht, Nat.zero_le (b*n)]
  have raw : 6*b*t ≤ ∑ j : Fin b, (univ.filter
      (fun m : Fin (7*n) => start (a:=a) K m (Sum.inr j) < K * t)).card := by
    refine (grid_count b (7*n) (6*b*t) cap).le.trans (sum_le_sum ?_)
    intro j _
    apply card_le_card
    intro m hm
    exact mem_filter.mpr ⟨mem_univ _, long_early hk hn m j t (mem_filter.mp hm).2⟩
  have real_bound : (6:ℝ)*b*t ≤ ∑ j : Fin b, ((univ.filter
      (fun m : Fin (7*n) => start (a:=a) K m (Sum.inr j) < K * t)).card : ℝ) := by
    exact_mod_cast raw
  rw [Fintype.card_fin]
  push_cast
  rw [mul_comm ((6:ℝ)*b*t)]
  exact mul_le_mul_of_nonneg_left real_bound (by positivity)

end
end HalfSlots

namespace HalfSlots
open Finset
open scoped Classical
noncomputable section

def Good {ι X : Type} [DecidableEq ι] (start : X → ι → ℝ) (k : ι → ℝ) : Prop :=
  ∀ x (Q : Finset ι), Q.Nonempty → ∃ i ∈ Q, (∑ j ∈ Q.erase i, k j) ≤ start x i

def Early {ι X : Type} [Fintype X] (start : X → ι → ℝ) (k : ι → ℝ) (n : ℕ) : Prop :=
  ∀ i (t : ℕ), t ≤ n →
    (6 : ℝ) * t * Fintype.card X ≤
      (7 : ℝ) * n * ((univ.filter (fun x : X => start x i < k i * t)).card : ℝ)

lemma good_relabel {ι κ X : Type} [DecidableEq ι] [DecidableEq κ]
    {start : X → κ → ℝ} {w : κ → ℝ} (hg : Good start w)
    (p : ι ≃ κ) {k : ι → ℝ} (hw : ∀ i, w (p i) = k i) :
    Good (fun x i => start x (p i)) k := by
  intro x Q hQ
  obtain ⟨j,hj,bound⟩ := hg x (Q.map p.toEmbedding) (map_nonempty.mpr hQ)
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  refine ⟨i,hi,?_⟩
  rw [← map_erase, sum_map] at bound
  simpa only [Equiv.toEmbedding_apply, hw] using bound

-- Every index has the same total over the family of relabelings.
lemma shuffle_sum {G : Type} [Fintype G] {m : ℕ}
    (ρ : G → Equiv.Perm (Fin m))
    (move : ∀ i j : Fin m, ∃ d : G ≃ G, ∀ g, ρ (d g) i = ρ g j)
    (H : Fin m → ℝ) (i : Fin m) :
    (m : ℝ) * (∑ g, H (ρ g i)) = (Fintype.card G : ℝ) * (∑ j, H j) := by
  have shift (j : Fin m) : (∑ g, H (ρ g j)) = ∑ g, H (ρ g i) := by
    obtain ⟨d,hd⟩ := move i j
    exact Fintype.sum_equiv d _ _ (fun g => congrArg H (hd g).symm)
  calc
    _ = ∑ _j : Fin m, ∑ g, H (ρ g i) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ j, ∑ g, H (ρ g j) := sum_congr rfl fun j _ => (shift j).symm
    _ = ∑ _g : G, ∑ j, H j := by
      rw [sum_comm]
      exact sum_congr rfl fun g _ => Equiv.sum_comp (ρ g) H
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

lemma shuffle_early {G X : Type} [Fintype G] [Fintype X] {m n t : ℕ}
    (ρ : G → Equiv.Perm (Fin m))
    (move : ∀ i j : Fin m, ∃ d : G ≃ G, ∀ g, ρ (d g) i = ρ g j)
    (u : X → Fin m → ℝ) (v : ℝ)
    (avg : (6 : ℝ) * m * t * Fintype.card X ≤
      (7 : ℝ) * n * (∑ j : Fin m, ((univ.filter (fun x : X => u x j < v)).card : ℝ)))
    (i : Fin m) :
    (6 : ℝ) * t * Fintype.card (G × X) ≤
      (7 : ℝ) * n * ((univ.filter (fun y : G × X => u y.2 (ρ y.1 i) < v)).card : ℝ) := by
  let H (j : Fin m) : ℝ := (univ.filter (fun x : X => u x j < v)).card
  have count :
      ((univ.filter (fun y : G × X => u y.2 (ρ y.1 i) < v)).card : ℝ) =
        ∑ g, H (ρ g i) := by
    simp only [H, natCast_card_filter, Fintype.sum_prod_type]
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [count, Fintype.card_prod, Nat.cast_mul]
  apply le_of_mul_le_mul_left _ hm
  calc
    _ = (Fintype.card G : ℝ) * ((6 : ℝ) * m * t * Fintype.card X) := by ring
    _ ≤ (Fintype.card G : ℝ) * ((7 : ℝ) * n * (∑ j, H j)) :=
      mul_le_mul_of_nonneg_left avg (by positivity)
    _ = 7 * (n : ℝ) * ((Fintype.card G : ℝ) * (∑ j, H j)) := by ring
    _ = _ := by rw [← shuffle_sum ρ move H i]; ring

-- The two permutations preserve every duration, including when one side is empty.
theorem shuffle {a b n : ℕ} (e : Fin n ≃ Fin a ⊕ Fin b)
    (k : Fin n → ℝ) {K : ℝ} (_hK : 0 < K)
    (ka : ∀ i : Fin a, k (e.symm (.inl i)) = 1)
    (kb : ∀ i : Fin b, k (e.symm (.inr i)) = K)
    {X : Type} [Fintype X] [Nonempty X] (start : X → Fin a ⊕ Fin b → ℝ)
    (hg : Good start (Sum.elim (fun _ => 1) (fun _ => K)))
    (left : ∀ t : ℕ, t ≤ n → (6 : ℝ) * a * t * Fintype.card X ≤
      (7 : ℝ) * n * (∑ i : Fin a,
        ((univ.filter (fun x : X => start x (.inl i) < 1 * (t : ℝ))).card : ℝ)))
    (right : ∀ t : ℕ, t ≤ n → (6 : ℝ) * b * t * Fintype.card X ≤
      (7 : ℝ) * n * (∑ i : Fin b,
        ((univ.filter (fun x : X => start x (.inr i) < K * t)).card : ℝ))) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (start' : Y → Fin n → ℝ),
      Good start' k ∧ Early start' k n := by
  let G := Equiv.Perm (Fin a) × Equiv.Perm (Fin b)
  let p (g : G) := e.trans (Equiv.sumCongr g.1 g.2)
  let s (y : G × X) (i : Fin n) := start y.2 (p y.1 i)
  have hp (g : G) (i : Fin n) :
      Sum.elim (fun _ : Fin a => (1 : ℝ)) (fun _ : Fin b => K) (p g i) = k i := by
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    cases j with
    | inl j => rw [ka]; simp [p, Equiv.sumCongr_apply]
    | inr j => rw [kb]; simp [p, Equiv.sumCongr_apply]
  refine ⟨G × X, inferInstance, inferInstance, s, ?_, ?_⟩
  · intro y Q hQ
    exact good_relabel hg (p y.1) (hp y.1) y.2 Q hQ
  · intro i t ht
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    cases j with
    | inl j =>
      have move (u v : Fin a) : ∃ d : G ≃ G, ∀ g : G, (d g).1 u = g.1 v := by
        refine ⟨Equiv.mulRight ((Equiv.swap u v, 1) : G), fun g => ?_⟩
        change g.1 ((Equiv.swap u v) u) = g.1 v
        rw [Equiv.swap_apply_left]
      have h := shuffle_early (X := X) (n := n) (t := t) (fun g : G => g.1) move
        (fun x i => start x (.inl i)) (1 * (t : ℝ)) (left t ht) j
      simpa only [s, p, ka, Equiv.trans_apply, Equiv.apply_symm_apply,
        Equiv.sumCongr_apply, Sum.map_inl] using h
    | inr j =>
      have move (u v : Fin b) : ∃ d : G ≃ G, ∀ g : G, (d g).2 u = g.2 v := by
        refine ⟨Equiv.mulRight ((1, Equiv.swap u v) : G), fun g => ?_⟩
        change g.2 ((Equiv.swap u v) u) = g.2 v
        rw [Equiv.swap_apply_left]
      have h := shuffle_early (X := X) (n := n) (t := t) (fun g : G => g.2) move
        (fun x i => start x (.inr i)) (K * t) (right t ht) j
      simpa only [s, p, kb, Equiv.trans_apply, Equiv.apply_symm_apply,
        Equiv.sumCongr_apply, Sum.map_inr] using h

end
end HalfSlots

namespace HalfSlots
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {n m : ℕ}

def highCount {I : Type} [Fintype I] (a : I → ℝ) (t : ℝ) : ℕ :=
  (univ.filter fun j => t ≤ a j).card

lemma level_sum {I : Type} [Fintype I] (a : I → ℝ) (r t : ℝ) :
    (∑ j, if t ≤ a j then t-r else 0) = (highCount a t : ℝ) * (t-r) := by
  unfold highCount
  rw [← sum_filter, sum_const, nsmul_eq_mul]

-- Only the positive levels attained by the left hand side need to be tested.
lemma tail_sum {J X : Type} [Fintype J] [Fintype X] (a : J → ℝ) (z : X → ℝ)
    (A B : ℝ) (hB : 0 ≤ B) (ha : ∀ j, 0 ≤ a j) (hz : ∀ x, 0 ≤ z x)
    (tails : ∀ j, A * highCount a (a j) ≤ B * highCount z (a j)) :
    A * (∑ j, a j) ≤ B * (∑ x, z x) := by
  have aux (S : Finset J) (r : ℝ) (hs : ∀ j, j ∈ S ↔ r < a j) :
      A * (∑ j, max (a j - r) 0) ≤ B * (∑ x, max (z x - r) 0) := by
    induction S using Finset.strongInductionOn generalizing r with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with he | hne
      · have zero (j) : max (a j - r) 0 = 0 := by
          apply max_eq_right
          exact sub_nonpos.mpr (le_of_not_gt fun h => notMem_empty j (he ▸ (hs j).mpr h))
        simp only [zero, sum_const_zero, mul_zero]
        exact mul_nonneg hB (sum_nonneg fun x _ => le_max_right _ _)
      obtain ⟨j,hj,least⟩ := S.exists_min_image a hne
      let t := a j
      have hrt : r < t := (hs j).mp hj
      let T := univ.filter fun i => t < a i
      have ht (i) : i ∈ T ↔ t < a i := by simp [T]
      have sub : T ⊂ S := by
        refine ⟨fun i hi => (hs i).mpr (hrt.trans ((ht i).mp hi)), ?_⟩
        exact fun h => (lt_irrefl t) ((ht j).mp (h hj))
      have left : (∑ i, max (a i - r) 0) =
          (∑ i, max (a i - t) 0) + (highCount a t : ℝ) * (t-r) := by
        rw [← level_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        by_cases h : t ≤ a i
        · rw [if_pos h, max_eq_left (sub_nonneg.mpr (hrt.le.trans h)),
            max_eq_left (sub_nonneg.mpr h)]
          ring
        · have lo : a i ≤ r := le_of_not_gt fun e => h (least i ((hs i).mpr e))
          rw [if_neg h, max_eq_right (sub_nonpos.mpr lo),
            max_eq_right (sub_nonpos.mpr (lt_of_not_ge h).le), add_zero]
      have right : (∑ x, max (z x - t) 0) + (highCount z t : ℝ) * (t-r) ≤
          (∑ x, max (z x - r) 0) := by
        rw [← level_sum, ← sum_add_distrib]
        refine sum_le_sum fun x _ => ?_
        by_cases h : t ≤ z x
        · rw [if_pos h, max_eq_left (sub_nonneg.mpr h),
            max_eq_left (sub_nonneg.mpr (hrt.le.trans h))]
          exact le_of_eq (by ring)
        · rw [if_neg h, max_eq_right (sub_nonpos.mpr (lt_of_not_ge h).le), add_zero]
          exact le_max_right _ _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left right hB)
      rw [left, mul_add, mul_add]
      refine add_le_add (ih T sub t ht) ?_
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tails j) (sub_nonneg.mpr hrt.le)
  have h := aux (univ.filter fun j => 0 < a j) 0 (by simp)
  simpa only [sub_zero, fun j => max_eq_left (ha j), fun x => max_eq_left (hz x)] using h

-- A bid appearing several times contributes once for each occurrence.
lemma sample_mean (req : Fin n → Finset (Fin m)) (p : HalfMenus.Price m)
    (hp : ∀ S, p S = ((univ.filter fun j => req j = S).card : ℝ) / n)
    (g : HalfMenus.Price m) :
    (∑ S, g S * p S) = (∑ j, g (req j)) / n := by
  have term (S) : g S * p S = (∑ j, if req j = S then g S else 0) / n := by
    rw [hp S, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm (g S)]
  simp only [term, ← sum_div]
  rw [sum_comm]
  simp

lemma sample_demand (req : Fin n → Finset (Fin m)) (p : HalfMenus.Price m)
    (hp : ∀ S, p S = ((univ.filter fun j => req j = S).card : ℝ) / n)
    (u : HalfMenus.Price m) (t : ℝ) :
    HalfDue.demand p u t = (highCount (fun j => u (req j)) t : ℝ) / n := by
  have h := sample_mean req p hp (fun S => if t ≤ u S then 1 else 0)
  simpa only [HalfDue.demand, highCount, ite_mul, one_mul, zero_mul, ← sum_filter,
    sum_const, nsmul_eq_mul, mul_one] using h

def levels (v : Fin n → ℝ) (k d : ℝ) : Finset ℝ :=
  insert 0 ((univ.image v).filter fun t => d < k * highCount v t)

lemma zero_level (v : Fin n → ℝ) (k d : ℝ) : 0 ∈ levels v k d :=
  mem_insert_self _ _

def score (v : Fin n → ℝ) (k d : ℝ) : ℝ :=
  (levels v k d).max' ⟨0,zero_level v k d⟩

lemma score_nn (v : Fin n → ℝ) (k d : ℝ) : 0 ≤ score v k d :=
  le_max' _ _ (zero_level v k d)

lemma score_ge (v : Fin n → ℝ) (k d : ℝ) (j : Fin n)
    (h : d < k * highCount v (v j)) : v j ≤ score v k d := by
  have hmem : v j ∈ levels v k d :=
    mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,h⟩))
  exact le_max' _ _ hmem

lemma score_valid (v : Fin n → ℝ) (k d : ℝ) (h : 0 < score v k d) :
    0 < highCount v (score v k d) ∧ d < k * highCount v (score v k d) := by
  have hmem : score v k d ∈ levels v k d :=
    max'_mem _ ⟨0,zero_level v k d⟩
  have ok := mem_filter.mp ((mem_insert.mp hmem).resolve_left h.ne')
  obtain ⟨j,hj,eq⟩ := mem_image.mp ok.1
  exact ⟨card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,eq.ge⟩⟩,ok.2⟩

lemma schedule_mean {X : Type} [Fintype X] (hn : 0 < n)
    (req : Fin n → Finset (Fin m)) (p : HalfMenus.Price m)
    (hp : ∀ S, p S = ((univ.filter fun j => req j = S).card : ℝ) / n)
    (u : HalfMenus.Price m) (hu : ∀ S, 0 ≤ u S) (k : ℝ) (d : X → ℝ)
    (timely : ∀ t : ℕ, t ≤ n → (6:ℝ) * t * Fintype.card X ≤
      7 * n * ((univ.filter fun x : X => d x < k * t).card : ℝ)) :
    (6/7:ℝ) * (∑ S, u S * p S) * Fintype.card X ≤
      ∑ x, score (fun j => u (req j)) k (d x) := by
  let v (j) := u (req j)
  let z (x) := score v k (d x)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have bound (j) : (6:ℝ) * Fintype.card X * highCount v (v j) ≤
      (7:ℝ) * n * (highCount z (v j) : ℝ) := by
    let t := highCount v (v j)
    have ht : t ≤ n := by
      unfold t highCount
      simpa only [card_univ, Fintype.card_fin] using
        card_le_card (filter_subset (fun i => v j ≤ v i) univ)
    have sub : (univ.filter fun x : X => d x < k * t) ⊆
        (univ.filter fun x : X => v j ≤ z x) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, score_ge v k (d x) j (mem_filter.mp hx).2⟩
    have step : (6:ℝ) * t * Fintype.card X ≤
        (7:ℝ) * n * ((univ.filter fun x : X => d x < k * t).card : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using timely t ht
    rw [mul_right_comm]
    refine step.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold highCount
    exact_mod_cast card_le_card sub
  rw [sample_mean req p hp u]
  apply le_of_mul_le_mul_left _ (show 0 < (7:ℝ) * n by positivity)
  calc
    _ = (6:ℝ) * Fintype.card X * (∑ j, v j) := by
      unfold v
      field_simp <;> ring
    _ ≤ _ := tail_sum v z ((6:ℝ) * Fintype.card X) ((7:ℝ) * n) (by positivity)
      (fun j => hu (req j)) (fun x => score_nn _ _ _) bound

theorem selection {X : Type} [Fintype X] [Nonempty X] (hn : 0 < n)
    (k : Fin n → ℝ) (_hk : ∀ i, 0 < k i)
    (p : Fin n → HalfMenus.Price m) (req : Fin n → Fin n → Finset (Fin m))
    (hp : ∀ i S, p i S = ((univ.filter fun j => req i j = S).card : ℝ) / n)
    (start : X → Fin n → ℝ)
    (feasible : ∀ x (Q : Finset (Fin n)), Q.Nonempty →
      ∃ i ∈ Q, (∑ j ∈ Q.erase i, k j) ≤ start x i)
    (timely : ∀ i (t : ℕ), t ≤ n → (6:ℝ) * t * Fintype.card X ≤
      7 * n * ((univ.filter fun x : X => start x i < k i * t).card : ℝ)) :
    HalfDue.selection (fun _ => 1/(n:ℝ)) k p := by
  intro u hu
  let v (i j) := u i (req i j)
  let z (x : X) (i) := score (v i) (k i) (start x i)
  let target := (6/7:ℝ) * (∑ i, ∑ S, u i S * p i S)
  have total : (∑ _x : X, target) ≤ ∑ x, ∑ i, z x i := by
    unfold target
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card X : ℝ), mul_sum, sum_mul,
      sum_comm (s := (univ : Finset X))]
    exact sum_le_sum fun i _ =>
      schedule_mean hn (req i) (p i) (hp i) (u i) (hu i) (k i) (fun x => start x i) (timely i)
  obtain ⟨x,hx⟩ : ∃ x : X, target ≤ ∑ i, z x i := by
    by_contra! bad
    exact (not_lt_of_ge total) (sum_lt_sum_of_nonempty univ_nonempty fun x _ => bad x)
  let R := univ.filter fun i => 0 < z x i
  have good (i) (hi : i ∈ R) : 0 < highCount (v i) (z x i) ∧
      start x i < k i * highCount (v i) (z x i) :=
    score_valid (v i) (k i) (start x i) (mem_filter.mp hi).2
  have mass (i) : HalfDue.demand (p i) (u i) (z x i) =
      (highCount (v i) (z x i) : ℝ) / n :=
    sample_demand (req i) (p i) (hp i) (u i) (z x i)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨R,z x,⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [mass]
    exact div_pos (by exact_mod_cast (good i hi).1) hn'
  · intro Q hQ ne
    obtain ⟨i,hi,before⟩ := feasible x Q ne
    refine ⟨i,hi,Or.inr ?_⟩
    rw [mass, ← mul_div_assoc, mul_one, ← mul_div_assoc]
    exact div_lt_div_of_pos_right (before.trans_lt (good i (hQ hi)).2) hn'
  · refine hx.trans (le_of_eq (Eq.symm ?_))
    refine sum_subset (subset_univ R) fun i _ hi => ?_
    exact le_antisymm (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
      (score_nn (v i) (k i) (start x i))

end
end HalfSlots

namespace HalfSlots
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1600000 in
lemma tiny {a t : ℕ} {K ρ : ℝ} (hk : 1 ≤ K) (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (ha : ρ * t ≤ (a : ℝ)) (ht : t ≤ 5) (f : ℕ → ℝ) (nn : ∀ i, 0 ≤ f i)
    (step : ∀ i : ℕ, i < t → ∃ x y : ℕ,
      (x : ℝ) * K ≤ (i : ℝ) + 1 ∧ (t : ℝ) - (i : ℝ) ≤ (y : ℝ) * K ∧ 1 ≤ y ∧
      min 1 ((1 - 6*(1-ρ)/7)*(y : ℝ) + (6*(1-ρ)/7)*(1-(x : ℝ))) ≤ f i) :
    6/7 * (ρ * t) ≤ ∑ i ∈ range a, f i := by
  let p := 1 - 6*(1-ρ)/7
  have hp : 0 ≤ p := by unfold p; linarith only [hr]
  have hq : 0 ≤ 1 - p := by unfold p; linarith only [hu]
  have hp' : 0 ≤ p - 1/7 := by unfold p; linarith only [hr]
  have sample (i : ℕ) (hi : i < t) : ∃ x y : ℕ,
      (x : ℝ) * K ≤ (i : ℝ) + 1 ∧ (t : ℝ) - i ≤ (y : ℝ) * K ∧
      min 1 (p * (y : ℝ) + (1-p)*(1-(x : ℝ))) ≤ f i := by
    obtain ⟨x,y,hx,hy,_,h⟩ := step i hi
    refine ⟨x,y,hx,hy,?_⟩
    rw [show 1-p = 6*(1-ρ)/7 by unfold p; ring]
    exact h
  let z := (p - 1/7) * (t : ℝ)
  have hz : 6/7 * (ρ * t) = z := by unfold z p; ring
  rw [hz]
  have cap : z ≤ 6/7 * (a : ℝ) := by rw [← hz]; linarith only [ha]
  have pref (m : ℕ) (h : m ≤ a) :
      (∑ i ∈ range m, f i) ≤ ∑ i ∈ range a, f i :=
    sum_le_sum_of_subset_of_nonneg
      (fun _ hi => mem_range.mpr ((mem_range.mp hi).trans_le h)) (fun i _ _ => nn i)
  -- For equal durations the lower bounds fill consecutive unit intervals.
  rcases hk.eq_or_lt with hK|hK
  · subst K
    have fill (m : ℕ) (hm : m ≤ t) :
        min (m : ℝ) (p * t) ≤ ∑ i ∈ range m, f i := by
      induction m with
      | zero =>
        rw [sum_range_zero, Nat.cast_zero]
        exact min_le_left _ _
      | succ m ih =>
        have hi : m < t := hm
        have prev := ih hi.le
        rw [Nat.cast_succ, sum_range_succ]
        rcases le_total (p * t) (m : ℝ) with h|h
        · rw [min_eq_right h] at prev
          exact (min_le_right _ _).trans (prev.trans (le_add_of_nonneg_right (nn _)))
        rw [min_eq_left h] at prev
        obtain ⟨x,y,hx,hy,b⟩ := sample m hi
        rw [mul_one] at hx hy
        have aux : min 1 (p * t - m) ≤ f m := by
          refine (min_le_min le_rfl ?_).trans b
          calc
            _ = p * ((t : ℝ) - m) + (1-p) * (1 - ((m : ℝ)+1)) := by ring
            _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hy hp)
              (mul_le_mul_of_nonneg_left (sub_le_sub_left hx 1) hq)
        rcases le_total 1 (p * t - m) with hh|hh
        · rw [min_eq_left hh] at aux
          exact (min_le_left _ _).trans (add_le_add prev aux)
        rw [min_eq_right hh] at aux
        exact (min_le_right _ _).trans (by linarith only [prev,aux])
    refine le_trans ?_ ((fill (min a t) (min_le_right _ _)).trans
      (pref _ (min_le_left _ _)))
    rw [Nat.cast_min]
    have tn : 0 ≤ (t : ℝ) := by positivity
    have an : 0 ≤ (a : ℝ) := by positivity
    have zt : z ≤ p * t := mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) tn
    exact le_min (le_min (by linarith only [cap,an])
      (zt.trans (mul_le_of_le_one_left tn (by linarith only [hq])))) zt
  -- For K > 1 it suffices to distinguish K ≤ 2 from K > 2.
  have kn : 0 ≤ K := by linarith only [hK]
  have lower (i r s : ℕ) (hi : i < t)
      (xr : (i : ℝ)+1 < ((r : ℝ)+1)*K) (sy : (s : ℝ)*K < (t : ℝ)-i)
      (v : ℝ) (v1 : v ≤ 1)
      (v2 : v ≤ p*((s : ℝ)+1) + (1-p)*(1-(r : ℝ))) : v ≤ f i := by
    obtain ⟨x,y,hx,hy,b⟩ := sample i hi
    have hxr : (x : ℝ) < (r : ℝ)+1 := lt_of_mul_lt_mul_right (hx.trans_lt xr) kn
    have hsy : (s : ℝ) < (y : ℝ) := lt_of_mul_lt_mul_right (sy.trans_le hy) kn
    have rx : x < r+1 := by exact_mod_cast hxr
    have ys : s < y := by exact_mod_cast hsy
    have rx' : (x : ℝ) ≤ r := by exact_mod_cast Nat.le_of_lt_succ rx
    have ys' : (s : ℝ)+1 ≤ y := by exact_mod_cast Nat.succ_le_of_lt ys
    refine le_trans (le_min v1 (v2.trans ?_)) b
    exact add_le_add (mul_le_mul_of_nonneg_left ys' hp)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left rx' 1) hq)
  have basic (i : ℕ) (hi : i < t) : 1 - (1-p)*(i : ℝ) ≤ f i := by
    have h : (i : ℝ) < t := by exact_mod_cast hi
    refine lower i i 0 hi ?_ ?_ _ ?_ ?_
    · exact lt_mul_of_one_lt_right (by positivity) hK
    · simpa using sub_pos.mpr h
    · exact sub_le_self _ (mul_nonneg hq (by positivity))
    · norm_num <;> ring_nf <;> exact le_rfl
  have zero : 0 ≤ ∑ i ∈ range a, f i := sum_nonneg fun i _ => nn i
  have atMost (m : ℕ) (h : t ≤ m) : z ≤ (p - 1/7) * (m : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) hp'
  by_cases a0 : a = 0
  · rw [a0, Nat.cast_zero, mul_zero] at cap
    exact cap.trans zero
  by_cases t0 : t = 0
  · simpa only [z,t0,Nat.cast_zero,mul_zero] using zero
  have b0 : 1 ≤ f 0 := by simpa using basic 0 (by omega)
  have s1 := pref 1 (by omega)
  norm_num [sum_range_succ] at s1
  by_cases a1 : a = 1
  · norm_num [a1] at cap
    linarith only [b0,s1,cap]
  by_cases t1 : t ≤ 1
  · have h := atMost 1 t1
    norm_num at h
    linarith only [h,b0,s1,hq]
  have b1 : p ≤ f 1 := by
    have h := basic 1 (by omega)
    norm_num at h
    linarith only [h]
  have s2 := pref 2 (by omega)
  norm_num [sum_range_succ] at s2
  by_cases t2 : t ≤ 2
  · have h := atMost 2 t2
    norm_num at h
    linarith only [h,b0,b1,s2,hq]
  have b2 := basic 2 (by omega)
  norm_num at b2
  by_cases t3 : t ≤ 3
  · have h := atMost 3 t3
    norm_num at h
    by_cases a2 : a = 2
    · norm_num [a2] at cap
      linarith only [h,cap,b0,b1,s2]
    have s3 := pref 3 (by omega)
    norm_num [sum_range_succ] at s3
    linarith only [h,b0,b1,b2,s3]
  have four : (4 : ℝ) ≤ t := by exact_mod_cast (show 4 ≤ t by omega)
  have boost (v : ℝ) (v1 : v ≤ 1) (v2 : v ≤ 2*p) : v ≤ f 1 := by
    rcases le_or_gt K 2 with h|h
    · refine lower 1 1 1 (by omega) ?_ ?_ v v1 ?_
      · norm_num <;> linarith only [hK]
      · norm_num <;> linarith only [h,four]
      · norm_num <;> linarith only [v2]
    · refine lower 1 0 0 (by omega) ?_ ?_ v v1 ?_
      · norm_num <;> linarith only [h]
      · norm_num <;> first | omega | linarith only [four]
      · norm_num <;> linarith only [v1]
  have five := atMost 5 ht
  norm_num at five
  rcases le_total (2*p) 1 with small|large
  · linarith only [boost (2*p) small le_rfl, b0,s2,five,small]
  have c1 := boost 1 le_rfl large
  by_cases a2 : a = 2
  · norm_num [a2] at cap
    linarith only [b0,c1,s2,cap]
  have s3 := pref 3 (by omega)
  norm_num [sum_range_succ] at s3
  have b3 := basic 3 (by omega)
  norm_num at b3
  by_cases t4 : t ≤ 4
  · have h := atMost 4 t4
    norm_num at h
    by_cases a3 : a = 3
    · norm_num [a3] at cap
      linarith only [h,cap,b0,c1,b2,s3]
    have s4 := pref 4 (by omega)
    norm_num [sum_range_succ] at s4
    linarith only [h,b0,c1,b2,b3,s4,large]
  -- At t = 5 the two middle places together contribute at least 3p - 1.
  have t5 : (t : ℝ) = 5 := by exact_mod_cast (show t = 5 by omega)
  have middle : p ≤ f 2 ∧ 3*p - 1 ≤ f 2 + f 3 := by
    rcases le_or_gt K 2 with h|h
    · have c2 : min 1 (3*p-1) ≤ f 2 := by
        refine lower 2 2 1 (by omega) ?_ ?_ (min 1 (3*p-1)) (min_le_left _ _) ?_
        · norm_num <;> linarith only [hK]
        · norm_num <;> linarith only [h,t5]
        · apply (min_le_right _ _).trans
          norm_num <;> linarith only [hp]
      rcases le_total 1 (3*p-1) with h'|h'
      · rw [min_eq_left h'] at c2
        constructor <;> linarith only [c2,b3,hq]
      rw [min_eq_right h'] at c2
      constructor <;> linarith only [c2,large,nn 3]
    · have c2 : p ≤ f 2 := by
        refine lower 2 1 0 (by omega) ?_ ?_ p (by linarith only [hq]) ?_
        · norm_num <;> linarith only [h]
        · norm_num <;> first | omega | linarith only [t5]
        · norm_num
      have c3 : p ≤ f 3 := by
        refine lower 3 1 0 (by omega) ?_ ?_ p (by linarith only [hq]) ?_
        · norm_num <;> linarith only [h]
        · norm_num <;> first | omega | linarith only [t5]
        · norm_num
      exact ⟨c2, by linarith only [c2,c3,hq]⟩
  by_cases a3 : a = 3
  · norm_num [a3] at cap
    linarith only [b0,c1,middle.1,s3,five,cap]
  have s4 := pref 4 (by omega)
  norm_num [sum_range_succ] at s4
  by_cases a4 : a = 4
  · norm_num [a4] at cap
    linarith only [b0,c1,middle.2,s4,five,cap]
  have s5 := pref 5 (by omega)
  have b4 := basic 4 (by omega)
  norm_num [sum_range_succ] at s5 b4
  linarith only [b0,c1,middle.2,b4,nn 4,s5,five]

end
end HalfSlots

namespace HalfSlots
open Finset
open scoped Classical
noncomputable section

def rem (R : ℝ) (i : ℕ) := max 0 (R - i)
def seg (R : ℝ) (i : ℕ) := rem R i - rem R (i+1)
def tail (R D : ℝ) (i : ℕ) := seg R i - seg (min R D) i

lemma seg_range (R : ℝ) (i : ℕ) : 0 ≤ seg R i ∧ seg R i ≤ 1 := by
  unfold seg rem
  push_cast
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

lemma seg_sum (R : ℝ) (a : ℕ) (hR : 0 ≤ R) (ha : R ≤ a) :
    ∑ i ∈ range a, seg R i = R := by
  unfold seg
  rw [sum_range_sub']
  simp [rem,hR,sub_nonpos.mpr ha]

lemma segment_tail_sum (R D : ℝ) (a : ℕ) (hR : 0 ≤ R) (ha : R ≤ a) (hd : 0 ≤ D) :
    ∑ i ∈ range a, tail R D i = max 0 (R-D) := by
  simp only [tail,sum_sub_distrib,seg_sum R a hR ha,
    seg_sum _ a (le_min hR hd) ((min_le_left R D).trans ha)]
  simp only [max_def,min_def]
  split_ifs <;> linarith

lemma tail_nn (R D : ℝ) (i : ℕ) : 0 ≤ tail R D i := by
  unfold tail seg rem
  push_cast
  rcases le_total R D with h|h
  · simp [min_eq_left h]
  rw [min_eq_right h]
  simp only [max_def]
  split_ifs <;> linarith

lemma tail_hit {R D : ℝ} {i : ℕ} (h : D ≤ i) : tail R D i = seg R i := by
  have hm : min R D ≤ i := (min_le_right _ _).trans h
  have hx : seg (min R D) i = 0 := by
    simp [seg,rem,sub_nonpos.mpr hm,
      show min R D - ((i:ℝ)+1) ≤ 0 by linarith]
  unfold tail
  rw [hx,sub_zero]

lemma cut_mul {R B u : ℝ} {i : ℕ} (hu : 0 ≤ u) (h : min 1 (1-B) ≤ u) (hb : 0 ≤ B) :
    seg R i ≤ u + B * seg R i := by
  have ⟨hl,hh⟩ := seg_range R i
  rw [min_eq_right (by linarith : 1-B ≤ 1)] at h
  nlinarith only [mul_nonneg hu (sub_nonneg.mpr hh),mul_le_mul_of_nonneg_right h hl]

def bank (K ρ R : ℝ) (i : ℕ) := (max 0 (K*ρ - rem R i))^2

lemma triangle (K ρ R : ℝ) (i : ℕ) :
    2 * max 0 (K*ρ - rem R i) * seg R i ≤ bank K ρ R (i+1) - bank K ρ R i := by
  unfold bank seg
  rw [max_def (0:ℝ) (K*ρ - rem R i)]
  split
  · have h := (seg_range R i).1
    unfold seg at h
    rw [max_eq_right (show 0 ≤ K*ρ - rem R (i+1) by linarith)]
    nlinarith only [sq_nonneg (rem R i - rem R (i+1))]
  · nlinarith only [sq_nonneg (max 0 (K*ρ - rem R (i+1)))]

lemma by_triangle {a t : ℕ} {K ρ : ℝ} (hk : 1 ≤ K) (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (ha : ρ * t ≤ (a:ℝ)) (ht : (6:ℝ) ≤ t)
    (f : ℕ → ℝ) (nn : ∀ i, 0 ≤ f i)
    (step : ∀ i : ℕ, i < t → ∃ x y : ℕ, (x:ℝ)*K ≤ (i:ℝ)+1 ∧
      (t:ℝ)-(i:ℝ) ≤ (y:ℝ)*K ∧ 1 ≤ y ∧
      min 1 ((1 - 6*(1-ρ)/7)*(y:ℝ) + (6*(1-ρ)/7)*(1-(x:ℝ))) ≤ f i)
    (narrow : 7*(1-6*(1-ρ)/7)^2*K ≤ 2*ρ*t) : 6/7 * (ρ * t) ≤ ∑ i ∈ range a, f i := by
  let P := 1-6*(1-ρ)/7
  have pp : 0 ≤ P := by unfold P; linarith
  let R : ℝ := ρ*t
  have rt : R ≤ t := mul_le_of_le_one_left (by positivity) hu
  have h0 : 0 ≤ R := by unfold R; positivity
  have kp : 0 < K := by linarith
  have one (i : ℕ) : 2*K * seg R i ≤ 2*K * f i + (bank K P R (i+1) - bank K P R i) := by
    have tr := triangle K P R i
    have bpos := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (le_max_left (0:ℝ) (K*P - rem R i))) (seg_range R i).1
    by_cases h : R ≤ i
    · have e : seg R i = 0 := by
        simp [seg,rem,sub_nonpos.mpr h,show R - ((i:ℝ)+1) ≤ 0 by linarith]
      rw [e,mul_zero]
      exact add_nonneg (mul_nonneg (by positivity) (nn i)) (bpos.trans tr)
    obtain ⟨x,y,hx,hy,_,hi⟩ := step i (by exact_mod_cast (lt_of_not_ge h).trans_le rt)
    let B := max 0 (K*P - rem R i)
    have bl : K*P - R + i ≤ B := by
      unfold B rem
      rw [max_eq_right (by linarith : 0 ≤ R - i)]
      exact le_trans (le_of_eq (by ring)) (le_max_right _ _)
    have comp : 1 - B/K ≤ (1 - 6*(1-ρ)/7)*(y:ℝ) + (6*(1-ρ)/7)*(1-(x:ℝ)) := by
      apply le_of_mul_le_mul_right _ kp
      rw [sub_mul,div_mul_cancel₀ _ kp.ne']
      unfold R P at bl
      linarith only [bl, mul_le_mul_of_nonneg_left hx (show 0 ≤ 6*(1-ρ)/7 by linarith),
        mul_le_mul_of_nonneg_left hy (show 0 ≤ 1 - 6*(1-ρ)/7 by linarith),
        mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ht)]
    have cmp := cut_mul (R:=R) (i:=i) (B:=B/K) (nn i)
      ((min_le_min_left 1 comp).trans hi) (div_nonneg (le_max_left _ _) kp.le)
    have le := mul_le_mul_of_nonneg_left cmp kp.le
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ kp.ne'] at le
    change 2 * B * seg R i ≤ _ at tr
    linarith only [le,tr]
  have sum := sum_le_sum (s:=range a) fun i _ => one i
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_range_sub,seg_sum R a h0 ha] at sum
  have e : bank K P R a = (K*P)^2 := by
    have l : R ≤ a := ha
    simp [bank,rem,sub_nonpos.mpr l,mul_nonneg kp.le pp]
  rw [e] at sum
  have pos : 0 ≤ bank K P R 0 := sq_nonneg _
  change 6/7 * R ≤ _
  apply le_of_mul_le_mul_left _ kp
  have key : 7*(K*P)^2 ≤ 2*K*R := by
    unfold R P
    linarith only [mul_le_mul_of_nonneg_left narrow kp.le]
  linarith only [sum,pos,key]

lemma two_tails {T ρ D E : ℝ} (ht : 0 ≤ T) (hu : ρ ≤ 1) (hr : 0 ≤ ρ)
    (hd : 2*T ≤ 5*D) (he : 2*T ≤ 5*E) (hs : 7*T ≤ 6*(D+E)) :
    6*(1-ρ)/7 * (max 0 (ρ*T-D) + max 0 (ρ*T-E)) ≤ ρ*T/7 := by
  have h1 : 6*(1-ρ)/7 * (ρ*T-2*T/5) ≤ ρ*T/7 := by
    linarith only [mul_nonneg (sq_nonneg (60*ρ-37)) ht,ht]
  have h2 : 6*(1-ρ)/7 * (ρ*T*2-7*T/6) ≤ ρ*T/7 := by
    linarith only [mul_nonneg (sq_nonneg (4*ρ-3)) ht,ht]
  have nn : 0 ≤ 6*(1-ρ)/7 := by linarith
  simp only [max_def]
  split_ifs
  · exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hs]) nn) h2
  · exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hd]) nn) h1
  · exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [he]) nn) h1
  · simp; positivity

lemma three_tail {T ρ : ℝ} (ht : 0 ≤ T) (hr : 0 ≤ ρ) :
    (3*(6*(1-ρ)/7)) * (max 0 (ρ*T-2*T/3) + max 0 (ρ*T-2*T/3)) / 2 ≤ ρ*T/7 := by
  rw [max_def]
  split
  · linarith only [mul_nonneg (sq_nonneg (36*ρ-29)) ht,ht]
  · simp; positivity

lemma pay {a t : ℕ} {K ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (ha : ρ * t ≤ (a:ℝ))
    (f : ℕ → ℝ) (nn : ∀ i, 0 ≤ f i)
    (step : ∀ i : ℕ, i < t → ∃ x y : ℕ, (x:ℝ)*K ≤ (i:ℝ)+1 ∧
      (t:ℝ)-(i:ℝ) ≤ (y:ℝ)*K ∧ 1 ≤ y ∧
      min 1 ((1 - 6*(1-ρ)/7)*(y:ℝ) + (6*(1-ρ)/7)*(1-(x:ℝ))) ≤ f i)
    (B D E : ℝ) (bn : 0 ≤ B) (dn : 0 ≤ D) (en : 0 ≤ E)
    (budget : B * (max 0 (ρ*t-D) + max 0 (ρ*t-E)) ≤ ρ*t/7)
    (charge : ∀ i x y : ℕ, i < t → (x:ℝ)*K ≤ (i:ℝ)+1 →
      (t:ℝ)-(i:ℝ) ≤ (y:ℝ)*K → 1 ≤ y →
      1 - (if D ≤ (i:ℝ) then B else 0) - (if E ≤ (i:ℝ) then B else 0) ≤
        (1 - 6*(1-ρ)/7)*(y:ℝ) + (6*(1-ρ)/7)*(1-(x:ℝ))) :
    6/7 * (ρ * t) ≤ ∑ i ∈ range a, f i := by
  let R : ℝ := ρ*t
  have rt : R ≤ t := mul_le_of_le_one_left (by positivity) hu
  have h0 : 0 ≤ R := by unfold R; positivity
  have one (i : ℕ) : seg R i ≤ f i + B * (tail R D i + tail R E i) := by
    have tp := mul_nonneg bn (add_nonneg (tail_nn R D i) (tail_nn R E i))
    by_cases h : R ≤ i
    · have e : seg R i = 0 := by
        simp [seg,rem,sub_nonpos.mpr h,show R - ((i:ℝ)+1) ≤ 0 by linarith]
      rw [e]
      exact add_nonneg (nn i) tp
    have it : i < t := by exact_mod_cast (lt_of_not_ge h).trans_le rt
    obtain ⟨x,y,hx,hy,yp,hi⟩ := step i it
    have hc := charge i x y it hx hy yp
    have mk (D : ℝ) : (if D ≤ (i:ℝ) then B else 0) * seg R i ≤ B * tail R D i := by
      split
      next h => rw [tail_hit h]
      next => rw [zero_mul]; exact mul_nonneg bn (tail_nn R D i)
    rw [sub_sub] at hc
    have h' := cut_mul (R:=R) (i:=i) (nn i) ((min_le_min_left 1 hc).trans hi)
      (by split_ifs <;> linarith)
    linarith only [h',mk D,mk E]
  have sum := sum_le_sum (s:=range a) fun i _ => one i
  rw [seg_sum _ _ h0 ha,sum_add_distrib,← mul_sum,sum_add_distrib,segment_tail_sum _ _ _ h0 ha dn,
    segment_tail_sum _ _ _ h0 ha en] at sum
  unfold R at sum
  linarith only [sum,budget]

lemma large {a t : ℕ} {K ρ : ℝ} (hk : 1 ≤ K) (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (ha : ρ * t ≤ (a:ℝ)) (htn : 6 ≤ t)
    (f : ℕ → ℝ) (nn : ∀ i, 0 ≤ f i)
    (step : ∀ i : ℕ, i < t → ∃ x y : ℕ, (x:ℝ)*K ≤ (i:ℝ)+1 ∧
      (t:ℝ)-(i:ℝ) ≤ (y:ℝ)*K ∧ 1 ≤ y ∧
      min 1 ((1 - 6*(1-ρ)/7)*(y:ℝ) + (6*(1-ρ)/7)*(1-(x:ℝ))) ≤ f i) :
    6/7 * (ρ * t) ≤ ∑ i ∈ range a, f i := by
  have ht : (6:ℝ) ≤ t := by exact_mod_cast htn
  have kp : 0 < K := by linarith
  by_cases narrow : 7*(1-6*(1-ρ)/7)^2*K ≤ 2*ρ*t
  · exact by_triangle hk hr hu ha ht f nn step narrow
  let B := 6*(1-ρ)/7
  have bn : 0 ≤ B := by unfold B; linarith
  have bp : 0 ≤ 1-B := by unfold B; linarith
  have price (x y : ℕ) (u v : ℝ) (a : (x:ℝ) ≤ u) (b : v ≤ y) :
      (1-B)*v + B*(1-u) ≤ (1-B)*y + B*(1-x) :=
    add_le_add (mul_le_mul_of_nonneg_left b bp)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left a _) bn)
  have tn : (0:ℝ) ≤ t := by positivity
  by_cases high : (t:ℝ) < 2*K
  · refine pay hr hu ha f nn step B (2*t/5) t bn (by positivity) tn
      (two_tails tn hu hr (by linarith) (by linarith) (by linarith)) ?_
    intro i x y it hx hy yp
    have lt : (i:ℝ)+1 ≤ t := by exact_mod_cast it
    have yl : (1:ℝ) ≤ y := by exact_mod_cast yp
    rw [if_neg (show ¬ (t:ℝ) ≤ i by linarith),sub_zero]
    split
    · have a : (x:ℝ) < 2 := lt_of_mul_lt_mul_right (by linarith : (x:ℝ)*K < 2*K) kp.le
      have e : x < 2 := by exact_mod_cast a
      exact le_trans (by linarith) (price x y 1 1 (by exact_mod_cast (show x ≤ 1 by omega)) yl)
    next hi =>
      by_cases small : (x:ℝ) < 1
      · have z : x < 1 := by exact_mod_cast small
        exact le_trans (by linarith) (price x y 0 1 (by exact_mod_cast (show x ≤ 0 by omega)) yl)
      have lower := mul_le_mul_of_nonneg_right (le_of_not_gt small) kp.le
      have w : t ≤ 2*i+1 := by
        have g : (t:ℝ) < 2*(i:ℝ)+2 := by linarith
        have l : t < 2*i+2 := by exact_mod_cast g
        omega
      have wc : (t:ℝ) ≤ 2*(i:ℝ)+1 := by exact_mod_cast w
      have e : (x:ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith : (x:ℝ)*K < 1*K) kp.le
      have z : x < 1 := by exact_mod_cast e
      exact le_trans (by linarith) (price x y 0 1 (by exact_mod_cast (show x ≤ 0 by omega)) yl)
  have easy (h : ∀ i x y : ℕ, (i:ℝ) < ρ*t → (x:ℝ)*K ≤ (i:ℝ)+1 →
      (t:ℝ)-(i:ℝ) ≤ (y:ℝ)*K → 1 ≤ y → 6/7 ≤ (1-B)*y + B*(1-x)) :
      6/7 * (ρ * t) ≤ ∑ i ∈ range a, f i := by
    have l (i : ℕ) : 6/7 * seg (ρ*t) i ≤ f i := by
      by_cases g : (i:ℝ) < ρ*t
      · have it : i < t := by exact_mod_cast g.trans_le (mul_le_of_le_one_left tn hu)
        obtain ⟨x,y,hx,hy,yp,hi⟩ := step i it
        have s : 6/7 ≤ f i := (le_min (by norm_num) (h i x y g hx hy yp)).trans hi
        linarith only [s,(seg_range (ρ*t) i).2]
      · have e : seg (ρ*t) i = 0 := by
          simp [seg,rem,sub_nonpos.mpr (le_of_not_gt g),
            show ρ*(t:ℝ) - ((i:ℝ)+1) ≤ 0 by linarith]
        rw [e,mul_zero]
        exact nn i
    have z := sum_le_sum (s:=range a) fun i _ => l i
    rwa [← mul_sum, seg_sum _ _ (by positivity) ha] at z
  by_cases low : ρ ≤ 1/12
  · have kk : 2*ρ*t < K := by
      have f1 : 7*(1-6*(1-ρ)/7)^2 ≤ 1 := by
        nlinarith only [mul_nonneg hr (sub_nonneg.mpr low),low]
      linarith only [narrow,mul_le_mul_of_nonneg_right f1 kp.le]
    apply easy
    intro i x y hi hx hy yp
    have yl : (1:ℝ) ≤ y := by exact_mod_cast yp
    by_cases w : x = 0
    · exact le_trans (by linarith) (price x y 0 1 (by simp [w]) yl)
    have a1 : 1 ≤ x := by omega
    have a2 : (1:ℝ) ≤ x := by exact_mod_cast a1
    have lim := mul_le_mul_of_nonneg_right a2 kp.le
    have ii : (i:ℝ) < 1 := by linarith
    have iz : i < 1 := by exact_mod_cast ii
    have eq : i = 0 := by omega
    subst i
    rw [Nat.cast_zero] at hx hy
    have ke : K = 1 := by linarith
    rw [ke,mul_one] at hx hy
    exact le_trans (by unfold B; linarith) (price x y 1 6 (by linarith) (by linarith))
  have limit (u : ℝ) (l : 7*(1-6*(1-ρ)/7)^2 ≤ u*ρ) : 2*(t:ℝ) < u*K := by
    have z : 2*(t:ℝ)*ρ < u*K*ρ := by
      linarith only [narrow,mul_le_mul_of_nonneg_right l kp.le]
    exact lt_of_mul_lt_mul_right z hr
  by_cases mid : (t:ℝ) < 3*K
  · have lo : 1/3 < ρ := by
      by_contra! l
      have w := limit 4 (by nlinarith only [low,l,mul_nonneg (sub_nonneg.mpr (le_of_not_ge low)) (sub_nonneg.mpr l)])
      linarith
    by_cases q : ρ ≤ 5/12
    · apply easy
      intro i x y hi hx hy yp
      have it := mul_le_mul_of_nonneg_right q tn
      have a : (x:ℝ) < 2 := lt_of_mul_lt_mul_right (by linarith : (x:ℝ)*K < 2*K) kp.le
      have e : x < 2 := by exact_mod_cast a
      have ya : (1:ℝ) < y := lt_of_mul_lt_mul_right (by linarith : 1*K < (y:ℝ)*K) kp.le
      have ye : 1 < y := by exact_mod_cast ya
      exact le_trans (by unfold B; linarith) (price x y 1 2
        (by exact_mod_cast (show x ≤ 1 by omega)) (by exact_mod_cast ye))
    have blo : B ≤ 1/2 := by unfold B; linarith
    refine pay hr hu ha f nn step B (t-K) (2*K-1) bn (by linarith) (by linarith)
      (two_tails tn hu hr (by linarith) (by linarith) (by linarith)) ?_
    intro i x y it hx hy yp
    have lt : (i:ℝ)+1 ≤ t := by exact_mod_cast it
    have yl : (1:ℝ) ≤ y := by exact_mod_cast yp
    have a : (x:ℝ) < 3 := lt_of_mul_lt_mul_right (by linarith : (x:ℝ)*K < 3*K) kp.le
    have e : x < 3 := by exact_mod_cast a
    have x2 : (x:ℝ) ≤ 2 := by exact_mod_cast (show x ≤ 2 by omega)
    have x1 (h : ¬ 2*K-1 ≤ i) : (x:ℝ) ≤ 1 := by
      have a : (x:ℝ) < 2 := lt_of_mul_lt_mul_right (by linarith : (x:ℝ)*K < 2*K) kp.le
      have e : x < 2 := by exact_mod_cast a
      exact_mod_cast (show x ≤ 1 by omega)
    have y2 (h : ¬ (t:ℝ)-K ≤ i) : (2:ℝ) ≤ y := by
      have a : (1:ℝ) < y := lt_of_mul_lt_mul_right (by linarith : 1*K < (y:ℝ)*K) kp.le
      have e : 1 < y := by exact_mod_cast a
      exact_mod_cast e
    split_ifs with h₁ h₂ h₃
    · exact le_trans (by linarith) (price x y 2 1 x2 yl)
    · exact le_trans (by linarith) (price x y 1 1 (x1 h₂) yl)
    · exact le_trans (by linarith) (price x y 2 2 x2 (y2 h₁))
    · exact le_trans (by linarith) (price x y 1 2 (x1 (by assumption)) (y2 h₁))
  have blo : B ≤ 1/4 := by
    have lo : 3/4 < ρ := by
      by_contra! l
      have w := limit 6 (by nlinarith only [low,l,mul_nonneg (sub_nonneg.mpr (le_of_not_ge low)) (sub_nonneg.mpr l)])
      linarith
    unfold B; linarith
  have lim := limit 8 (by nlinarith only [low,hu,mul_nonneg (sub_nonneg.mpr (le_of_not_ge low)) (sub_nonneg.mpr hu)])
  refine pay hr hu ha f nn step (3*B/2) (2*t/3) (2*t/3) (by positivity) (by positivity)
    (by positivity) (by unfold B; linarith only [three_tail tn hr]) ?_
  intro i x y it hx hy yp
  have lt : (i:ℝ)+1 ≤ t := by exact_mod_cast it
  have yl : (1:ℝ) ≤ y := by exact_mod_cast yp
  have a : (x:ℝ) < 4 := lt_of_mul_lt_mul_right
    (by linarith [mul_le_mul_of_nonneg_right hu kp.le] : (x:ℝ)*K < 4*K) kp.le
  have e : x < 4 := by exact_mod_cast a
  have x3 : (x:ℝ) ≤ 3 := by exact_mod_cast (show x ≤ 3 by omega)
  split_ifs
  · exact le_trans (by linarith) (price x y 3 1 x3 yl)
  · have a : (1:ℝ) < y := lt_of_mul_lt_mul_right (by linarith : 1*K < (y:ℝ)*K) kp.le
    have e : 1 < y := by exact_mod_cast a
    exact le_trans (by linarith) (price x y 3 2 x3 (by exact_mod_cast e))

end
end HalfSlots
namespace HalfSlots
open Finset
open scoped Classical
noncomputable section

variable {a b n : ℕ}

def clockS (b : ℕ) (K : ℝ) (m : Fin (7*n)) (i : ℕ) : ℝ :=
  (i:ℝ) + K * (((univ : Finset (Fin b)).filter fun j =>
    7*n*(j.val+1) ≤ 6*b*(⌊((i+1:ℕ):ℝ)/K⌋₊ + j.val) + m.val).card : ℝ)

lemma step_count {K : ℝ} (hn : a+b=n) (hk : 1 ≤ K) (t i : ℕ) (it : i < t) :
    (∃ x y : ℕ, (x:ℝ)*K ≤ (i:ℝ)+1 ∧ (t:ℝ)-(i:ℝ) ≤ (y:ℝ)*K ∧ 1 ≤ y ∧
    7*n*y ≤ 6*b*(x+(y-1)) +
      ((univ.filter fun m : Fin (7*n) => clockS b K m i < (t:ℝ)).card)) ∨
    (∃ x y : ℕ, (x:ℝ)*K ≤ (i:ℝ)+1 ∧ (t:ℝ)-(i:ℝ) ≤ (y:ℝ)*K ∧ 1 ≤ y ∧
      7*n ≤ ((univ.filter fun m : Fin (7*n) => clockS b K m i < (t:ℝ)).card)) := by
  have kp : 0 < K := by linarith
  let x := ⌊((i+1:ℕ):ℝ)/K⌋₊
  let y := ⌈((t:ℝ)-i)/K⌉₊
  have hx : (x:ℝ)*K ≤ (i:ℝ)+1 := by
    have hs := (le_div_iff₀ kp).mp (Nat.floor_le (show 0 ≤ ((i+1:ℕ):ℝ)/K by positivity))
    simpa [x] using hs
  have hy : (t:ℝ)-i ≤ y*K := (div_le_iff₀ kp).mp (Nat.le_ceil _)
  have yp : 1 ≤ y := Nat.ceil_pos.mpr (div_pos
    (sub_pos.mpr (by exact_mod_cast it : (i:ℝ) < t)) kp)
  have prev : ((y-1:ℕ):ℝ)*K < (t:ℝ)-i := by
    apply (lt_div_iff₀ kp).mp
    rw [Nat.cast_sub yp, Nat.cast_one]
    have hp : 0 < ((t:ℝ)-i)/K :=
      div_pos (sub_pos.mpr (by exact_mod_cast it : (i:ℝ) < t)) kp
    exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hp.le)
  let N := 7*n*y - 6*b*(x+(y-1))
  have ct : min (7*n) N ≤ ((univ.filter fun m : Fin (7*n) => clockS b K m i < (t:ℝ)).card) := by
    rw [← Fin.card_filter_val_lt]
    apply card_le_card
    intro m hm
    have ml : m.val < N := (mem_filter.mp hm).2
    have ss : (univ.filter fun j : Fin b =>
        7*n*(j.val+1) ≤ 6*b*(x+j.val) + m.val) ⊆
        (univ.filter fun j : Fin b => j.val < y-1) := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra! no
      have h := (mem_filter.mp hj).2
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le no
      have he : j.val+1 = y+d := by omega
      have hj' : x+j.val = x+(y-1)+d := by omega
      rw [he,hj',Nat.mul_add,Nat.mul_add] at h
      have q := Nat.mul_le_mul_right d (show 6*b ≤ 7*n by omega)
      unfold N at ml
      omega
    have cc := card_le_card ss
    rw [Fin.card_filter_val_lt] at cc
    have nr := (Nat.cast_le (α:=ℝ)).mpr (cc.trans (min_le_right _ _))
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have p := (mul_le_mul_of_nonneg_left nr kp.le).trans_lt
      (show K * ((y-1:ℕ):ℝ) < (t:ℝ)-i by rw [mul_comm]; exact prev)
    exact add_lt_of_lt_sub_left p
  rcases le_total N (7*n) with h|h
  · rw [min_eq_right h] at ct
    left
    refine ⟨x,y,hx,hy,yp,?_⟩
    unfold N at ct
    omega
  · rw [min_eq_left h] at ct
    exact Or.inr ⟨x,y,hx,hy,yp,ct⟩

lemma short_slots {K : ℝ} (hk : 1 ≤ K) (hn : a+b=n) (hnp : 0 < n)
    (t : ℕ) (ht : t ≤ n) :
    (6:ℝ)*a*t*Fintype.card (Fin (7*n)) ≤
      7*n*(∑ i : Fin a, ((univ.filter
        (fun m : Fin (7*n) => start (b:=b) K m (Sum.inl i) < 1 * t)).card : ℝ)) := by
  let c (i : ℕ) := (univ.filter fun m : Fin (7*n) => clockS b K m i < (t:ℝ)).card
  let f (i : ℕ) := (c i:ℝ)/(7*n)
  let ρ : ℝ := a/(n:ℝ)
  have he : (a:ℝ) + b = n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hnp
  have dp : 0 < (7:ℝ)*n := by positivity
  have h0 : 0 ≤ ρ := by unfold ρ; positivity
  have h1 : ρ ≤ 1 := (div_le_one np).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) b])
  have h2 : ρ * t ≤ (a:ℝ) := by
    unfold ρ
    rw [div_mul_eq_mul_div,div_le_iff₀ np]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)
  have nn (i) : 0 ≤ f i := by unfold f; positivity
  have step (i : ℕ) (hit : i < t) : ∃ x y : ℕ, (x:ℝ)*K ≤ (i:ℝ)+1 ∧
      (t:ℝ)-(i:ℝ) ≤ (y:ℝ)*K ∧ 1 ≤ y ∧
      min 1 ((1 - 6*(1-ρ)/7)*(y:ℝ) + (6*(1-ρ)/7)*(1-(x:ℝ))) ≤ f i := by
    rcases step_count hn hk t i hit with ⟨x,y,hx,hy,yp,h⟩|⟨x,y,hx,hy,yp,h⟩
    · refine ⟨x,y,hx,hy,yp,le_trans (min_le_right _ _) ?_⟩
      change 7*n*y ≤ 6*b*(x+(y-1)) + c i at h
      have he' : (7:ℝ)*n*y ≤ 6*b*((x:ℝ)+((y-1:ℕ):ℝ)) + c i := by exact_mod_cast h
      rw [Nat.cast_sub yp,Nat.cast_one] at he'
      unfold f ρ
      rw [le_div_iff₀ dp]
      have eq : 1-(a:ℝ)/n = b/n := by field_simp; linarith
      rw [eq]
      have fac : ((1-6*((b:ℝ)/n)/7)*y + 6*((b:ℝ)/n)/7*(1-(x:ℝ)))*(7*n) = 7*n*y-6*b*((x:ℝ)+((y:ℝ)-1)) := by field_simp; ring
      rw [fac]
      linarith only [he']
    · refine ⟨x,y,hx,hy,yp,le_trans (min_le_left _ _) ?_⟩
      change 7*n ≤ c i at h
      unfold f
      rw [le_div_iff₀ dp,one_mul]
      exact_mod_cast h
  have h : 6/7 * (ρ * t) ≤ ∑ i ∈ range a, f i := by
    rcases le_or_gt 6 t with high|low
    · exact large hk h0 h1 h2 high f nn step
    exact tiny hk h0 h1 h2 (by omega) f nn step
  unfold f ρ at h
  rw [← sum_div,le_div_iff₀ dp] at h
  have eq : 6/7 * ((a:ℝ)/n * t) * (7*n) = 6*a*t := by field_simp
  rw [eq] at h
  simp only [one_mul, Fintype.card_fin, Nat.cast_mul,Nat.cast_ofNat]
  have eqc (i : Fin a) : (univ.filter (fun m : Fin (7*n) =>
      start (b:=b) K m (Sum.inl i) < (t:ℝ))).card = c i.val := by
    unfold c
    apply congrArg Finset.card
    ext m
    simp only [mem_filter,mem_univ,true_and]
    have eqs : start (b:=b) K m (Sum.inl i) = clockS b K m i.val := by
      simp only [start,Sum.elim_inl,clockS]
      congr 4
      ext j
      simp only [mem_filter,mem_univ,true_and,before]
    rw [eqs]
  simp only [eqc]
  rw [Fin.sum_univ_eq_sum_range (fun i => (c i:ℝ)), mul_comm (6*(a:ℝ)*t)]
  exact mul_le_mul_of_nonneg_left h dp.le

end
end HalfSlots

open Finset

theorem half_bundle_lottery_two_grant_costs {n m : ℕ} (hn : 0 < n)
    (k : Fin n → ℝ) (K : ℝ) (hK : 1 ≤ K) (hk : ∀ i, k i = 1 ∨ k i = K)
    (v p : Fin n → Finset (Fin m) → ℝ) (w : Fin m → ℝ)
    (req : Fin n → Fin n → Finset (Fin m))
    (hv : ∀ i, is_monotone_valuation (v i))
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (he : ∀ i S, p i S = ((univ.filter fun j => req i j = S).card : ℝ) / n)
    (hl : ∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ 1/(n:ℝ))
    (hw : ∀ e, 0 ≤ w e)
    (win : ∀ i S T, 0 < p i S → T ⊆ S → (∑ e ∈ T, w e) < k i →
      ∃ A, A ⊆ S ∧ Disjoint A T ∧ (∑ e ∈ A, w e) ≤ k i ∧ v i S ≤ 2 * v i A) :
    half_bundle_lottery v p (6/7) := by
  classical
  let A := {i : Fin n // k i = 1}
  let B := {i : Fin n // ¬ k i = 1}
  let a := Fintype.card A
  let b := Fintype.card B
  let e : Fin n ≃ Fin a ⊕ Fin b := (Equiv.sumCompl fun i => k i = 1).symm.trans
    (Equiv.sumCongr (Fintype.equivFin A) (Fintype.equivFin B))
  have hh : a+b=n := by simpa using Fintype.card_congr e.symm
  have ka (i : Fin a) : k (e.symm (.inl i)) = 1 :=
    ((Fintype.equivFin A).symm i).property
  have kb (i : Fin b) : k (e.symm (.inr i)) = K :=
    (hk _).resolve_left ((Fintype.equivFin B).symm i).property
  have kp : 0 < K := by linarith
  have hk' (i : Fin n) : 0 < k i := by rcases hk i with h|h <;> rw [h] <;> positivity
  letI : Nonempty (Fin (7*n)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨Y,hY,nY,s,good,early⟩ := HalfSlots.shuffle e k kp ka kb
    (HalfSlots.start (n:=n) K) (HalfSlots.start_order hK hh)
    (HalfSlots.short_slots hK hh hn) (HalfSlots.long_slots hK hh)
  exact half_bundle_lottery_of_deadline_selection (fun _ => 1/(n:ℝ)) k v p w
    (fun _ => by positivity) hv hp hl hw win
    (HalfSlots.selection hn k hk' p req he s good early)
