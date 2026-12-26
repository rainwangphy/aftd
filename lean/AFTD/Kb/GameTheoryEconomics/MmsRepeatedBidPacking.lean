import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.MinimaxSkewOptimal
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_repeated_bid_packing

Topic: fair_division   Node: 3727b91df8c5

Provenance: original. Related work: OP-4106, IN-2760. The one-class mirroring comparison appears in arXiv:2612.31277, Claims 3.1–3.3 and arXiv:2612.35816. Here the opponent has a hard cap on total bid and we repeat the entire class draw independently within each agent. See state/campaigns/subadditive_half_mms/repeated.md.

Let α be a finite type with decidable equality and let n, d and k be natural numbers satisfying n*k*2^k + n*d < d*2^k. For each of n agents i, let W i be a monotone predicate on finite subsets of α. Suppose each agent has d pairwise disjoint classes in α, and that for every one of its classes C and every finite set T, at least one of C ∩ T and C minus T satisfies the predicate of that agent. There exist pairwise disjoint finite sets, one for each agent, each satisfying the predicate of its agent.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 2500
namespace MmsRepeat
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {d k L n : ℕ}

def cap (y : α → Fin (L+1)) : α → Fin (L+1) :=
  if cost y ≤ L then y else 0

lemma cap_le (y : α → Fin (L+1)) : cost (cap y) ≤ L := by
  unfold cap
  split
  · assumption
  · simp [cost]

def loss (W : Finset α → Prop) (C : Finset α) (x y : α → Fin (L+1)) : ℝ :=
  ind (¬W (C.filter fun e => cap y e ≤ cap x e))

lemma pair {W : Finset α → Prop} {C : Finset α} (mono : ∀ S T, S ⊆ T → W S → W T)
    (cut : ∀ S, W (C ∩ S) ∨ W (C \ S)) (x y : α → Fin (L+1)) :
    loss W C x y + loss W C y x ≤ 1 := by
  have key : W (C.filter fun e => cap y e ≤ cap x e) ∨ W (C.filter fun e => cap x e ≤ cap y e) := by
    rcases cut (C.filter fun e => cap y e ≤ cap x e) with h|h
    · exact .inl (mono _ _ inter_subset_right h)
    right
    refine mono _ _ ?_ h
    intro e he
    obtain ⟨a,b⟩ := mem_sdiff.mp he
    exact mem_filter.mpr ⟨a, le_of_not_ge fun h => b (mem_filter.mpr ⟨a,h⟩)⟩
  unfold loss ind
  split_ifs <;> norm_num1
  all_goals tauto

abbrev Draw (α : Type) (d L : ℕ) := Fin d × (α → Fin (L+1))

def offer (C : Fin d → Finset α) (a : Draw α d L) (e : α) : Fin (L+2) :=
  if e ∈ C a.1 then (cap a.2 e).succ else 0

lemma offer_total {C : Fin d → Finset α} (hc : Pairwise fun i j => Disjoint (C i) (C j))
    (x : α → Fin (L+1)) :
    ∑ b, cost (offer C (b,x)) ≤ (Fintype.card α : ℝ) + L := by
  have t := cost_bids (r:=1) hc (fun _ => cap x)
  have eq (b : Fin d) : bid (C b) (fun _ : Fin 2 => cap x) = offer C (b,x) := by
    ext e
    by_cases he : e ∈ C b <;> simp [bid, offer, he]
  simp only [eq, Fin.sum_univ_one] at t
  exact t.trans (add_le_add le_rfl (cap_le x))

def miss (W : Finset α → Prop) (x : α → Fin (L+2)) (y : α → Fin (L+1)) : ℝ :=
  ind (¬W (univ.filter fun e => (cap y e : ℕ) < x e))

lemma strategy (L : ℕ) (hd : 0 < d) {W : Finset α → Prop} (mono : ∀ S T, S ⊆ T → W S → W T)
    {C : Fin d → Finset α} (hc : Pairwise fun i j => Disjoint (C i) (C j))
    (cut : ∀ b S, W (C b ∩ S) ∨ W (C b \ S)) :
    ∃ p : Draw α d L → ℝ, (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
      ∑ a, p a * cost (offer C a) ≤ (Fintype.card α + (L:ℝ)) / d ∧
      ∀ y, ∑ a, p a * miss W (offer C a) y ≤ 1/2 := by
  let A (x y : α → Fin (L+1)) := ∑ b, loss W (C b) x y
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨q,q0,q1,opt⟩ := Minimax.skew_optimal (fun x y => A y x - A x y) (by intros; ring)
  have av (y) : ∑ x, q x * A x y ≤ d / (2:ℝ) := by
    have t := opt y
    simp only [mul_sub, sum_sub_distrib] at t
    have h : (∑ x, q x * A x y) + ∑ x, q x * A y x ≤ ∑ x, q x * d := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (q0 x)
      unfold A
      rw [← sum_add_distrib]
      simpa using sum_le_sum (s:=univ) (fun b _ => pair mono (cut b) x y)
    rw [← sum_mul,q1] at h
    linarith
  refine ⟨fun a => q a.2 / d, fun a => div_nonneg (q0 _) dp.le, ?_, ?_, fun y => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← sum_div,q1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  · rw [Fintype.sum_prod_type,sum_comm]
    simp only [div_mul_eq_mul_div, ← sum_div, ← mul_sum]
    refine div_le_div_of_nonneg_right ?_ dp.le
    calc _ ≤ ∑ x, q x * (Fintype.card α + (L:ℝ)) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (offer_total hc x) (q0 x)
      _ = _ := by rw [← sum_mul, q1, one_mul]
  · have bound (x : α → Fin (L+1)) (b : Fin d) : miss W (offer C (b,x)) y ≤ loss W (C b) x y := by
      apply ind_le
      intro h g
      refine h (mono _ _ ?_ g)
      intro e he
      obtain ⟨a,t⟩ := mem_filter.mp he
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [offer, if_pos a, Fin.val_succ]
      exact Nat.lt_succ_of_le t
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [div_mul_eq_mul_div, ← sum_div, ← mul_sum]
    rw [div_le_iff₀ dp]
    refine le_trans (b := ∑ x, q x * A x y) ?_ (by linarith [av y])
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => bound x b) (q0 x)

section amplify
variable {X : Type} [Fintype X]
def join (b : X → α → Fin (L+2)) (z : Fin k → X) (e : α) : Fin (L+2) :=
  univ.sup fun t => b (z t) e

lemma cost_join (b : X → α → Fin (L+2)) (z : Fin k → X) :
    cost (join b z) ≤ ∑ t, cost (b (z t)) := by
  unfold cost
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  have h : ((join b z e : ℕ)) ≤ ∑ t, (b (z t) e : ℕ) := by
    by_cases hn : Nonempty (Fin k)
    · obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup univ (univ_nonempty_iff.mpr hn)
        (fun t => b (z t) e)
      unfold join
      rw [eq]
      exact single_le_sum (f:=fun t => (b (z t) e : ℕ)) (fun _ _ => Nat.zero_le _) hi
    · have : IsEmpty (Fin k) := not_nonempty_iff.mp hn
      simp [join]
      rfl
  exact_mod_cast h

lemma repeat_cost (p : X → ℝ) (p0 : ∀ a, 0 ≤ p a) (p1 : ∑ a, p a = 1)
    (b : X → α → Fin (L+2)) (v : ℝ) (h : ∑ a, p a * cost (b a) ≤ v) :
    ∑ z : Fin k → X, (∏ t, p (z t)) * cost (join b z) ≤ k * v := by
  calc _ ≤ ∑ z : Fin k → X, (∏ t, p (z t)) * ∑ t, cost (b (z t)) :=
            sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (cost_join b z) (prod_nonneg fun _ _ => p0 _)
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      have t (i : Fin k) := resample (fun _ : Fin k => p) (fun _ => p0) (fun _ => p1) i
        (fun z => cost (b (z i))) v (fun z => by simpa only [Function.update_self] using h)
      simpa using sum_le_sum (s:=univ) fun i _ => t i

lemma repeat_miss {W : Finset α → Prop} (mono : ∀ S T, S ⊆ T → W S → W T)
    (p : X → ℝ) (p0 : ∀ a, 0 ≤ p a) (b : X → α → Fin (L+2)) (y : α → Fin (L+1))
    (h : ∑ a, p a * miss W (b a) y ≤ 1/2) :
    ∑ z : Fin k → X, (∏ t, p (z t)) * miss W (join b z) y ≤ (1/2:ℝ)^k := by
  have bound (z : Fin k → X) : miss W (join b z) y ≤ ∏ t, miss W (b (z t)) y := by
    by_cases hh : W (univ.filter fun e => (cap y e : ℕ) < join b z e)
    · simp only [miss, ind, hh, not_true, if_false]
      exact prod_nonneg fun _ _ => by split <;> norm_num
    have ht (t : Fin k) : miss W (b (z t)) y = 1 := by
      apply ind_true
      intro h1
      apply hh
      refine mono _ _ ?_ h1
      intro e he
      obtain ⟨hu,he⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hu, lt_of_lt_of_le he (show (b (z t) e : ℕ) ≤ join b z e from
        Fin.le_def.mp (le_sup (f:=fun j => b (z j) e) (mem_univ t)))⟩
    simp [ht, show miss W (join b z) y = 1 from ind_true hh]
  calc _ ≤ ∑ z : Fin k → X, (∏ t, p (z t)) * ∏ t, miss W (b (z t)) y :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (bound z) (prod_nonneg fun _ _ => p0 _)
    _ = (∑ a, p a * miss W (b a) y) ^ k := by
      simp only [← prod_mul_distrib]
      rw [← Fintype.prod_sum (fun _ : Fin k => fun a => p a * miss W (b a) y)]
      simp
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun a _ => mul_nonneg (p0 _) (ind_nonneg _)) h k
end amplify

lemma chance (L : ℕ) (hd : 0 < d) (k : ℕ) {W : Fin n → Finset α → Prop}
    {C : Fin n → Fin d → Finset α}
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) (h : mms_cut_blocks W C) :
    ∃ x : Fin n → α → Fin (L+2),
      (∑ i, (cost (x i) + L * miss (W i) (x i) (rival x i))) ≤
      n * (k * ((Fintype.card α + (L:ℝ)) / d) + L * (1/2:ℝ)^k) := by
  choose p p0 p1 pc pm using fun i => strategy L hd (mono i) (h i).1 (h i).2
  let X := Fin k → Draw α d L
  let P (i : Fin n) (z : X) := ∏ t, p i (z t)
  have P0 (i : Fin n) (z : X) : 0 ≤ P i z := prod_nonneg fun _ _ => p0 i _
  have P1 (i : Fin n) : ∑ z, P i z = 1 := mass (fun _ : Fin k => p i) (fun _ => p1 i)
  let B (z : Fin n → X) := fun i => join (offer (C i)) (z i)
  let g (i : Fin n) (z : Fin n → X) := cost (B z i) + L * miss (W i) (B z i) (rival (B z) i)
  let v : ℝ := k * ((Fintype.card α + (L:ℝ)) / d) + L * (1/2:ℝ)^k
  have each (i) : ∑ z : Fin n → X, (∏ j, P j (z j)) * g i z ≤ v := by
    refine resample P P0 P1 i (g i) v ?_
    intro z
    have eq (a : X) : B (Function.update z i a) =
        Function.update (B z) i (join (offer (C i)) a) := by
      funext j
      by_cases hji : j = i
      · subst j; simp [B]
      · simp [B,Function.update_of_ne hji]
    simp only [g, eq, rival_update, Function.update_self, mul_add, sum_add_distrib]
    refine add_le_add (repeat_cost (p i) (p0 i) (p1 i) _ _ (pc i)) ?_
    have h1 := repeat_miss (k:=k) (mono i) (p i) (p0 i) _ _ (pm i (rival (B z) i))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L))
    rw [mul_sum]
    exact sum_congr rfl fun a _ => mul_left_comm _ _ _
  obtain ⟨z,hz⟩ := pick P P0 P1 (fun z => ∑ i, g i z) (n*v) (by
    simp only [mul_sum]
    rw [sum_comm]
    simpa using sum_le_sum (s:=univ) fun i _ => each i)
  exact ⟨B z, hz⟩

lemma success {W : Fin n → Finset α → Prop} (mono : ∀ i S T, S ⊆ T → W i S → W i T)
    (x : Fin n → α → Fin (L+2))
    (good : (∑ i, (cost (x i) + L * miss (W i) (x i) (rival x i))) < L) :
    ∃ S : Fin n → Finset α, (∀ i, W i (S i)) ∧ Pairwise fun i j => Disjoint (S i) (S j) := by
  rw [sum_add_distrib] at good
  have nn (i) : 0 ≤ (L:ℝ) * miss (W i) (x i) (rival x i) :=
    mul_nonneg (Nat.cast_nonneg _) (ind_nonneg _)
  have ct := sum_nonneg (s:=univ) fun i _ => cost_nonneg (x i)
  have small : ∑ i, cost (x i) < L :=
    (le_add_of_nonneg_right (sum_nonneg fun i _ => nn i)).trans_lt good
  refine ⟨share x, fun i => ?_, fun i j ne => disjoint_left.mpr fun e a b =>
    absurd ((mem_filter.mp a).2 j ne.symm) (not_lt.mpr ((mem_filter.mp b).2 i ne).le)⟩
  have s : ∑ j ∈ univ.erase i, cost (x j) < L :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
      (fun j _ _ => cost_nonneg (x j))) small
  have capEq : cap (rival x i) = rival x i := if_pos ((cost_rival x i).trans s.le)
  have wins : W i (univ.filter fun e => (rival x i e : ℕ) < x i e) := by
    by_contra bad
    have one : miss (W i) (x i) (rival x i) = 1 := by
      unfold miss
      rw [capEq]
      exact ind_true bad
    have a := single_le_sum (f:=fun j => L * miss (W j) (x j) (rival x j)) (fun j _ => nn j) (mem_univ i)
    rw [one,mul_one] at a
    linarith
  by_contra bad
  have u := fail_share (mono i) x i
  rw [ind_true bad, show ind (¬W i (univ.filter fun e => (rival x i e : ℕ) < x i e)) = 0 by
    simp [ind,wins], zero_add, le_div_iff₀ (by positivity)] at u
  linarith
end
end MmsRepeat

theorem mms_repeated_bid_packing {α : Type} [DecidableEq α] [Fintype α] {n d k : ℕ}
    (hd : n * k * 2^k + n * d < d * 2^k)
    {W : Fin n → Finset α → Prop} {C : Fin n → Fin d → Finset α}
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) (h : mms_cut_blocks W C) :
    ∃ S : Fin n → Finset α, (∀ i, W i (S i)) ∧ Pairwise fun i j => Disjoint (S i) (S j) := by
  have d0 : 0 < d := Nat.pos_of_ne_zero (by intro eq; simp [eq] at hd)
  have dp : (0:ℝ) < d := by exact_mod_cast d0
  have gap : (n:ℝ) * k / d + n * (1/2:ℝ)^k < 1 := by
    rw [one_div, inv_pow]
    field_simp
    have e : (n:ℝ) * k * 2^k + n * d < d * 2^k := by exact_mod_cast hd
    linarith
  obtain ⟨L,hl⟩ := exists_nat_gt ((n * (k * (Fintype.card α / (d:ℝ)))) /
    (1 - ((n:ℝ) * k / d + n * (1/2:ℝ)^k)))
  rw [div_lt_iff₀ (sub_pos.mpr gap)] at hl
  obtain ⟨x,hx⟩ := MmsRepeat.chance L d0 k mono h
  refine MmsRepeat.success mono x (hx.trans_lt ?_)
  simp only [div_eq_mul_inv] at hl ⊢
  linarith only [hl]
