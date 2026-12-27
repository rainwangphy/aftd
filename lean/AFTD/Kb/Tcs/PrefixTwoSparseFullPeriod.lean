import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseSubsetOverlap
import AFTD.Kb.Tcs.PrefixTwoSparseSmallWeightedSum
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# prefix_two_sparse_full_period

Topic: combinatorics   Node: b810af85a6d3

Provenance: original. Related work: OP-4561, IN-2865. For the Fourier test on local signings motivated by section 4 of arXiv:2202.02217. Extends the two-bit method of prefix_two_sparse_signed_moment_barrier by taking all subsets for prefix_two_sparse_full_period.

Let w be a finite list of m real numbers such that the absolute value of every signed sum on a nonempty subset is at least a given positive δ. Fix any real B. For all sufficiently large N, consider any real function p on signings of N consecutive copies of the list. Suppose its sum of squares is one, its Walsh coefficients vanish at odd sizes and have nonnegative product with (−1)^k at size 2k, and the second moment under the probability law with masses p² of every signed prefix ending at a copy boundary is at most B. Then there is one copy on which the support of p realizes every one of the 2^m possible sign patterns.
-/

open Finset
private theorem pf_change {N m : ℕ} (w : Fin m → ℝ) (δ : ℝ)
    (gap : ∀ S : Finset (Fin m), S.Nonempty → ∀ u : Fin m → Bool,
      δ ≤ |∑ i ∈ S, w i * prefix_two_sparse_bit u i|)
    (b : Fin N) (D : Finset (Fin N × Fin m))
    (sub : D ⊆ ({b} : Finset (Fin N)) ×ˢ (univ : Finset (Fin m)))
    (ne : D.Nonempty) (f : ℕ → ℝ) (fb : f b.val = 1)
    (x : Fin N × Fin m → Bool) :
    let X (t : ℕ) (u : Fin N × Fin m → Bool) :=
      if ht : t < N then ∑ k, w k * prefix_two_sparse_bit u ((⟨t,ht⟩ : Fin N),k) else 0
    let Y := ∑ t ∈ Ico 0 (0+N), f t • X t
    2*δ ≤ |Y x - Y (prefix_two_sparse_set_flip D x)| := by
  intro X Y
  let y := prefix_two_sparse_set_flip D x
  let S := univ.filter (fun i : Fin m => (b,i) ∈ D)
  let u := fun i : Fin m => x (b,i)
  have row {a : Fin N} {i : Fin m} (h : (a,i) ∈ D) : a = b :=
    mem_singleton.mp (mem_product.mp (sub h)).1
  have hS : S.Nonempty := by
    obtain ⟨⟨a,i⟩,hai⟩ := ne
    have hab := row hai
    subst a
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hai⟩⟩
  have ex : Y x - Y y = 2 * ∑ i ∈ S, w i * prefix_two_sparse_bit u i := by
    dsimp only [Y]
    rw [Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib,
      sum_eq_single_of_mem b.val (by simp [b.isLt])]
    · rw [fb, one_smul]
      simp only [X, dif_pos b.isLt, Fin.eta]
      unfold S
      rw [← sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro k _
      by_cases hk : (b,k) ∈ D
      · cases h : x (b,k) <;> simp [prefix_two_sparse_bit, y, prefix_two_sparse_set_flip, u, hk, h] <;> ring
      · simp [prefix_two_sparse_bit, y, prefix_two_sparse_set_flip, hk]
    intro t _ tb
    simp only [Pi.smul_apply, smul_eq_mul, X]
    split
    · rename_i ht
      have out (k : Fin m) : ((⟨t,ht⟩ : Fin N),k) ∉ D :=
        fun h => tb (congrArg Fin.val (row h))
      simp [prefix_two_sparse_bit, y, prefix_two_sparse_set_flip, out]
    · simp
  change 2*δ ≤ |Y x - Y y|
  rw [ex, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (gap S hS u) (by norm_num)


open Finset

private theorem pf_pattern {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ) (hp : ∑ x, (p x)^2 = 1)
    (I : Finset ι) (η : ℝ) (small : (2 : ℝ)^I.card * η < 1)
    (hm : ∀ D ⊆ I, D.Nonempty →
      |∑ x, (p x)^2 * (∏ i ∈ D, prefix_two_sparse_bit x i)| ≤ η)
    (u : ι → Bool) : ∃ x, p x ≠ 0 ∧ ∀ i ∈ I, x i = u i := by
  classical
  by_contra h
  have hz (x : ι → Bool) :
      (p x)^2 * (∏ i ∈ I, (1 + prefix_two_sparse_bit x i * prefix_two_sparse_bit u i)) = 0 := by
    by_cases hx : p x = 0
    · simp [hx]
    obtain ⟨i, hi, hne⟩ : ∃ i ∈ I, x i ≠ u i := by
      by_contra! heq
      exact h ⟨x, hx, heq⟩
    apply mul_eq_zero.mpr
    right
    apply prod_eq_zero hi
    unfold prefix_two_sparse_bit
    cases h₁ : x i <;> cases h₂ : u i <;> simp [h₁, h₂] at hne ⊢
  let M (D : Finset ι) : ℝ :=
    (∑ x, (p x)^2 * (∏ i ∈ D, prefix_two_sparse_bit x i)) *
      (∏ i ∈ D, prefix_two_sparse_bit u i)
  have hzero : ∑ D ∈ I.powerset, M D = 0 := by
    simp only [M, sum_mul]
    rw [sum_comm]
    refine sum_eq_zero ?_
    intro x _
    simpa only [prod_one_add, prod_mul_distrib, mul_sum, mul_assoc] using hz x
  have hbase : M ∅ = 1 := by simp [M, hp]
  by_cases hI : I = ∅
  · simp [hI, hbase] at hzero
  have he : 0 ≤ η :=
    (abs_nonneg _).trans (hm I Subset.rfl (nonempty_iff_ne_empty.mpr hI))
  have hterm (D : Finset ι) (hD : D ∈ I.powerset) :
      (if (∅ : Finset ι) = D then (1 : ℝ) else 0) ≤ M D + η := by
    by_cases hE : (∅ : Finset ι) = D
    · subst D
      rw [if_pos rfl, hbase]
      exact le_add_of_nonneg_right he
    rw [if_neg hE]
    have hM : |M D| ≤ η := by
      dsimp only [M]
      rw [abs_mul, Finset.abs_prod]
      simp only [prefix_two_sparse_bit_abs, prod_const_one, mul_one]
      exact hm D (mem_powerset.mp hD) (nonempty_iff_ne_empty.mpr (Ne.symm hE))
    linarith only [(abs_le.mp hM).1]
  have hsum := sum_le_sum (s := I.powerset) hterm
  rw [sum_ite_eq, if_pos (mem_powerset.mpr (empty_subset I)),
    sum_add_distrib, hzero, zero_add, sum_const, nsmul_eq_mul, card_powerset] at hsum
  push_cast at hsum
  exact (not_lt_of_ge hsum) small

private theorem pg_small_overlap {α : Type} [Fintype α] (p Y : α → ℝ) (g : α → α)
    (iv : Function.Involutive g) (unit : ∑ x, (p x)^2 = 1)
    (δ η : ℝ) (hd : 0 < δ) (he : 0 < η)
    (low : ∑ x, (p x)^2 * (Y x)^2 ≤ (η*δ)^2)
    (sep : ∀ x, 2*δ ≤ |Y x - Y (g x)|) :
    ∑ x, |p x * p (g x)| ≤ η := by
  have flip (f : α → ℝ) : ∑ x, f (g x) = ∑ x, f x :=
    Equiv.sum_comp (Function.Involutive.toPerm g iv) f
  let W (x : α) := |Y x| * |p x * p (g x)|
  have up : 2*δ * ∑ x, |p x * p (g x)| ≤ (∑ x, W x) + ∑ x, W (g x) := by
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum ?_
    intro x _
    have z := mul_le_mul_of_nonneg_right ((sep x).trans (abs_sub _ _)) (abs_nonneg (p x * p (g x)))
    dsimp [W]
    rw [iv x,mul_comm (p (g x)) (p x)]
    exact z.trans_eq (add_mul _ _ _)
  rw [flip W] at up
  have est : 2*(η*δ) * (∑ x, W x) ≤
      ∑ x, ((p x)^2 * (Y x)^2 + (η*δ)^2 * (p (g x))^2) := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro x _
    have h := sq_nonneg (|Y x| * |p x| - (η*δ) * |p (g x)|)
    dsimp [W]
    rw [abs_mul]
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs,sq_abs] at h
    linarith
  rw [sum_add_distrib, ← mul_sum,flip (fun x => (p x)^2),unit] at est
  have b : (∑ x, W x) ≤ η*δ := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(η*δ) by positivity)
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*δ by positivity)
  linarith

theorem prefix_two_sparse_full_period {m : ℕ} (w : Fin m → ℝ) (δ : ℝ) (hd : 0 < δ)
    (gap : ∀ S : Finset (Fin m), S.Nonempty → ∀ u : Fin m → Bool,
      δ ≤ |∑ i ∈ S, w i * prefix_two_sparse_bit u i|) (B : ℝ) :
    ∃ R : ℕ, 0 < R ∧ ∀ N ≥ R, ∀ p : (Fin N × Fin m → Bool) → ℝ,
      (∑ x, (p x)^2) = 1 →
      (∀ S : Finset (Fin N × Fin m),
        if Even S.card then 0 ≤ (-1:ℝ)^(S.card/2) * prefix_two_sparse_walsh p S
        else prefix_two_sparse_walsh p S = 0) →
      (∀ r : ℕ, r ≤ N →
        (∑ x, (p x)^2 * (∑ t ∈ Finset.Ico 0 r,
          if ht : t < N then ∑ i, w i * prefix_two_sparse_bit x ((⟨t,ht⟩ : Fin N),i) else 0)^2) ≤ B) →
      ∃ b : Fin N, ∀ u : Fin m → Bool, ∃ x : Fin N × Fin m → Bool,
        p x ≠ 0 ∧ ∀ i, x (b,i) = u i := by
  classical
  let η := (1:ℝ) / (2^(m+1))
  have he : 0 < η := by unfold η; positivity
  obtain ⟨R,hr,T⟩ := prefix_two_sparse_small_weighted_sum B ((η*δ)^2) (by positivity) 1 (by decide)
  refine ⟨R,hr,?_⟩
  intro N hN p hp hm hB
  let α := Fin N × Fin m → Bool
  let L : (α → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun q => ∑ x, (p x)^2 * q x
    map_add' := by intro u v; simp only [Pi.add_apply,mul_add,sum_add_distrib]
    map_smul' := by
      intro c u
      simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring }
  have pos (q) (hq : ∀ x, 0 ≤ q x) : 0 ≤ L q :=
    sum_nonneg (fun x _ => mul_nonneg (sq_nonneg _) (hq x))
  let X := fun t : ℕ => fun x : α =>
    if ht : t < N then ∑ i, w i * prefix_two_sparse_bit x ((⟨t,ht⟩ : Fin N),i) else 0
  have hX (r : ℕ) (hl : r ≤ N) : L ((∑ t ∈ Ico 0 r, X t)^2) ≤ B := by
    change (∑ x, (p x)^2 * (((∑ t ∈ Ico 0 r, X t)^2) x)) ≤ B
    simp only [Pi.pow_apply,Finset.sum_apply]
    exact hB r hl
  obtain ⟨k,f,_,hk,_,hf,hY⟩ := T α L pos 0 X (fun j _ hj => hX j (by omega))
  let b : Fin N := ⟨k,by omega⟩
  let g (t : ℕ) := if t < R then f t else 0
  have fb : g b.val = 1 := by
    change (if k < R then f k else 0) = 1
    rw [if_pos (by omega)]
    exact hf k (mem_Ico.mpr ⟨le_rfl,by omega⟩)
  let Y := ∑ t ∈ Ico 0 (0+N), g t • X t
  have eq : Y = ∑ t ∈ Ico 0 (0+R), f t • X t := by
    have e : (Ico 0 (0+N)).filter (fun t => t < R) = Ico 0 (0+R) := by
      ext t
      simp only [mem_filter,mem_Ico]
      omega
    unfold Y
    rw [← e,sum_filter]
    refine sum_congr rfl ?_
    intro t _
    by_cases h : t < R <;> simp [g,h]
  have y : (∑ x, (p x)^2 * (Y x)^2) ≤ (η*δ)^2 := by
    rw [eq]
    exact hY
  let I := ({b} : Finset (Fin N)) ×ˢ (univ : Finset (Fin m))
  have small : (2:ℝ)^I.card * η < 1 := by
    simp only [I,card_product,card_singleton,card_univ,Fintype.card_fin,one_mul,η]
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),one_mul,pow_succ]
    linarith [show (0:ℝ) < 2^m by positivity]
  have cross (D) (sub : D ⊆ I) (ne : D.Nonempty) :
      |∑ x, (p x)^2 * (∏ i ∈ D, prefix_two_sparse_bit x i)| ≤ η :=
    (prefix_two_sparse_subset_overlap p hm D).trans (pg_small_overlap p Y _ (prefix_two_sparse_set_flip_invol D) hp
      δ η hd he y (pf_change w δ gap b D sub ne g fb))
  refine ⟨b,?_⟩
  intro u
  obtain ⟨x,hx,v⟩ := pf_pattern p hp I η small cross (fun z => u z.2)
  exact ⟨x,hx,fun i => v (b,i) (by simp [I])⟩
