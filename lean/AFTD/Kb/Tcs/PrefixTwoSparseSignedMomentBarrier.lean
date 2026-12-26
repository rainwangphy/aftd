import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparsePairOverlap
import AFTD.Kb.Tcs.PrefixTwoSparseSmallWeightedSum

/-!
# prefix_two_sparse_signed_moment_barrier

Topic: combinatorics   Node: eaccba32dd3d

Provenance: original. Related work: OP-4561, IN-2865. A local Fourier criterion for the transfer orientation formulation of arXiv:2202.02217 section 4. The criterion would suffice because each selected edge contributes a minus sign at its opposite endpoint, canceled by the alternating local signs. See experiments 80919, 80930, 81008.

Let w be a finite list of numbers in [0,1], with every two distinct positions having weights separated by at least a given positive δ. For every positive N suppose there is a real function p on signings of N copies of the list with sum of squares one. Its Walsh coefficients, defined as sums of p times products of the indicated signs, vanish at odd sizes and have nonnegative product with (−1)^k at size 2k. Under the probability law with masses p² the second moment of the signed sum over any interval of whole copies is at most B, uniformly in N. Then the sum of squares of the weights in one copy is at most B.
-/

open Finset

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

private theorem pg_diag {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    {α : Type} (L : (α → ℝ) →ₗ[ℝ] ℝ) (h1 : L 1 = 1)
    (s : Fin m → α → ℝ) (hs : ∀ i x, s i x = 1 ∨ s i x = -1)
    (η : ℝ) (he : 0 < η) (h : ∀ i j, i ≠ j → |L (s i * s j)| ≤ η) :
    (∑ i, (w i)^2) ≤ L ((∑ i, w i • s i)^2) + m * ((m:ℝ) * η) := by
  have a (i j : Fin m) :
      (if i = j then (w i)^2 else 0) ≤ L ((w i • s i) * (w j • s j)) + η := by
    have e : (w i • s i) * (w j • s j) = (w i * w j) • (s i * s j) := by
      ext x
      simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
      ring
    rw [e,map_smul,smul_eq_mul]
    by_cases o : i = j
    · subst j
      have x : s i * s i = 1 := by
        ext z
        simp only [Pi.mul_apply,Pi.one_apply]
        rcases hs i z with p|p <;> rw [p] <;> norm_num
      rw [if_pos rfl,x,h1]
      linarith
    rw [if_neg o]
    have w0 := mul_nonneg (hw i).1 (hw j).1
    have w1 := mul_le_one₀ (hw i).2 (hw j).1 (hw j).2
    have z := mul_le_mul_of_nonneg_left (abs_le.mp (h i j o)).1 w0
    linarith [mul_le_mul_of_nonneg_right w1 he.le]
  have z := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => a i j
  simp only [sum_ite_eq,mem_univ,if_true,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at z
  rw [sq,sum_mul,map_sum]
  simp_rw [mul_sum,map_sum]
  linarith

private theorem pg_change {N m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (δ : ℝ)
    (gap : ∀ i j, i ≠ j → δ ≤ |w i - w j|)
    (b : Fin N) (i j : Fin m) (ne : i ≠ j)
    (f : ℕ → ℝ) (fb : f b.val = 1)
    (x : Fin N × Fin m → Bool) :
    let X (t : ℕ) (u : Fin N × Fin m → Bool) :=
      if ht : t < N then ∑ k, w k * prefix_two_sparse_bit u ((⟨t,ht⟩ : Fin N),k) else 0
    let Y := ∑ t ∈ Ico 0 (0+N), f t • X t
    2*δ ≤ |Y x - Y (prefix_two_sparse_flip (b,i) (b,j) x)| := by
  intro X Y
  let y := prefix_two_sparse_flip (b,i) (b,j) x
  have changebit (k : Fin m) :
      w k * prefix_two_sparse_bit x (b,k) - w k * prefix_two_sparse_bit y (b,k) =
      (if k = i then 2 * w i * prefix_two_sparse_bit x (b,i) else 0) +
      (if k = j then 2 * w j * prefix_two_sparse_bit x (b,j) else 0) := by
    by_cases u : k = i
    · subst k
      cases h : x (b,i) <;> simp [prefix_two_sparse_bit,y,prefix_two_sparse_flip,h,ne] <;> ring
    by_cases v : k = j
    · subst k
      cases h : x (b,j) <;> simp [prefix_two_sparse_bit,y,prefix_two_sparse_flip,h,u] <;> ring
    simp [prefix_two_sparse_bit,y,prefix_two_sparse_flip,u,v]
  have ex : Y x - Y y = 2 * w i * prefix_two_sparse_bit x (b,i) + 2 * w j * prefix_two_sparse_bit x (b,j) := by
    dsimp only [Y]
    rw [Finset.sum_apply,Finset.sum_apply,← sum_sub_distrib,sum_eq_single_of_mem b.val (by simp [b.isLt])]
    · rw [fb,one_smul]
      simp only [X,dif_pos b.isLt,Fin.eta]
      rw [← sum_sub_distrib]
      simp_rw [changebit]
      simp [sum_add_distrib]
    intro t _ tb
    simp only [Pi.smul_apply,smul_eq_mul,X]
    split
    · rename_i ht
      have o : (⟨t,ht⟩ : Fin N) ≠ b := fun e => tb (congrArg Fin.val e)
      simp [prefix_two_sparse_bit,y,prefix_two_sparse_flip,o]
    · simp
  change 2*δ ≤ |Y x - Y y|
  rw [ex]
  have a := hw i
  have c := hw j
  have g := gap i j ne
  have bit (k) : prefix_two_sparse_bit x (b,k) = 1 ∨ prefix_two_sparse_bit x (b,k) = -1 := by
    unfold prefix_two_sparse_bit
    split <;> simp
  rcases bit i with h|h <;> rcases bit j with l|l <;> rw [h,l] <;> 
    rcases le_abs.mp g with g|g <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)

theorem prefix_two_sparse_signed_moment_barrier {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (δ : ℝ) (hd : 0 < δ)
    (gap : ∀ i j, i ≠ j → δ ≤ |w i - w j|)
    (B : ℝ)
    (h : ∀ N : ℕ, 0 < N → ∃ p : (Fin N × Fin m → Bool) → ℝ,
      (∑ x, (p x)^2) = 1 ∧
      (∀ S : Finset (Fin N × Fin m),
        if Even S.card then 0 ≤ (-1:ℝ)^(S.card/2) * prefix_two_sparse_walsh p S else prefix_two_sparse_walsh p S = 0) ∧
      ∀ l r : ℕ, r ≤ N →
        (∑ x, (p x)^2 * (∑ t ∈ Finset.Ico l r,
          if ht : t < N then ∑ i, w i * prefix_two_sparse_bit x ((⟨t,ht⟩ : Fin N),i) else 0)^2) ≤ B) :
    ∑ i, (w i)^2 ≤ B := by
  classical
  by_contra! low
  let D := (∑ i, (w i)^2) - B
  have dp : 0 < D := sub_pos.mpr low
  let η := D / ((m:ℝ)*m+1)
  have he : 0 < η := by unfold η; positivity
  have small : (m:ℝ) * (m * η) < D := by
    have e : ((m:ℝ)*m+1)*η = D := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨N,hn,T⟩ := prefix_two_sparse_small_weighted_sum B ((η*δ)^2) (by positivity) 1 (by decide)
  obtain ⟨p,hp,hm,hB⟩ := h N hn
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
  have one : L 1 = 1 := by
    change (∑ x, (p x)^2 * (1:ℝ)) = 1
    simpa using hp
  let X := fun t : ℕ => fun x : α =>
    if ht : t < N then ∑ i, w i * prefix_two_sparse_bit x ((⟨t,ht⟩ : Fin N),i) else 0
  have hX (l r) (hr : r ≤ N) : L ((∑ t ∈ Ico l r, X t)^2) ≤ B := by
    change (∑ x, (p x)^2 * (((∑ t ∈ Ico l r, X t)^2) x)) ≤ B
    simp only [Pi.pow_apply,Finset.sum_apply]
    exact hB l r hr
  obtain ⟨k,f,_,hk,_,hf,hY⟩ := T α L pos 0 X (fun j _ hj => hX _ j (by omega))
  let b : Fin N := ⟨k,by omega⟩
  have fb : f b.val = 1 := hf k (mem_Ico.mpr ⟨le_rfl,by omega⟩)
  let Y := ∑ t ∈ Ico 0 (0+N), f t • X t
  have y : (∑ x, (p x)^2 * (Y x)^2) ≤ (η*δ)^2 := hY
  let s (i : Fin m) := fun x : α => prefix_two_sparse_bit x (b,i)
  have cross (i j : Fin m) (ne : i ≠ j) : |L (s i * s j)| ≤ η := by
    have iv := prefix_two_sparse_flip_invol (b,i) (b,j)
    have e : (b,i) ≠ (b,j) := by simp [ne]
    exact (prefix_two_sparse_pair_overlap p hm _ _ e).trans
      (pg_small_overlap p Y _ iv hp δ η hd he y (pg_change w hw δ gap b i j ne f fb))
  have bit (i x) : s i x = 1 ∨ s i x = -1 := by
    unfold s prefix_two_sparse_bit
    split <;> simp
  have diag := pg_diag w hw L one s bit η he cross
  have u := hX k (k+1) (by omega)
  have e : Ico k (k+1) = {k} := by ext z; simp only [mem_Ico,mem_singleton]; omega
  have hbk : k < N := by omega
  have eq : X k = ∑ i, w i • s i := by
    funext x
    simp only [X,dif_pos hbk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [e,sum_singleton,eq] at u
  unfold D at small
  linarith
