import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainTailDerivative

/-!
# balanced_chain_grid_cover

Topic: combinatorics   Node: 6ff65bfd322f

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The grid mixes product measures to estimate the chance of exact balance at several nested ranks.

Consider independent positive labels on 2d sites along a grid of K+1 product measures with probabilities in [1/4,3/4] and common increment 8/(2d). Assume the probability of at least d positives increases from at most δ to at least 1−δ between the endpoints and the probability of exactly d is at most that of an event U plus δ throughout. If (2+32 exp(32) K)δ ≤ 1/2, the sum of the probabilities of U over the grid is at least 1/(64 exp(32)).
-/

open Finset in
set_option maxHeartbeats 1900000 in
theorem balanced_chain_grid_increment {d : ℕ} (hd : 0 < d)
    (p q : Fin (2*d) → ℝ) (bounds : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4 ∧ 1/4 ≤ q i ∧ q i ≤ 3/4)
    (gap : ∀ i, q i - p i = 8/((2*d:ℕ):ℝ)) :
    let mass := fun (u : Fin (2*d) → ℝ) (S : Finset (Fin (2*d))) =>
      ∏ i, if i ∈ S then u i else 1-u i
    (∑ S ∈ univ.filter (fun S : Finset (Fin (2*d)) => d ≤ S.card), mass q S) -
        (∑ S ∈ univ.filter (fun S : Finset (Fin (2*d)) => d ≤ S.card), mass p S) ≤
      32 * Real.exp 32 * ∑ S ∈ univ.filter (fun S : Finset (Fin (2*d)) => S.card = d),
        mass p S := by
  intro mass
  let T := univ.filter (fun S : Finset (Fin (2*d)) => d ≤ S.card)
  let P := univ.filter (fun S : Finset (Fin (2*d)) => S.card = d)
  let v := fun (s : ℝ) i => p i + s * (q i - p i)
  let F := fun s => ∑ S ∈ T, mass (v s) S
  let G := fun s => ∑ S ∈ P, mass (v s) S * ∑ i ∈ S, (q i-p i) / v s i
  have vv (s : ℝ) (sp : 0 ≤ s) (su : s ≤ 1) (i) :
      1/4 ≤ v s i ∧ v s i ≤ 3/4 := by
    obtain ⟨p1,p2,q1,q2⟩ := bounds i
    have nn : 0 ≤ q i - p i := by rw [gap]; positivity
    unfold v
    exact ⟨p1.trans (le_add_of_nonneg_right (mul_nonneg sp nn)), by
      linarith only [q2,mul_le_mul_of_nonneg_right su nn]⟩
  have diff (s : ℝ) (sp : 0 ≤ s) (su : s ≤ 1) : HasDerivAt F (G s) s := by
    apply balanced_chain_tail_derivative d p (fun i => q i-p i) s
    intro i
    change v s i ≠ 0
    linarith only [(vv s sp su i).1]
  obtain ⟨s,⟨sp,su⟩,e⟩ := exists_hasDerivAt_eq_slope F G (show (0:ℝ) < 1 by norm_num)
    (fun z hz => (diff z hz.1 hz.2).continuousAt.continuousWithinAt)
    (fun z hz => diff z hz.1.le hz.2.le)
  have v0 : v 0 = p := by funext i; simp [v]
  have v1 : v 1 = q := by funext i; simp [v]
  simp only [F,v0,v1,sub_zero,div_one] at e
  change (∑ S ∈ T, mass q S) - (∑ S ∈ T, mass p S) ≤ _
  rw [← e,mul_sum]
  let a := 32/((2*d:ℕ):ℝ)
  have an : 0 ≤ a := by unfold a; positivity
  have aa : ((2*d:ℕ):ℝ)*a = 32 := by
    unfold a
    exact mul_div_cancel₀ _ (by positivity)
  have small (i) : q i - p i = a / 4 := by rw [gap]; unfold a; ring
  refine sum_le_sum ?_
  intro S hS
  have factor : (∑ i ∈ S, (q i-p i) / v s i) ≤ 32 := by
    calc
      _ ≤ ∑ _i ∈ S, a := by
        refine sum_le_sum ?_
        intro i _
        have hp := (vv s sp.le su.le i).1
        apply (div_le_iff₀ (by linarith only [hp] : 0 < v s i)).mpr
        linarith only [small i,mul_le_mul_of_nonneg_left hp an]
      _ = (S.card:ℝ)*a := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ((2*d:ℕ):ℝ)*a := mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card ≤ 2*d by simpa using card_le_univ S)) an
      _ = _ := aa
  let x (i : Fin (2*d)) := if i ∈ S then p i else 1-p i
  let y (i : Fin (2*d)) := if i ∈ S then v s i else 1-v s i
  have yn (i) : 0 ≤ y i := by
    obtain ⟨lo,hi⟩ := vv s sp.le su.le i
    unfold y
    split <;> linarith only [lo,hi]
  have point (i) : y i ≤ Real.exp a * x i := by
    have xmin : 1/4 ≤ x i := by
      obtain ⟨lo,hi,-⟩ := bounds i
      unfold x
      split <;> linarith only [lo,hi]
    have xnn : 0 ≤ x i := by linarith only [xmin]
    have drift : y i ≤ x i + a/4 := by
      unfold x y v
      rw [small]
      split <;> linarith only [mul_le_mul_of_nonneg_right su.le an, mul_nonneg sp.le an,an]
    linarith only [drift,mul_le_mul_of_nonneg_left xmin an,
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) xnn]
  have prod : mass (v s) S ≤ Real.exp 32 * mass p S := by
    calc
      _ ≤ ∏ i, Real.exp a * x i := prod_le_prod (fun i _ => yn i) (fun i _ => point i)
      _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
                       ← Real.exp_nat_mul,aa]
  have nn : 0 ≤ mass (v s) S := prod_nonneg (fun i _ => yn i)
  linarith only [mul_le_mul_of_nonneg_left factor nn,prod]

open Finset in
set_option maxHeartbeats 1400000 in
theorem balanced_chain_grid_cover {d K : ℕ} (hd : 0 < d)
    (p : ℕ → Fin (2*d) → ℝ)
    (bounds : ∀ k ≤ K, ∀ i, 1/4 ≤ p k i ∧ p k i ≤ 3/4)
    (gap : ∀ k < K, ∀ i, p (k+1) i - p k i = 8/((2*d:ℕ):ℝ))
    (U : Finset (Finset (Fin (2*d)))) (δ : ℝ)
    (small : 2*δ + 32 * Real.exp 32 * (K*δ) ≤ 1/2) :
    let mass := fun (k : ℕ) (Z : Finset (Fin (2*d))) =>
      ∏ i, if i ∈ Z then p k i else 1-p k i
    let tail := fun k => ∑ Z ∈ univ.filter (fun Z : Finset (Fin (2*d)) => d ≤ Z.card), mass k Z
    let half := fun k => ∑ Z ∈ univ.filter (fun Z : Finset (Fin (2*d)) => d = Z.card), mass k Z
    tail 0 ≤ δ → 1 ≤ tail K + δ →
      (∀ k ≤ K, half k ≤ (∑ Z ∈ U, mass k Z) + δ) →
      1 ≤ 2*(32 * Real.exp 32) * ∑ k : Fin (K+1), ∑ Z ∈ U, mass k.val Z := by
  intro mass tail half h0 hK good
  let a := 32 * Real.exp 32
  let clean := fun k => ∑ Z ∈ U, mass k Z
  have ap : 0 ≤ a := by unfold a; positivity
  have step (k) (hk : k < K) : tail (k+1) - tail k ≤ a * (clean k + δ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (good k hk.le) ap)
    have h := balanced_chain_grid_increment hd (p k) (p (k+1)) (fun i =>
      ⟨(bounds k hk.le i).1,(bounds k hk.le i).2,bounds (k+1) hk i⟩) (gap k hk)
    have eq : univ.filter (fun Z : Finset (Fin (2*d)) => d = Z.card) =
        univ.filter (fun Z : Finset (Fin (2*d)) => Z.card = d) := by ext; simp [eq_comm]
    unfold half
    rw [eq]
    exact h
  have last : 0 ≤ clean K := by
    refine sum_nonneg ?_
    intro Z _
    refine prod_nonneg ?_
    intro i _
    obtain ⟨l,u⟩ := bounds K le_rfl i
    split <;> linarith only [l,u]
  have telesc : tail K - tail 0 ≤ a * ((∑ k ∈ range K, clean k) + K*δ) := by
    have h := sum_le_sum (s := range K) (fun k hk => step k (mem_range.mp hk))
    rw [sum_range_sub,← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
    exact h
  change 1 ≤ 2*a * ∑ k : Fin (K+1), clean k.val
  rw [Fin.sum_univ_eq_sum_range clean,sum_range_succ]
  change 2*δ + a * (K*δ) ≤ 1/2 at small
  linarith only [h0,hK,small,telesc,mul_nonneg ap last]
