import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainGridFilter
import AFTD.Kb.Tcs.BalancedChainGridCover

/-!
# balanced_chain_intercept

Topic: combinatorics   Node: ec272d083521

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The grid mixes product measures to estimate the chance of exact balance at several nested ranks.

Fix natural C and q. On n=2d sufficiently large and any family F of at most C n² sets, consider product probabilities within 1/(1024(q+1)) of 9/16 on a target d-set Y and 7/16 outside Y. Shift every probability by 8k/n−1/8 for integral k from 0 through the floor of n/32. The sum over these shifts of the probabilities of obtaining a d-set Z for which every F-state of discrepancy at most one for Z has discrepancy times q at most n for Y is bounded below by a positive constant.
-/

open Filter in
open scoped Topology in
theorem balanced_chain_grid_small (C : ℕ) (t δ : ℝ) (tp : 0 < t) (dp : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, (n:ℝ) * ((C:ℝ)*n^2+1) * (2 * Real.exp (-(t^2)*n)) ≤ δ := by
  have decay (m : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^m * Real.exp (-(t^2)*n))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m _ (pow_pos tp 2)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : Tendsto (fun n : ℕ => (n:ℝ) * ((C:ℝ)*n^2+1) * (2 * Real.exp (-(t^2)*n)))
      atTop (𝓝 0) := by
    have a := ((decay 3).const_mul (2*(C:ℝ))).add ((decay 1).const_mul 2)
    simp only [mul_zero,add_zero] at a
    refine a.congr' (Eventually.of_forall ?_)
    intro n
    ring
  exact eventually_atTop.1 (h.eventually (ge_mem_nhds dp))

open Finset in
set_option maxHeartbeats 1100000 in
theorem balanced_chain_grid_deviation {n : ℕ} (Y : Finset (Fin n)) (b : Fin n → ℝ)
    (g t : ℝ) (tp : 0 < t) (hb : ∀ i, |b i - (if i ∈ Y then 9/16 else 7/16)| ≤ t)
    (Z X : Finset (Fin n)) (hz : |((X ∩ Z).card : ℝ) - ∑ i ∈ X, (b i + g)| ≤ 2*t*n) :
    |((X ∩ Z).card : ℝ) - X.card/2 - (2*((X ∩ Y).card : ℝ) - X.card)/16 -
        X.card*g| ≤ 3*t*n := by
  let base (i : Fin n) : ℝ := if i ∈ Y then 9/16 else 7/16
  have l : (∑ i ∈ X, (base i + g - t)) ≤ ∑ i ∈ X, (b i + g) := by
    refine sum_le_sum ?_
    intro i _
    unfold base
    linarith only [(abs_le.mp (hb i)).1]
  have u : (∑ i ∈ X, (b i + g)) ≤ ∑ i ∈ X, (base i + g + t) := by
    refine sum_le_sum ?_
    intro i _
    unfold base
    linarith only [(abs_le.mp (hb i)).2]
  have exactMean : (∑ i ∈ X, (base i + g)) =
      (X.card:ℝ)/2 + (2*((X ∩ Y).card : ℝ) - X.card)/16 + X.card*g := by
    calc
      _ = ∑ i ∈ X, ((7/16+g) + (if i ∈ Y then (1:ℝ)/8 else 0)) := by
        apply sum_congr rfl
        intro i _
        unfold base
        split <;> ring
      _ = _ := by
        rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,
          nsmul_eq_mul,nsmul_eq_mul]
        ring
  rw [sum_sub_distrib,exactMean,sum_const,nsmul_eq_mul] at l
  rw [sum_add_distrib (f := fun i => base i + g) (g := fun _ => t),exactMean,sum_const,nsmul_eq_mul] at u
  have xn : (X.card:ℝ) ≤ n := by
    exact_mod_cast (show X.card ≤ n by simpa using card_le_univ X)
  obtain ⟨a,c⟩ := abs_le.mp hz
  apply abs_le.mpr
  constructor <;> linarith only [l,u,a,c,mul_le_mul_of_nonneg_right xn tp.le]

open Finset in
set_option maxHeartbeats 1500000 in
theorem balanced_chain_grid_compatible {d q : ℕ} (large : 16*q ≤ 2*d)
    (F : Finset (Finset (Fin (2*d)))) (Y : Finset (Fin (2*d))) (hy : Y.card = d)
    (b : Fin (2*d) → ℝ) (g t : ℝ) (tp : 0 < t) (tu : (q:ℝ)*t ≤ 1/256)
    (hb : ∀ i, |b i - (if i ∈ Y then 9/16 else 7/16)| ≤ t)
    (Z : Finset (Fin (2*d))) (hz : Z.card = d)
    (all : ∀ X ∈ insert univ F, |((X ∩ Z).card : ℝ) - ∑ i ∈ X, (b i + g)| ≤
      2*t*((2*d:ℕ):ℝ)) :
    ∀ X ∈ F, X.card ≤ 2*(X ∩ Z).card + 1 → 2*(X ∩ Z).card ≤ X.card + 1 →
      q*X.card ≤ 2*q*(X ∩ Y).card + 2*d ∧ 2*q*(X ∩ Y).card ≤ q*X.card + 2*d := by
  intro X hX hl hu
  have a := balanced_chain_grid_deviation Y b g t tp hb Z univ (all _ (mem_insert_self _ _))
  have c := balanced_chain_grid_deviation Y b g t tp hb Z X (all _ (mem_insert_of_mem hX))
  simp only [univ_inter,hz,hy,card_univ,Fintype.card_fin] at a
  have xn : (X.card:ℝ) ≤ ((2*d:ℕ):ℝ) := by
    exact_mod_cast (show X.card ≤ 2*d by simpa using card_le_univ X)
  have bn : 16*(q:ℝ) ≤ ((2*d:ℕ):ℝ) := by exact_mod_cast large
  have low : (X.card:ℝ) ≤ 2*((X ∩ Z).card : ℝ) + 1 := by exact_mod_cast hl
  have up : 2*((X ∩ Z).card : ℝ) ≤ X.card + 1 := by exact_mod_cast hu
  have sg : |(X.card:ℝ)*g| ≤ 3*t*((2*d:ℕ):ℝ) := by
    rw [abs_mul,Nat.abs_cast]
    refine le_trans (mul_le_mul_of_nonneg_right xn (abs_nonneg g)) ?_
    have mul := (abs_mul ((2*d:ℕ):ℝ) g).symm
    rw [Nat.abs_cast] at mul
    rw [mul]
    obtain ⟨l,u⟩ := abs_le.mp a
    apply abs_le.mpr
    push_cast at l u ⊢
    constructor <;> linarith only [l,u]
  have y : |2*((X ∩ Y).card : ℝ) - X.card| ≤ 8 + 96*t*((2*d:ℕ):ℝ) := by
    obtain ⟨l,u⟩ := abs_le.mp c
    obtain ⟨gl,gu⟩ := abs_le.mp sg
    apply abs_le.mpr
    constructor <;> linarith only [l,u,gl,gu,low,up]
  have max : (q:ℝ) * |2*((X ∩ Y).card : ℝ) - X.card| ≤ ((2*d:ℕ):ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg q))
    linarith only [bn,mul_le_mul_of_nonneg_right tu (Nat.cast_nonneg (2*d)), Nat.cast_nonneg (α := ℝ) (2*d)]
  rw [← Nat.abs_cast q (R := ℝ),← abs_mul] at max
  obtain ⟨lo,hi⟩ := abs_le.mp max
  have result : (q:ℝ)*X.card ≤ 2*q*((X ∩ Y).card : ℝ) + ((2*d:ℕ):ℝ) ∧
      2*q*((X ∩ Y).card : ℝ) ≤ (q:ℝ)*X.card + ((2*d:ℕ):ℝ) := by
    constructor <;> linarith only [lo,hi]
  exact_mod_cast result

open Finset in
set_option maxHeartbeats 900000 in
theorem balanced_chain_grid_endpoints {d : ℕ} (hd : 0 < d)
    (Y : Finset (Fin (2*d))) (hy : Y.card = d) (b : Fin (2*d) → ℝ)
    (g t : ℝ) (tp : 0 < t) (tu : t ≤ 1/256)
    (hb : ∀ i, |b i - (if i ∈ Y then 9/16 else 7/16)| ≤ t)
    (Z : Finset (Fin (2*d))) (hz : |((univ ∩ Z).card : ℝ) - ∑ i, (b i + g)| ≤
      2*t*((2*d:ℕ):ℝ)) :
    (g ≤ -1/16 → Z.card < d) ∧ (1/16 ≤ g → d ≤ Z.card) := by
  have a := balanced_chain_grid_deviation Y b g t tp hb Z univ hz
  simp only [univ_inter,hy,card_univ,Fintype.card_fin] at a
  obtain ⟨l,u⟩ := abs_le.mp a
  have dd : (0:ℝ) < d := by exact_mod_cast hd
  push_cast at l u
  constructor
  · intro h
    have lt : (Z.card:ℝ) < d := by
      linarith only [dd,u,mul_le_mul_of_nonneg_left h dd.le,mul_le_mul_of_nonneg_left tu dd.le]
    exact_mod_cast lt
  intro h
  have le : (d:ℝ) ≤ Z.card := by
    linarith only [dd,l,mul_le_mul_of_nonneg_left h dd.le,mul_le_mul_of_nonneg_left tu dd.le]
  exact_mod_cast le

open Finset in
set_option maxHeartbeats 1000000 in
theorem balanced_chain_grid_sites {n : ℕ} (hn : 128 ≤ n)
    (Y : Finset (Fin n)) (b : Fin n → ℝ)
    (hb : ∀ i, |b i - (if i ∈ Y then 9/16 else 7/16)| ≤ 1/256) :
    let g := fun k : ℕ => 8*(k:ℝ)/(n:ℝ) - 1/8
    let p := fun k i => b i + g k
    (∀ k ≤ n/32, ∀ i, 1/4 ≤ p k i ∧ p k i ≤ 3/4) ∧
    (∀ k < n/32, ∀ i, p (k+1) i - p k i = 8/(n:ℝ)) ∧
    g 0 ≤ -1/16 ∧ 1/16 ≤ g (n/32) := by
  intro g p
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have range (k : ℕ) (hk : k ≤ n/32) : -1/8 ≤ g k ∧ g k ≤ 1/8 := by
    have h : 32*(k:ℝ) ≤ n := by exact_mod_cast (show 32*k ≤ n by omega)
    have lo : 0 ≤ 8*(k:ℝ)/(n:ℝ) := by positivity
    have hi : 8*(k:ℝ)/(n:ℝ) ≤ 1/4 := (div_le_iff₀ np).mpr (by linarith only [h])
    unfold g
    constructor <;> linarith only [lo,hi]
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk i
    obtain ⟨lo,hi⟩ := range k hk
    obtain ⟨l,u⟩ := abs_le.mp (hb i)
    unfold p
    by_cases h : i ∈ Y
    · rw [if_pos h] at l u
      constructor <;> linarith only [l,u,lo,hi]
    rw [if_neg h] at l u
    constructor <;> linarith only [l,u,lo,hi]
  · intro k _ i
    unfold p g
    push_cast
    ring
  · unfold g
    norm_num
  have h : 3*(n:ℝ) ≤ 128*((n/32:ℕ):ℝ) := by
    exact_mod_cast (show 3*n ≤ 128*(n/32) by omega)
  have hi : 3/16 ≤ 8*((n/32:ℕ):ℝ)/(n:ℝ) := (le_div_iff₀ np).mpr (by linarith only [h])
  unfold g
  linarith only [hi]

open Finset in
set_option maxHeartbeats 1200000 in
theorem balanced_chain_grid_error {C n K : ℕ} (hn : 0 < n) (hk : K ≤ n)
    (a t : ℝ) (ap : 0 ≤ a)
    (small : (n:ℝ) * ((C:ℝ)*n^2+1) * (2 * Real.exp (-(t^2)*n)) ≤ 1/(2*(2+a)))
    (F : Finset (Finset (Fin n))) (hF : F.card ≤ C*n^2) :
    let δ := ((insert univ F).card:ℝ) * (2 * Real.exp (-(t^2)*n))
    2*δ + a * (K*δ) ≤ 1/2 := by
  intro δ
  have size : ((insert univ F).card:ℝ) ≤ (C:ℝ)*n^2+1 := by
    exact_mod_cast ((card_insert_le univ F).trans (Nat.add_le_add_right hF 1))
  have nn : 0 ≤ δ := by unfold δ; positivity
  have h1 : 1*δ ≤ (n:ℝ)*δ := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 1 ≤ n from hn)) nn
  have h2 : (K:ℝ)*δ ≤ (n:ℝ)*δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) nn
  have h3 : (n:ℝ)*δ ≤ 1/(2*(2+a)) := by
    unfold δ
    rw [← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size
      (Nat.cast_nonneg n)) (by positivity)) small
  have h4 := (le_div_iff₀ (by positivity : (0:ℝ) < 2*(2+a))).mp h3
  linarith only [h1,mul_le_mul_of_nonneg_left h2 ap,h4]

open Finset in
set_option maxHeartbeats 3500000 in
theorem balanced_chain_intercept (C q : ℕ) :
    ∃ D N : ℕ, 0 < D ∧ ∀ d ≥ N, 0 < d →
      ∀ F : Finset (Finset (Fin (2*d))), F.card ≤ C*(2*d)^2 →
      ∀ Y : Finset (Fin (2*d)), Y.card = d →
      ∀ b : Fin (2*d) → ℝ, (∀ i, |b i - (if i ∈ Y then 9/16 else 7/16)| ≤
        1/(1024*((q:ℝ)+1))) →
      1 ≤ (D:ℝ) * ∑ k : Fin (2*d/32+1),
        ∑ Z ∈ univ.filter (fun Z : Finset (Fin (2*d)) => Z.card = d ∧
          ∀ X ∈ F, X.card ≤ 2*(X ∩ Z).card + 1 → 2*(X ∩ Z).card ≤ X.card + 1 →
            q*X.card ≤ 2*q*(X ∩ Y).card + 2*d ∧ 2*q*(X ∩ Y).card ≤ q*X.card + 2*d),
          ∏ i, if i ∈ Z then b i + (8*(k.val:ℝ)/(2*d:ℕ) - 1/8)
            else 1-(b i + (8*(k.val:ℝ)/(2*d:ℕ) - 1/8)) := by
  let t := 1/(256*((q:ℝ)+1))
  let a := 32 * Real.exp 32
  have ap : 0 < a := by unfold a; positivity
  have tp : 0 < t := by unfold t; positivity
  have tu : t ≤ 1/256 := by
    unfold t
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 256*((q:ℝ)+1))).mpr
    linarith only [Nat.cast_nonneg (α := ℝ) q]
  have tq : (q:ℝ)*t ≤ 1/256 := by
    unfold t
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 256*((q:ℝ)+1))).mpr
    linarith
  have ts : t ≤ 1 := by linarith only [tu]
  obtain ⟨D,hD⟩ := exists_nat_gt (2*a)
  obtain ⟨N,hN⟩ := balanced_chain_grid_small C t (1/(2*(2+a))) tp (by positivity)
  have dp : 0 < (D:ℝ) := lt_trans (by positivity) hD
  refine ⟨D,N + 128 + 16*q,by exact_mod_cast dp,?_⟩
  intro d hd dd F hF Y hy b hb
  let K := 2*d/32
  let g := fun k : ℕ => 8*(k:ℝ)/(2*d:ℕ) - 1/8
  let p := fun k i => b i + g k
  let mass (k : ℕ) (Z : Finset (Fin (2*d))) := ∏ i, if i ∈ Z then p k i else 1-p k i
  let T := univ.filter (fun Z : Finset (Fin (2*d)) => d ≤ Z.card)
  let P := univ.filter (fun Z : Finset (Fin (2*d)) => d = Z.card)
  let U := univ.filter (fun Z : Finset (Fin (2*d)) => Z.card = d ∧
    ∀ X ∈ F, X.card ≤ 2*(X ∩ Z).card + 1 → 2*(X ∩ Z).card ≤ X.card + 1 →
      q*X.card ≤ 2*q*(X ∩ Y).card + 2*d ∧ 2*q*(X ∩ Y).card ≤ q*X.card + 2*d)
  let δ := ((insert univ F).card:ℝ) * (2*Real.exp (-(t^2)*((2*d:ℕ):ℝ)))
  have close (i) : |b i - (if i ∈ Y then 9/16 else 7/16)| ≤ t := by
    apply le_trans (hb i)
    unfold t
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) q])
  obtain ⟨bounds,gap,g0,gK⟩ := balanced_chain_grid_sites (show 128 ≤ 2*d by omega)
    Y b (fun i => (close i).trans tu)
  have prob (k) (hk : k ≤ K) (i) : 0 ≤ p k i ∧ p k i ≤ 1 := by
    have h : 1/4 ≤ p k i ∧ p k i ≤ 3/4 := bounds k hk i
    constructor <;> linarith only [h.1,h.2]
  have nn (k) (hk : k ≤ K) (Z) : 0 ≤ mass k Z := by
    refine prod_nonneg ?_
    intro i _
    split
    · exact (prob k hk i).1
    · exact sub_nonneg.mpr (prob k hk i).2
  have small : 2*δ + a * (K*δ) ≤ 1/2 := balanced_chain_grid_error (by omega)
    (show K ≤ 2*d by unfold K; omega) a t ap.le (hN (2*d) (by omega)) F hF
  have left : (∑ Z ∈ T, mass 0 Z) ≤ δ := by
    have h := balanced_chain_grid_filter (p 0) (prob 0 (Nat.zero_le _)) (insert univ F)
      t tp ts T ∅ (by
        intro Z hz ok
        have lt := (balanced_chain_grid_endpoints dd Y hy b (g 0) t tp tu close Z
          (ok _ (mem_insert_self _ _))).1 g0
        exact ((not_le.mpr lt) (mem_filter.mp hz).2).elim)
    rw [sum_empty,zero_add] at h
    exact h
  have right : 1 ≤ (∑ Z ∈ T, mass K Z) + δ := by
    have h := balanced_chain_grid_filter (p K) (prob K le_rfl) (insert univ F)
      t tp ts univ T (by
        intro Z _ ok
        exact mem_filter.mpr ⟨mem_univ _,(balanced_chain_grid_endpoints dd Y hy b (g K)
          t tp tu close Z (ok _ (mem_insert_self _ _))).2 gK⟩)
    have total : (∑ Z, mass K Z) = 1 := by
      unfold mass
      rw [balanced_chain_bernoulli_product (p K) (fun i => 1-p K i)]
      exact prod_eq_one (fun i _ => by ring)
    rw [← total]
    exact h
  have good (k) (hk : k ≤ K) : (∑ Z ∈ P, mass k Z) ≤ (∑ Z ∈ U, mass k Z) + δ := by
    apply balanced_chain_grid_filter (p k) (prob k hk) (insert univ F) t tp ts P U
    intro Z hz ok
    have z : Z.card = d := (mem_filter.mp hz).2.symm
    exact mem_filter.mpr ⟨mem_univ _,z,balanced_chain_grid_compatible (by omega : 16*q ≤ 2*d)
      F Y hy b (g k) t tp tq close Z z ok⟩
  have main := balanced_chain_grid_cover dd p bounds gap U δ small left right good
  refine main.trans (mul_le_mul_of_nonneg_right hD.le ?_)
  exact sum_nonneg (fun k _ => sum_nonneg (fun Z _ => nn k.val (Nat.le_of_lt_succ k.isLt) Z))
