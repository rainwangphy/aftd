import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainIntercept
import AFTD.Kb.Tcs.BalancedChainPerturb
import AFTD.Kb.Tcs.BalancedChainCenteredGrid
import AFTD.Kb.Tcs.BalancedChainThickPalette
import AFTD.Kb.Tcs.BalancedChainGridTest
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_mixture_law

Topic: combinatorics   Node: 17b3fa29961a

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in §7 of arXiv:2612.39219. Strengthening of the eight-rank estimate for use in a local obstruction.

For each C and q, all sufficiently large even n, a family F of at most C n² sets and target half-set Y, there is a probability law on half-sets Z. On its support, every F-state with discrepancy at most one for Z has discrepancy times q at most n for Y. For 1≤h≤8 nested even F-states with rank gaps at least n/s including both ends, each with at least n²/s^16 F-states within symmetric difference n/(10^9 s), simultaneous bisection has probability at most K s^96/n^h. Here s is any positive integer. For q=0 the law comes from a finite mixture of product measures with site probabilities in [1/4,3/4], conditioned on the half slice. For |E| groups of floor(n/32)+1 measures each, the total pre-normalization half-slice mass is at least |E|/L. K and L depend only on C and q.
-/

open Finset in
set_option maxHeartbeats 1800000 in
theorem balanced_chain_grid_condition {α β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
    (E : Finset α) (U : Finset γ) (p : α → β → γ → ℝ)
    (nn : ∀ x ∈ E, ∀ k Z, 0 ≤ p x k Z)
    (L M : ℕ) (mp : 0 < M) (size : M ≤ 2*E.card)
    (mass : ∀ x ∈ E, 1 ≤ (L:ℝ) * ∑ k, ∑ Z ∈ U, p x k Z) :
    ∃ μ : γ → ℝ, (∀ Z, 0 ≤ μ Z) ∧ (∑ Z, μ Z) = 1 ∧
      (∀ Z, 0 < μ Z → Z ∈ U) ∧
      (∃ t : ℝ, 0 < t ∧ (E.card:ℝ) ≤ L*t ∧
        ∀ Z ∈ U, μ Z * t = ∑ x ∈ E, ∑ k, p x k Z) ∧
      ∀ (T : Finset γ) (a b : ℝ), 0 ≤ b →
        a * (∑ x ∈ E, ∑ k, ∑ Z ∈ T ∩ U, p x k Z) ≤ b*M →
        a * (∑ Z ∈ T, μ Z) ≤ b*(2*L) := by
  classical
  let w (Z : γ) := if Z ∈ U then ∑ x ∈ E, ∑ k, p x k Z else 0
  have wn (Z : γ) : 0 ≤ w Z := by
    unfold w
    split
    · exact sum_nonneg fun x hx => sum_nonneg fun k _ => nn x hx k Z
    exact le_rfl
  have formula (T : Finset γ) : ∑ Z ∈ T, w Z =
      ∑ x ∈ E, ∑ k, ∑ Z ∈ T ∩ U, p x k Z := by
    dsimp only [w]
    rw [← sum_filter,show T.filter (fun Z => Z ∈ U) = T ∩ U by ext; simp,sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  let t := ∑ Z, w Z
  have sm : (E.card:ℝ) ≤ L*t := by
    unfold t
    rw [formula,univ_inter,mul_sum]
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      sum_le_sum (s := E) (f := fun _ => (1:ℝ)) mass
  have lb : (M:ℝ) ≤ 2*L*t := by
    have sz : (M:ℝ) ≤ 2*E.card := by exact_mod_cast size
    linarith
  have tp : 0 < t := by
    by_contra! ht
    have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2*L by positivity) ht
    have : (0:ℝ) < M := by exact_mod_cast mp
    linarith
  refine ⟨fun Z => w Z / t,fun Z => div_nonneg (wn Z) tp.le,?_,?_,?_,?_⟩
  · rw [← sum_div]
    exact div_self tp.ne'
  · intro Z hz
    by_contra hu
    simp [w,hu] at hz
  · refine ⟨t,tp,sm,?_⟩
    intro Z hz
    rw [div_mul_cancel₀ _ tp.ne']
    exact if_pos hz
  intro T a b hp h
  rw [← sum_div,← mul_div_assoc]
  apply (div_le_iff₀ tp).mpr
  rw [formula,mul_assoc b]
  exact h.trans (mul_le_mul_of_nonneg_left lb hp)

open Finset in
set_option maxHeartbeats 900000 in
theorem balanced_chain_grid_constant {D L s h : ℕ} (dp : 0 < D) (lp : 0 < L)
    (sp : 0 < s) (hh : h ≤ 8) :
    (((D*s^12:ℕ):ℝ)^h * 2048^(h+1)) * (2*L) ≤
      ((D^8*2048^9*(2*L):ℕ):ℝ) * (s:ℝ)^96 := by
  have hd : D^h ≤ D^8 := Nat.pow_le_pow_right dp hh
  have hs : s^(12*h) ≤ s^96 := Nat.pow_le_pow_right sp (by omega)
  have ho : (2048:ℕ)^(h+1) ≤ 2048^9 := Nat.pow_le_pow_right (by decide) (by omega)
  have z := Nat.mul_le_mul_right (2*L) (Nat.mul_le_mul (Nat.mul_le_mul hd hs) ho)
  have e : (D*s^12)^h * 2048^(h+1) * (2*L) ≤ D^8*2048^9*(2*L)*s^96 := by
    rw [mul_pow,← pow_mul]
    exact z.trans_eq (by ring)
  exact_mod_cast e

set_option maxHeartbeats 3600000

open Finset in
theorem balanced_chain_mixture_law (C q : ℕ) :
    ∃ K L N : ℕ, 0 < K ∧ 0 < L ∧ ∀ d ≥ N, 0 < d →
      ∀ F : Finset (Finset (Fin (2*d))), F.card ≤ C*(2*d)^2 →
      ∀ Y : Finset (Fin (2*d)), Y.card = d →
      ∃ μ : Finset (Fin (2*d)) → ℝ, (∀ Z, 0 ≤ μ Z) ∧ (∑ Z, μ Z) = 1 ∧
        (∀ Z, 0 < μ Z → Z.card = d ∧
          ∀ X ∈ F, X.card ≤ 2*(X ∩ Z).card + 1 → 2*(X ∩ Z).card ≤ X.card + 1 →
            q*X.card ≤ 2*q*(X ∩ Y).card + 2*d ∧ 2*q*(X ∩ Y).card ≤ q*X.card + 2*d) ∧
        (q = 0 → ∃ (α : Type) (E : Finset α)
          (p : α → Fin (2*d/32+1) → Fin (2*d) → ℝ) (t : ℝ),
          0 < t ∧ (E.card:ℝ) ≤ L*t ∧
          (∀ x ∈ E, ∀ k i, 1/4 ≤ p x k i ∧ p x k i ≤ 3/4) ∧
          ∀ Z : Finset (Fin (2*d)), Z.card = d → μ Z * t =
            ∑ x ∈ E, ∑ k, ∏ i, if i ∈ Z then p x k i else 1-p x k i) ∧
        ∀ s : ℕ, 0 < s →
          ∀ h : ℕ, 1 ≤ h → h ≤ 8 →
          ∀ A : Fin h → Finset (Fin (2*d)), Monotone A →
          (∀ j, A j ∈ F ∧ (A j).card % 2 = 0 ∧
            2*d ≤ s*(A j).card ∧ 2*d ≤ s*(2*d-(A j).card) ∧
            (2*d)^2 ≤ s^16 * (F.filter (fun B =>
              1000000000*s*((B \ A j).card + (A j \ B).card) ≤ 2*d)).card) →
          (∀ j k, j < k → 2*d ≤ s*((A k).card - (A j).card)) →
          ((2*d : ℕ) : ℝ)^h *
            (∑ Z ∈ univ.filter (fun Z : Finset (Fin (2*d)) =>
              ∀ j, 2*(A j ∩ Z).card = (A j).card), μ Z) ≤ (K : ℝ) * (s : ℝ)^96 := by
  classical
  obtain ⟨D,dp,grids⟩ := balanced_chain_centered_grid C q
  obtain ⟨L,N,lp,lower⟩ := balanced_chain_intercept C q
  let K := D^8*2048^9*(2*L)
  have kp : 0 < K := by unfold K; positivity
  refine ⟨K,L,N,kp,lp,?_⟩
  intro d dn hd F size Y hy
  let n := 2*d
  have np : 0 < n := by dsimp [n]; omega
  obtain ⟨ι,fi,de,r,W,rp,ct,net⟩ := balanced_chain_thick_palette np F size
  letI : Fintype ι := fi
  letI : DecidableEq ι := de
  let X := Finset (Fin n)
  choose u v big zero small jump using fun i : ι => grids n np (r i) (rp i)
  let δ : ℝ := 1/(1024*((q:ℝ)+1))
  have dpos : 0 < δ := by unfold δ; positivity
  obtain ⟨E,g,half,bound,clip⟩ := balanced_chain_perturb np r rp ct W δ dpos u v zero small
  let Ω := (i : ι) → Fin (u i+1)
  let b (x : Ω) (i : Fin n) := (if i ∈ Y then 9/16 else 7/16) + g x i
  let p (x : Ω) (k : Fin (n/32+1)) (i : Fin n) := b x i + (8*(k.val:ℝ)/n - 1/8)
  have close (x : Ω) (i) : |b x i - (if i ∈ Y then 9/16 else 7/16)| ≤ δ := by
    simpa only [b,add_sub_cancel_left] using bound x i
  have prob (x : Ω) (k) (i) : 1/4 ≤ p x k i ∧ p x k i ≤ 3/4 := by
    have dz : δ ≤ 1/1024 := by
      unfold δ
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) q]
    have gv := abs_le.mp ((bound x i).trans dz)
    have hp : (0:ℝ) < n := by exact_mod_cast np
    have kn : (8:ℝ)*k.val/n ≤ 1/4 := by
      apply (div_le_iff₀ hp).mpr
      have hz : 32*k.val ≤ n := by omega
      have : (32:ℝ)*k.val ≤ n := by exact_mod_cast hz
      linarith
    have kl : (0:ℝ) ≤ 8*k.val/n := by positivity
    dsimp only [p,b]
    split <;> constructor <;> linarith
  let U := univ.filter (fun Z : X => Z.card = d ∧
    ∀ A ∈ F, A.card ≤ 2*(A ∩ Z).card + 1 → 2*(A ∩ Z).card ≤ A.card + 1 →
      q*A.card ≤ 2*q*(A ∩ Y).card + n ∧ 2*q*(A ∩ Y).card ≤ q*A.card + n)
  let mass (x : Ω) (k : Fin (n/32+1)) (Z : X) :=
    ∏ i, if i ∈ Z then p x k i else 1-p x k i
  have nn : ∀ x ∈ E, ∀ k Z, 0 ≤ mass x k Z := by
    intro x _ k Z
    refine prod_nonneg ?_
    intro i _
    have hi := prob x k i
    split <;> linarith
  have card : 0 < Fintype.card Ω := Fintype.card_pos
  obtain ⟨μ,nonneg,one,supp,repr,test⟩ := balanced_chain_grid_condition E U mass nn L
    (Fintype.card Ω) card half (fun x _ => lower d dn hd F size Y hy (b x) (close x))
  refine ⟨μ,nonneg,one,fun Z hz => (mem_filter.mp (supp Z hz)).2,?_,?_⟩
  · intro hq
    obtain ⟨t,tp,sz,rep⟩ := repr
    refine ⟨Ω,E,p,t,tp,sz,fun x _ => prob x,?_⟩
    intro Z hz
    exact rep Z (by simp [U,hq,hz])
  intro s sp h _ hh A mono side gap
  let T := univ.filter (fun Z : X => ∀ j, 2*(A j ∩ Z).card = (A j).card)
  by_cases sn : s ≤ n
  · choose f rf near using fun j : Fin h =>
      net s sp sn (A j) (side j).1 (side j).2.2.2.2
    have width (j) : n ≤ D*s^12*(u (f j)+1) := by
      simpa only [rf] using big (f j)
    have step (j) (a b) (ne : a ≠ b) : (2:ℝ)*s ≤ n*|v (f j) a - v (f j) b| := by
      simpa only [rf] using jump (f j) a b ne
    let c := ((D*s^12:ℕ):ℝ)^h * 2048^(h+1)
    have cp : 0 ≤ c := by unfold c; positivity
    refine le_trans (test T ((n:ℝ)^h) c cp ?_) (balanced_chain_grid_constant dp lp sp hh)
    have target (Z : X) (hz : Z ∈ T ∩ U) :
        2*Z.card = n ∧ ∀ j, 2*(A j ∩ Z).card = (A j).card := by
      obtain ⟨a,b⟩ := mem_inter.mp hz
      exact ⟨by rw [(mem_filter.mp b).2.1],(mem_filter.mp a).2⟩
    refine le_trans (balanced_chain_grid_test np (by dsimp [n]; omega) sp hh A mono
      (fun j => ⟨(side j).2.1,(side j).2.2.1,(side j).2.2.2.1⟩)
      gap W f near u v width step E b ?_ p (fun x _ => prob x)
      (fun _ _ _ => rfl) (T ∩ U) target) ?_
    · intro x hx y hy off
      have cl := clip s sp x hx y hy (by
        intro i hi
        apply off
        intro hm
        obtain ⟨j,_,rfl⟩ := mem_image.mp hm
        exact hi (rf j))
      simpa only [b,add_sub_add_left_eq_sub] using cl
    · unfold c
      change _ ≤ _ * (Fintype.card ((i : ι) → Fin (u i+1)) : ℝ)
      exact le_of_eq (by ring)
  have probT : ∑ Z ∈ T, μ Z ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nonneg i)).trans_eq one
  have power : n^h ≤ K*s^96 := by
    have t := Nat.pow_le_pow_left (le_of_not_ge sn) h
    exact t.trans ((Nat.pow_le_pow_right sp (show h ≤ 96 by omega)).trans
      (Nat.le_mul_of_pos_left _ kp))
  refine le_trans (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ (n:ℝ)^h) probT) ?_
  exact_mod_cast power
