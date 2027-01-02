import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing

/-!
# ulam_two_window_projection

Topic: combinatorics   Node: e6c6c4a1199f

Provenance: helper lemma. IN-3959. Finite high-degree estimate in state/campaigns/ulam_anticode_conjecture/shift-3959.md for the priority coupling toward ulam_three_regular_slices, OP-4544, arXiv:2403.02276.

For a uniform letter let each phase θ in a finite field give a uniform field-valued tie. On two windows of probability p>0 the ties are separately uniform. On the first all phases agree, and on the second tie θ equals tie zero minus θ. Window weights in [0,1] are allowed. Take h independent letters and a real function f of them centered in every coordinate. For each θ project f orthogonally onto the tie tuple for that one phase across all letters. The projections are represented by separately centered tie functions. Their squared norms averaged over θ are at most 3/K times the squared norm of f when K is a positive integer, the first K² natural numbers have distinct field images and h≤H², K³ H≤ph for some H>0.
-/

set_option maxHeartbeats 1200000
namespace UShift
open Finset
open scoped BigOperators
noncomputable section
variable {ι A Z : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Field Z] [Fintype Z]

structure Windows (τ : Z → A → Z) (L R : A → ℝ) (p : ℝ) : Prop where
  pos : 0 < p
  le : p ≤ 1
  prob : ∀ W ∈ ({L,R} : Set (A → ℝ)), ∀ x, 0 ≤ W x ∧ W x ≤ 1
  uni : ∀ θ (g : Z → ℝ), (𝔼 x, g (τ θ x)) = 𝔼 z, g z
  cond : ∀ W ∈ ({L,R} : Set (A → ℝ)), ∀ θ (g : Z → ℝ),
    (𝔼 x, W x * g (τ θ x)) = p * 𝔼 z, g z
  left : ∀ x, L x ≠ 0 → ∀ θ σ, τ θ x = τ σ x
  right : ∀ x, R x ≠ 0 → ∀ θ σ, τ θ x = τ σ x + (σ - θ)

def Lift (τ : Z → A → Z) (a : Z → (ι → Z) → ℝ) (θ : Z) (x : ι → A) : ℝ :=
  a θ (τ θ ∘ x)

def shifted (τ : Z → A → Z) (a : Z → (ι → Z) → ℝ) (i : ι) (j : ℕ)
    (θ σ : Z) (x : ι → A) : ℝ :=
  a θ (Function.update (τ θ ∘ x) i (τ θ (x i) + (j:Z) * (σ - θ)))

def Center (a : Z → (ι → Z) → ℝ) : Prop :=
  ∀ θ z i, (𝔼 u, a θ (Function.update z i u)) = 0

variable {τ : Z → A → Z} {a : Z → (ι → Z) → ℝ} {L R : A → ℝ} {p : ℝ}



lemma bessel_sum {I X : Type} [Fintype X] (s : Finset I) (f : I → X → ℝ)
    (orth : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → (𝔼 z, f i z * f k z) = 0)
    {v : ℝ} (norm : ∀ i ∈ s, (𝔼 z, f i z ^ 2) ≤ v) :
    (𝔼 z, (∑ i ∈ s, f i z)^2) ≤ s.card * v := by
  classical
  simp only [sq, sum_mul, mul_sum, expect_sum_comm]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [sum_eq_single_of_mem i hi (fun k hk ne => orth k hk i hi ne)]
  simpa only [sq] using norm i hi

lemma dot_bound {X : Type} [Fintype X] (f g : X → ℝ) {v q : ℝ}
    (pos : 0 < q) (hf : (𝔼 z, f z ^ 2) ≤ q^2*v) (hg : (𝔼 z, g z ^ 2) = v) :
    |𝔼 z, f z * g z| ≤ q * v := by
  apply abs_le.mpr
  have both (c : ℝ) :
      0 ≤ (𝔼 z, f z ^ 2) + 2*c*(𝔼 z, f z * g z) + c^2*(𝔼 z, g z ^ 2) := by
    simp only [mul_expect, ← expect_add_distrib]
    exact expect_nonneg fun z _ => by nlinarith only [sq_nonneg (f z+c*g z)]
  constructor
  · apply le_of_mul_le_mul_left _ pos
    linarith only [both q, hf, congrArg (fun v => q^2*v) hg]
  apply le_of_mul_le_mul_left _ pos
  linarith only [both (-q),hf,congrArg (fun v => q^2*v) hg]

def power (τ : Z → A → Z) (a : Z → (ι → Z) → ℝ) : ℝ :=
  𝔼 θ, 𝔼 x, Lift τ a θ x ^ 2

def pooled (τ : Z → A → Z) (a : Z → (ι → Z) → ℝ) : ℝ :=
  𝔼 x, (𝔼 θ, Lift τ a θ x)^2

abbrev Sample (ι A Z : Type) := Z × Z × (ι → A)
def second (τ : Z → A → Z) (a : Z → (ι → Z) → ℝ) (z : Sample ι A Z) : ℝ :=
  Lift τ a z.2.1 z.2.2

def corr (τ : Z → A → Z) (a : Z → (ι → Z) → ℝ) (j : ℕ) : ℝ :=
  ∑ i : ι, 𝔼 z : Sample ι A Z, shifted τ a i j z.1 z.2.1 z.2.2 * second τ a z

lemma second_norm (τ : Z → A → Z) (a : Z → (ι → Z) → ℝ) :
    (𝔼 z, second τ a z ^ 2) = power τ a := by
  simp only [second,UFans.eprod,Fintype.expect_const,power]

lemma corr_zero (τ : Z → A → Z) (a : Z → (ι → Z) → ℝ) :
    corr τ a 0 = Fintype.card ι * pooled τ a := by
  have sh (i : ι) (θ σ : Z) (x : ι → A) :
      shifted τ a i 0 θ σ x = Lift τ a θ x := by
    simp only [shifted, Nat.cast_zero, zero_mul, add_zero, Lift]
    rw [show τ θ (x i) = (τ θ ∘ x) i by rfl, Function.update_eq_self]
  simp only [corr, second, UFans.eprod, sh, sum_const, card_univ, nsmul_eq_mul, pooled]
  congr 1
  calc
    _ = 𝔼 θ, 𝔼 x, 𝔼 σ, Lift τ a θ x * Lift τ a σ x := by
      exact expect_congr rfl fun _ _ => expect_comm _ _ _
    _ = _ := by
      rw [expect_comm]
      simp only [sq,expect_mul,mul_expect]
      exact expect_congr rfl fun _ _ => expect_comm _ _ _


-- Two different shifts give a bijection from the phase and the old tie to the two new ties.
private lemma ush_pair_avg {u v : Z} (huv : u ≠ v) (θ : Z) (b : Z → ℝ)
    (hb : (𝔼 z, b z) = 0) :
    (𝔼 σ, 𝔼 z, b (z + u * (σ - θ)) * b (z + v * (σ - θ))) = 0 := by
  let t : Z × Z → Z × Z := fun y =>
    (y.2 + u * (y.1 - θ), y.2 + v * (y.1 - θ))
  have inj : Function.Injective t := by
    rintro ⟨σ, z⟩ ⟨σ', z'⟩ he
    have h₁ : z + u * (σ - θ) = z' + u * (σ' - θ) := congrArg Prod.fst he
    have h₂ : z + v * (σ - θ) = z' + v * (σ' - θ) := congrArg Prod.snd he
    have hs : σ = σ' := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr huv)
      linear_combination h₁ - h₂
    subst σ'
    exact Prod.ext rfl (add_right_cancel h₁)
  let e := Equiv.ofBijective t (Finite.injective_iff_bijective.mp inj)
  let g : Z × Z → ℝ := fun y => b y.1 * b y.2
  have eq : (𝔼 y, g (t y)) = 𝔼 y, g y :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  simpa only [UFans.eprod, g, t, ← mul_expect, hb, mul_zero, Fintype.expect_const] using eq

lemma shift_ortho (w : Windows τ L R p) (ca : Center a) (i : ι) {j k : ℕ}
    (jk : (j:Z) ≠ k) (θ : Z) :
    (𝔼 σ, 𝔼 x, shifted τ a i j θ σ x * shifted τ a i k θ σ x) = 0 := by
  rw [expect_comm, ← UFans.avupd i
    (fun x => 𝔼 σ, shifted τ a i j θ σ x * shifted τ a i k θ σ x)]
  refine expect_eq_zero fun x _ => ?_
  rw [expect_comm]
  let b := fun z => a θ (Function.update (τ θ ∘ x) i z)
  simp only [shifted, Function.comp_update, Function.update_self, Function.update_idem]
  refine (expect_congr rfl (fun σ _ => w.uni θ
    (fun z => b (z + (j:Z) * (σ - θ)) * b (z + (k:Z) * (σ - θ))))).trans ?_
  exact ush_pair_avg jk θ b (ca θ (τ θ ∘ x) i)

lemma shift_norm (w : Windows τ L R p) (a : Z → (ι → Z) → ℝ) (i : ι) (j : ℕ)
    (θ σ : Z) :
    (𝔼 x, shifted τ a i j θ σ x ^ 2) = 𝔼 x, Lift τ a θ x ^ 2 := by
  rw [← UFans.avupd i (fun x => shifted τ a i j θ σ x ^ 2),
      ← UFans.avupd i (fun x => Lift τ a θ x ^ 2)]
  refine expect_congr rfl fun x _ => ?_
  let b := fun z => a θ (Function.update (τ θ ∘ x) i z)
  let d := (j:Z) * (σ - θ)
  simp only [shifted, Lift, Function.comp_update, Function.update_self, Function.update_idem]
  change (𝔼 u, b (τ θ u + d) ^ 2) = 𝔼 u, b (τ θ u) ^ 2
  rw [w.uni θ (fun z => b (z + d) ^ 2), w.uni θ (fun z => b z ^ 2)]
  exact Fintype.expect_equiv (Equiv.addRight d) _ _ (fun _ => rfl)



lemma err_ortho (w : Windows τ L R p) (a : Z → (ι → Z) → ℝ)
    {W : A → ℝ} (hW : W ∈ ({L,R} : Set (A → ℝ))) {i k : ι}
    (ne : i ≠ k) (j : ℕ) (θ σ : Z) :
    (𝔼 x, ((p-W (x i))*shifted τ a i j θ σ x) *
      ((p-W (x k))*shifted τ a k j θ σ x)) = 0 := by
  rw [← UFans.avupd i]
  refine expect_eq_zero fun x _ => ?_
  let g : Z → ℝ := fun z =>
    a θ (Function.update (τ θ ∘ x) i (z + (j:Z) * (σ - θ))) *
      ((p-W (x k)) * a θ (Function.update (Function.update (τ θ ∘ x) i z) k
        (τ θ (x k) + (j:Z) * (σ - θ))))
  calc
    _ = 𝔼 y, (p-W y) * g (τ θ y) := by
      refine expect_congr rfl fun y _ => ?_
      simp only [shifted, Function.comp_update, Function.update_self, Function.update_idem,
        Function.update_of_ne ne.symm, g, mul_assoc]
    _ = 0 := by
      simp only [sub_mul, expect_sub_distrib, ← mul_expect, w.uni θ g, w.cond W hW θ g,
        sub_self]

lemma window_swap (w : Windows τ L R p) (a : Z → (ι → Z) → ℝ)
    (i : ι) (j : ℕ) (θ σ : Z) :
    (𝔼 x, R (x i) * shifted τ a i j θ σ x * Lift τ a σ x) =
    (𝔼 x, L (x i) * shifted τ a i (j+1) θ σ x * Lift τ a σ x) := by
  conv_lhs => rw [← UFans.avupd i]
  conv_rhs => rw [← UFans.avupd i]
  refine expect_congr rfl fun x _ => ?_
  let g : Z → ℝ := fun z =>
    a θ (Function.update (τ θ ∘ x) i (z + ((j+1:ℕ):Z) * (σ - θ))) *
      a σ (Function.update (τ σ ∘ x) i z)
  calc
    _ = 𝔼 y, R y * g (τ σ y) := by
      refine expect_congr rfl fun y _ => ?_
      simp only [shifted, Lift, Function.comp_update, Function.update_self,
        Function.update_idem, g, mul_assoc]
      by_cases hr : R y = 0
      · rw [hr, zero_mul, zero_mul]
      have e : τ θ y + (j:Z) * (σ - θ) = τ σ y + ((j+1:ℕ):Z) * (σ - θ) := by
        rw [w.right y hr θ σ, Nat.cast_add, Nat.cast_one]
        ring
      rw [e]
    _ = p * 𝔼 z, g z := w.cond R (by simp) σ g
    _ = 𝔼 y, L y * g (τ σ y) := (w.cond L (by simp) σ g).symm
    _ = _ := by
      refine expect_congr rfl fun y _ => ?_
      simp only [shifted, Lift, Function.comp_update, Function.update_self,
        Function.update_idem, g, mul_assoc]
      by_cases hl : L y = 0
      · rw [hl, zero_mul, zero_mul]
      rw [w.left y hl θ σ]


private def uw_cond_atom (s t : Z) : ℝ := by
  classical
  exact if s = t then (Fintype.card Z : ℝ) else 0

private def uw_cond_mass (s t : ι → Z) : ℝ := ∏ i, uw_cond_atom (s i) (t i)

private lemma uw_cond_mean (s : Z) : (𝔼 u, uw_cond_atom s u) = 1 := by
  classical
  have hn : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card]
  simp [uw_cond_atom, hn]

omit [Nonempty A] in
private lemma uw_cond_prod (f : ι → A → ℝ) :
    (𝔼 x : ι → A, ∏ i, f i (x i)) = ∏ i, 𝔼 u, f i u := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum,
    prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

omit [Nonempty A] in
private lemma uw_cond_eval (w : Windows τ L R p) (θ : Z) (s : ι → Z)
    (g : (ι → Z) → ℝ) :
    (𝔼 x : ι → A, uw_cond_mass s (τ θ ∘ x) * g (τ θ ∘ x)) = g s := by
  have unit : (𝔼 x : ι → A, uw_cond_mass s (τ θ ∘ x)) = 1 := by
    refine (uw_cond_prod (fun i x => uw_cond_atom (s i) (τ θ x))).trans ?_
    exact prod_eq_one fun i _ => (w.uni θ (uw_cond_atom (s i))).trans (uw_cond_mean _)
  have test (z : ι → Z) : uw_cond_mass s z * g z = uw_cond_mass s z * g s := by
    by_cases hz : uw_cond_mass s z = 0
    · rw [hz, zero_mul, zero_mul]
    have h : s = z := by
      funext i
      by_contra hn
      apply hz
      exact prod_eq_zero (mem_univ i) (by simp [uw_cond_atom, hn])
    rw [h]
  simp only [test, ← expect_mul, unit, one_mul]

private lemma uw_cond_erase (s z : ι → Z) (i : ι) :
    (𝔼 u, uw_cond_mass s (Function.update z i u)) =
      ∏ j ∈ univ.erase i, uw_cond_atom (s j) (z j) := by
  have splitMass (u : Z) : uw_cond_mass s (Function.update z i u) =
      uw_cond_atom (s i) u * ∏ j ∈ univ.erase i, uw_cond_atom (s j) (z j) := by
    rw [uw_cond_mass, ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [splitMass, ← expect_mul, uw_cond_mean, one_mul]

lemma project_tie (w : Windows τ L R p) (f : (ι → A) → ℝ)
    (cf : ∀ i x, (𝔼 u, f (Function.update x i u)) = 0) :
    ∃ a : Z → (ι → Z) → ℝ, Center a ∧ ∀ θ (g : (ι → Z) → ℝ),
      (𝔼 x, (f x - Lift τ a θ x) * g (τ θ ∘ x)) = 0 := by
  let a := fun θ (z : ι → Z) => 𝔼 x, f x * uw_cond_mass (τ θ ∘ x) z
  refine ⟨a, ?_, ?_⟩
  · intro θ z i
    unfold a
    rw [expect_comm]
    simp only [← mul_expect, uw_cond_erase]
    let h := fun x : ι → A => ∏ j ∈ univ.erase i, uw_cond_atom (τ θ (x j)) (z j)
    have stable (x : ι → A) (u : A) : h (Function.update x i u) = h x := by
      unfold h
      refine prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    change (𝔼 x, f x * h x) = 0
    rw [← UFans.avupd i (fun x => f x * h x)]
    simp only [stable, ← expect_mul, cf i, zero_mul, Fintype.expect_const]
  · intro θ g
    simp only [sub_mul, expect_sub_distrib]
    refine sub_eq_zero.mpr ?_
    simp only [Lift, a, expect_mul]
    rw [expect_comm]
    refine expect_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← mul_expect, uw_cond_eval w θ]



def crossed (τ : Z → A → Z) (a : Z → (ι → Z) → ℝ) (W : A → ℝ) (j : ℕ) : ℝ :=
  ∑ i : ι, 𝔼 z : Sample ι A Z, W (z.2.2 i) * shifted τ a i j z.1 z.2.1 z.2.2 * second τ a z

lemma approximate (w : Windows τ L R p) (a : Z → (ι → Z) → ℝ)
    {W : A → ℝ} (hW : W ∈ ({L,R} : Set (A → ℝ))) (j : ℕ)
    {H : ℝ} (ph : 0 < H) (nh : (Fintype.card ι:ℝ) ≤ H^2) :
    |p * corr τ a j - crossed τ a W j| ≤ H * power τ a := by
  let f (i : ι) (z : Sample ι A Z) :=
    (p - W (z.2.2 i)) * shifted τ a i j z.1 z.2.1 z.2.2
  have orth : ∀ i ∈ (univ : Finset ι), ∀ k ∈ (univ : Finset ι), i ≠ k →
      (𝔼 z, f i z * f k z) = 0 := by
    intro i _ k _ ne
    simp only [f,UFans.eprod,err_ortho w a hW ne,Fintype.expect_const]
  have norm (i : ι) (_ : i ∈ (univ : Finset ι)) : (𝔼 z, f i z ^ 2) ≤ power τ a := by
    calc
      _ ≤ 𝔼 z : Sample ι A Z, shifted τ a i j z.1 z.2.1 z.2.2 ^ 2 := by
        refine expect_le_expect fun z _ => ?_
        simp only [f,mul_pow]
        apply mul_le_of_le_one_left (sq_nonneg _)
        obtain ⟨w₁,w₂⟩ := w.prob W hW (z.2.2 i)
        nlinarith only [mul_nonneg (show 0 ≤ 1 - (p-W (z.2.2 i)) by linarith [w.le])
          (show 0 ≤ 1 + (p-W (z.2.2 i)) by linarith [w.pos])]
      _ = power τ a := by
        simp only [UFans.eprod,shift_norm w a,Fintype.expect_const,power]
  have h := dot_bound (fun z => ∑ i, f i z) (second τ a) ph
    ((bessel_sum _ f orth norm).trans
      (mul_le_mul_of_nonneg_right nh (expect_nonneg fun _ _ =>
        expect_nonneg fun _ _ => sq_nonneg _))) (second_norm τ a)
  simpa only [f,sum_mul,expect_sum_comm,sub_mul,expect_sub_distrib,mul_assoc,← mul_expect,
    sum_sub_distrib,← mul_sum,corr,crossed] using h

lemma next_corr (w : Windows τ L R p) (a : Z → (ι → Z) → ℝ) (j : ℕ)
    {H : ℝ} (ph : 0 < H) (nh : (Fintype.card ι:ℝ) ≤ H^2) :
    p * corr τ a j ≤ p * corr τ a (j+1) + 2 * H * power τ a := by
  have step : crossed τ a R j = crossed τ a L (j+1) := by
    simp only [crossed,second,UFans.eprod,window_swap w a]
  have h := (abs_le.mp (approximate w a (W := R) (by simp) j ph nh)).2
  have h' := (abs_le.mp (approximate w a (W := L) (by simp) (j+1) ph nh)).1
  linarith only [step,h,h']

lemma sum_corr (w : Windows τ L R p) (ca : Center a) {K : ℕ} (hk : 0 < K)
    (distinct : ∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k) :
    ∑ j ∈ range (K^2), corr τ a j ≤ (Fintype.card ι:ℝ) * (K * power τ a) := by
  unfold corr
  rw [sum_comm,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  let f (j : ℕ) (z : Sample ι A Z) := shifted τ a i j z.1 z.2.1 z.2.2
  have orth : ∀ j ∈ range (K^2), ∀ k ∈ range (K^2), j ≠ k → (𝔼 z, f j z * f k z) = 0 := by
    intro j hj k hkk ne
    have jk := distinct j k (mem_range.mp hj) (mem_range.mp hkk) ne
    simp only [f,UFans.eprod,shift_ortho w ca i jk,Fintype.expect_const]
  have norm (j : ℕ) (_ : j ∈ range (K^2)) : (𝔼 z, f j z ^ 2) ≤ power τ a := by
    simp only [f,UFans.eprod,shift_norm w a,Fintype.expect_const,power,le_refl]
  have h := bessel_sum _ f orth norm
  rw [card_range,Nat.cast_pow] at h
  simpa only [f,sum_mul,expect_sum_comm] using
    (le_abs_self _).trans (dot_bound (fun z => ∑ j ∈ range (K^2), f j z)
      (second τ a) (by exact_mod_cast hk) h (second_norm τ a))


lemma pooled_bound (w : Windows τ L R p) (ca : Center a) {K : ℕ} (hk : 0 < K)
    (distinct : ∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k)
    {H : ℝ} (ph : 0 < H) (nh : (Fintype.card ι:ℝ) ≤ H^2)
    (large : (K:ℝ)^3 * H ≤ p * Fintype.card ι) :
    (K:ℝ) * pooled τ a ≤ 3 * power τ a := by
  have pv : 0 ≤ power τ a := expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  have h (j : ℕ) : p * corr τ a 0 ≤ p * corr τ a j + j * (2 * H * power τ a) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith only [ih, next_corr w a j ph nh]
  have h' (j) (hj : j ∈ range (K^2)) :
      p * corr τ a 0 ≤ p * corr τ a j + (K:ℝ)^2 * (2 * H * power τ a) := by
    refine (h j).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    exact_mod_cast (mem_range.mp hj).le
  have hs := sum_le_sum h'
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, card_range,Nat.cast_pow,corr_zero] at hs
  have hc := mul_le_mul_of_nonneg_left (sum_corr w ca hk distinct) w.pos.le
  have kp : 0 < (K:ℝ) := by exact_mod_cast hk
  have pos : 0 < p * Fintype.card ι := lt_of_lt_of_le (by positivity) large
  apply le_of_mul_le_mul_left _ (mul_pos kp pos)
  linarith only [hs,hc,mul_le_mul_of_nonneg_right large (mul_nonneg kp.le pv)]



lemma tie_bound (w : Windows τ L R p) (f : (ι → A) → ℝ)
    (cf : ∀ i x, (𝔼 u, f (Function.update x i u)) = 0)
    {K : ℕ} (hk : 0 < K)
    (distinct : ∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k)
    {H : ℝ} (ph : 0 < H) (nh : (Fintype.card ι:ℝ) ≤ H^2)
    (large : (K:ℝ)^3 * H ≤ p * Fintype.card ι) :
    ∃ a : Z → (ι → Z) → ℝ, Center a ∧
      (∀ θ (g : (ι → Z) → ℝ), (𝔼 x, (f x - Lift τ a θ x) * g (τ θ ∘ x)) = 0) ∧
      (K:ℝ) * power τ a ≤ 3 * 𝔼 x, (f x)^2 := by
  obtain ⟨a,ca,proj⟩ := project_tie w f cf
  refine ⟨a,ca,proj,?_⟩
  have hb := pooled_bound w ca hk distinct ph nh large
  have h (θ : Z) : (𝔼 x, f x * Lift τ a θ x) = 𝔼 x, Lift τ a θ x ^ 2 := by
    have h' := proj θ (a θ)
    simp only [Lift,sub_mul,expect_sub_distrib] at h'
    simpa only [Lift,sq] using sub_eq_zero.mp h'
  let T (x : ι → A) := 𝔼 θ, Lift τ a θ x
  have dot : (𝔼 x, f x * T x) = power τ a := by
    simp only [T,mul_expect]
    rw [expect_comm]
    exact expect_congr rfl fun θ _ => h θ
  have test : 0 ≤ (9:ℝ) * (𝔼 x, f x ^ 2) - (6:ℝ)*K*(𝔼 x, f x*T x) +
      (K:ℝ)^2*(𝔼 x, T x ^ 2) := by
    simp only [mul_expect, ← expect_sub_distrib, ← expect_add_distrib]
    exact expect_nonneg fun x _ => by nlinarith only [sq_nonneg (3*f x-K*T x)]
  rw [dot] at test
  change (K:ℝ) * (𝔼 x, T x ^ 2) ≤ 3 * power τ a at hb
  linarith only [test,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) K)]

end
end UShift

open scoped BigOperators

theorem ulam_two_window_projection {ι A Z : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Nonempty A] [Field Z] [Fintype Z]
    {τ : Z → A → Z} {L R : A → ℝ} {p : ℝ}
    (w : UShift.Windows τ L R p) (f : (ι → A) → ℝ)
    (cf : ∀ i x, (𝔼 u, f (Function.update x i u)) = 0)
    {K : ℕ} (hk : 0 < K)
    (distinct : ∀ j k : ℕ, j < K^2 → k < K^2 → j ≠ k → (j:Z) ≠ k)
    {H : ℝ} (ph : 0 < H) (nh : (Fintype.card ι:ℝ) ≤ H^2)
    (large : (K:ℝ)^3 * H ≤ p * Fintype.card ι) :
    ∃ a : Z → (ι → Z) → ℝ, UShift.Center a ∧
      (∀ θ (g : (ι → Z) → ℝ), (𝔼 x, (f x - UShift.Lift τ a θ x) * g (τ θ ∘ x)) = 0) ∧
      (K:ℝ) * UShift.power τ a ≤ 3 * 𝔼 x, (f x)^2 := by
  exact UShift.tie_bound w f cf hk distinct ph nh large
