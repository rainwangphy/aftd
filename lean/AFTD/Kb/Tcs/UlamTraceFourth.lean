import AFTD.Prelude

/-!
# ulam_trace_fourth

Topic: combinatorics   Node: 9a2fbe2a155b

Provenance: helper lemma. IN-3904, OP-4544. For the t=3 two-list support approach to Conjecture 1 in arXiv:2403.02276 and the second question in arXiv:2612.40620 §6. See state/campaigns/ulam_three_anticode/riffle.md and the finite proof notes. Related global estimates in arXiv:2307.01356.

In a finite uniform product let f take values in [0,1]. If fixing any r or fewer coordinates leaves conditional mean at most δ, the fourth moment of the projection of f onto functions of degree at most r is at most 1152^r times δ times the mean of f. Degree refers to the number of active coordinates.
-/

open Finset
open scoped BigOperators
namespace UFans
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
def mix (S : Finset ι) (x y : ι → A) : ι → A := fun i => if i ∈ S then x i else y i
def pin (S : Finset ι) (f : (ι → A) → ℝ) (x : ι → A) := 𝔼 y, f (mix S x y)
def Clean (S : Finset ι) (f : (ι → A) → ℝ) : Prop :=
  (∀ x y, f (mix S x y) = f x) ∧ ∀ i ∈ S, ∀ x, (𝔼 a, f (Function.update x i a)) = 0
def Coord (f : (ι → A) → ℝ) (S : Finset ι) (x : ι → A) :=
  ∑ T ∈ S.powerset, (-1 : ℝ)^(S.card-T.card) * pin T f x
lemma eprod {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  simpa using expect_product univ univ f

lemma jensen {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (𝔼 x, f x)^2 ≤ 𝔼 x, (f x)^2 := by
  let a := 𝔼 x, f x
  have h : 0 ≤ 𝔼 x, ((f x)^2 - 2*a*f x + a^2) :=
    expect_nonneg fun x _ => by nlinarith only [sq_nonneg (f x-a)]
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const] at h
  change a^2 ≤ _
  change 0 ≤ _ - 2*a*a + a^2 at h
  linarith

lemma exinv {X : Type} [Fintype X] (t : X → X) (h : Function.Involutive t) (f : X → ℝ) :
    (𝔼 x, f (t x)) = 𝔼 x, f x :=
  Fintype.expect_equiv h.toPerm _ _ fun _ => rfl

lemma avmix (S : Finset ι) (f : (ι → A) → ℝ) :
    (𝔼 x, 𝔼 y, f (mix S x y)) = 𝔼 x, f x := by
  let t : (ι → A) × (ι → A) → (ι → A) × (ι → A) :=
    fun z => (mix S z.1 z.2, mix S z.2 z.1)
  have h : Function.Involutive t := by
    intro x
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [t, mix, hi]
  simpa only [eprod, t, Fintype.expect_const] using exinv t h (fun z => f z.1)

lemma avupd (i : ι) (f : (ι → A) → ℝ) :
    (𝔼 x, 𝔼 a, f (Function.update x i a)) = 𝔼 x, f x := by
  let t : (ι → A) × A → (ι → A) × A := fun z => (Function.update z.1 i z.2,z.1 i)
  have h : Function.Involutive t := by
    intro x
    simp [t]
  simpa only [eprod, t, Fintype.expect_const] using exinv t h (fun z => f z.1)

lemma pin_sub (S : Finset ι) {f g : (ι → A) → ℝ} (hg : ∀ x y, g (mix S x y) = g x) :
    (𝔼 x, pin S f x * g x) = 𝔼 x, f x * g x := by
  rw [← avmix S (fun x => f x * g x)]
  simp only [pin, expect_mul, hg]

lemma pin_stable {T S : Finset ι} (ts : T ⊆ S) (f : (ι → A) → ℝ) (x y : ι → A) :
    pin T f (mix S x y) = pin T f x := by
  apply expect_congr rfl
  intro z _
  congr 1
  funext i
  by_cases hi : i ∈ T
  · simp [mix, hi, ts hi]
  simp [mix,hi]

lemma pin_pin (S T : Finset ι) (f : (ι → A) → ℝ) (x : ι → A) :
    pin S (pin T f) x = pin (S ∩ T) f x := by
  unfold pin
  rw [← avmix T (fun z => f (mix (S ∩ T) x z))]
  apply expect_congr rfl
  intro y _
  apply expect_congr rfl
  intro z _
  congr 1
  funext i
  by_cases hi : i ∈ T <;> simp [mix,hi]

lemma pin_update {i : ι} {S : Finset ι} (hi : i ∉ S) (f : (ι → A) → ℝ) (x : ι → A) :
    (𝔼 a, pin (insert i S) f (Function.update x i a)) = pin S f x := by
  unfold pin
  rw [expect_comm, ← avupd i (fun z => f (mix S x z))]
  apply expect_congr rfl
  intro y _
  apply expect_congr rfl
  intro a _
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp [mix,hi]
  simp [mix,h]

lemma co_ins {i : ι} {S : Finset ι} (hi : i ∉ S) (f : (ι → A) → ℝ) (x : ι → A) :
    Coord f (insert i S) x = ∑ T ∈ S.powerset, (-1 : ℝ)^(S.card-T.card) *
      (pin (insert i T) f x - pin T f x) := by
  rw [Coord, sum_powerset_insert hi, ← sum_add_distrib, card_insert_of_notMem hi]
  apply sum_congr rfl
  intro T ht
  have sub := mem_powerset.mp ht
  have ni : i ∉ T := fun e => hi (sub e)
  have tc := card_le_card sub
  rw [card_insert_of_notMem ni,show S.card + 1 - T.card = S.card-T.card+1 by omega,
    Nat.add_sub_add_right,pow_succ]
  ring

lemma clean (f : (ι → A) → ℝ) (S : Finset ι) : Clean S (Coord f S) := by
  constructor
  · intro x y
    apply sum_congr rfl
    intro T ht
    rw [pin_stable (mem_powerset.mp ht)]
  intro i hi x
  obtain ⟨T,ni,rfl⟩ : ∃ T : Finset ι, i ∉ T ∧ S = insert i T := ⟨S.erase i, notMem_erase _ _, (insert_erase hi).symm⟩
  simp only [cons_eq_insert, co_ins ni, expect_sum_comm]
  apply sum_eq_zero
  intro U hu
  have iu : i ∉ U := fun h => ni (mem_powerset.mp hu h)
  have us (a : A) : pin U f (Function.update x i a) = pin U f x := by
    apply expect_congr rfl
    intro y _
    congr 1
    funext j
    by_cases e : j = i
    · subst j; simp [mix,iu]
    simp [mix,e]
  rw [← mul_expect, expect_sub_distrib, pin_update iu]
  simp only [us, Fintype.expect_const, sub_self, mul_zero]

lemma parts (f : (ι → A) → ℝ) (S : Finset ι) (x : ι → A) :
    (∑ T ∈ S.powerset, Coord f T x) = pin S f x := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [Coord]
  | @insert i S hi ih =>
    let U := ({i} : Finset ι)
    let g := fun z => f (mix U x z)
    have aux (T : Finset ι) (ht : T ⊆ S) :
        pin T g x = pin (insert i T) f x := by
      apply expect_congr rfl
      intro z _
      unfold g
      congr 1
      funext j
      by_cases h : j = i
      · subst j; simp [mix,U]
      simp [mix,U,h]
    rw [sum_powerset_insert hi, ← sum_add_distrib, ← aux S (Subset.refl _), ← ih g]
    apply sum_congr rfl
    intro T ht
    have sub := mem_powerset.mp ht
    have it : i ∉ T := fun e => hi (sub e)
    rw [co_ins it, Coord, Coord, ← sum_add_distrib]
    apply sum_congr rfl
    intro V hv
    rw [aux V ((mem_powerset.mp hv).trans sub)]
    ring

lemma split (f : (ι → A) → ℝ) (x : ι → A) : (∑ S, Coord f S x) = f x := by
  have h (y : ι → A) : mix univ x y = x := by funext i; simp [mix]
  simpa [pin,h] using parts f univ x
lemma stable_upd {S : Finset ι} {f : (ι → A) → ℝ} (hf : Clean S f)
    {i : ι} (hi : i ∉ S) (x : ι → A) (a : A) : f (Function.update x i a) = f x := by
  rw [← hf.1 (Function.update x i a) x, ← hf.1 x x]
  congr 1
  funext j
  by_cases e : j = i
  · subst j; simp [mix,hi]
  simp [mix,e]

lemma oneway {S T : Finset ι} {f g : (ι → A) → ℝ} (hf : Clean S f)
    (hg : Clean T g) (ne : ¬ S ⊆ T) : (𝔼 x, f x * g x) = 0 := by
  obtain ⟨i,hi,ni⟩ := not_subset.mp ne
  rw [← avupd i (fun x => f x * g x)]
  simp only [stable_upd hg ni, ← expect_mul, hf.2 i hi, zero_mul, Fintype.expect_const]

lemma ortho {S T : Finset ι} {f g : (ι → A) → ℝ} (hf : Clean S f) (hg : Clean T g) (ne : S ≠ T) :
    (𝔼 x, f x * g x) = 0 := by
  by_cases st : S ⊆ T
  · simpa only [mul_comm] using oneway hg hf (fun ts => ne (Subset.antisymm st ts))
  exact oneway hf hg st

lemma orthsum (f : Finset ι → (ι → A) → ℝ) (hf : ∀ S, Clean S (f S)) (D : Finset (Finset ι)) :
    (𝔼 x, (∑ S ∈ D, f S x)^2) = ∑ S ∈ D, 𝔼 x, (f S x)^2 := by
  simp only [sq, sum_mul, mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro S hs
  exact sum_eq_single_of_mem S hs (fun T _ h => ortho (hf T) (hf S) h)

lemma parseval (f : (ι → A) → ℝ) :
    (∑ S, 𝔼 x, (Coord f S x)^2) = 𝔼 x, (f x)^2 := by
  simpa only [split] using (orthsum (Coord f) (clean f) univ).symm

def Low (r : ℕ) (f : (ι → A) → ℝ) (x : ι → A) :=
    ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.card ≤ r), Coord f S x

variable {B C D : Type} [Fintype B] [Nonempty B] [Fintype D] [Nonempty D]
def Cost (Y : D → A → B → C) (e L : ℝ) : Prop :=
  ∀ (f : A → ℝ), (𝔼 a, f a) = 0 → ∀ g : D → C → ℝ,
    (𝔼 s, 𝔼 a, 𝔼 b, f a * g s (Y s a b)) ≤
      e * ((𝔼 a, (f a)^2) + (𝔼 s, 𝔼 a, 𝔼 b, (g s (Y s a b))^2)) +
      L * (𝔼 s, 𝔼 a, 𝔼 b, (g s (Y s a b) - 𝔼 c, g s (Y s a c))^2)
end
end UFans

namespace UFans
open Finset
open scoped BigOperators
noncomputable section

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

-- A doubled random sign absorbs the cubic term of a centered perturbation.
private def kick (b : Bool) : ℝ := if b then 2 else -2

private lemma kick_avg (u v : ℝ) :
    (𝔼 b, (u + kick b * v)^4) = u^4 + 24 * (u^2 * v^2) + 16 * v^4 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
  norm_num [kick] <;> ring

private lemma kick_le (u v : ℝ) :
    (u + v)^4 ≤ (𝔼 b, (u + kick b * v)^4) + 4 * u^3 * v := by
  rw [kick_avg]
  nlinarith only [sq_nonneg (u*v - v^2), sq_nonneg (u*v), sq_nonneg (v^2)]

private def march (e : ι → Bool) (S : Finset ι) : ℝ := ∏ i ∈ S, kick (e i)

private lemma march_off {i : ι} {S : Finset ι} (hi : i ∉ S) (e : ι → Bool) (b : Bool) :
    march (Function.update e i b) S = march e S := by
  unfold march
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

private lemma march_on {i : ι} {S : Finset ι} (hi : i ∉ S) (e : ι → Bool) (b : Bool) :
    march (Function.update e i b) (insert i S) = kick b * march e S := by
  rw [← march_off hi e b]
  unfold march
  rw [prod_insert hi, Function.update_self]

-- Introduce the signs on W, keeping the original functions as coefficients.
private def pert (D : Finset (Finset ι)) (f : (ι → A) → ℝ) (W : Finset ι)
    (e : ι → Bool) (x : ι → A) : ℝ :=
  ∑ S ∈ D, march e (S ∩ W) * Coord f S x

private lemma coord_off (f : (ι → A) → ℝ) {S : Finset ι} {i : ι} (hi : i ∉ S)
    (x : ι → A) (a : A) : Coord f S (Function.update x i a) = Coord f S x := by
  have h : mix S (Function.update x i a) x = x := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [mix, hi]
    · simp [mix, Function.update_of_ne hj]
  exact ((clean f S).1 (Function.update x i a) x).symm.trans (congrArg (Coord f S) h)

private lemma pert_step (D : Finset (Finset ι)) (f : (ι → A) → ℝ)
    {W : Finset ι} {i : ι} (hi : i ∉ W) (e : ι → Bool) :
    (𝔼 x, (pert D f W e x)^4) ≤
      𝔼 x, 𝔼 b, (pert D f (insert i W) (Function.update e i b) x)^4 := by
  let P := D.filter (fun S => i ∈ S)
  let N := D.filter (fun S => i ∉ S)
  let u := pert N f W e
  let v := pert P f W e
  have decomp (Y : Finset ι) (q : ι → Bool) (x : ι → A) :
      pert D f Y q x = pert N f Y q x + pert P f Y q x := by
    rw [add_comm]
    exact (sum_filter_add_sum_filter_not D (fun S => i ∈ S)
      (fun S => march q (S ∩ Y) * Coord f S x)).symm
  have off (x : ι → A) (a : A) : u (Function.update x i a) = u x := by
    unfold u pert
    exact sum_congr rfl fun S hS =>
      congrArg (fun z => march e (S ∩ W) * z) (coord_off f (mem_filter.mp hS).2 x a)
  have centered (x : ι → A) : (𝔼 a, v (Function.update x i a)) = 0 := by
    unfold v pert
    rw [expect_sum_comm]
    refine sum_eq_zero fun S hS => ?_
    rw [← mul_expect, (clean f S).2 i (mem_filter.mp hS).2 x, mul_zero]
  have zero : (𝔼 x, 4 * (u x)^3 * v x) = 0 := by
    rw [← avupd i (fun x => 4 * (u x)^3 * v x)]
    refine expect_eq_zero fun x _ => ?_
    simp_rw [off]
    rw [← mul_expect, centered, mul_zero]
  have step (x : ι → A) (b : Bool) :
      pert D f (insert i W) (Function.update e i b) x = u x + kick b * v x := by
    rw [decomp]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold u pert
      refine sum_congr rfl fun S hS => ?_
      have h : i ∉ S := (mem_filter.mp hS).2
      have hn : i ∉ S ∩ W := fun h' => hi (mem_inter.mp h').2
      rw [inter_insert_of_notMem h, march_off hn]
    · unfold v pert
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have h : i ∈ S := (mem_filter.mp hS).2
      have hn : i ∉ S ∩ W := fun h' => hi (mem_inter.mp h').2
      rw [inter_insert_of_mem h, march_on hn, mul_assoc]
  calc
    _ ≤ 𝔼 x, ((𝔼 b, (pert D f (insert i W) (Function.update e i b) x)^4) +
        4 * (u x)^3 * v x) := by
      refine expect_le_expect fun x _ => ?_
      rw [decomp W e x]
      simp_rw [step x]
      exact kick_le (u x) (v x)
    _ = _ := by rw [expect_add_distrib, zero, add_zero]

private lemma pert_bound (D : Finset (Finset ι)) (f : (ι → A) → ℝ) (W : Finset ι) :
    (𝔼 x, (∑ S ∈ D, Coord f S x)^4) ≤ 𝔼 x, 𝔼 e, (pert D f W e x)^4 := by
  induction W using Finset.induction_on with
  | empty => simp [pert, march, Fintype.expect_const]
  | @insert i W hi ih =>
    refine ih.trans ?_
    rw [expect_comm]
    calc
      _ ≤ 𝔼 e, 𝔼 x, 𝔼 b, (pert D f (insert i W) (Function.update e i b) x)^4 :=
        expect_le_expect fun e _ => pert_step D f hi e
      _ = 𝔼 x, 𝔼 e, 𝔼 b, (pert D f (insert i W) (Function.update e i b) x)^4 :=
        expect_comm _ _ _
      _ = _ := expect_congr rfl fun x _ =>
        avupd i (fun e => (pert D f (insert i W) e x)^4)

-- The sign polynomial has fourth norm squared bounded by its weighted energy.
private def kickPoly (W : Finset ι) (c : Finset ι → ℝ) (e : ι → Bool) : ℝ :=
  ∑ S ∈ W.powerset, march e S * c S

private def kickCost (W : Finset ι) (c : Finset ι → ℝ) : ℝ :=
  ∑ S ∈ W.powerset, (12 : ℝ)^S.card * (c S)^2

private lemma kickCost_pos (W : Finset ι) (c : Finset ι → ℝ) :
    0 ≤ kickCost W c := sum_nonneg fun _ _ => by positivity

private lemma kickPoly_insert {i : ι} {W : Finset ι} (hi : i ∉ W) (c : Finset ι → ℝ)
    (e : ι → Bool) (b : Bool) :
    kickPoly (insert i W) c (Function.update e i b) =
      kickPoly W c e + kick b * kickPoly W (fun S => c (insert i S)) e := by
  unfold kickPoly
  rw [sum_powerset_insert hi, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro S hS
    have h : i ∉ S := fun h => hi (mem_powerset.mp hS h)
    rw [march_off h]
  · intro S hS
    have h : i ∉ S := fun h => hi (mem_powerset.mp hS h)
    rw [march_on h, mul_assoc]

private lemma kickCost_insert {i : ι} {W : Finset ι} (hi : i ∉ W) (c : Finset ι → ℝ) :
    kickCost (insert i W) c = kickCost W c + 12 * kickCost W (fun S => c (insert i S)) := by
  unfold kickCost
  rw [sum_powerset_insert hi, mul_sum]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl ?_)
  intro S hS
  have h : i ∉ S := fun h => hi (mem_powerset.mp hS h)
  rw [card_insert_of_notMem h, pow_succ]
  ring

private lemma kick_pair {B : Type} [Fintype B] (g h : B → ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hg : (𝔼 e, (g e)^4) ≤ u^2)
    (hh : (𝔼 e, (h e)^4) ≤ v^2) :
    (𝔼 e, 𝔼 b, (g e + kick b * h e)^4) ≤ (u + 12 * v)^2 := by
  have cross : (𝔼 e, (g e)^2 * (h e)^2) ≤ u * v := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hu hv)
    rw [mul_pow]
    have cs := expect_mul_sq_le_sq_mul_sq univ (fun e => (g e)^2) (fun e => (h e)^2)
    simp only [← pow_mul] at cs
    exact cs.trans (mul_le_mul hg hh (expect_nonneg fun i _ => by rw [pow_mul]; exact sq_nonneg _) (sq_nonneg u))
  simp_rw [kick_avg]
  simp only [expect_add_distrib, ← mul_expect]
  nlinarith only [hg, hh, cross, sq_nonneg v]

private lemma kick_bound (W : Finset ι) (c : Finset ι → ℝ) :
    (𝔼 e, (kickPoly W c e)^4) ≤ (kickCost W c)^2 := by
  induction W using Finset.induction_on generalizing c with
  | empty =>
    simp [kickPoly, kickCost, march, Fintype.expect_const] <;> apply le_of_eq <;> ring
  | @insert i W hi ih =>
    rw [← avupd i (fun e => (kickPoly (insert i W) c e)^4), kickCost_insert hi]
    simp_rw [kickPoly_insert hi]
    exact kick_pair (kickPoly W c) (kickPoly W (fun S => c (insert i S)))
      (kickCost_pos W c) (kickCost_pos W _) (ih c) (ih _)

private lemma kick_sparse (D : Finset (Finset ι)) (z : Finset ι → ℝ) :
    (𝔼 e, (∑ S ∈ D, march e S * z S)^4) ≤
      (∑ S ∈ D, (12 : ℝ)^S.card * (z S)^2)^2 := by
  let c := fun S => if S ∈ D then z S else 0
  have h : (univ : Finset (Finset ι)).filter (fun S => S ∈ D) = D := by ext; simp
  simpa only [kickPoly, kickCost, powerset_univ, c, ite_pow, mul_ite,
    zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, ← sum_filter, h] using
      kick_bound (univ : Finset ι) c

lemma fourth_compare (r : ℕ) (f : (ι → A) → ℝ) :
    (𝔼 x, (Low r f x)^4) ≤ (144 : ℝ)^r *
      (𝔼 x, (∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.card ≤ r),
        (Coord f S x)^2)^2) := by
  let D := (univ : Finset (Finset ι)).filter (fun S => S.card ≤ r)
  refine (pert_bound D f univ).trans ?_
  rw [mul_expect]
  refine expect_le_expect fun x _ => ?_
  simp only [pert, inter_univ]
  refine (kick_sparse D (fun S => Coord f S x)).trans ?_
  have h : (∑ S ∈ D, (12 : ℝ)^S.card * (Coord f S x)^2) ≤
      (12 : ℝ)^r * ∑ S ∈ D, (Coord f S x)^2 := by
    rw [mul_sum]
    exact sum_le_sum fun S hS => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) (mem_filter.mp hS).2) (sq_nonneg _)
  have e : ((12 : ℝ)^r)^2 = (144 : ℝ)^r := by
    rw [← pow_mul, Nat.mul_comm r 2, pow_mul]
    norm_num
  have hn : 0 ≤ ∑ S ∈ D, (12 : ℝ)^S.card * (Coord f S x)^2 :=
    sum_nonneg fun _ _ => by positivity
  have bound := pow_le_pow_left₀ hn h 2
  rw [mul_pow, e] at bound
  exact bound

end
end UFans

namespace UFans
open Finset
open scoped BigOperators
noncomputable section

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

-- Retaining all components containing I applies the product of centering
-- operators on I. Each new factor costs at most four in conditional energy.
private def overSum (f : (ι → A) → ℝ) (I : Finset ι) (x : ι → A) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => I ⊆ S), Coord f S x

private lemma over_insert (f : (ι → A) → ℝ) (I : Finset ι) (i : ι) (x : ι → A) :
    overSum f (insert i I) x = overSum f I x -
      𝔼 a, overSum f I (Function.update x i a) := by
  unfold overSum
  rw [expect_sum_comm, ← sum_sub_distrib]
  simp only [sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · rw [(clean f S).2 i hi x]
    simp [insert_subset_iff, hi]
  · simp [insert_subset_iff, hi, stable_upd (clean f S) hi, Fintype.expect_const]

private lemma centered_pin {J : Finset ι} {i : ι} (hi : i ∈ J)
    (g : (ι → A) → ℝ) {c : ℝ} (hc : ∀ x, pin J (fun y => (g y)^2) x ≤ c)
    (x : ι → A) :
    pin J (fun y => (g y - 𝔼 a, g (Function.update y i a))^2) x ≤ 4 * c := by
  have commute (y : ι → A) (a : A) :
      Function.update (mix J x y) i a = mix J (Function.update x i a) y := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [mix, hi]
    simp [mix, hj]
  let u := fun y => g (mix J x y)
  let v := fun y => 𝔼 a, g (Function.update (mix J x y) i a)
  have hu : (𝔼 y, (u y)^2) ≤ c := hc x
  have hv : (𝔼 y, (v y)^2) ≤ c := by
    calc
      _ ≤ 𝔼 y, 𝔼 a, (g (Function.update (mix J x y) i a))^2 :=
        expect_le_expect fun y _ => jensen (fun a => g (Function.update (mix J x y) i a))
      _ = 𝔼 a, pin J (fun y => (g y)^2) (Function.update x i a) := by
        rw [expect_comm]
        simp only [commute, pin]
      _ ≤ _ := expect_le univ_nonempty fun a _ => hc _
  change (𝔼 y, (u y - v y)^2) ≤ _
  calc
    _ ≤ 𝔼 y, (2 * (u y)^2 + 2 * (v y)^2) :=
      expect_le_expect fun y _ => by nlinarith only [sq_nonneg (u y + v y)]
    _ ≤ _ := by
      simp only [expect_add_distrib, ← mul_expect]
      linarith only [hu, hv]

private lemma over_bound (f : (ι → A) → ℝ) (J : Finset ι) {δ : ℝ}
    (h : ∀ x, pin J (fun y => (f y)^2) x ≤ δ) (I : Finset ι) :
    I ⊆ J → ∀ x, pin J (fun y => (overSum f I y)^2) x ≤ (4 : ℝ)^I.card * δ := by
  induction I using Finset.induction_on with
  | empty =>
    intro _ x
    have e (y : ι → A) : overSum f ∅ y = f y := by simp [overSum, UFans.split]
    simpa only [e, card_empty, pow_zero, one_mul] using h x
  | @insert i I hi ih =>
    intro hI x
    obtain ⟨hj, sub⟩ := insert_subset_iff.mp hI
    simp_rw [over_insert f I i]
    rw [card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact centered_pin hj (overSum f I) (ih sub) x

-- After fixing the coordinates in I, a component on S is clean on S \ I.
private lemma clean_rest (f : (ι → A) → ℝ) (I S : Finset ι) (x : ι → A) :
    Clean (S \ I) (fun y => Coord f S (mix I x y)) := by
  constructor
  · intro y z
    have e : mix I x (mix (S \ I) y z) = mix S (mix I x y) (mix I x z) := by
      funext i
      by_cases hi : i ∈ I <;> by_cases hs : i ∈ S <;> simp [mix, hi, hs]
    dsimp only
    rw [e]
    exact (clean f S).1 _ _
  intro i hi y
  obtain ⟨hs, hn⟩ := mem_sdiff.mp hi
  have e (a : A) : mix I x (Function.update y i a) = Function.update (mix I x y) i a := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [mix, hn]
    simp [mix, hj]
  simp_rw [e]
  exact (clean f S).2 i hs _

private def atomSq (f : (ι → A) → ℝ) (S : Finset ι) (x : ι → A) : ℝ := (Coord f S x)^2

private lemma over_energy (f : (ι → A) → ℝ) (I : Finset ι) (x : ι → A) :
    (∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => I ⊆ S), pin I (atomSq f S) x) =
      pin I (fun y => (overSum f I y)^2) x := by
  symm
  simp only [pin, overSum, atomSq, sq, sum_mul, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun S hS => sum_eq_single_of_mem S hS ?_
  intro T hT ne
  have hs : I ⊆ S := (mem_filter.mp hS).2
  have ht : I ⊆ T := (mem_filter.mp hT).2
  have diff : T \ I ≠ S \ I := by
    intro h
    apply ne
    ext i
    by_cases hi : i ∈ I
    · exact iff_of_true (ht hi) (hs hi)
    simpa [hi] using Finset.ext_iff.mp h i
  exact ortho (clean_rest f I T x) (clean_rest f I S x) diff

private lemma mass_cap (r : ℕ) (f : (ι → A) → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ S : Finset ι, S.card ≤ r → ∀ x, pin S f x ≤ δ)
    (I : Finset ι) (hi : I.card ≤ r) (x : ι → A) :
    (∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => I ⊆ S), pin I (atomSq f S) x) ≤
      (4 : ℝ)^r * δ := by
  have h (z : ι → A) : pin I (fun y => (f y)^2) z ≤ δ := by
    refine le_trans ?_ (hg I hi z)
    unfold pin
    refine expect_le_expect fun y _ => ?_
    nlinarith only [(hf (mix I z y)).1, (hf (mix I z y)).2]
  rw [over_energy]
  exact (over_bound f I h I (Subset.refl I) x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hd)

private def squareSum (f : (ι → A) → ℝ) (D : Finset (Finset ι)) (x : ι → A) : ℝ :=
  ∑ S ∈ D, atomSq f S x

private lemma atom_stable (f : (ι → A) → ℝ) (S : Finset ι) (x y : ι → A) :
    atomSq f S (mix S x y) = atomSq f S x := by
  rw [atomSq, atomSq, (clean f S).1]

private lemma atom_pin (f : (ι → A) → ℝ) (S T : Finset ι) (x : ι → A) :
    pin S (atomSq f T) x = pin (S ∩ T) (atomSq f T) x := by
  have ht : pin T (atomSq f T) = atomSq f T := by
    funext y
    simp only [pin, atom_stable, Fintype.expect_const]
  simpa only [ht] using pin_pin S T (atomSq f T) x

-- A component T contributes to the conditional second moment at S through
-- the intersection I = S ∩ T. Enlarge each group to all supersets of I.
private lemma square_pin (r : ℕ) (f : (ι → A) → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ S : Finset ι, S.card ≤ r → ∀ x, pin S f x ≤ δ)
    (D : Finset (Finset ι)) (S : Finset ι) (hs : S.card ≤ r) (x : ι → A) :
    pin S (squareSum f D) x ≤ (8 : ℝ)^r * δ := by
  have pos (I T : Finset ι) : 0 ≤ pin I (atomSq f T) x :=
    expect_nonneg fun _ _ => sq_nonneg _
  calc
    _ = ∑ T ∈ D, pin S (atomSq f T) x :=
      expect_sum_comm univ D (fun y T => atomSq f T (mix S x y))
    _ = ∑ T ∈ D, pin (S ∩ T) (atomSq f T) x :=
      sum_congr rfl fun T _ => atom_pin f S T x
    _ ≤ ∑ T, pin (S ∩ T) (atomSq f T) x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ D) fun _ _ _ => pos _ _
    _ ≤ ∑ I ∈ S.powerset, ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => I ⊆ T),
        pin I (atomSq f T) x := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun T _ => ?_
      have mem : S ∩ T ∈ S.powerset := mem_powerset.mpr inter_subset_left
      have h := single_le_sum (f := fun I => if I ⊆ T then pin I (atomSq f T) x else 0)
        (fun I _ => by split <;> [exact pos I T; exact le_rfl]) mem
      simpa only [if_pos (show S ∩ T ⊆ T from inter_subset_right)] using h
    _ ≤ ∑ _I ∈ S.powerset, (4 : ℝ)^r * δ :=
      sum_le_sum fun I hI => mass_cap r f δ hd hf hg I
        ((card_le_card (mem_powerset.mp hI)).trans hs) x
    _ = (2 : ℝ)^S.card * (4^r * δ) := by
      rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ)^r * (4^r * δ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

private lemma square_energy (f : (ι → A) → ℝ) (D : Finset (Finset ι)) (c : ℝ)
    (cap : ∀ S ∈ D, ∀ x, pin S (squareSum f D) x ≤ c) :
    (𝔼 x, (squareSum f D x)^2) ≤ c * 𝔼 x, squareSum f D x := by
  have part (S : Finset ι) (hs : S ∈ D) :
      (𝔼 x, squareSum f D x * atomSq f S x) ≤ c * 𝔼 x, atomSq f S x := by
    rw [← pin_sub S (f := squareSum f D) (atom_stable f S), mul_expect]
    exact expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (cap S hs x) (sq_nonneg _)
  simp only [sq, squareSum, mul_sum, expect_sum_comm]
  exact sum_le_sum part

private lemma square_mean (f : (ι → A) → ℝ) (D : Finset (Finset ι))
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (𝔼 x, squareSum f D x) ≤ 𝔼 x, f x := by
  unfold squareSum atomSq
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ S, 𝔼 x, (Coord f S x)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ D) fun _ _ _ =>
        expect_nonneg fun _ _ => sq_nonneg _
    _ = _ := parseval f
    _ ≤ _ := expect_le_expect fun x _ => by nlinarith only [(hf x).1, (hf x).2]

end
end UFans

open UFans Finset
open scoped BigOperators

theorem ulam_trace_fourth {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] (r : ℕ) (f : (ι → A) → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ S : Finset ι, S.card ≤ r → ∀ x, pin S f x ≤ δ) :
    (𝔼 x, (Low r f x)^4) ≤ (1152 : ℝ)^r * δ * (𝔼 x, f x) := by
  let D := (univ : Finset (Finset ι)).filter (fun S => S.card ≤ r)
  have cap (S : Finset ι) (hs : S ∈ D) (x : ι → A) :
      pin S (squareSum f D) x ≤ (8 : ℝ)^r * δ :=
    square_pin r f δ hd hf hg D S (mem_filter.mp hs).2 x
  have e : (𝔼 x, (squareSum f D x)^2) ≤ (8 : ℝ)^r * δ * (𝔼 x, f x) :=
    (square_energy f D _ cap).trans
      (mul_le_mul_of_nonneg_left (square_mean f D hf) (by positivity))
  calc
    _ ≤ (144 : ℝ)^r * (𝔼 x, (squareSum f D x)^2) := fourth_compare r f
    _ ≤ (144 : ℝ)^r * (8^r * δ * (𝔼 x, f x)) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num
