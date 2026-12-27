import AFTD.Prelude

/-!
# condorcet_oblivious_heterogeneous

Topic: social_choice   Node: 9963228e4793

Provenance: original. Related work: OP-4157, IN-2930. Rank relaxation of the four-seat sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling/hidden.md. Independent sampling motivation in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666. For one-dimensional order couplings see https://arxiv.org/pdf/1602.05807#page=5. These statements concern rank distributions, without a claim of a common deterministic outsider.

For positive t with 4t³=1 let s=t/2. No real function H(u,x) has all four properties. For every 0≤x≤u≤y≤1, (y−u)H(u,x)+(u−x)H(u,y)=(y−x)u. For every x in [0,1] the function of u is nondecreasing on [0,1]. For x in [0,1] one has H(s,x)≤3t/4+x²s². For x in [0,1] one has H(t,x)≤3t/4+x²((x+t)/2)².
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_heterogeneous
    (t : ℝ) (ht : 0 < t) (hc : 4*t^3 = 1) :
    let s := t/2
    ¬ ∃ H : ℝ → ℝ → ℝ,
       (∀ u x y : ℝ, 0 ≤ x → x ≤ u → u ≤ y → y ≤ 1 →
         (y-u)*H u x + (u-x)*H u y = (y-x)*u) ∧
       (∀ u u' x : ℝ, 0 ≤ u → u ≤ u' → u' ≤ 1 → 0 ≤ x → x ≤ 1 →
         H u x ≤ H u' x) ∧
       (∀ x : ℝ, 0 ≤ x → x ≤ 1 → H s x ≤ 3*t/4 + x^2*s^2) ∧
       (∀ x : ℝ, 0 ≤ x → x ≤ 1 → H t x ≤ 3*t/4 + x^2*((x+t)/2)^2) := by
  intro s
  let v := 31*t/32
  rintro ⟨H,cal,ord,cut₁,cut₂⟩
  have ht' : t < 63/100 := by
    by_contra! bad
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 63/100) bad 3
    linarith
  have t1 : t < 1 := by linarith
  have s0 : 0 ≤ s := by unfold s; positivity
  have st : s ≤ t := by unfold s; linarith
  have s1 := st.trans t1.le
  have v0 : 0 ≤ v := by unfold v; positivity
  have vt : v ≤ t := by unfold v; linarith
  have c₁ := cal s 0 1 le_rfl s0 s1 le_rfl
  have c₂ := cal t 0 1 le_rfl ht.le t1.le le_rfl
  have c₃ := cal t v 1 v0 vt t1.le le_rfl
  have line : H t v = 31*t/32 + H t 0/32 := by
    have h : (1-t)*(H t v - (31*t/32+H t 0/32)) = 0 := by
      unfold v at c₃ ⊢
      linarith only [c₂,c₃]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by linarith))
  have small : H t 0 ≤ 3*t/10 := by
    have b := cut₂ v v0 (vt.trans t1.le)
    rw [line] at b
    unfold v at b
    linarith only [b,ht,congrArg (fun z : ℝ => t*z) hc]
  have down := (ord s t 0 s0 st t1.le le_rfl zero_le_one).trans small
  have b₁ : H s 1 ≤ 3*(63/100)/4 + ((63/100)/2)^2 := by
    have e := cut₁ 1 zero_le_one le_rfl
    unfold s at e
    nlinarith
  have big : (1-s)*(3*t/10) + s*(3*(63/100)/4 + ((63/100)/2)^2) < s := by
    have low : 3/5 < t := by
      by_contra! bad
      linarith [pow_le_pow_left₀ ht.le bad 3]
    unfold s
    nlinarith [mul_lt_mul_of_pos_left low ht]
  linarith only [big,c₁, mul_le_mul_of_nonneg_left down (sub_nonneg.mpr s1),
    mul_le_mul_of_nonneg_left b₁ s0]
