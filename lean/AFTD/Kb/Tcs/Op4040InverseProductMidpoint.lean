import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040AlternatingMidpoint
import AFTD.Kb.Tcs.G

/-!
# op4040_inverse_product_midpoint

Topic: combinatorics   Node: 417a4cc3a194

Provenance: helper lemma. OP-4040. IN-2547. Mixed radial midpoint route for the distance potential question related to arXiv:2612.17520 and arXiv:2612.00830. Experiments 73075, 73090, 73124 and 73151.

Let h be positive on the positive ray and have derivative ((1+h)/h)^p h/(h+p) there. For j at most p and j real constants c_i at least one, the kernel obtained by evaluating the product of h/(1+c_i h) at pairwise arithmetic means of positive arguments has nonpositive quadratic form on the zero-sum subspace.
-/

set_option maxHeartbeats 3200000
set_option maxRecDepth 4000
namespace MidpointProduct
open Finset

inductive Good : (ℝ → ℝ) → Prop
  | const (a : ℝ) (ha : 0 ≤ a) : Good (fun _ => a)
  | recip (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : Good (fun t => (a+b*t)⁻¹)
  | add {f g} (hf : Good f) (hg : Good g) : Good (fun t => f t + g t)
  | mul {f g} (hf : Good f) (hg : Good g) : Good (fun t => f t * g t)
  | resp {f g} (hf : Good f) (he : ∀ t : ℝ, 0 < t → f t=g t) : Good g

lemma Good.pow {f} (hf : Good f) (n : ℕ) : Good (fun t => (f t)^n) := by
  induction n with
  | zero => simpa using Good.const 1 zero_le_one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma Good.prod {ι : Type} (f : ι → ℝ → ℝ) (hf : ∀ i, Good (f i)) (s : Finset ι) :
    Good (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.const 1 zero_le_one
  | @insert i s hi ih => simp only [prod_insert hi]; exact (hf i).mul ih

lemma Good.sum {ι : Type} (f : ι → ℝ → ℝ) (hf : ∀ i, Good (f i)) (s : Finset ι) :
    Good (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.const 0 le_rfl
  | @insert i s hi ih => simp only [sum_insert hi]; exact (hf i).add ih

lemma Good.nonneg {f} (hf : Good f) {t : ℝ} (ht : 0 < t) : 0 ≤ f t := by
  induction hf with
  | const a ha => exact ha
  | recip a b ha hb => exact inv_nonneg.mpr (by positivity)
  | add _ _ ih jh => exact add_nonneg ih jh
  | mul _ _ ih jh => exact mul_nonneg ih jh
  | resp _ he ih => rwa [←he t ht]

lemma Good.differential {f} (hf : Good f) :
    ∃ g, Good g ∧ ∀ t : ℝ, 0 < t → HasDerivAt f (-g t) t := by
  induction hf with
  | const a ha =>
    exact ⟨_,Good.const 0 le_rfl,fun t _ => by simpa using hasDerivAt_const t a⟩
  | recip a b ha hb =>
    refine ⟨_,(Good.const b hb.le).mul ((Good.recip a b ha hb).pow 2),fun t ht => ?_⟩
    convert! ((((hasDerivAt_id' t).const_mul b).const_add a).inv (by positivity)) using 1
    field_simp
  | @add f g _ _ ih jh =>
    obtain ⟨u,hu,du⟩ := ih
    obtain ⟨v,hv,dv⟩ := jh
    refine ⟨_,hu.add hv,fun t ht => ?_⟩
    simpa only [neg_add] using! (du t ht).add (dv t ht)
  | @mul f g hf hg ih jh =>
    obtain ⟨u,hu,du⟩ := ih
    obtain ⟨v,hv,dv⟩ := jh
    refine ⟨_,(hu.mul hg).add (hf.mul hv),fun t ht => ?_⟩
    simpa only [neg_mul,mul_neg,neg_add] using! (du t ht).mul (dv t ht)
  | @resp f g _ he ih =>
    obtain ⟨u,hu,du⟩ := ih
    refine ⟨u,hu,fun t ht => (du t ht).congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds ht] with x hx using (he x hx).symm

noncomputable def speed (p : ℕ) (t : ℝ) := ((1+t)/t)^p * t / (t+p)

lemma speed_good (p : ℕ) : Good (speed p) := by
  have inv : Good (fun t : ℝ => t⁻¹) := by simpa using Good.recip 0 1 le_rfl one_pos
  have h : Good (fun t : ℝ => ((1+t)/t)^p * t - t - p) := by
    induction p with
    | zero => simpa using Good.const 0 le_rfl
    | succ n ih =>
      refine Good.resp ((((Good.const 1 zero_le_one).add inv).mul ih).add
        ((Good.const n (Nat.cast_nonneg n)).mul inv)) ?_
      intro t ht
      rw [pow_succ]
      push_cast
      field_simp
      ring
  refine Good.resp ((Good.const 1 zero_le_one).add (h.mul
    (Good.recip p 1 (Nat.cast_nonneg p) one_pos))) ?_
  intro t ht
  simp only [speed,one_mul,add_comm (p:ℝ) t]
  field_simp
  ring

noncomputable def seq (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => fun x => -deriv (seq f n) x

lemma chain (h f : ℝ → ℝ) (p : ℕ)
    (hh : ∀ x : ℝ, 0 < x → 0 < h x)
    (dh : ∀ x : ℝ, 0 < x → HasDerivAt h (speed p (h x)) x)
    (hf : ∃ g, Good g ∧ ∀ x : ℝ, 0 < x → HasDerivAt f (-g (h x)) x) :
    (∀ n : ℕ, ∀ x : ℝ, 0 < x → HasDerivAt (seq f n) (-seq f (n+1) x) x) ∧
    (∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ seq f (n+1) x) := by
  have step (n : ℕ) : ∃ g, Good g ∧ ∀ x : ℝ, 0 < x → HasDerivAt (seq f n) (-g (h x)) x := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      obtain ⟨g,hg,dg⟩ := ih
      obtain ⟨u,hu,du⟩ := hg.differential
      refine ⟨_,hu.mul (speed_good p),fun x hx => ?_⟩
      have e : HasDerivAt (fun y => g (h y)) (-(u (h x)*speed p (h x))) x := by
        simpa only [Function.comp_def,neg_mul] using (du (h x) (hh x hx)).comp x (dh x hx)
      apply e.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hx] with y hy
      simp only [seq,(dg y hy).deriv,neg_neg]
  constructor
  · intro n x hx
    obtain ⟨g,hg,dg⟩ := step n
    change HasDerivAt (seq f n) (- -deriv (seq f n) x) x
    rw [neg_neg,(dg x hx).deriv]
    exact dg x hx
  · intro n x hx
    obtain ⟨g,hg,dg⟩ := step n
    change 0 ≤ -deriv (seq f n) x
    rw [(dg x hx).deriv,neg_neg]
    exact hg.nonneg (hh x hx)

lemma good_factor (c : ℝ) (hc : 1 ≤ c) : Good (fun t : ℝ => (1+t)/(1+c*t)) := by
  have pc : 0<c := by linarith
  refine Good.resp ((Good.const c⁻¹ (by positivity)).add
    ((Good.const (1-c⁻¹) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hc))).mul
    (Good.recip 1 c zero_le_one pc))) ?_
  intro t ht
  field_simp
  ring

lemma product_chain (j p : ℕ) (hj : j ≤ p) (c : Fin j → ℝ) (hc : ∀ i, 1 ≤ c i)
    (h : ℝ → ℝ) (hh : ∀ x : ℝ, 0 < x → 0 < h x)
    (dh : ∀ x : ℝ, 0 < x → HasDerivAt h (speed p (h x)) x) :
    ∃ g, Good g ∧ ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => -(∏ i, h t/(1+c i*h t))) (-g (h x)) x := by
  have pc (i) : 0 < c i := zero_lt_one.trans_le (hc i)
  have g1 : Good (fun t : ℝ => (1+t)/t) := by
    refine Good.resp ((Good.const 1 zero_le_one).add (Good.recip 0 1 le_rfl one_pos)) ?_
    intro t ht; simp; field_simp; ring
  have g2 : Good (fun t : ℝ => (t+p)⁻¹) := by
    simpa [add_comm] using Good.recip p 1 (Nat.cast_nonneg p) one_pos
  have g3 := Good.prod (fun i t => (1+t)/(1+c i*t)) (fun i => good_factor _ (hc i)) univ
  have g4 := Good.sum (fun i t => (1+c i*t)⁻¹) (fun i => Good.recip 1 (c i) zero_le_one (pc i)) univ
  refine ⟨_,(((g1.pow (p-j)).mul g2).mul g3).mul g4,fun x hx => ?_⟩
  have ht := hh x hx
  have pos (i) : 0 < 1+c i*h x := add_pos one_pos (mul_pos (pc i) ht)
  let v (i : Fin j) (t : ℝ) := h t/(1+c i*h t)
  have dv (i : Fin j) : HasDerivAt (v i) (speed p (h x)/(1+c i*h x)^2) x := by
    convert! (dh x hx).div (((dh x hx).const_mul (c i)).const_add 1) (pos i).ne' using 1
    ring
  have prod_eq : (∏ i, (1+h x)/(1+c i*h x)) = ((1+h x)/h x)^j * (∏ i, v i x) := by
    rw [show ((1+h x)/h x)^j = ∏ _i : Fin j, ((1+h x)/h x) by simp [div_pow],←prod_mul_distrib]
    exact prod_congr rfl fun i _ => by unfold v; field_simp
  apply HasDerivAt.neg
  convert! HasDerivAt.fun_finsetProd (u := univ) (fun i _ => dv i) using 1
  rw [prod_eq, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [←mul_prod_erase _ _ hi]
  have e : ((1+h x)/h x)^p = ((1+h x)/h x)^(p-j)*((1+h x)/h x)^j := by
    rw [←pow_add,Nat.sub_add_cancel hj]
  rw [speed,e,smul_eq_mul]
  have hi' := pos i
  unfold v
  field_simp
end MidpointProduct

open Finset in
theorem op4040_inverse_product_midpoint {p j N : ℕ} (hj : j ≤ p)
    (a u : Fin N → ℝ) (ha : ∀ i, 0 < a i) (hu : (∑ i, u i)=0)
    (c : Fin j → ℝ) (hc : ∀ i, 1 ≤ c i)
    (h : ℝ → ℝ) (hh : ∀ x : ℝ, 0 < x → 0 < h x)
    (dh : ∀ x : ℝ, 0 < x → HasDerivAt h (((1+h x)/h x)^p * h x / (h x+p)) x) :
    (∑ i, ∑ l, u i*u l*(∏ k, h ((a i+a l)/2)/(1+c k*h ((a i+a l)/2)))) ≤ 0 := by
  let f (t : ℝ) := -(∏ i, h t/(1+c i*h t))
  have g := MidpointProduct.product_chain j p hj c hc h hh dh
  have d := MidpointProduct.chain h f p hh dh g
  have q := op4040_alternating_midpoint a u ha (MidpointProduct.seq f) d.1 d.2 (Or.inr hu)
  simpa only [MidpointProduct.seq,f,mul_neg,sum_neg_distrib,neg_nonneg] using q
