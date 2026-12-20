import AFTD.Prelude
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_rational_packet_affine

Topic: combinatorics   Node: e1624144fabf

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiment 69735. Variant of the parameter-field method of bonsai_parametric_integral_separation for isolated finite packets.

Let two natural sequences x and y tend to infinity with x eventually at most y. Let f and F be two indexed families of rational functions over the rationals. Suppose the only common natural divisor of all degrees of the f functions is one, measuring degree by the maximum of the numerator and denominator degrees. If each f evaluated at x agrees eventually with its partner F evaluated at y, then eventually x=a y+b for fixed rational a and b.
-/

namespace BonsaiDirections
open Polynomial Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000
local notation "K" => RatFunc ℚ

def value (g : K) (x : ℕ) : ℚ := RatFunc.eval (RingHom.id ℚ) (x:ℚ) g

lemma castTop {x : ℕ → ℕ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun i => (x i:ℚ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hx

lemma clean {x : ℕ → ℕ} (hx : Tendsto x atTop atTop) (g : K) :
    ∀ᶠ i in atTop, g.denom.eval₂ (RingHom.id ℚ) (x i:ℚ) ≠ 0 :=
  (castTop hx).eventually (g.denom.eventually_atTop_not_isRoot (RatFunc.denom_ne_zero g))

lemma evalInv {x : ℕ → ℕ} (hx : Tendsto x atTop atTop) (g : K) :
    ∀ᶠ i in atTop, value g⁻¹ (x i) = (value g (x i))⁻¹ := by
  by_cases h : g=0
  · simp [h,value]
  filter_upwards [clean hx g,clean hx g⁻¹] with i a b
  have v := RatFunc.eval_mul (RingHom.id ℚ) (x i:ℚ) a b
  rw [mul_inv_cancel₀ h,RatFunc.eval_one] at v
  symm at v
  change value g (x i) * value g⁻¹ (x i) = 1 at v
  have nz : value g (x i) ≠ 0 := left_ne_zero_of_mul_eq_one v
  rw [←one_div (value g (x i)),eq_div_iff nz,mul_comm,v]

abbrev alg (F : Type) [Field F] : Algebra F (RatFunc F) := inferInstance
local instance  aftdLocal_b378fc8f0e675498_0 : Algebra ℚ K := alg ℚ

def transfer (x y : ℕ → ℕ) (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop) :
    IntermediateField ℚ K where
  carrier := {g | ∃ f : K, ∀ᶠ i in atTop, value g (x i) = value f (y i)}
  algebraMap_mem' a := by
    refine ⟨RatFunc.C a, Filter.Eventually.of_forall fun i => ?_⟩
    change value (RatFunc.C a) (x i) = value (RatFunc.C a) (y i)
    rw [value,value,RatFunc.eval_C,RatFunc.eval_C]
  zero_mem' := ⟨0,by simp [value]⟩
  one_mem' := ⟨1,by simp [value]⟩
  add_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p+q,?_⟩
    filter_upwards [hp,hq,clean hx a,clean hx b,clean hy p,clean hy q] with i e f A B P Q
    unfold value at *
    rw [RatFunc.eval_add _ _ A B,RatFunc.eval_add _ _ P Q,e,f]
  mul_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p*q,?_⟩
    filter_upwards [hp,hq,clean hx a,clean hx b,clean hy p,clean hy q] with i e f A B P Q
    unfold value at *
    rw [RatFunc.eval_mul _ _ A B,RatFunc.eval_mul _ _ P Q,e,f]
  inv_mem' := by
    rintro a ⟨p,hp⟩
    refine ⟨p⁻¹,?_⟩
    filter_upwards [hp,evalInv hx a,evalInv hy p] with i e A P
    rw [A,P,e]

lemma divisor {E : IntermediateField ℚ K} {a : K} (ha : a ∈ E) :
    Module.finrank E K ∣ max a.num.natDegree a.denom.natDegree := by
  have h : IntermediateField.adjoin ℚ {a} ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ha)
  have e := IntermediateField.finrank_dvd_of_le_left h
  rw [← a.finrank_eq_max_natDegree]
  exact e

lemma grid (p : ℚ[X]) : ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, ∃ z : ℤ, (d:ℚ)*p.eval (n:ℚ) = z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha,hp⟩ := hp
    obtain ⟨b,hb,hq⟩ := hq
    refine ⟨a*b,by positivity,fun n => ?_⟩
    obtain ⟨u,hu⟩ := hp n
    obtain ⟨v,hv⟩ := hq n
    refine ⟨b*u+a*v,?_⟩
    rw [eval_add,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
      Int.cast_natCast,←hu,←hv]
    ring
  | monomial i c =>
    refine ⟨c.den,c.den_pos,fun n => ⟨c.num*(n:ℤ)^i,?_⟩⟩
    rw [eval_monomial,Int.cast_mul,Int.cast_pow,Int.cast_natCast,←mul_assoc,mul_comm _ c,
      Rat.mul_den_eq_num]

lemma exactPoly {x y : ℕ → ℕ} (hy : Tendsto y atTop atTop) (p q : ℚ[X]) (hq : q ≠ 0)
    (e : ∀ᶠ i in atTop, (x i:ℚ) = p.eval (y i:ℚ)/q.eval (y i:ℚ)) :
    ∀ᶠ i in atTop, (x i:ℚ) = (p/q).eval (y i:ℚ) := by
  obtain ⟨d,hd,g⟩ := grid (p/q)
  have lim := ((p%q).div_tendsto_atTop_zero_of_degree_lt q (degree_mod_lt _ hq)).comp (castTop hy)
  have sm : ∀ᶠ i in atTop, |(d:ℚ)*((p%q).eval (y i:ℚ)/q.eval (y i:ℚ))| < 1 := by
    simpa [Function.comp_def] using ((lim.const_mul (d:ℚ)).abs.eventually
      (gt_mem_nhds (show |(d:ℚ)*0| < 1 by simp)))
  filter_upwards [sm,e,(castTop hy).eventually (q.eventually_atTop_not_isRoot hq)] with i s h t
  have t' : q.eval (y i:ℚ) ≠ 0 := t
  have a : (x i:ℚ) - (p/q).eval (y i:ℚ) = (p%q).eval (y i:ℚ)/q.eval (y i:ℚ) := by
    have u := congrArg (Polynomial.eval (y i:ℚ)) (EuclideanDomain.mod_add_div p q)
    rw [eval_add,eval_mul] at u
    rw [h,←u]
    field_simp
    ring
  obtain ⟨z,hz⟩ := g (y i)
  rw [←a,mul_sub,hz] at s
  have v : |(d:ℤ)*(x i:ℤ) - z| < 1 := by exact_mod_cast s
  rw [abs_lt] at v
  have w : (d:ℤ)*(x i:ℤ) = z := by omega
  apply mul_left_cancel₀ (show (d:ℚ) ≠ 0 by positivity)
  rw [hz]
  exact_mod_cast w

lemma linear {x y : ℕ → ℕ} (hy : Tendsto y atTop atTop)
    (small : ∀ᶠ i in atTop, x i ≤ y i)
    (p : ℚ[X]) (h : ∀ᶠ i in atTop, (x i:ℚ) = p.eval (y i:ℚ)) :
    ∃ a b : ℚ, ∀ᶠ i in atTop, (x i:ℚ) = a*(y i:ℚ)+b := by
  have deg : p.degree ≤ (X:ℚ[X]).degree := by
    by_contra! bad
    have lim := (p.abs_div_tendsto_atTop_atTop_of_degree_gt X bad X_ne_zero).comp (castTop hy)
    obtain ⟨i,hi,s,e,z⟩ := ((lim.eventually (eventually_gt_atTop 1)).and
      (small.and (h.and ((castTop hy).eventually (eventually_gt_atTop 0))))).exists
    change (1:ℚ) < |p.eval (y i:ℚ)/eval (y i:ℚ) X| at hi
    change (0:ℚ) < y i at z
    rw [eval_X,←e,abs_of_nonneg (by positivity),lt_div_iff₀ z,one_mul] at hi
    exact hi.not_ge (by exact_mod_cast s)
  rw [degree_X] at deg
  have v : p.natDegree ≤ 1 := natDegree_le_of_degree_le deg
  refine ⟨p.coeff 1,p.coeff 0,?_⟩
  filter_upwards [h] with i hi
  rw [hi]
  conv_lhs => rw [as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le v)]
  simp [Finset.sum_range_succ,add_comm]

end
end BonsaiDirections

open Filter in
theorem bonsai_rational_packet_affine (x y : ℕ → ℕ)
    (hx : Filter.Tendsto x Filter.atTop Filter.atTop)
    (hy : Filter.Tendsto y Filter.atTop Filter.atTop)
    (small : ∀ᶠ i in Filter.atTop, x i ≤ y i)
    {I : Type} (f F : I → RatFunc ℚ)
    (cop : ∀ d : ℕ, (∀ i, d ∣ max (f i).num.natDegree (f i).denom.natDegree) → d = 1)
    (hf : ∀ i, ∀ᶠ j in Filter.atTop, RatFunc.eval (RingHom.id ℚ) (x j:ℚ) (f i) =
      RatFunc.eval (RingHom.id ℚ) (y j:ℚ) (F i)) :
    ∃ a b : ℚ, ∀ᶠ i in Filter.atTop, (x i:ℚ) = a*(y i:ℚ)+b := by
  let : Algebra ℚ (RatFunc ℚ) := BonsaiDirections.alg ℚ
  let M := BonsaiDirections.transfer x y hx hy
  have h (i : I) : f i ∈ M := ⟨F i,hf i⟩
  have d := cop (Module.finrank M (RatFunc ℚ)) (fun i => BonsaiDirections.divisor (h i))
  have top : M = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp d
  have mem : (RatFunc.X:RatFunc ℚ) ∈ M := by rw [top]; trivial
  obtain ⟨r,hr⟩ := mem
  apply BonsaiDirections.linear hy small (r.num/r.denom)
  apply BonsaiDirections.exactPoly hy _ _ (RatFunc.denom_ne_zero r)
  filter_upwards [hr] with i h
  rw [BonsaiDirections.value,RatFunc.eval_X] at h
  exact h
