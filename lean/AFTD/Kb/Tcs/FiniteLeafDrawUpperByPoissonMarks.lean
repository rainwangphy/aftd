import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteMarkingSingleLeafAverage
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Wt

/-!
# finite_leaf_draw_upper_by_poisson_marks

Topic: combinatorics   Node: 8da93bf3458c

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

The one-representative expected payoff of any bounded nonnegative payoff on a visible palette exceeds its Poisson marked expectation by at most the squared visible fraction.
-/

open Finset
namespace TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem average_upper (s : ℕ) (hs : 0 < s) (K : Finset V) (g : Finset V → ℝ)
    (hg : ∀ Q⊆K,0≤g Q ∧ g Q≤1) :
    (1-(K.card:ℝ)/s)*g ∅+(∑ c∈K,g {c})/s ≤ marking s K g+((K.card:ℝ)/s)^2 := by
  classical
  by_cases empty : K=∅
  · subst K; simp [marking]
  have kn := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  let t := 1/(s:ℝ)
  let u := Real.exp (-t)
  let z := u^K.card
  let d : ℝ := K.card
  let G := ∑ c∈K,g {c}
  have t0 : 0≤t := by dsimp [t]; positivity
  have u0 : 0≤u := (Real.exp_pos _).le
  have u1 : u≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t0)
  have d0 : 0≤d := by dsimp [d]; positivity
  have G0 : 0≤G := sum_nonneg (fun c hc => (hg {c} (singleton_subset_iff.mpr hc)).1)
  have Gd : G≤d := by
    calc _ ≤ ∑ _∈K,(1:ℝ) := sum_le_sum (fun c hc => (hg {c} (singleton_subset_iff.mpr hc)).2)
         _ = _ := by simp [d]
  have g0 := (hg ∅ (empty_subset _)).1
  have gbar (Q) (hq : Q⊆K) : 0≤1-g Q ∧ 1-g Q≤1 := by obtain ⟨a,b⟩ := hg Q hq; constructor <;> linarith
  have lower := singleton_losses u ⟨u0,u1⟩ K (fun Q => 1-g Q) gbar
  have eq : (∑ Q∈K.powerset,atom u K Q*(1-g Q))=1-marking s K g := by
    simp only [mul_sub,mul_one,sum_sub_distrib,atom_sum]; rfl
  rw [eq] at lower
  simp only [sub_sub_cancel] at lower
  have zbound : 1-d*t≤z := by
    dsimp only [z,u]; rw [←Real.exp_nat_mul]
    have le := Real.add_one_le_exp (-(d*t))
    dsimp [d] at *; simpa only [mul_neg,neg_mul] using (by linarith only [le] : 1-(K.card:ℝ)*t≤Real.exp (-((K.card:ℝ)*t)))
  have ut : u*t≤1-u := by
    have a := Real.add_one_le_exp t
    have b := mul_le_mul_of_nonneg_left a u0
    have c : u*Real.exp t=1 := by dsimp [u]; rw [←Real.exp_add]; simp
    nlinarith only [b,c]
  have wt : z*t≤(1-u)*u^(K.card-1) := by
    calc z*t = (u*t)*u^(K.card-1) := by
           dsimp [z]
           conv_lhs => rw [←Nat.sub_add_cancel (show 1≤K.card by omega),pow_succ]
           ring
         _ ≤ _ := mul_le_mul_of_nonneg_right ut (pow_nonneg u0 _)
  have a := mul_le_mul_of_nonneg_right zbound g0
  have b := mul_le_mul_of_nonneg_right wt G0
  have c := mul_le_mul_of_nonneg_right (show 1-z≤d*t by linarith) (mul_nonneg t0 G0)
  have e := mul_le_mul_of_nonneg_left Gd (mul_nonneg d0 (sq_nonneg t))
  simp only [div_eq_mul_inv] at ⊢
  simp only [t,one_div] at *
  change (1-d*((s:ℝ)⁻¹))*g ∅ + G*((s:ℝ)⁻¹) ≤ marking s K g+(d*((s:ℝ)⁻¹))^2
  change z*g ∅+(1-u)*u^(K.card-1)*G≤ marking s K g at lower
  nlinarith only [lower,a,b,c,e]
end TransversalLeaf

open TransversalLeaf Finset in
open scoped Classical in
theorem finite_leaf_draw_upper_by_poisson_marks {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) (K : Finset V) (g : Finset V → ℝ)
    (hg : ∀ Q⊆K,0≤g Q ∧ g Q≤1) :
    (1-(K.card:ℝ)/s)*g ∅+(∑ c∈K,g {c})/s ≤ marking s K g+((K.card:ℝ)/s)^2 := by
  exact TransversalLeaf.average_upper s hs K g hg
