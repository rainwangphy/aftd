import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# subsidy_maximum_transfer_cycle

Topic: fair_division   Node: b57f4b55585b

Provenance: original. Related work: OP-4525, IN-2862. Five-agent counterexample to termination of maximum-gain transfers with a fixed priority, experiments 81005 and 81015.

For five agents and eight goods, there exist a real valuation v_i on finite sets of goods for each agent, fifteen complete allocations σ_t and, simultaneously, functions of t giving an item e_t, two labels a_t and b_t and a map d_t from the five agents to the five labels. Time is Fin 15 with cyclic successor. All of the following hold.
Each v_i is monotone, takes the empty set to zero, and satisfies v_i(S with x inserted) − v_i(S) ≤ 1 for every set S and every item x.
For every t, a_t differs from b_t, σ_t(e_t) equals b_t, every item x mapped to b_t by σ_t satisfies x ≤ e_t, and σ at the next step is the function update of σ_t at e_t to a_t.
For every t and every real function r on labels, the sum of r(d_t(i)) over agents i plus r(a_t) equals the sum of r(i) over i plus r(b_t).
Write W_t(f) for the sum over i of v_i on the bundle of σ_t labeled f(i). For every t and every permutation π of the labels, W_t(π) + 1 is strictly less than W_t(d_t).
For every t, every two labels x,y (possibly equal), and every map f of agents to labels, suppose that for every real function r on labels the sum of r(f(i)) plus r(x) equals the sum of r(i) plus r(y). The conclusion is the conjunction of an unconditional upper bound and a separate implication in the equality case. In symbols it is (W_t(f) ≤ W_t(d_t)) ∧ ((W_t(f) = W_t(d_t)) → (x = a_t ∧ y = b_t)).
-/

set_option maxHeartbeats 1800000
namespace SubsidyRotate
open Finset
def idx (i : Fin 5) (x : Fin 8) := i - (⟨x.val%5, by omega⟩ : Fin 5)
def single (i : Fin 5) (x : Fin 8) : ℕ :=
  if x.val < 5 then ![0,3,6,3,0] (idx i x) else 3
def large (_ : Fin 5) : ℕ := 9
def pair (i : Fin 5) (x y : Fin 8) : ℕ :=
  if x.val < 5 ∧ 5 ≤ y.val then ![3,4,7,9,5] (idx i x)
  else if y.val < 5 ∧ 5 ≤ x.val then ![3,4,7,9,5] (idx i y) else 6
def price (i : Fin 5) (S : Finset (Fin 8)) : ℕ :=
  if S.card ≤ 1 then ∑ x ∈ S, single i x
  else if S.card = 2 then ∑ x ∈ S, ∑ y ∈ S, if x < y then pair i x y else 0
  else large i
noncomputable def value (i : Fin 5) (S : Finset (Fin 8)) : ℝ := (price i S : ℝ) / 6

lemma pOne (i : Fin 5) (x : Fin 8) : price i {x} = single i x := by simp [price]

lemma pTwo (i : Fin 5) (x y : Fin 8) (hne : x ≠ y) : price i {x,y} = pair i x y := by
  have symm : ∀ j x y, pair j x y = pair j y x := by decide
  rcases lt_or_gt_of_ne hne with h|h
  · simp [price,hne,h,not_lt_of_ge h.le]
  · simp [price,hne,h,not_lt_of_ge h.le,symm i y x]

lemma pBig (i : Fin 5) (S : Finset (Fin 8)) (h : 3 ≤ S.card) :
    price i S = large i := by
  simp [price,show ¬ S.card ≤ 1 by omega,show S.card ≠ 2 by omega]

lemma step (i : Fin 5) (S : Finset (Fin 8)) (e : Fin 8) :
    price i S ≤ price i (insert e S) ∧ price i (insert e S) ≤ price i S + 6 := by
  by_cases he : e ∈ S
  · simp [insert_eq_of_mem he]
  have hcard := card_insert_of_notMem he
  by_cases h0 : S.card = 0
  · obtain rfl := card_eq_zero.mp h0
    have small : ∀ j x, single j x ≤ 6 := by decide
    rw [show insert e (∅ : Finset (Fin 8)) = {e} by simp, pOne, show price i ∅ = 0 by simp [price]]
    exact ⟨Nat.zero_le _, (small i e).trans (by decide)⟩
  by_cases h1 : S.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    rw [pOne, pTwo i e x (by simpa using he)]
    exact (show ∀ j x y, single j y ≤ pair j x y ∧ pair j x y ≤ single j y + 6 by decide) i e x
  rw [pBig i _ (by omega : 3 ≤ (insert e S).card)]
  by_cases h2 : S.card = 2
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
    rw [pTwo i x y hxy]
    exact (show ∀ j x y, pair j x y ≤ large j ∧ large j ≤ pair j x y + 6 by decide) i x y
  rw [pBig i S (by omega)]
  omega

lemma ok (i : Fin 5) : is_monotone_valuation (value i) ∧ value i ∅ = 0 ∧
    ∀ S e, value i (insert e S) - value i S ≤ 1 := by
  have zero : value i ∅ = 0 := by simp [value,price]
  refine ⟨⟨zero.ge,?_⟩,zero,?_⟩
  · intro S T h
    have aux (R : Finset (Fin 8)) : price i S ≤ price i (S ∪ R) := by
      induction R using Finset.induction_on with
      | empty => simp
      | @insert x t _ ih =>
        rw [Finset.union_insert]
        exact ih.trans (step _ _ _).1
    have hx := aux T
    rw [union_eq_right.mpr h] at hx
    unfold value
    gcongr
  · intro S e
    have h : (price i (insert e S) : ℝ) ≤ (price i S : ℝ) + 6 := by exact_mod_cast (step i S e).2
    unfold value
    linarith

def state : Fin 15 → Fin 8 → Fin 5 :=
  ![![0,1,2,3,4,2,3,4],![0,1,2,3,4,0,3,4],![0,1,2,3,4,0,1,4],![0,1,2,3,4,0,1,2],![0,1,2,3,4,3,1,2],![0,1,2,3,4,3,4,2],![0,1,2,3,4,3,4,0],![0,1,2,3,4,1,4,0],![0,1,2,3,4,1,2,0],![0,1,2,3,4,1,2,3],![0,1,2,3,4,4,2,3],![0,1,2,3,4,4,0,3],![0,1,2,3,4,4,0,1],![0,1,2,3,4,2,0,1],![0,1,2,3,4,2,3,1]]
def moved (t : Fin 15) : Fin 8 := ⟨5+t.val%3,by omega⟩
def phase (t : Fin 15) : Fin 5 := (⟨t.val%5, by omega⟩ : Fin 5)
def donor (t : Fin 15) : Fin 5 := phase t + 2
def d (k i : Fin 5) : Fin 5 := k + (![2,3,4,1,2] : Fin 5 → Fin 5) (i-k)
def u (k i : Fin 5) : ℕ := ![2,4,6,3,0] (i-k)
def q (k j : Fin 5) : ℕ := ![0,3,7,5,3] (j-k)
def w (t : Fin 15) (i j : Fin 5) := price i (bundle_of (state t) j)
theorem steps (t : Fin 15) : phase t ≠ donor t ∧ state t (moved t) = donor t ∧
    (∀ x, state t x = donor t → x ≤ moved t) ∧
    state (t+1) = Function.update (state t) (moved t) (phase t) := by
  have h : ∀ k, phase k ≠ donor k ∧ state k (moved k) = donor k ∧
      (∀ x, state k x = donor k → x ≤ moved k) ∧
      ∀ e, state (k+1) e = Function.update (state k) (moved k) (phase k) e := by decide
  exact ⟨(h t).1,(h t).2.1,(h t).2.2.1,funext (h t).2.2.2⟩
theorem counts (k : Fin 5) (r : Fin 5 → ℝ) :
    (∑ i, r (d k i)) + r k = (∑ i, r i) + r (k+2) := by
  fin_cases k <;> simp [Fin.sum_univ_succ, d] <;> ring
theorem dual : ∀ t i j, w t i j ≤ u (phase t) i + q (phase t) j := by decide
theorem tight : ∀ t i, w t i (d (phase t) i) = u (phase t) i + q (phase t) (d (phase t) i) := by decide
theorem bound (t : Fin 15) (x y : Fin 5) (f : Fin 5 → Fin 5)
    (hf : ∀ r : Fin 5 → ℝ, (∑ i, r (f i)) + r x = (∑ i, r i) + r y) :
    (∑ i, value i (bundle_of (state t) (f i))) * 6 + 7 + q (phase t) x ≤
      (∑ i, value i (bundle_of (state t) (d (phase t) i))) * 6 + q (phase t) y := by
  let k := phase t
  have le : (∑ i, (w t i (f i) : ℝ)) ≤
      (∑ i, (u k i : ℝ)) + ∑ i, (q k (f i) : ℝ) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by exact_mod_cast dual t i (f i)
  have eq : (∑ i, (w t i (d k i) : ℝ)) =
      (∑ i, (u k i : ℝ)) + ∑ i, (q k (d k i) : ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by exact_mod_cast tight t i
  have hz : ∀ a, q a a = 0 ∧ q a (a+2) = 7 := by decide
  have cd := counts k (fun i => (q k i : ℝ))
  rw [(hz k).1,(hz k).2,Nat.cast_zero,Nat.cast_ofNat] at cd
  have cf := hf (fun i => (q k i : ℝ))
  change (∑ i, (w t i (f i) : ℝ) / 6) * 6 + 7 + q k x ≤
      (∑ i, (w t i (d k i) : ℝ) / 6) * 6 + q k y
  rw [← Finset.sum_div,← Finset.sum_div]
  linarith only [le,eq,cd,cf]
end SubsidyRotate

theorem subsidy_maximum_transfer_cycle :
    ∃ (v : Fin 5 → Finset (Fin 8) → ℝ) (σ : Fin 15 → Fin 8 → Fin 5)
      (e : Fin 15 → Fin 8) (a b : Fin 15 → Fin 5) (d : Fin 15 → Fin 5 → Fin 5),
      (∀ i, is_monotone_valuation (v i) ∧ v i ∅ = 0 ∧
        ∀ S x, v i (insert x S) - v i S ≤ 1) ∧
      (∀ t, a t ≠ b t ∧ σ t (e t) = b t ∧ (∀ x, σ t x = b t → x ≤ e t) ∧
        σ (t + 1) = Function.update (σ t) (e t) (a t)) ∧
      (∀ t (r : Fin 5 → ℝ), (∑ i, r (d t i)) + r (a t) = (∑ i, r i) + r (b t)) ∧
      (∀ t (π : Equiv.Perm (Fin 5)),
        (∑ i, v i (bundle_of (σ t) (π i))) + 1 < ∑ i, v i (bundle_of (σ t) (d t i))) ∧
      ∀ t (x y : Fin 5) (f : Fin 5 → Fin 5),
        (∀ r : Fin 5 → ℝ, (∑ i, r (f i)) + r x = (∑ i, r i) + r y) →
        (∑ i, v i (bundle_of (σ t) (f i))) ≤ (∑ i, v i (bundle_of (σ t) (d t i))) ∧
        ((∑ i, v i (bundle_of (σ t) (f i))) = (∑ i, v i (bundle_of (σ t) (d t i))) →
          x = a t ∧ y = b t) := by
  refine ⟨SubsidyRotate.value,SubsidyRotate.state,SubsidyRotate.moved,SubsidyRotate.phase,SubsidyRotate.donor,fun t => SubsidyRotate.d (SubsidyRotate.phase t),SubsidyRotate.ok,SubsidyRotate.steps,
    fun t => SubsidyRotate.counts (SubsidyRotate.phase t),?_,?_⟩
  · intro t π
    have h := SubsidyRotate.bound t 0 0 π (fun r => by rw [Equiv.sum_comp π r])
    linarith only [h]
  · intro t x y f hf
    have h := SubsidyRotate.bound t x y f hf
    have hq : (SubsidyRotate.q (SubsidyRotate.phase t) y : ℝ) ≤ 7 := by
      exact_mod_cast (show ∀ k j, SubsidyRotate.q k j ≤ 7 by decide) (SubsidyRotate.phase t) y
    have hx : (0:ℝ) ≤ SubsidyRotate.q (SubsidyRotate.phase t) x := by positivity
    refine ⟨by linarith only [h,hq,hx],?_⟩
    intro eq
    have cl : ∀ k a b, SubsidyRotate.q k a = 0 → SubsidyRotate.q k b = 7 → a = k ∧ b = k + 2 := by decide
    have z : (SubsidyRotate.q (SubsidyRotate.phase t) x : ℝ) = 0 := by linarith only [h,hq,hx,eq]
    have m : (SubsidyRotate.q (SubsidyRotate.phase t) y : ℝ) = 7 := by linarith only [h,hq,hx,eq]
    exact cl (SubsidyRotate.phase t) x y (by exact_mod_cast z) (by exact_mod_cast m)
