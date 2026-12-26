import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_secretive_assignment_prices

Topic: fair_division   Node: 07eb11b9eed0

Provenance: helper lemma. OP-4191, IN-2834, session 11. See https://arxiv.org/abs/1811.10859 for secretive rent division by maximum matchings. Here the bonuses must be nonnegative with a fixed total budget over an arbitrary ordered field. Used to pay bonuses from a common subinterval.

Let n be positive. In an n by n+1 utility matrix over a linearly ordered field, suppose deleting any column leaves a matching giving every row a utility within ε of its maximum over all columns. If ε is nonnegative and n(n+1)ε is at most one, there exist nonnegative bonuses on the columns totaling one such that after any one column is removed, every row can receive a distinct column maximizing its utility plus bonus over all columns, including the removed one.
-/

namespace CakeSubsidy

open Finset
noncomputable section
variable {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def score (U : ι → ι → K) : Matrix ι ι K →ₗ[K] K where
  toFun X := ∑ i, ∑ j, X i j * U i j
  map_add' X Y := by simp [add_mul, sum_add_distrib]
  map_smul' c X := by simp [mul_sum, mul_assoc]

lemma sp (U : ι → ι → K) (a : Equiv.Perm ι) :
    score U (a.permMatrix K) = ∑ i, U i (a i) := by
  simp [score, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, ite_mul]

lemma se (U : ι → ι → K) (a b : ι) :
    score U (Matrix.single a b 1) = U a b := by
  simp [score, Matrix.single_apply, ite_and, ite_mul]

lemma singleRow (a b i : ι) :
    ∑ j, Matrix.single a b (1:K) i j = if a=i then 1 else 0 := by
  by_cases h : a = i <;> simp [Matrix.single_apply, h]

lemma singleCol (a b j : ι) :
    ∑ i, Matrix.single a b (1:K) i j = if b=j then 1 else 0 := by
  by_cases h : b = j <;> simp [Matrix.single_apply, h]

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma oneLess (a : Equiv.Perm ι) (u i j : ι) :
    0 ≤ (a.permMatrix K - Matrix.single u (a u) (1:K) : Matrix ι ι K) i j := by
  by_cases h : u=i ∧ a u=j
  · obtain ⟨rfl,rfl⟩ := h
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  change 0 ≤ a.permMatrix K i j - (if u=i ∧ a u=j then (1:K) else 0)
  rw [if_neg h, sub_zero]
  exact nonneg_of_mem_doublyStochastic (permMatrix_mem_doublyStochastic (σ := a) (R := K))

/-- Swapping two edges, one from each of two optimal permutations, preserves
the row and column sums of their combined incidence matrix. -/
lemma exchange (U : ι → ι → K)
    (ub : ∀ a : Equiv.Perm ι, (∑ i, U i (a i)) ≤ 0)
    (a b : Equiv.Perm ι) (ha : (∑ i, U i (a i)) = 0) (hb : (∑ i, U i (b i)) = 0)
    (u v : ι) : U u (b v) + U v (a u) ≤ U u (a u) + U v (b v) := by
  let X := (a.permMatrix K - Matrix.single u (a u) 1) +
           (b.permMatrix K - Matrix.single v (b v) 1) +
           Matrix.single u (b v) 1 + Matrix.single v (a u) 1
  have sa : a.permMatrix K ∈ doublyStochastic K ι := permMatrix_mem_doublyStochastic
  have sb : b.permMatrix K ∈ doublyStochastic K ι := permMatrix_mem_doublyStochastic
  have hX : ∃ Y ∈ doublyStochastic K ι, X = (2:K) • Y := by
    apply (exists_mem_doublyStochastic_eq_smul_iff (by norm_num : (0:K) ≤ 2)).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      have nn (r s : ι) : 0 ≤ Matrix.single r s (1:K) i j := by
        rw [Matrix.single_apply]
        split <;> norm_num
      exact add_nonneg (add_nonneg (add_nonneg (oneLess a u i j) (oneLess b v i j))
        (nn u (b v))) (nn v (a u))
    · intro i
      simp only [X, Matrix.add_apply, Matrix.sub_apply, sum_add_distrib, sum_sub_distrib,
        singleRow, sum_row_of_mem_doublyStochastic sa, sum_row_of_mem_doublyStochastic sb]
      ring
    · intro j
      simp only [X, Matrix.add_apply, Matrix.sub_apply, sum_add_distrib, sum_sub_distrib,
        singleCol, sum_col_of_mem_doublyStochastic sa, sum_col_of_mem_doublyStochastic sb]
      ring
  obtain ⟨Y,hY,e⟩ := hX
  obtain ⟨w,hw,_,eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hY
  have bound : score U X ≤ 0 := by
    rw [e, ← eq, map_smul, smul_eq_mul, map_sum]
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:K) ≤ 2)
    apply sum_nonpos
    intro σ _
    rw [map_smul, smul_eq_mul, sp]
    exact mul_nonpos_of_nonneg_of_nonpos (hw σ) (ub σ)
  simp only [X, map_add, map_sub, sp, se, ha, hb] at bound
  linarith only [bound]

lemma complete {n : ℕ} (s : Fin (n+1)) (f : Fin n → Fin (n+1))
    (inj : Function.Injective f) (avoid : ∀ i, f i ≠ s) :
    ∃ a : Equiv.Perm (Fin (n+1)), a 0 = s ∧ ∀ i : Fin n, a i.succ = f i := by
  let g : Fin (n+1) → Fin (n+1) := Fin.cons (α := fun _ => Fin (n+1)) s f
  have hg : Function.Injective g := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · intro e
      rename_i j
      exact False.elim (avoid j (by simpa [g] using e.symm))
    · intro e
      rename_i i
      exact False.elim (avoid i (by simpa [g] using e))
    · intro e
      exact congrArg Fin.succ (inj (by simpa [g] using e))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), by simp [g], by simp [g]⟩

omit [Field K] [IsStrictOrderedRing K] in
lemma optimizer {n : ℕ} (W : Equiv.Perm (Fin (n+1)) → K) (s : Fin (n+1)) :
    ∃ a : Equiv.Perm (Fin (n+1)), a 0 = s ∧
      ∀ b : Equiv.Perm (Fin (n+1)), b 0 = s → W b ≤ W a := by
  let S := univ.filter (fun a : Equiv.Perm (Fin (n+1)) => a 0 = s)
  have hs : S.Nonempty := ⟨Equiv.swap 0 s, by simp [S]⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image S W hs
  exact ⟨a, (mem_filter.mp ha).2, fun b hb => hmax b (by simp [S,hb])⟩

end
end CakeSubsidy

open Finset CakeSubsidy

theorem cake_secretive_assignment_prices {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n : ℕ) (hn : 0 < n)
    (M : Fin n → Fin (n+1) → K) (ε : K) (_hm : 0 ≤ ε)
    (budget : ((n:K)+1)*n*ε ≤ 1)
    (approx : ∀ s : Fin (n+1), ∃ f : Fin n → Fin (n+1), Function.Injective f ∧
      (∀ i, f i ≠ s) ∧ ∀ i j, M i j ≤ M i (f i)+ε) :
    ∃ p : Fin (n+1) → K, (∑ j, p j) = 1 ∧ (∀ j, 0 ≤ p j) ∧
      ∀ s : Fin (n+1), ∃ f : Fin n → Fin (n+1), Function.Injective f ∧
        (∀ i, f i ≠ s) ∧ ∀ i j, M i j+p j ≤ M i (f i)+p (f i) := by
  classical
  let W (a : Equiv.Perm (Fin (n+1))) := ∑ i : Fin n, M i (a i.succ)
  choose A hA hmax using optimizer W
  let T (s : Fin (n+1)) := W (A s)
  have delta (s t : Fin (n+1)) : T s ≤ T t + n*ε := by
    obtain ⟨f,inj,avoid,near⟩ := approx t
    obtain ⟨b,hb,matchB⟩ := CakeSubsidy.complete t f inj avoid
    calc
      T s ≤ ∑ i : Fin n, (M i (b i.succ)+ε) := by
        refine sum_le_sum fun i _ => ?_
        rw [matchB]
        exact near i _
      _ = W b + n*ε := by simp [W, sum_add_distrib]
      _ ≤ T t + n*ε := add_le_add (hmax t b hb) le_rfl
  let d := (n:K) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let c := (1 - ∑ t, T t)/d
  let p (s : Fin (n+1)) := T s + c
  have pay : (∑ s, p s) = 1 := by
    have e : d*c = 1 - ∑ t, T t := mul_div_cancel₀ _ hd.ne'
    simp only [p, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    change (∑ s, T s) + d*c = 1
    rw [e]
    ring
  have nonneg (s : Fin (n+1)) : 0 ≤ p s := by
    have e : (∑ t, p t) ≤ ∑ _ : Fin (n+1), (p s + n*ε) := by
      apply sum_le_sum
      intro t _
      dsimp [p]
      linarith only [delta t s]
    simp only [pay, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] at e
    apply nonneg_of_mul_nonneg_right _ hd
    dsimp [d]
    linarith only [e, budget]
  refine ⟨p, pay, nonneg, ?_⟩
  let U : Fin (n+1) → Fin (n+1) → K := Fin.cons (α := fun _ => Fin (n+1) → K) (fun j => -T j) M
  have sc (a : Equiv.Perm (Fin (n+1))) :
      (∑ i, U i (a i)) = -T (a 0) + W a := by
    rw [Fin.sum_univ_succ]
    simp [W, U]
  have ub (a : Equiv.Perm (Fin (n+1))) : (∑ i, U i (a i)) ≤ 0 := by
    rw [sc]
    have e : W a ≤ T (a 0) := hmax (a 0) a rfl
    linarith only [e]
  have tight (s : Fin (n+1)) : (∑ i, U i (A s i)) = 0 := by
    rw [sc, hA]
    exact neg_add_cancel _
  intro s
  refine ⟨fun i => A s i.succ, (A s).injective.comp (Fin.succ_injective _),
    fun i e => Fin.succ_ne_zero i ((A s).injective (e.trans (hA s).symm)), ?_⟩
  intro i j
  have sw := CakeSubsidy.exchange U ub (A s) (A j) (tight s) (tight j) i.succ 0
  simp [U, hA] at sw
  dsimp [p]
  linarith only [sw]
