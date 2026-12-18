import AFTD.Prelude
import AFTD.Kb.Tcs.CalibrationGridMixture

/-!
# calibration_adaptive_wealth_bound

Topic: online_algorithms   Node: 1ae3528dc72f

Provenance: helper lemma. Helper for OP-3720, arXiv:2612.20611 Sections 3 and 6 and Appendix A. Rational local mixtures for controlling interval products, experiment 66913.

Let N be a positive integer. At state s, suppose a choice of grid index i between zero and N and an outcome bit b update rational wealth W by adding D(s,i) times (b−i/N), with absolute slope at most the current wealth. There is one action rule using a uniform draw from Fin N that works for every state-dependent binary outcome rule Y. For t rounds from state s, the sum of terminal wealth over all N^t tapes is at most (N+3)^t W(s). The state may include the past, but Y uses it before the current draw.
-/

theorem calibration_adaptive_wealth_bound {S : Type*}
    (N : ℕ) (hN : 0 < N) (W : S → ℚ) (D : S → ℕ → ℚ)
    (step : S → ℕ → Bool → S)
    (bound : ∀ s i, i ≤ N → |D s i| ≤ W s)
    (update : ∀ s i, i ≤ N → ∀ b : Bool, W (step s i b) =
      W s + D s i * ((if b then 1 else 0) - i / (N : ℚ))) :
    ∃ draw : S → Fin N → ℕ, (∀ s r, draw s r ≤ N) ∧
      ∀ (Y : S → Bool) (t : ℕ) (s : S),
        (∑ tape : Fin t → Fin N, W ((List.ofFn tape).foldl
          (fun u r => step u (draw u r) (Y u)) s)) ≤
          ((N : ℚ) + 3)^t * W s := by
  classical
  have hpos : (0 : ℚ) < N := by exact_mod_cast hN
  have localMix (s : S) : ∃ f : Fin N → ℕ, (∀ r, f r ≤ N) ∧
      ∀ b, (∑ r, W (step s (f r) b)) ≤ ((N : ℚ) + 3) * W s := by
    obtain ⟨i,j,k,ij,_,jn,kn,mix⟩ := calibration_grid_mixture N hN (D s) (W s) (bound s)
    refine ⟨fun r => if r.val < k then i else j, ?_, ?_⟩
    · intro r
      change (if r.val < k then i else j) ≤ N
      split <;> omega
    intro b
    let A := W (step s i b)
    let B := W (step s j b)
    have splitSum :
        (∑ r : Fin N, W (step s (if r.val < k then i else j) b)) =
          (k : ℚ)*A + ((N : ℚ)-k)*B := by
      have cut : (Finset.range N).filter (fun r => r < k) = Finset.range k := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      calc
        _ = ∑ r : Fin N, ((if r.val < k then A-B else 0) + B) := by
          apply Finset.sum_congr rfl
          intro r _
          by_cases hr : r.val < k <;> simp [hr,A,B]
        _ = _ := by
          rw [Finset.sum_add_distrib,Fin.sum_univ_eq_sum_range
            (fun r => if r < k then A-B else 0), ← Finset.sum_filter,cut,
            Finset.sum_const,Finset.sum_const,Finset.card_range,Finset.card_univ,
            Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
          ring
    rw [splitSum]
    unfold A B
    rw [update s i (ij.trans jn),update s j jn]
    have m := (div_le_div_iff_of_pos_right hpos).mp
      (mix (if b then 1 else 0) (by split <;> norm_num) (by split <;> norm_num))
    linarith
  choose draw rangeD avg using localMix
  refine ⟨draw,rangeD,?_⟩
  intro Y t
  let f := fun u r => step u (draw u r) (Y u)
  induction t with
  | zero =>
    intro s
    simp
  | succ t ih =>
    intro s
    let Z := fun tape : Fin (t+1) → Fin N => W ((List.ofFn tape).foldl f s)
    change (∑ tape, Z tape) ≤ _
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Fin N)) Z,
      Fintype.sum_prod_type]
    calc
      _ = ∑ r : Fin N, ∑ tape : Fin t → Fin N, W ((List.ofFn tape).foldl f (f s r)) := by
        simp only [Z,Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,
          List.foldl_cons]
      _ ≤ ∑ r : Fin N, ((N : ℚ)+3)^t * W (f s r) :=
        Finset.sum_le_sum (fun r _ => ih (f s r))
      _ ≤ _ := by
        rw [← Finset.mul_sum,pow_succ,mul_assoc]
        exact mul_le_mul_of_nonneg_left (avg s (Y s)) (by positivity)
