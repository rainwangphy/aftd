import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMaximalLottery
import AFTD.Kb.GameTheoryEconomics.IsMetricConsistent
import AFTD.Kb.GameTheoryEconomics.TotalDistance
import AFTD.Kb.GameTheoryEconomics.CondorcetParadox

/-!
# maximal_lottery_below_half_mass_distortion_gt_three

Topic: social_choice   Node: 678b462a6aaa

Provenance: original. Related work: arXiv:2602.08871, Theorem 4.1; open problem OP-2724

For every real alpha < 1/2, there exists a finite election with strict preference rankings, a consistent pseudometric, and a maximal lottery q assigning some candidate a probability at least alpha such that a's total distance to all voters is strictly greater than three times the total distance from some candidate c to all voters.
-/

namespace BelowHalfElection

abbrev Electorate (n : ℕ) := Fin n ⊕ (Fin (2*n+1) ⊕ Fin (n+1))

def group {n : ℕ} : Electorate n → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

abbrev pref {n : ℕ} (v : Electorate n) := condorcet_paradox_pref (group v)

noncomputable def home : Fin 3 → ℝ × ℝ := ![(1,1),(-1,1),(0,0)]
noncomputable def site : Fin 3 → ℝ × ℝ := ![(2,0),(0,2),(0,0)]

theorem compatible (i a b : Fin 3) (h : condorcet_paradox_pref i a b) :
    dist (home i) (site a) ≤ dist (home i) (site b) := by
  change max |(home i).1 - (site a).1| |(home i).2 - (site a).2| ≤
    max |(home i).1 - (site b).1| |(home i).2 - (site b).2|
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    first | exact False.elim ((by decide : ¬ condorcet_paradox_pref _ _ _) h)
          | norm_num [home, site, Matrix.cons_val, max_def, abs_of_neg]

theorem counts (n : ℕ) (a b : Fin 3) :
    (Finset.univ.filter (fun v : Electorate n => pref v a b)).card =
      n * (if condorcet_paradox_pref 0 a b then 1 else 0) +
      ((2*n+1) * (if condorcet_paradox_pref 1 a b then 1 else 0) +
       (n+1) * (if condorcet_paradox_pref 2 a b then 1 else 0)) := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ _ : Fin n, if condorcet_paradox_pref 0 a b then 1 else 0) +
    ((∑ _ : Fin (2*n+1), if condorcet_paradox_pref 1 a b then 1 else 0) +
     (∑ _ : Fin (n+1), if condorcet_paradox_pref 2 a b then 1 else 0)) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

noncomputable def votes (n : ℕ) : Fin 3 → ℝ :=
  ![(n:ℝ)/(2*n+1), ((n:ℝ)+1)/(2*n+1), 0]

theorem maximal (n : ℕ) : is_maximal_lottery (@pref n) (votes n) := by
  have hp : (0:ℝ) < 2*n+1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro c
    fin_cases c <;> simp [votes] <;> positivity
  · simp [Fin.sum_univ_succ, votes]
    field_simp
    ring
  · intro b
    simp only [counts, Fin.sum_univ_three, show votes n 2 = 0 from rfl, zero_mul, add_zero]
    fin_cases b <;>
      norm_num [Fin.sum_univ_three, votes, Matrix.cons_val, condorcet_paradox_pref,
        condorcet_paradox_score, Electorate, Fintype.card_sum] <;>
      field_simp <;> linarith

theorem costs (n : ℕ) :
    3 * total_distance (fun v : Electorate n => home (group v)) site 2 <
      total_distance (fun v : Electorate n => home (group v)) site 0 := by
  have sum (c : Fin 3) : total_distance (fun v : Electorate n => home (group v)) site c =
      n * dist (home 0) (site c) + (((2:ℝ)*n+1) * dist (home 1) (site c) +
        ((n:ℝ)+1) * dist (home 2) (site c)) := by
    unfold total_distance
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [group, nsmul_eq_mul]
  have d (x y : ℝ × ℝ) : dist x y = max |x.1-y.1| |x.2-y.2| := rfl
  rw [sum, sum, show home 2 = (0,0) from rfl, show site 2 = (0,0) from rfl]
  norm_num [d, home, site, Matrix.cons_val, max_def]
  linarith

end BelowHalfElection

/-- For every alpha < 1/2, there exists an election and consistent pseudometric with a maximal lottery candidate of mass >= alpha and distortion > 3. -/
theorem maximal_lottery_below_half_mass_distortion_gt_three :
    ∀ (α : ℝ), α < 1 / 2 →
      ∃ (V C M : Type) (_ : Fintype V) (_ : Nonempty V) (_ : Fintype C) (_ : Nonempty C)
        (pref : V → C → C → Prop) (_ : ∀ v, DecidableRel (pref v))
        (_ : ∀ v, IsStrictTotalOrder C (pref v))
        (_ : PseudoMetricSpace M) (fV : V → M) (fC : C → M),
        is_metric_consistent pref fV fC ∧
        ∃ (q : C → ℝ) (_ : is_maximal_lottery pref q)
          (a : C) (_ : α ≤ q a) (c : C),
          3 * total_distance fV fC c < total_distance fV fC a := by
  intro α hα
  have hp : 0 < 1 - 2 * α := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (α / (1 - 2 * α))
  have hq : α ≤ (n:ℝ) / (2*n+1) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*n+1)).2
    linarith [(div_lt_iff₀ hp).mp hn]
  let _ : Nonempty (BelowHalfElection.Electorate n) := ⟨.inr (.inr 0)⟩
  refine ⟨BelowHalfElection.Electorate n, Fin 3, ℝ × ℝ, inferInstance, inferInstance,
    inferInstance, inferInstance, @BelowHalfElection.pref n, inferInstance,
    fun v => condorcet_paradox_strict_order (BelowHalfElection.group v), inferInstance,
    fun v => BelowHalfElection.home (BelowHalfElection.group v), BelowHalfElection.site,
    fun v a b => BelowHalfElection.compatible _ a b, BelowHalfElection.votes n,
    BelowHalfElection.maximal n, 0, hq, 2, BelowHalfElection.costs n⟩
