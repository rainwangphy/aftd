import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeOccurrences
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsGroupedTrials

/-!
# subadditive_half_mms_aligned_candidates

Topic: fair_division   Node: 803f41ed854e

Provenance: original. Related work: OP-4106, arXiv:2612.31277 §4. Builds on subadditive_half_mms_three_occurrences and the classwise cut argument of arXiv:2502.05141. Experiments with the mms_trial_groups tool, including 74806.

Let n be positive and m a natural number. Give each of n agents a normalized monotone subadditive real valuation on the m goods and n candidate bundles indexed by j, each worth at least that agent's n-way maximin share. For each good, either it occurs in at most min(n,3) of all the indexed candidates, or all its occurrences have the same candidate index j. This common index can vary with the good. Then some complete allocation gives every agent at least half their n-way maximin share.
-/

namespace MmsAxis
open Equiv
noncomputable section
variable {n : ℕ} [NeZero n]

def step (i : Fin (n+1)) : Fin (n+1) → Equiv.Perm (Fin (n+1)) :=
  Fin.cases (Equiv.refl _) (fun s =>
    (Equiv.swap i 0).trans (Equiv.Perm.decomposeFin.symm (0,Equiv.addRight s)))

def table (v : Fin (n+1) × Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :=
  if v.1 = 0 then v.2 0 else v.2 i

def chart (i : Fin (n+1)) :
    (Fin (n+1) × Equiv.Perm (Fin (n+1))) ≃ (Equiv.Perm (Fin (n+1)) × Fin (n+1)) where
  toFun x := ((step i x.1).symm.trans x.2,x.1)
  invFun y := (y.2,(step i y.2).trans y.1)
  left_inv := by intro x; ext <;> simp
  right_inv := by intro y; ext <;> simp

lemma step_same (i : Fin (n+1)) (b : Equiv.Perm (Fin (n+1))) (t : Fin (n+1)) :
    table ((chart i).symm (b,t)) i = b 0 := by
  cases t using Fin.cases with
  | zero => simp [chart,table,step]
  | succ s => simp [chart,table,step]

lemma step_diff {i j : Fin (n+1)} (ne : j ≠ i) (b : Equiv.Perm (Fin (n+1))) :
    Function.Injective (fun t => table ((chart i).symm (b,t)) j) := by
  have nz : Equiv.swap i 0 j ≠ 0 := by
    intro h
    exact ne ((Equiv.swap i 0).injective (h.trans (Equiv.swap_apply_left i 0).symm))
  obtain ⟨a,ha⟩ := Fin.exists_succ_eq_of_ne_zero nz
  intro s t e
  cases s using Fin.cases <;> cases t using Fin.cases <;>
    simp [table,chart,step,← ha] at e ⊢ <;> first | exact e | exact (Fin.succ_ne_zero _ e.symm).elim

lemma table_lines (i : Fin (n+1)) (x y : Fin (n+1) × Equiv.Perm (Fin (n+1)))
    (ne : x ≠ y) (eq : (chart i x).1 = (chart i y).1) :
    table x i = table y i ∧ ∀ j, j ≠ i → table x j ≠ table y j := by
  obtain ⟨⟨b,t⟩,rfl⟩ := (chart i).symm.surjective x
  obtain ⟨⟨c,u⟩,rfl⟩ := (chart i).symm.surjective y
  simp only [Equiv.apply_symm_apply] at eq
  subst c
  refine ⟨(step_same i b t).trans (step_same i b u).symm,fun j hj ee => ?_⟩
  have e : t = u := step_diff hj b ee
  exact ne (by rw [e])

end
end MmsAxis

theorem subadditive_half_mms_aligned_candidates {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (C : Fin n × Fin n → Finset (Fin m))
    (hc : ∀ l, maximin_share (v l.1) n ≤ v l.1 (C l))
    (groups : ∀ z, (Finset.univ.filter fun l => z ∈ C l).card ≤ min n 3 ∨
      ∃ b, ∀ l, z ∈ C l → l.2 = b) :
    ∃ σ : Fin m → Fin n, ∀ i,
      (1 / 2 : ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i) := by
  classical
  cases n with
  | zero => omega
  | succ n =>
    by_cases e : n = 0
    · subst n
      refine subadditive_half_mms_three_occurrences hn v hv C hc (fun z => ?_)
      exact le_trans (Finset.card_le_univ _) (by simp)
    have : NeZero n := ⟨e⟩
    apply subadditive_half_mms_grouped_trials hn v hv C hc
      MmsAxis.table MmsAxis.chart MmsAxis.table_lines
    intro z
    rcases groups z with small|⟨b,hb⟩
    · exact Or.inl small
    right
    refine ⟨⟨(0,Equiv.swap 0 b),?_⟩,?_⟩
    · intro i j h
      exact (show MmsAxis.table (0,Equiv.swap 0 b) i = b by simp [MmsAxis.table]).trans
        (hb (i,j) h).symm
    intro x i j ij hi hj a c h
    have eq : MmsAxis.table x i = MmsAxis.table x j :=
      (hb (_,_) hi).trans (hb (_,_) hj).symm
    have zero : x.1 = 0 := by
      by_contra ne
      simp [MmsAxis.table,ne,ij] at eq
    exact (show MmsAxis.table x a = MmsAxis.table x i by simp [MmsAxis.table,zero]).trans
      ((hb (_,_) hi).trans (hb (_,_) h).symm)
