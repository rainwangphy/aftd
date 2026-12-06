import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalAllLargeUniformities
import AFTD.Kb.Tcs.UniformTransversalFixedDeficitRationalInterval
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.UniformTransversalDistinguishedRowCoverageBound
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination

/-!
# uniform_transversal_fixed_width_infimum_convergence

Topic: combinatorics   Node: 4578ca426d94

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

At each sufficiently large prescribed row size m, the infimum over uniform families with at most m rows and deficit at most k is between the unrestricted extremal weight and that weight plus 8/n. The lower threshold on m is an explicit polynomial in k and n.
-/

open Finset
namespace TransversalSampling
def fixed_width_values (k m : ℕ) : Set ℝ :=
  {x | ∃ (N : ℕ) (F : Finset (Finset (Fin N))), (∀ E∈F,E.card=m) ∧ F.card ≤ m ∧
    F.card-finset_transversal_number F ≤ k ∧ uniform_minimal_transversal_weight m F=x}
theorem feasible_bdd (k : ℕ) : BddBelow (feasible_values k) := by
  refine ⟨0,?_⟩; intro x hx
  obtain ⟨N,r,F,_,_,_,rfl⟩ := hx
  rw [TransversalBernoulli.weight_eq]; exact sum_nonneg (fun _ _ => by positivity)
theorem fixed_width_interval (k n m : ℕ) (hn : 3 ≤ n) (hm : 0 < m)
    (ht : max (width_limit k n) (n*ground_limit k n) ≤ m) (rows : row_limit k n ≤ m) :
    extremal_weight k ≤ sInf (fixed_width_values k m) ∧
    sInf (fixed_width_values k m) ≤ extremal_weight k+8/(n:ℝ) := by
  classical
  have one : (1:ℝ)∈fixed_width_values k m := ⟨0,∅,by simp,by simp,by simp,TransversalBernoulli.empty_weight _⟩
  have subset : fixed_width_values k m ⊆ feasible_values k := by
    intro x hx; obtain ⟨N,F,sz,_,df,z⟩ := hx; exact ⟨N,m,F,hm,sz,df,z⟩
  have bounded := (feasible_bdd k).mono subset
  refine ⟨le_csInf ⟨1,one⟩ (fun x hx => csInf_le (feasible_bdd k) (subset hx)),?_⟩
  apply sub_le_iff_le_add.mp
  apply le_csInf ⟨1,subset one⟩
  intro x hx
  obtain ⟨N,s,A,hs,reg,df,rfl⟩ := hx
  obtain ⟨G,gz,gc,gd,gw⟩ := all_large_widths k n s m hn hs ht A reg df
  have mem : uniform_minimal_transversal_weight m G∈fixed_width_values k m := ⟨_,G,gz,gc.trans rows,gd,rfl⟩
  linarith only [csInf_le bounded mem,gw]
end TransversalSampling

open TransversalBernoulli TransversalSampling Finset in
open scoped Classical in
theorem uniform_transversal_fixed_width_infimum_convergence (k n m : ℕ) (hn : 3 ≤ n) (hm : 0 < m)
    (ht : max (width_limit k n) (n*ground_limit k n) ≤ m) (rows : row_limit k n ≤ m) :
    extremal_weight k ≤ sInf (fixed_width_values k m) ∧
    sInf (fixed_width_values k m) ≤ extremal_weight k+8/(n:ℝ) := by
  exact TransversalSampling.fixed_width_interval k n m hn hm ht rows
