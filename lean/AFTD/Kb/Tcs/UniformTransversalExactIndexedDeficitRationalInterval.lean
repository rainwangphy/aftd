import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalExactDeficitIndexedWitness
import AFTD.Kb.Tcs.UniformTransversalFixedDeficitRationalInterval
import AFTD.Kb.Tcs.UniformTransversalUniformCloneInvariance
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformTransversalDistinguishedRowCoverageBound
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.TransversalDisjointPrivatePaddingDeficit
import AFTD.Kb.Tcs.F

/-!
# uniform_transversal_exact_indexed_deficit_rational_interval

Topic: combinatorics   Node: c4024ee865e0

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

For nonempty indexed uniform families of exact deficit k, the infimum lies in the explicit rational interval of width 7/n calculated by bounded finite search.
-/

open Finset
namespace TransversalSampling
def exact_indexed_values (k : ℕ) : Set ℝ :=
  {x | ∃ (N s m : ℕ) (A : Fin m → Finset (Fin N)),0 < s ∧ 0 < m ∧ (∀ i,(A i).card=s) ∧
    m-finset_transversal_number (univ.image A)=k ∧ uniform_minimal_transversal_weight s (univ.image A)=x }
theorem indexed_values_eq (k : ℕ) : exact_indexed_values k=feasible_values k := by
  classical
  ext v
  constructor
  · rintro ⟨N,s,m,A,hs,_,reg,df,rfl⟩
    have cap : (univ.image A).card ≤ m := by simpa using card_image_le (f:=A) (s:=univ)
    refine ⟨N,s,univ.image A,hs,?_,by omega,rfl⟩
    intro E e; obtain ⟨i,_,rfl⟩ := mem_image.mp e; exact reg i
  · rintro ⟨N,s,F,hs,reg,df,rfl⟩
    by_cases ne : F.Nonempty
    · obtain ⟨m,B,mp,_,eq,de⟩ := repeat_to_budget F ne k df
      refine ⟨N,s,m,B,hs,mp,fun i => reg (B i) (eq ▸ mem_image_of_mem B (mem_univ i)),by rwa [eq],by rw [eq]⟩
    · have emp := not_nonempty_iff_eq_empty.mp ne
      rw [emp,TransversalBernoulli.empty_weight]
      let U : Finset (Fin 1) := {0}
      let B : Fin (k+1) → Finset (Fin 1) := fun _ => U
      have eq : univ.image B={U} := by ext R; simp [B,eq_comm]
      have tz : finset_transversal_number {U}=1 := by
        obtain ⟨T,h,t⟩ := TransversalClone.hit_card {U} (by simp [U])
        have pos := card_pos.mpr ((h U (mem_singleton_self _)).mono inter_subset_left)
        have cap := TransversalPad.tau_le (T:=U) (F:={U}) (by simp [U])
        have sz : U.card=1 := card_singleton _; rw [sz] at cap; omega
      exact ⟨1,1,k+1,B,by decide,by omega,fun _ => card_singleton _,by rw [eq,tz]; omega,
        by rw [eq,TransversalBernoulli.full_row_weight 1 (by decide) U (card_singleton _)]⟩
theorem exact_indexed_interval (k n : ℕ) (hn : 3 ≤ n) :
    (approx_value k n:ℝ)-7/(n:ℝ) ≤ sInf (exact_indexed_values k) ∧ sInf (exact_indexed_values k) ≤ (approx_value k n:ℝ) := by
  rw [indexed_values_eq]; exact exact_interval k n hn
end TransversalSampling

open TransversalBernoulli TransversalSampling Finset in
open scoped Classical in
theorem uniform_transversal_exact_indexed_deficit_rational_interval (k n : ℕ) (hn : 3 ≤ n) :
    (approx_value k n:ℝ)-7/(n:ℝ) ≤ sInf (exact_indexed_values k) ∧ sInf (exact_indexed_values k) ≤ (approx_value k n:ℝ) := by
  exact TransversalSampling.exact_indexed_interval k n hn
