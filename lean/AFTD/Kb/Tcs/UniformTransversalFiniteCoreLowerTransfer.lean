import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalBoundedPoissonCoreReduction
import AFTD.Kb.Tcs.UniformTransversalPoissonCoreRealization
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformTransversalQuantitativePoissonCoreRealization
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.Tau

/-!
# uniform_transversal_finite_core_lower_transfer

Topic: combinatorics   Node: 85b1acf9145d

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

A lower bound on all marked profiles with at most 4k+2k²/ε rows and deficit budget k gives a lower bound within ε on every finite uniform family of deficit at most k. In the reverse direction any common lower bound for actual finite families bounds every marked profile at its predicted deficit.
-/

open Finset
namespace TransversalRealization
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem lower_transfer (k : ℕ) (x : ℝ)
    (all_ : ∀ (N r : ℕ) (G : Finset (Finset (Fin N))),0 < r → (∀ E∈G,E.card=r) →
      G.card-finset_transversal_number G ≤ k → x ≤ uniform_minimal_transversal_weight r G)
    (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (hF : ∀ E∈F,E.card=s) (D : Finset V)
    (budget : F.card-finset_transversal_number (F.filter (fun E => Disjoint E D)) ≤ k) :
    x ≤ poisson_leaf_core_objective s F D := by
  by_contra! h
  obtain ⟨N,r,G,hr,sz,df,cl⟩ := realization s hs F hF D _ (sub_pos.mpr h)
  have lower := all_ N r G hr sz (df.le.trans budget)
  have hi := (abs_lt.mp cl).2
  linarith
theorem finite_reduction (k : ℕ) (hk : 0 < k) (ε x : ℝ) (he : 0 < ε)
    (s : ℕ) (hs : 0 < s) (A : Finset (Finset V)) (hu : ∀ E∈A,E.card=s) (df : A.card-finset_transversal_number A ≤ k)
    (bound : ∀ (F : Finset (Finset V)) (D : Finset V),F⊆A →
      (F.card:ℝ) ≤ 4*k+2*(k:ℝ)^2/ε → F.card-finset_transversal_number (F.filter (fun E => Disjoint E D)) ≤ k →
      x ≤ poisson_leaf_core_objective s F D) :
    x-ε ≤ uniform_minimal_transversal_weight s A := by
  classical
  have k0 : 0<(k:ℝ) := by exact_mod_cast hk
  obtain ⟨F,fa,_,cost,tau,lo⟩ := uniform_transversal_bounded_poisson_core_reduction A s k (ε/k) hs (div_pos he k0) hu df
  let L := A\F
  have eq : F.filter (fun E => Disjoint E (L.biUnion id))=F.filter (fun E => ∀ B∈L,Disjoint E B) := by
    ext E; simp only [mem_filter,Finset.disjoint_biUnion_right,id_eq]
  have size := card_sdiff_add_card_eq_card fa
  have ok : F.card-finset_transversal_number (F.filter (fun E => Disjoint E (L.biUnion id))) ≤ k := by
    rw [eq]; dsimp only [L]; omega
  have cd : (F.card:ℝ) ≤ 4*k+2*(k:ℝ)^2/ε := by
    convert cost using 1 <;> field_simp <;> ring
  have bz := bound F (L.biUnion id) fa cd ok
  have ar : (k:ℝ)*(ε/k)=ε := by field_simp
  rw [ar] at lo
  exact (sub_le_sub_right bz ε).trans lo
end TransversalRealization

open TransversalRealization Finset in
open scoped Classical in
theorem uniform_transversal_finite_core_lower_transfer {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (hk : 0 < k) (ε x : ℝ) (he : 0 < ε)
    (s : ℕ) (hs : 0 < s) (A : Finset (Finset V)) (hu : ∀ E∈A,E.card=s) (df : A.card-finset_transversal_number A ≤ k)
    (bound : ∀ (F : Finset (Finset V)) (D : Finset V),F⊆A →
      (F.card:ℝ) ≤ 4*k+2*(k:ℝ)^2/ε → F.card-finset_transversal_number (F.filter (fun E => Disjoint E D)) ≤ k →
      x ≤ poisson_leaf_core_objective s F D) :
    x-ε ≤ uniform_minimal_transversal_weight s A := by
  exact TransversalRealization.finite_reduction k hk ε x he s hs A hu df bound
