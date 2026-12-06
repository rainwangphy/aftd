import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreAllNestedTerminalTests
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreTerminalMassFlagLaw
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.Code

/-!
# fixed_core_full_geometry_selector

Topic: graphs   Node: 7e178e110e03

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

A rational weight on terminal subsets representable by summed tests of their full unweighted permutation histories preserves the observed sum of any function of their charged hull at the chosen time.
-/

open Finset SimpleGraph Polynomial RecognizedSeed TerminalNestedLaw SaturatedSide
namespace TerminalWordSelect

noncomputable def geometry {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (p : Equiv.Perm (Fin q)) (j : Fin q) := (tree_metric_hull G ((seen p (j.val+1)).image t)).card

noncomputable def total {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (k : ℕ)
    (w : (Fin q → ℕ) → ℚ) (T : Finset (Fin q)) : ℚ :=
  ∑ p∈univ.filter (fun p : Equiv.Perm (Fin q) => seen p k=T),w (geometry G t p)

private theorem collect {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (k : ℕ)
    (w : (Fin q → ℕ) → ℚ) (f : Finset (Fin q) → Code) :
    (∑ T : Finset (Fin q),Polynomial.C (Polynomial.C (total G t k w T))*f T)=
      ∑ p : Equiv.Perm (Fin q),Polynomial.C (Polynomial.C (w (geometry G t p)))*f (seen p k) := by
  classical
  unfold total
  simp only [map_sum,sum_mul]
  have fibers (T : Finset (Fin q)) :
      (∑ p∈univ.filter (fun p : Equiv.Perm (Fin q) => seen p k=T),Polynomial.C (Polynomial.C (w (geometry G t p)))*f T)=
      ∑ p∈univ.filter (fun p : Equiv.Perm (Fin q) => seen p k=T),Polynomial.C (Polynomial.C (w (geometry G t p)))*f (seen p k) := by
    apply sum_congr rfl
    intro p hp
    rw [(mem_filter.mp hp).2]
  rw [sum_congr rfl (fun T _ => fibers T)]
  exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
end TerminalWordSelect

open Finset SimpleGraph Polynomial RecognizedSeed TerminalNestedLaw SaturatedSide TerminalWordSelect in
theorem fixed_core_full_geometry_selector {v m q} (hv : 2≤v) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (a b : Fin m → Fin v)
    (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (law : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (k : ℕ) (hk : 0<k) (kq : k≤q) (target : Finset (Fin q) → ℚ) (w : (Fin q → ℕ) → ℚ)
    (cert : ∀ T,target T=total G t k w T) (f : ℕ × ℕ → Code) :
    (∑ T : Finset (Fin q),Polynomial.C (Polynomial.C (target T))*f (obs G t a T))=
      ∑ T : Finset (Fin q),Polynomial.C (Polynomial.C (target T))*f (obs G t b T) := by
  classical
  obtain ⟨E,hE⟩ := flag_coupling G t a b (fixed_core_terminal_mass_flag_law hv G ht t hd a b ha hb law)
  simp_rw [cert]
  rw [collect,collect]
  have preserves (p : Equiv.Perm (Fin q)) : geometry G t (E p)=geometry G t p := by
    funext j
    exact congrArg Prod.fst (hE p (j.val+1) (by omega) (by omega))
  let test (p : Equiv.Perm (Fin q)):=Polynomial.C (Polynomial.C (w (geometry G t p)))*f (obs G t b (seen p k))
  calc
    _=∑ p,test (E p) := sum_congr rfl (fun p _ => by simp [test,preserves,hE p k hk kq])
    _=_ := Equiv.sum_comp E test
