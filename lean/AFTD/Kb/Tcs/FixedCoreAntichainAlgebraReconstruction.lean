import AFTD.Prelude
import AFTD.Kb.Tcs.FixedTreeAntichainOrbitSeparation
import AFTD.Kb.Tcs.FixedCoreSpanningAlgebraReconstruction
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreSpanningPolynomialObservability
import AFTD.Kb.Tcs.FixedCoreIidPolynomialObservability
import AFTD.Kb.Tcs.RootedTreeAntichainProbeSeparation

/-!
# fixed_core_antichain_algebra_reconstruction

Topic: graphs   Node: 1c3761788df0

Provenance: helper lemma. Antichain separating invariants for the fixed-core question in arXiv:2612.02091v1; compare https://doi.org/10.1093/qmathj/50.1.93.

On a known tree, suppose a rooted encoding recognizes marked core automorphism orbits and is preserved by them. If the orbit sums of its antichain monomials belong to the normalized spanning-observation algebra, the complete original length law reconstructs every terminal-positive placement up to a core automorphism and relabeling of the leaves.
-/

open MvPolynomial
open scoped Classical

open Finset SimpleGraph in
theorem fixed_core_antichain_algebra_reconstruction {v m q : ℕ} (G : SimpleGraph (Fin v))
    [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v) (hq : 0 < q)
    (hd : ∀ x, G.degree x=1 ↔ ∃ i,t i=x) (D h : ℕ) (s : hierarchySites (Fin v) h)
    (hs : ∀ (u : corePermutationGroup G) c,
      hierarchyColor (fun x => c (u.val x)) h s = hierarchyColor c h s)
    (hfaith : ∀ c d : Fin v → ℚ, hierarchyColor c h s=hierarchyColor d h s →
      ∃ u : corePermutationGroup G, ∀ x, c x=d (u.val x))
    (hgen : ∀ p ∈ hierarchyAntichainMonomials h s,
      (∑ u : corePermutationGroup G, rename (u.val : Fin v → Fin v) p) ∈ coreSpanningAlgebra G t D)
    (a b : Fin m → Fin v) (ha : ∀ i, ∃ j, a j=t i)
    (hlaw : ∀ w, fixed_core_record_count G a w=fixed_core_record_count G b w) :
    ∃ (e : G ≃g G) (p : Equiv.Perm (Fin m)), ∀ i, b (p i)=e (a i) := by
  classical
  let X (c : Fin m → Fin v) (i : Fin v) : ℚ := coreLocationWeight c i
  let A (c : Fin m → Fin v) : MvPolynomial (Fin v) ℚ →ₐ[ℚ] ℚ := aeval (X c)
  have observable : coreSpanningAlgebra G t D ≤ AlgHom.equalizer (A a) (A b) := by
    apply Algebra.adjoin_le
    rintro P ⟨k,_,w,rfl⟩
    change aeval (X a) _ = aeval (X b) _
    simpa only [X,aeval_eq_eval] using
      fixed_core_spanning_polynomial_observability G ht t hq hd a b ha hlaw k w
  have hh := fixed_tree_antichain_orbit_separation h s (fun u : corePermutationGroup G => u.val) hs (X a) (X b) (by
    intro p hp
    have he := observable (hgen p hp)
    change aeval (X a) _ = aeval (X b) _ at he
    simpa only [aeval_eq_eval,map_sum,eval_rename,Function.comp_def] using he)
  obtain ⟨u,hu⟩ := hfaith _ _ hh
  let e : G ≃g G := {toEquiv := u.val,map_rel_iff' := u.prop _ _}
  refine ⟨e,?_⟩
  obtain ⟨p,hp⟩ := terminal_flag_histogram_relabel (fun i => e (a i)) b (by
    intro z
    have eqset : univ.filter (fun i => e (a i) = z) = univ.filter (fun i => a i=u.val.symm z) := by
      ext i; simp only [mem_filter,mem_univ,true_and]; exact u.val.apply_eq_iff_eq_symm_apply
    rw [eqset]
    have hw := hu (u.val.symm z)
    simp only [u.val.apply_symm_apply,X] at hw
    exact_mod_cast hw)
  exact ⟨p,hp⟩
