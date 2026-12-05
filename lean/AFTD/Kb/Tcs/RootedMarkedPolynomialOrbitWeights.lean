import AFTD.Prelude
import AFTD.Kb.Tcs.RootedForestMarkedBranchSeparation

/-!
# rooted_marked_polynomial_orbit_weights

Topic: graphs   Node: 207bc7f38e8a

Provenance: helper lemma. Auxiliary observable and obstruction analysis for OP-2803. For rooted branch polynomials, arXiv:2302.08394v3, Theorem 9 and Proposition 11.

In a rooted branching hierarchy with paths indexed by child types, suppose each local marked response has the displayed root-and-children decomposition whenever it vanishes, with pairwise distinct prime factors and child response degrees strictly bounded by their incoming factor degrees. If the root response is zero, all weights on admitted type paths are zero.
-/

open Finset Polynomial
/- A path names the successive rooted branch types from an anchored vertex. Repeated
isomorphic branches enter once, after summing their responses. -/

open Finset SimpleGraph in
theorem rooted_marked_polynomial_orbit_weights {F I : Type*} [Field F] [DecidableEq I]
    (children : List I → Finset I) (Q : List I → I → F[X])
    (D c : List I → F[X]) (admitted : List I → Prop) (hroot : admitted [])
    (hparent : ∀ i p, admitted (i::p) → admitted p ∧ i ∈ children p)
    (hprime : ∀ p, admitted p → ∀ i ∈ children p, Prime (Q p i))
    (hdist : ∀ p, admitted p → ∀ i ∈ children p, ∀ j ∈ children p, i ≠ j → ¬ Q p i ∣ Q p j)
    (hX : ∀ p, admitted p → ∀ i ∈ children p, ¬ Q p i ∣ X)
    (hdeg : ∀ p, admitted p → ∀ i ∈ children p, (D (i::p)).natDegree < (Q p i).natDegree)
    (hstep : ∀ p, admitted p → D p = 0 →
      c p * (∏ i ∈ children p, Q p i) +
        ∑ i ∈ children p, (X * D (i::p)) * ∏ j ∈ (children p).erase i, Q p j = 0)
    (hz : D [] = 0) : ∀ p, admitted p → c p = 0 := by
  have local_ (p) (hp : admitted p) (he : D p=0) : c p=0 ∧ ∀ i ∈ children p, D (i::p)=0 :=
    rooted_forest_marked_branch_separation (children p) (Q p) (fun i => D (i::p)) (c p)
      (hprime p hp) (hdist p hp) (hX p hp) (hdeg p hp) (hstep p hp he)
  have all_ (p) : admitted p → D p=0 := by
    induction p with
    | nil => exact fun _ => hz
    | cons i p ih =>
      intro hp
      obtain ⟨hp',hi⟩ := hparent i p hp
      exact (local_ p hp' (ih hp')).2 i hi
  exact fun p hp => (local_ p hp (all_ p hp)).1
