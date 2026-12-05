import AFTD.Prelude

/-!
# tripod_residual_distance_separation

Topic: graphs   Node: ef3519859781

Provenance: helper lemma. Single-extra ordered subtree-span rank on three-arm trees for OP-2803.

For three ordered arm lengths A at least B at least C, the hub and the at most three classes on an arm whose distance to its terminal equals a shorter arm length are separated by their total weight and their summed distances-to-terminal histograms. Equal arm lengths are grouped.
-/

open Finset
def tripodPick (k n : ℕ) : ℚ := if n=k then 1 else 0

/- The hub and at most three singular interior cells are separated by their
distances to the three terminals. The equations for coincident lengths use
one coefficient for each class of interchangeable sites. -/

open Finset SimpleGraph in
theorem tripod_residual_distance_separation (A B C : ℕ) (hc : C ≤ B) (hb : B ≤ A)
    (z u v w : ℚ) (hu : A=B → u=0) (hv : B=C → v=0)
    (hw : A=B ∨ B=C → w=0) (total : z+u+v+w=0)
    (obs : ∀ T : ℕ → ℚ,
      z*(T A+T B+T C) + u*(T B+T A+T (A-B+C)) +
      v*(T C+T (A+B-C)+T A) + w*(T C+T (A+B-C)+T B)=0) :
    z=0 ∧ u=0 ∧ v=0 ∧ w=0 := by
  by_cases eqBC : B=C
  · obtain rfl := eqBC
    have v0 := hv rfl
    have w0 := hw (Or.inr rfl)
    by_cases heq : A=B
    · have u0 := hu heq
      exact ⟨by linarith,u0,v0,w0⟩
    · have h := obs (tripodPick A)
      simp [tripodPick,v0,w0,Ne.symm heq, Nat.sub_add_cancel hb] at h
      exact ⟨by linarith,by linarith,v0,w0⟩
  · have hMax : A<A+B-C := by omega
    have hh := obs (tripodPick (A+B-C))
    simp [tripodPick,show A≠A+B-C by omega,show B≠A+B-C by omega,
      show C≠A+B-C by omega,show A-B+C≠A+B-C by omega] at hh
    by_cases eqAB : A=B
    · have u0 := hu eqAB
      have w0 := hw (Or.inl eqAB)
      exact ⟨by linarith,u0,by linarith,w0⟩
    · have hC := obs (tripodPick C)
      simp [tripodPick,show A≠C by omega,eqBC,show A-B≠0 by omega,
        show A+B-C≠C by omega] at hC
      have z0 : z=0 := by linarith
      have u0 : u=0 := by linarith
      have hA := obs (tripodPick A)
      simp [tripodPick,z0,u0,Ne.symm eqAB,show C≠A by omega,show A+B-C≠A by omega] at hA
      exact ⟨z0,u0,by linarith,by linarith⟩
