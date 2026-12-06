import AFTD.Prelude

/-!
# single_hub_binomial_rows_separate_two_root_codes

Topic: graphs   Node: e0888c550bb6

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

A triangular family of single-hub binomial-moment rows separates the total and full exterior-code contributions in every sibling-size class. If a class has two distinct normalized codes, these two separated quantities force both signed coefficients to vanish.
-/

open Finset
namespace SiblingClassResponse
theorem invert {R : Type*} [CommRing R] (sizes : Finset ℕ) (x : R) (W : ℕ → R)
    (rows : ∀ k∈sizes,∑ m∈sizes,(m.choose k : R)*x^(m-k)*W m=0) :
    ∀ m∈sizes,W m=0 := by
  classical
  intro s hs
  by_contra nz
  let D:=sizes.filter (fun m => W m≠0)
  have non : D.Nonempty:=⟨s,mem_filter.mpr ⟨hs,nz⟩⟩
  let k:=D.max' non
  have kD : k∈D:=Finset.max'_mem D non
  have ks : k∈sizes:=(mem_filter.mp kD).1
  have zero := rows k ks
  rw [sum_eq_single k] at zero
  · exact (mem_filter.mp kD).2 (by simpa using zero)
  · intro m hm ne
    by_cases lt:m<k
    · simp [Nat.choose_eq_zero_of_lt lt]
    · have wm : W m=0 := by
        by_contra no
        have le : m≤k:=le_max' D m (mem_filter.mpr ⟨hm,no⟩)
        omega
      simp [wm]
  · exact fun bad => False.elim (bad ks)

theorem two_normalized {R : Type*} [CommRing R] [IsDomain R]
    (x y A B : R) (different : A≠B) (sum : x+y=0) (mix : x*A+y*B=0) : x=0 ∧ y=0 := by
  have e:x*(A-B)=0:=by linear_combination mix-B*sum
  have hx: x=0:=(mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr different)
  exact ⟨hx,by simpa [hx] using sum⟩
end SiblingClassResponse

open Finset SiblingClassResponse in
theorem single_hub_binomial_rows_separate_two_root_codes
    {R : Type*} [CommRing R] [IsDomain R] (sizes : Finset ℕ) (x : R)
    (a b A B : ℕ → R) (sep : ∀ m∈sizes,A m≠B m)
    (constantRows : ∀ k∈sizes,∑ m∈sizes,(m.choose k : R)*x^(m-k)*(a m+b m)=0)
    (codeRows : ∀ k∈sizes,∑ m∈sizes,(m.choose k : R)*x^(m-k)*(a m*A m+b m*B m)=0) :
    ∀ m∈sizes,a m=0 ∧ b m=0 := by
  have h:=invert sizes x _ constantRows
  have v:=invert sizes x _ codeRows
  exact fun m hm => two_normalized (a m) (b m) (A m) (B m) (sep m hm) (h m hm) (v m hm)
