import AFTD.Prelude

/-!
# bonsai_two_censuses_tie

Topic: combinatorics   Node: 5a7892a6d11b

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-3436 harvest of the order-14 example in IN-2536, experiments 80996, 81001 and 92639. Tests using two specializations of the normalized forest form.

Represent union by multiplication and adding a root by t ↦ q+vt starting at one for the empty forest. For the indicated two order-14 forests the difference factors as qv(q−1)(v−1)(q+v−1)(v+1)(v²+v+1) over integer polynomials. Their antichain specializations at v=1 and order-ideal specializations at q=1 agree. At q=v=2 the difference is 252. Equality of the two specializations need not recover the whole form.
-/

namespace BonsaiTwoCounts
noncomputable def addRoot (q v t : Polynomial ℤ) := q+v*t
noncomputable def first (q v : Polynomial ℤ) :=
  let f := addRoot q v
  let l := f 1
  let p := f l
  let r := f p
  let s := f r
  r*f (f (p*f (f (l*s))))
noncomputable def second (q v : Polynomial ℤ) :=
  let f := addRoot q v
  let l := f 1
  let p := f l
  let r := f p
  let s := f r
  l*f (s*f (f (f (p*r))))
end BonsaiTwoCounts

open BonsaiTwoCounts in
theorem bonsai_two_censuses_tie :
    (∀ q v : Polynomial ℤ, first q v - second q v =
      q*v*(q-1)*(v-1)*(q+v-1)*(v+1)*(v^2+v+1)) ∧
    (∀ q : Polynomial ℤ, first q 1 = second q 1) ∧
    (∀ v : Polynomial ℤ, first 1 v = second 1 v) ∧ first 2 2 - second 2 2 = 252 := by
  have eq (q v : Polynomial ℤ) : first q v - second q v =
      q*v*(q-1)*(v-1)*(q+v-1)*(v+1)*(v^2+v+1) := by
    unfold first second addRoot
    ring
  refine ⟨eq, fun q => sub_eq_zero.mp ?_, fun v => sub_eq_zero.mp ?_, ?_⟩
  · simp [eq]
  · simp [eq]
  · rw [eq]; norm_num
