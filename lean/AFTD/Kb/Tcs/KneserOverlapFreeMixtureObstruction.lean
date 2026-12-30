import AFTD.Prelude

/-!
# kneser_overlap_free_mixture_obstruction

Topic: combinatorics   Node: 96c69c6b1bf8

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. The first critical layer of the marked-shadow argument, m=2b+s.

Set l=binomial(12,4), u=binomial(12,5), h=binomial(12,6), and c(x)=201201l+ux−(l+u)binomial(7,4)(l+u−h). Then c(184756)=178376(l+u), c(192192)=182952(l+u), and 178376 is less than the sum of binomial(2a+1,a−i) times binomial(2(10−a),10−a+i) for natural i<min(2,a+1) for every natural a<10.
-/

open Finset in
theorem kneser_overlap_free_mixture_obstruction :
    let l := Nat.choose 12 4
    let u := Nat.choose 12 5
    let h := Nat.choose 12 6
    let cost (x : ℕ) := l*201201 + u*x - (l+u)*Nat.choose 7 4*(l+u-h)
    cost 184756 = (l+u)*178376 ∧ cost 192192 = (l+u)*182952 ∧
    ∀ a < 10, 178376 < ∑ i ∈ range (min 2 (a+1)),
       (2*a+1).choose (a-i) * (2*(10-a)).choose (10-a+i) := by
  intro l u h cost
  refine ⟨?_,?_,?_⟩
  · unfold cost l u h
    decide +kernel
  · unfold cost l u h
    decide +kernel
  intro a ha
  interval_cases a <;> decide +kernel
