import AFTD.Prelude

/-!
# kneser_overlap_local_gap_obstruction

Topic: combinatorics   Node: 0353a3fce0cd

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. The first critical layer of the marked-shadow argument, m=2b+s.

For each of (s,b)=(1,3) and (2,8), put p=2b+s−1. Let top(j)=3 binomial(p−3,j−2) plus binomial(p−3,j−3) when j≥3, with just the first term when j<3. Write q=top(b−1), x=top(b), y=binomial(p,b)−x, and r=binomial(p,b−2)−binomial(p−3,b−2). For l=binomial(p−1,b−2), u=binomial(p−1,b−1) and h=binomial(p−1,b), we have (l+u−h)((b+s+1)r−(b−1)q) < u(b−1)(q+x−y). Subtractions are on natural numbers.
-/

theorem kneser_overlap_local_gap_obstruction :
    let bad (s b : ℕ) :=
      let p := 2*b+s-1
      let top (j : ℕ) := 3 * (p-3).choose (j-2) + (if 3 ≤ j then (p-3).choose (j-3) else 0)
      let q := top (b-1)
      let x := top b
      let y := p.choose b - x
      let r := p.choose (b-2) - (p-3).choose (b-2)
      let l := (p-1).choose (b-2)
      let u := (p-1).choose (b-1)
      let h := (p-1).choose b
      (l+u-h) * ((b+s+1)*r-(b-1)*q) < u*(b-1)*(q+x-y)
    bad 1 3 ∧ bad 2 8 := by
  intro bad
  unfold bad
  decide +kernel
