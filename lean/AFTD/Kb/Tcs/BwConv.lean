import AFTD.Prelude

/-!
# bw_conv

Topic: combinatorics   Node: 3eb5ba391004

Provenance: helper lemma. step towards parity_bias_non_unitary_bw_odd

Auxiliary conversion C(e; o) of the parity-bias injection: given a weakly decreasing list E of even numbers (all at least 4) and a strictly decreasing list O of odd numbers (all at least 3) with |E| + |O| even and |E| >= 1, produce a pair of lists (odds, evens) of the same total sum, where the odd block consists of the top |E| - c entries of E raised by 1 and the bottom c entries lowered by 1 (c = (|E| - |O|)/2 if |O| <= |E|), or of all entries of E raised by 1 (and the analogous split of O) in the other case.
-/

/-- List-level conversion of parity blocks used by the injection q_od_eu_bw -> q_ed_ou_bw. -/
def bw_conv (E O : List ℕ) : List ℕ × List ℕ := if O.length ≤ E.length then
    let c := (E.length - O.length) / 2
    ((E.take (E.length - c)).map (· + 1) ++ (E.drop (E.length - c)).map (· - 1),
     O.map (· - 1))
  else
    let c := (O.length - E.length) / 2
    (E.map (· + 1),
     (O.take c).map (· + 1) ++ (O.drop c).map (· - 1))
