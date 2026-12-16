import AFTD.Prelude
import AFTD.Kb.Tcs.BwConv

/-!
# bw_phi_parts

Topic: combinatorics   Node: fcd67b199e14

Provenance: helper lemma. step towards parity_bias_non_unitary_bw_odd

The candidate injection phi from the BW class with distinct odd parts to the BW class with distinct even parts, on the level of the multiset of parts: split the parts of p into the decreasing list E of even parts and the decreasing list O of odd parts. If E is empty, send (o_1, o_2, ..., o_k) to (o_1 + k - 1, o_2 - 1, ..., o_k - 1); if |E| is odd, use bw_conv E O; if |E| is even and nonempty, keep o_1 and apply bw_conv to E and the tail of O.
-/

/-- Multiset-level definition of the injection used in the odd parity-bias theorem. -/
noncomputable def bw_phi_parts {n : ℕ} (p : Nat.Partition n) : Multiset ℕ := let E := (p.parts.filter Even).sort.reverse
  let O := (p.parts.filter Odd).sort.reverse
  if E = [] then
    (match O with
     | [] => 0
     | o :: t => Multiset.ofList ((o + O.length - 1) :: t.map (· - 1)))
  else if E.length % 2 = 1 then
    Multiset.ofList ((bw_conv E O).1 ++ (bw_conv E O).2)
  else
    (match O with
     | [] => 0
     | o :: t => ({o} : Multiset ℕ) +
        Multiset.ofList ((bw_conv E t).1 ++ (bw_conv E t).2))
