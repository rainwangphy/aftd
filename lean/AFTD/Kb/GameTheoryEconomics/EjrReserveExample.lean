import AFTD.Prelude

/-!
# ejr_reserve_example

Topic: social_choice   Node: 0456ac94ea9b

Provenance: helper lemma. Supporting work on OP-22, arXiv:2007.01795 open question 2. Fixed-target reserve criterion inspired by the greedy justified candidate rule of arXiv:2302.01989, proof of Proposition 7.

Profile on 18 voters and 18 candidates. Four initial candidates represent distinct pairs among voters 6 to 13. Four doubletons of candidates each serve one such pair together with a pair among the first six voters. The last six candidates have three supporters each among the first six. Voters 14 to 17 abstain.
-/

def ejr_reserve_example (i : Fin 18) : Finset (Fin 18) := Finset.univ.filter fun c =>
    if c.val < 4 then 6+2*c.val ≤ i.val ∧ i.val < 8+2*c.val
    else if c.val < 12 then
      let g := (c.val-4)/2
      (6+2*g ≤ i.val ∧ i.val < 8+2*g) ∨ (2*(g%3) ≤ i.val ∧ i.val < 2*(g%3)+2)
    else
      let g := (c.val-12)/2
      i.val < 6 ∧ i.val/2 ≠ g ∧
        i.val ≠ (if c.val%2 = 0 then (if g = 0 then 2 else 0)
                 else (if g = 2 then 3 else 5))
