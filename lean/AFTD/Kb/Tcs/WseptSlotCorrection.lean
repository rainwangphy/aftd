import AFTD.Prelude

/-!
# wsept_slot_correction

Topic: approximation   Node: e9acdd1ca4c0

Provenance: helper lemma. OP-3624, integral WSEPT comparison and sharp independent three-wave lists. Related to arXiv:2611.30731, Theorem 3 and Lemma 4.

A correction to the price of a job of normalized size x. With v=u+1, use x(1−vx) up to vx=1, then (1−ux)(1−vx) up to ux=1, then x−1/u minus (1−1/u) times the square of the positive part of vx−u.
-/

noncomputable def wsept_slot_correction (u x : ℝ) : ℝ := if (u + 1) * x ≤ 1 then x * (1 - (u + 1) * x)
  else if u * x ≤ 1 then (1 - u * x) * (1 - (u + 1) * x)
  else x - 1/u - (1 - 1/u) * (max 0 ((u + 1) * x - u))^2
