import AFTD.Prelude

/-!
# op3583_shift6

Topic: combinatorics   Node: c45410876dd4

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

Explicit angular polynomials for the successive shifts in degree 6, indexed from zero to 6, constant after the last shift.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

noncomputable def op3583_shift6 (d : ℝ) (k : ℕ) : ℝ → ℝ :=
  if k = 0 then
    (d/(6*(d+1)*(d+5)):ℝ) • ((9:ℝ) • (fun _ : ℝ => 1) + (72 + 18*(d-2):ℝ) • (fun u : ℝ => u) + (72 + 54*(d-2) + 9*(d-2)^2:ℝ) • (fun u : ℝ => u^2) + (-432 - 204*(d-2) - 24*(d-2)^2:ℝ) • (fun u : ℝ => u^3) + (-432 - 312*(d-2) - 75*(d-2)^2 - 6*(d-2)^3:ℝ) • (fun u : ℝ => u^4) + (576 + 384*(d-2) + 84*(d-2)^2 + 6*(d-2)^3:ℝ) • (fun u : ℝ => u^5) + (576 + 480*(d-2) + 148*(d-2)^2 + 20*(d-2)^3 + (d-2)^4:ℝ) • (fun u : ℝ => u^6))
  else
  if k = 1 then
    (d/((d+1)*(d+5)):ℝ) • ((78 + 27*(d-2) + 3*(d-2)^2:ℝ) • (fun _ : ℝ => 1) + (-12 - 39*(d-2) - 9*(d-2)^2:ℝ) • (fun u : ℝ => u) + (-480 - 288*(d-2) - 66*(d-2)^2 - 6*(d-2)^3:ℝ) • (fun u : ℝ => u^2) + (-24 + 146*(d-2) + 70*(d-2)^2 + 8*(d-2)^3:ℝ) • (fun u : ℝ => u^3) + (1440 + 1216*(d-2) + 386*(d-2)^2 + 55*(d-2)^3 + 3*(d-2)^4:ℝ) • (fun u : ℝ => u^4) + (1056 + 800*(d-2) + 218*(d-2)^2 + 25*(d-2)^3 + (d-2)^4:ℝ) • (fun u : ℝ => u^5))
  else
  if k = 2 then
    (d/((d+1)*(d+5)):ℝ) • ((990 + 489*(d-2) + 78*(d-2)^2 + 3*(d-2)^3:ℝ) • (fun _ : ℝ => 1) + (-432 - 108*(d-2) + 48*(d-2)^2 + 12*(d-2)^3:ℝ) • (fun u : ℝ => u) + (7200 + 7104*(d-2) + 2382*(d-2)^2 + 336*(d-2)^3 + 18*(d-2)^4:ℝ) • (fun u : ℝ => u^2) + (20736 + 18288*(d-2) + 5772*(d-2)^2 + 768*(d-2)^3 + 36*(d-2)^4:ℝ) • (fun u : ℝ => u^3) + (12960 + 12384*(d-2) + 4690*(d-2)^2 + 881*(d-2)^3 + 82*(d-2)^4 + 3*(d-2)^5:ℝ) • (fun u : ℝ => u^4))
  else
  if k = 3 then
    (12*d*(d+2):ℝ) • ((30 + 4*(d-2):ℝ) • (fun _ : ℝ => 1) + (117 + 21*(d-2):ℝ) • (fun u : ℝ => u) + (240 + 72*(d-2) + 6*(d-2)^2:ℝ) • (fun u : ℝ => u^2) + (144 + 43*(d-2) + 3*(d-2)^2:ℝ) • (fun u : ℝ => u^3))
  else
  if k = 4 then
    (72*d*(d+2)*(d+3):ℝ) • ((25 + 4*(d-2):ℝ) • (fun _ : ℝ => 1) + (60 + 10*(d-2):ℝ) • (fun u : ℝ => u) + (40 + 12*(d-2) + (d-2)^2:ℝ) • (fun u : ℝ => u^2))
  else
  if k = 5 then
    (720*d*(d+1)*(d+2)*(d+3)*(d+4):ℝ) • ((1:ℝ) • (fun _ : ℝ => 1) + (1:ℝ) • (fun u : ℝ => u))
  else
    (720*d*(d-1)*(d+1)*(d+2)*(d+3)*(d+4):ℝ) • ((1:ℝ) • (fun _ : ℝ => 1))
