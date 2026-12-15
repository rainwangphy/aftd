import AFTD.Prelude

/-!
# op3583_shift7

Topic: combinatorics   Node: feee926a377f

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

Explicit angular polynomials for the successive shifts in degree 7, indexed from zero to 7, constant after the last shift.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

noncomputable def op3583_shift7 (d : ℝ) (k : ℕ) : ℝ → ℝ :=
  if k = 0 then
    (d*(d+2)/(6*(d+1)):ℝ) • ((0:ℝ) • (fun _ : ℝ => 1) + (0:ℝ) • (fun u : ℝ => u) + (9:ℝ) • (fun u : ℝ => u^2) + (9:ℝ) • (fun u : ℝ => u^3) + (-36 - 6*(d-2):ℝ) • (fun u : ℝ => u^4) + (-36 - 6*(d-2):ℝ) • (fun u : ℝ => u^5) + (36 + 12*(d-2) + (d-2)^2:ℝ) • (fun u : ℝ => u^6) + (36 + 12*(d-2) + (d-2)^2:ℝ) • (fun u : ℝ => u^7))
  else
  if k = 1 then
    (d*(d+2)/(6*(d+1)):ℝ) • ((18:ℝ) • (fun _ : ℝ => 1) + (54:ℝ) • (fun u : ℝ => u) + (-27 - 27*(d-2):ℝ) • (fun u : ℝ => u^2) + (-360 - 84*(d-2):ℝ) • (fun u : ℝ => u^3) + (-108 + 54*(d-2) + 12*(d-2)^2:ℝ) • (fun u : ℝ => u^4) + (648 + 288*(d-2) + 30*(d-2)^2:ℝ) • (fun u : ℝ => u^5) + (468 + 192*(d-2) + 25*(d-2)^2 + (d-2)^3:ℝ) • (fun u : ℝ => u^6))
  else
  if k = 2 then
    (d*(d+2)/(d+1):ℝ) • ((99 + 9*(d-2):ℝ) • (fun _ : ℝ => 1) + (-45 - 39*(d-2):ℝ) • (fun u : ℝ => u) + (-360 - 54*(d-2) + 6*(d-2)^2:ℝ) • (fun u : ℝ => u^2) + (540 + 402*(d-2) + 58*(d-2)^2:ℝ) • (fun u : ℝ => u^3) + (1980 + 1104*(d-2) + 183*(d-2)^2 + 9*(d-2)^3:ℝ) • (fun u : ℝ => u^4) + (1188 + 636*(d-2) + 103*(d-2)^2 + 5*(d-2)^3:ℝ) • (fun u : ℝ => u^5))
  else
  if k = 3 then
    (3*d*(d+2)/(d+1):ℝ) • ((585 + 204*(d-2) + 19*(d-2)^2:ℝ) • (fun _ : ℝ => 1) + (720 + 432*(d-2) + 64*(d-2)^2:ℝ) • (fun u : ℝ => u) + (5400 + 3678*(d-2) + 720*(d-2)^2 + 42*(d-2)^3:ℝ) • (fun u : ℝ => u^2) + (10800 + 6744*(d-2) + 1264*(d-2)^2 + 72*(d-2)^3:ℝ) • (fun u : ℝ => u^3) + (5940 + 3972*(d-2) + 917*(d-2)^2 + 88*(d-2)^3 + 3*(d-2)^4:ℝ) • (fun u : ℝ => u^4))
  else
  if k = 4 then
    (24*d*(d+2)*(d+5):ℝ) • ((120 + 20*(d-2):ℝ) • (fun _ : ℝ => 1) + (450 + 78*(d-2):ℝ) • (fun u : ℝ => u) + (810 + 225*(d-2) + 15*(d-2)^2:ℝ) • (fun u : ℝ => u^2) + (450 + 131*(d-2) + 9*(d-2)^2:ℝ) • (fun u : ℝ => u^3))
  else
  if k = 5 then
    (360*d*(d+2)*(d+3)*(d+4)*(d+5):ℝ) • ((6:ℝ) • (fun _ : ℝ => 1) + (14:ℝ) • (fun u : ℝ => u) + (9 + (d-2):ℝ) • (fun u : ℝ => u^2))
  else
  if k = 6 then
    (5040*d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5):ℝ) • ((1:ℝ) • (fun _ : ℝ => 1) + (1:ℝ) • (fun u : ℝ => u))
  else
    (5040*d*(d-1)*(d+1)*(d+2)*(d+3)*(d+4)*(d+5):ℝ) • ((1:ℝ) • (fun _ : ℝ => 1))
