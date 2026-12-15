import AFTD.Prelude

/-!
# op3583_dim24_sequence

Topic: combinatorics   Node: d084befdccb9

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The twelve angular functions for dimension 24 and order eleven, with the last function repeated thereafter.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

noncomputable def op3583_dim24_sequence (k : ℕ) : ℝ → ℝ :=
  if k = 0 then
    ((728/15):ℝ) • ((1:ℝ) • (fun u : ℝ => u^2) + (1:ℝ) • (fun u : ℝ => u^3) + (-40:ℝ) • (fun u : ℝ => u^4) + (-40:ℝ) • (fun u : ℝ => u^5) + (528:ℝ) • (fun u : ℝ => u^6) + (528:ℝ) • (fun u : ℝ => u^7) + (-2560:ℝ) • (fun u : ℝ => u^8) + (-2560:ℝ) • (fun u : ℝ => u^9) + (4096:ℝ) • (fun u : ℝ => u^10) + (4096:ℝ) • (fun u : ℝ => u^11))
  else
  if k = 1 then
    ((728/15):ℝ) • ((2:ℝ) • (fun _ : ℝ => 1) + (6:ℝ) • (fun u : ℝ => u) + (-165:ℝ) • (fun u : ℝ => u^2) + (-512:ℝ) • (fun u : ℝ => u^3) + (5480:ℝ) • (fun u : ℝ => u^4) + (13056:ℝ) • (fun u : ℝ => u^5) + (-40400:ℝ) • (fun u : ℝ => u^6) + (-99840:ℝ) • (fun u : ℝ => u^7) + (53760:ℝ) • (fun u : ℝ => u^8) + (235520:ℝ) • (fun u : ℝ => u^9) + (176128:ℝ) • (fun u : ℝ => u^10))
  else
  if k = 2 then
    ((1456/3):ℝ) • ((31:ℝ) • (fun _ : ℝ => 1) + (-129:ℝ) • (fun u : ℝ => u) + (2088:ℝ) • (fun u : ℝ => u^2) + (13568:ℝ) • (fun u : ℝ => u^3) + (-2832:ℝ) • (fun u : ℝ => u^4) + (-177792:ℝ) • (fun u : ℝ => u^5) + (-313024:ℝ) • (fun u : ℝ => u^6) + (527616:ℝ) • (fun u : ℝ => u^7) + (2015232:ℝ) • (fun u : ℝ => u^8) + (965632:ℝ) • (fun u : ℝ => u^9))
  else
  if k = 3 then
    (4368:ℝ) • ((1425:ℝ) • (fun _ : ℝ => 1) + (5376:ℝ) • (fun u : ℝ => u) + (49816:ℝ) • (fun u : ℝ => u^2) + (-87552:ℝ) • (fun u : ℝ => u^3) + (-1098480:ℝ) • (fun u : ℝ => u^4) + (-382464:ℝ) • (fun u : ℝ => u^5) + (8678592:ℝ) • (fun u : ℝ => u^6) + (12180480:ℝ) • (fun u : ℝ => u^7) + (8732672:ℝ) • (fun u : ℝ => u^8))
  else
  if k = 4 then
    (139776:ℝ) • ((13801:ℝ) • (fun _ : ℝ => 1) + (20040:ℝ) • (fun u : ℝ => u) + (-113034:ℝ) • (fun u : ℝ => u^2) + (-690480:ℝ) • (fun u : ℝ => u^3) + (3467640:ℝ) • (fun u : ℝ => u^4) + (14731920:ℝ) • (fun u : ℝ => u^5) + (34809008:ℝ) • (fun u : ℝ => u^6) + (14083680:ℝ) • (fun u : ℝ => u^7))
  else
  if k = 5 then
    (698880:ℝ) • ((515107:ℝ) • (fun _ : ℝ => 1) + (-107136:ℝ) • (fun u : ℝ => u) + (4818282:ℝ) • (fun u : ℝ => u^2) + (41251392:ℝ) • (fun u : ℝ => u^3) + (277513320:ℝ) • (fun u : ℝ => u^4) + (318657024:ℝ) • (fun u : ℝ => u^5) + (243663056:ℝ) • (fun u : ℝ => u^6))
  else
  if k = 6 then
    (2490808320:ℝ) • ((26985:ℝ) • (fun _ : ℝ => 1) + (65088:ℝ) • (fun u : ℝ => u) + (1096620:ℝ) • (fun u : ℝ => u^2) + (2864624:ℝ) • (fun u : ℝ => u^3) + (7034440:ℝ) • (fun u : ℝ => u^4) + (2950528:ℝ) • (fun u : ℝ => u^5))
  else
  if k = 7 then
    (2702527027200:ℝ) • ((5379:ℝ) • (fun _ : ℝ => 1) + (22560:ℝ) • (fun u : ℝ => u) + (165732:ℝ) • (fun u : ℝ => u^2) + (212800:ℝ) • (fun u : ℝ => u^3) + (200984:ℝ) • (fun u : ℝ => u^4))
  else
  if k = 8 then
    (12539725406208000:ℝ) • ((192:ℝ) • (fun _ : ℝ => 1) + (669:ℝ) • (fun u : ℝ => u) + (2520:ℝ) • (fun u : ℝ => u^2) + (1330:ℝ) • (fun u : ℝ => u^3))
  else
  if k = 9 then
    (24377226189668352000:ℝ) • ((10:ℝ) • (fun _ : ℝ => 1) + (22:ℝ) • (fun u : ℝ => u) + (35:ℝ) • (fun u : ℝ => u^2))
  else
  if k = 10 then
    (13407474404317593600000:ℝ) • ((1:ℝ) • (fun _ : ℝ => 1) + (1:ℝ) • (fun u : ℝ => u))
  else
    (308371911299304652800000:ℝ) • ((1:ℝ) • (fun _ : ℝ => 1))
