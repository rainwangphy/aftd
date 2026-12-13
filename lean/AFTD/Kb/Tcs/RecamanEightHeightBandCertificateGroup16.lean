import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_eight_height_band_certificate_group_16

Topic: combinatorics   Node: 13135f21728b

Provenance: helper lemma. OP-2872. Finite root verification for the eight-height band; experiment 56733. Exact initial transitions: floor excursion, ordinary rise, credited rise, descent, ordinary rise.

In the eight-height first-crossing tree, all continuations of the displayed states are safe with the displayed remaining fuel. Each state records the current height, time, area, excursion epoch, visits, recorded losses and budget used.
-/

namespace RecamanExcursionBand.Cert8
set_option Elab.async true
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn2378 : State := ⟨0,6,7,4,[⟨0,3,7⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2380 : State := ⟨0,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2381 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2383 : State := ⟨1,9,10,3,[⟨2,3,(-8)⟩,⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,0,1,1⟩],5⟩
def sn2384 : State := ⟨3,9,10,3,[⟨2,3,(-8)⟩,⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,0,1,1⟩],6⟩
def sn2382 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,0,1,1⟩],5⟩
def sn2385 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,8⟩,⟨0,0,1,1⟩],5⟩
def sn2386 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,8⟩,⟨0,0,1,1⟩],5⟩
def sn2379 : State := ⟨1,7,7,3,[⟨0,3,7⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2377 : State := ⟨0,6,7,3,[⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2389 : State := ⟨0,8,8,3,[⟨0,2,8⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2391 : State := ⟨0,10,9,2,[⟨1,2,(-1)⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2392 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2393 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,2⟩,⟨0,0,1,1⟩],5⟩
def sn2394 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,9⟩,⟨0,0,1,1⟩],5⟩
def sn2395 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,9⟩,⟨0,0,1,1⟩],5⟩
def sn2390 : State := ⟨1,9,8,2,[⟨0,2,8⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2388 : State := ⟨0,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2398 : State := ⟨0,10,11,2,[⟨1,2,1⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2399 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2400 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩,⟨0,0,1,1⟩],5⟩
def sn2401 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,11⟩,⟨0,0,1,1⟩],5⟩
def sn2402 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,11⟩,⟨0,0,1,1⟩],5⟩
def sn2397 : State := ⟨1,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2403 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2396 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2406 : State := ⟨0,10,11,2,[⟨1,2,1⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],5⟩
def sn2407 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],5⟩
def sn2405 : State := ⟨1,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],4⟩
def sn2408 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],5⟩
def sn2404 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],4⟩
def sn2409 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,8⟩,⟨0,0,1,1⟩],4⟩
def sn2412 : State := ⟨0,10,11,2,[⟨1,2,1⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,0,1,1⟩],5⟩
def sn2413 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,0,1,1⟩],5⟩
def sn2411 : State := ⟨1,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,0,1,1⟩],4⟩
def sn2414 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,0,1,1⟩],5⟩
def sn2410 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,0,1,1⟩],4⟩
def sn2387 : State := ⟨1,7,7,2,[⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2376 : State := ⟨0,6,7,2,[⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2418 : State := ⟨0,8,8,3,[⟨0,2,8⟩,⟨0,1,8⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2419 : State := ⟨1,9,8,2,[⟨0,2,8⟩,⟨0,1,8⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2417 : State := ⟨0,8,8,2,[⟨0,1,8⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2420 : State := ⟨1,9,8,1,[⟨0,1,8⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2416 : State := ⟨0,8,8,1,[⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2422 : State := ⟨1,9,10,1,[⟨2,1,(-8)⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2423 : State := ⟨3,9,10,1,[⟨2,1,(-8)⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2425 : State := ⟨2,10,13,1,[⟨3,1,(-17)⟩,⟨2,1,(-8)⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2426 : State := ⟨4,10,13,1,[⟨3,1,(-17)⟩,⟨2,1,(-8)⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2424 : State := ⟨3,9,10,1,[⟨2,1,(-8)⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2421 : State := ⟨2,8,8,1,[⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2415 : State := ⟨1,7,7,1,[⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2375 : State := ⟨0,6,7,1,[⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2431 : State := ⟨0,8,10,3,[⟨0,2,10⟩,⟨0,1,10⟩,⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2433 : State := ⟨0,10,11,2,[⟨1,2,1⟩,⟨0,2,10⟩,⟨0,1,10⟩,⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2434 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨0,2,10⟩,⟨0,1,10⟩,⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2435 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨0,2,10⟩,⟨0,1,10⟩,⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],5⟩
def sn2436 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨0,2,10⟩,⟨0,1,10⟩,⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,11⟩,⟨0,0,1,1⟩],5⟩
def sn2437 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨0,2,10⟩,⟨0,1,10⟩,⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,11⟩,⟨0,0,1,1⟩],5⟩
def sn2432 : State := ⟨1,9,10,2,[⟨0,2,10⟩,⟨0,1,10⟩,⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2430 : State := ⟨0,8,10,2,[⟨0,1,10⟩,⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2438 : State := ⟨1,9,10,1,[⟨0,1,10⟩,⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2429 : State := ⟨0,8,10,1,[⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2439 : State := ⟨2,8,10,1,[⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2428 : State := ⟨1,7,9,1,[⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2442 : State := ⟨1,9,14,1,[⟨2,1,(-4)⟩,⟨3,1,(-12)⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2443 : State := ⟨3,9,14,1,[⟨2,1,(-4)⟩,⟨3,1,(-12)⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2441 : State := ⟨2,8,12,1,[⟨3,1,(-12)⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2444 : State := ⟨4,8,12,1,[⟨3,1,(-12)⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2446 : State := ⟨3,9,16,1,[⟨4,1,(-20)⟩,⟨3,1,(-12)⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2447 : State := ⟨5,9,16,1,[⟨4,1,(-20)⟩,⟨3,1,(-12)⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2445 : State := ⟨4,8,12,1,[⟨3,1,(-12)⟩,⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2440 : State := ⟨3,7,9,1,[⟨2,1,(-5)⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2427 : State := ⟨2,6,7,1,[⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2374 : State := ⟨1,5,6,1,[⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
def sn2453 : State := ⟨0,8,12,3,[⟨0,2,12⟩,⟨0,1,12⟩,⟨1,1,4⟩,⟨2,1,(-3)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2454 : State := ⟨1,9,12,2,[⟨0,2,12⟩,⟨0,1,12⟩,⟨1,1,4⟩,⟨2,1,(-3)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2452 : State := ⟨0,8,12,2,[⟨0,1,12⟩,⟨1,1,4⟩,⟨2,1,(-3)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2455 : State := ⟨1,9,12,1,[⟨0,1,12⟩,⟨1,1,4⟩,⟨2,1,(-3)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2451 : State := ⟨0,8,12,1,[⟨1,1,4⟩,⟨2,1,(-3)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2456 : State := ⟨2,8,12,1,[⟨1,1,4⟩,⟨2,1,(-3)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2450 : State := ⟨1,7,11,1,[⟨2,1,(-3)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2458 : State := ⟨2,8,14,1,[⟨3,1,(-10)⟩,⟨2,1,(-3)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2459 : State := ⟨4,8,14,1,[⟨3,1,(-10)⟩,⟨2,1,(-3)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2457 : State := ⟨3,7,11,1,[⟨2,1,(-3)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2449 : State := ⟨2,6,9,1,[⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2461 : State := ⟨3,7,13,1,[⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2462 : State := ⟨5,7,13,1,[⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2460 : State := ⟨4,6,9,1,[⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2469 : State := ⟨0,10,19,3,[⟨0,2,19⟩,⟨0,1,19⟩,⟨1,1,9⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2471 : State := ⟨0,12,20,2,[⟨1,2,8⟩,⟨0,2,19⟩,⟨0,1,19⟩,⟨1,1,9⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2472 : State := ⟨2,12,20,2,[⟨1,2,8⟩,⟨0,2,19⟩,⟨0,1,19⟩,⟨1,1,9⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2473 : State := ⟨2,12,20,2,[⟨1,2,8⟩,⟨0,2,19⟩,⟨0,1,19⟩,⟨1,1,9⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],5⟩
def sn2474 : State := ⟨2,12,20,2,[⟨1,2,8⟩,⟨0,2,19⟩,⟨0,1,19⟩,⟨1,1,9⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,20⟩,⟨0,0,1,1⟩],5⟩
def sn2475 : State := ⟨2,12,20,2,[⟨1,2,8⟩,⟨0,2,19⟩,⟨0,1,19⟩,⟨1,1,9⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,20⟩,⟨0,0,1,1⟩],5⟩
def sn2470 : State := ⟨1,11,19,2,[⟨0,2,19⟩,⟨0,1,19⟩,⟨1,1,9⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2468 : State := ⟨0,10,19,2,[⟨0,1,19⟩,⟨1,1,9⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2477 : State := ⟨0,12,20,1,[⟨1,1,8⟩,⟨0,1,19⟩,⟨1,1,9⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2478 : State := ⟨2,12,20,1,[⟨1,1,8⟩,⟨0,1,19⟩,⟨1,1,9⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2476 : State := ⟨1,11,19,1,[⟨0,1,19⟩,⟨1,1,9⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2467 : State := ⟨0,10,19,1,[⟨1,1,9⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2479 : State := ⟨2,10,19,1,[⟨1,1,9⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2466 : State := ⟨1,9,18,1,[⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2481 : State := ⟨2,10,21,1,[⟨3,1,(-9)⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2482 : State := ⟨4,10,21,1,[⟨3,1,(-9)⟩,⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2480 : State := ⟨3,9,18,1,[⟨2,1,0⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2465 : State := ⟨2,8,16,1,[⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2484 : State := ⟨3,9,20,1,[⟨4,1,(-16)⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2485 : State := ⟨5,9,20,1,[⟨4,1,(-16)⟩,⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2483 : State := ⟨4,8,16,1,[⟨3,1,(-8)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2464 : State := ⟨3,7,13,1,[⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2488 : State := ⟨3,9,22,1,[⟨4,1,(-14)⟩,⟨5,1,(-22)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2489 : State := ⟨5,9,22,1,[⟨4,1,(-14)⟩,⟨5,1,(-22)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2487 : State := ⟨4,8,18,1,[⟨5,1,(-22)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2490 : State := ⟨6,8,18,1,[⟨5,1,(-22)⟩,⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2486 : State := ⟨5,7,13,1,[⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2463 : State := ⟨4,6,9,1,[⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2448 : State := ⟨3,5,6,1,[⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2373 : State := ⟨2,4,4,1,[⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩

theorem n2378 : Phys.check 8 70 sn2378=true := by
  decide +kernel

theorem n2380 : Phys.check 8 69 sn2380=true := by
  decide +kernel

theorem n2381 : Phys.check 8 69 sn2381=true := by
  decide +kernel

theorem n2383 : Phys.check 8 68 sn2383=true := by
  decide +kernel

theorem n2384 : Phys.check 8 68 sn2384=true := by
  decide +kernel

theorem n2385 : Phys.check 8 69 sn2385=true := by
  decide +kernel

theorem n2386 : Phys.check 8 69 sn2386=true := by
  decide +kernel

theorem n2389 : Phys.check 8 69 sn2389=true := by
  decide +kernel

theorem n2391 : Phys.check 8 68 sn2391=true := by
  decide +kernel

theorem n2392 : Phys.check 8 68 sn2392=true := by
  decide +kernel

theorem n2393 : Phys.check 8 68 sn2393=true := by
  decide +kernel

theorem n2394 : Phys.check 8 68 sn2394=true := by
  decide +kernel

theorem n2395 : Phys.check 8 68 sn2395=true := by
  decide +kernel

theorem n2398 : Phys.check 8 68 sn2398=true := by
  decide +kernel

theorem n2399 : Phys.check 8 68 sn2399=true := by
  decide +kernel

theorem n2400 : Phys.check 8 68 sn2400=true := by
  decide +kernel

theorem n2401 : Phys.check 8 68 sn2401=true := by
  decide +kernel

theorem n2402 : Phys.check 8 68 sn2402=true := by
  decide +kernel

theorem n2403 : Phys.check 8 69 sn2403=true := by
  decide +kernel

theorem n2406 : Phys.check 8 68 sn2406=true := by
  decide +kernel

theorem n2407 : Phys.check 8 68 sn2407=true := by
  decide +kernel

theorem n2408 : Phys.check 8 69 sn2408=true := by
  decide +kernel

theorem n2409 : Phys.check 8 70 sn2409=true := by
  decide +kernel

theorem n2412 : Phys.check 8 68 sn2412=true := by
  decide +kernel

theorem n2413 : Phys.check 8 68 sn2413=true := by
  decide +kernel

theorem n2414 : Phys.check 8 69 sn2414=true := by
  decide +kernel

theorem n2418 : Phys.check 8 69 sn2418=true := by
  decide +kernel

theorem n2419 : Phys.check 8 69 sn2419=true := by
  decide +kernel

theorem n2420 : Phys.check 8 70 sn2420=true := by
  decide +kernel

theorem n2422 : Phys.check 8 70 sn2422=true := by
  decide +kernel

theorem n2423 : Phys.check 8 70 sn2423=true := by
  decide +kernel

theorem n2425 : Phys.check 8 69 sn2425=true := by
  decide +kernel

theorem n2426 : Phys.check 8 69 sn2426=true := by
  decide +kernel

theorem n2431 : Phys.check 8 69 sn2431=true := by
  decide +kernel

theorem n2433 : Phys.check 8 68 sn2433=true := by
  decide +kernel

theorem n2434 : Phys.check 8 68 sn2434=true := by
  decide +kernel

theorem n2435 : Phys.check 8 68 sn2435=true := by
  decide +kernel

theorem n2436 : Phys.check 8 68 sn2436=true := by
  decide +kernel

theorem n2437 : Phys.check 8 68 sn2437=true := by
  decide +kernel

theorem n2438 : Phys.check 8 70 sn2438=true := by
  decide +kernel

theorem n2439 : Phys.check 8 71 sn2439=true := by
  decide +kernel

theorem n2442 : Phys.check 8 70 sn2442=true := by
  decide +kernel

theorem n2443 : Phys.check 8 70 sn2443=true := by
  decide +kernel

theorem n2444 : Phys.check 8 71 sn2444=true := by
  decide +kernel

theorem n2446 : Phys.check 8 70 sn2446=true := by
  decide +kernel

theorem n2447 : Phys.check 8 70 sn2447=true := by
  decide +kernel

theorem n2453 : Phys.check 8 69 sn2453=true := by
  decide +kernel

theorem n2454 : Phys.check 8 69 sn2454=true := by
  decide +kernel

theorem n2455 : Phys.check 8 70 sn2455=true := by
  decide +kernel

theorem n2456 : Phys.check 8 71 sn2456=true := by
  decide +kernel

theorem n2458 : Phys.check 8 71 sn2458=true := by
  decide +kernel

theorem n2459 : Phys.check 8 71 sn2459=true := by
  decide +kernel

theorem n2461 : Phys.check 8 72 sn2461=true := by
  decide +kernel

theorem n2462 : Phys.check 8 72 sn2462=true := by
  decide +kernel

theorem n2469 : Phys.check 8 67 sn2469=true := by
  decide +kernel

theorem n2471 : Phys.check 8 66 sn2471=true := by
  decide +kernel

theorem n2472 : Phys.check 8 66 sn2472=true := by
  decide +kernel

theorem n2473 : Phys.check 8 66 sn2473=true := by
  decide +kernel

theorem n2474 : Phys.check 8 66 sn2474=true := by
  decide +kernel

theorem n2475 : Phys.check 8 66 sn2475=true := by
  decide +kernel

theorem n2477 : Phys.check 8 67 sn2477=true := by
  decide +kernel

theorem n2478 : Phys.check 8 67 sn2478=true := by
  decide +kernel

theorem n2479 : Phys.check 8 69 sn2479=true := by
  decide +kernel

theorem n2481 : Phys.check 8 69 sn2481=true := by
  decide +kernel

theorem n2482 : Phys.check 8 69 sn2482=true := by
  decide +kernel

theorem n2484 : Phys.check 8 70 sn2484=true := by
  decide +kernel

theorem n2485 : Phys.check 8 70 sn2485=true := by
  decide +kernel

theorem n2488 : Phys.check 8 70 sn2488=true := by
  decide +kernel

theorem n2489 : Phys.check 8 70 sn2489=true := by
  decide +kernel

theorem n2490 : Phys.check 8 71 sn2490=true := by
  decide +kernel

theorem n2382 : Phys.check 8 69 sn2382=true := by
  have ks : children sn2382=[sn2383,sn2384] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2383,n2384]

theorem n2379 : Phys.check 8 70 sn2379=true := by
  have ks : children sn2379=[sn2380,sn2381,sn2382,sn2385,sn2386] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2380,n2381,n2382,n2385,n2386]

theorem n2377 : Phys.check 8 71 sn2377=true := by
  have ks : children sn2377=[sn2378,sn2379] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2378,n2379]

theorem n2390 : Phys.check 8 69 sn2390=true := by
  have ks : children sn2390=[sn2391,sn2392,sn2393,sn2394,sn2395] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2391,n2392,n2393,n2394,n2395]

theorem n2388 : Phys.check 8 70 sn2388=true := by
  have ks : children sn2388=[sn2389,sn2390] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2389,n2390]

theorem n2397 : Phys.check 8 69 sn2397=true := by
  have ks : children sn2397=[sn2398,sn2399,sn2400,sn2401,sn2402] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2398,n2399,n2400,n2401,n2402]

theorem n2396 : Phys.check 8 70 sn2396=true := by
  have ks : children sn2396=[sn2397,sn2403] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2397,n2403]

theorem n2405 : Phys.check 8 69 sn2405=true := by
  have ks : children sn2405=[sn2406,sn2407] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2406,n2407]

theorem n2404 : Phys.check 8 70 sn2404=true := by
  have ks : children sn2404=[sn2405,sn2408] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2405,n2408]

theorem n2411 : Phys.check 8 69 sn2411=true := by
  have ks : children sn2411=[sn2412,sn2413] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2412,n2413]

theorem n2410 : Phys.check 8 70 sn2410=true := by
  have ks : children sn2410=[sn2411,sn2414] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2411,n2414]

theorem n2387 : Phys.check 8 71 sn2387=true := by
  have ks : children sn2387=[sn2388,sn2396,sn2404,sn2409,sn2410] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2388,n2396,n2404,n2409,n2410]

theorem n2376 : Phys.check 8 72 sn2376=true := by
  have ks : children sn2376=[sn2377,sn2387] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2377,n2387]

theorem n2417 : Phys.check 8 70 sn2417=true := by
  have ks : children sn2417=[sn2418,sn2419] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2418,n2419]

theorem n2416 : Phys.check 8 71 sn2416=true := by
  have ks : children sn2416=[sn2417,sn2420] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2417,n2420]

theorem n2424 : Phys.check 8 70 sn2424=true := by
  have ks : children sn2424=[sn2425,sn2426] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2425,n2426]

theorem n2421 : Phys.check 8 71 sn2421=true := by
  have ks : children sn2421=[sn2422,sn2423,sn2424] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2422,n2423,n2424]

theorem n2415 : Phys.check 8 72 sn2415=true := by
  have ks : children sn2415=[sn2416,sn2421] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2416,n2421]

theorem n2375 : Phys.check 8 73 sn2375=true := by
  have ks : children sn2375=[sn2376,sn2415] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2376,n2415]

theorem n2432 : Phys.check 8 69 sn2432=true := by
  have ks : children sn2432=[sn2433,sn2434,sn2435,sn2436,sn2437] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2433,n2434,n2435,n2436,n2437]

theorem n2430 : Phys.check 8 70 sn2430=true := by
  have ks : children sn2430=[sn2431,sn2432] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2431,n2432]

theorem n2429 : Phys.check 8 71 sn2429=true := by
  have ks : children sn2429=[sn2430,sn2438] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2430,n2438]

theorem n2428 : Phys.check 8 72 sn2428=true := by
  have ks : children sn2428=[sn2429,sn2439] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2429,n2439]

theorem n2441 : Phys.check 8 71 sn2441=true := by
  have ks : children sn2441=[sn2442,sn2443] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2442,n2443]

theorem n2445 : Phys.check 8 71 sn2445=true := by
  have ks : children sn2445=[sn2446,sn2447] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2446,n2447]

theorem n2440 : Phys.check 8 72 sn2440=true := by
  have ks : children sn2440=[sn2441,sn2444,sn2445] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2441,n2444,n2445]

theorem n2427 : Phys.check 8 73 sn2427=true := by
  have ks : children sn2427=[sn2428,sn2440] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2428,n2440]

theorem n2374 : Phys.check 8 74 sn2374=true := by
  have ks : children sn2374=[sn2375,sn2427] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2375,n2427]

theorem n2452 : Phys.check 8 70 sn2452=true := by
  have ks : children sn2452=[sn2453,sn2454] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2453,n2454]

theorem n2451 : Phys.check 8 71 sn2451=true := by
  have ks : children sn2451=[sn2452,sn2455] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2452,n2455]

theorem n2450 : Phys.check 8 72 sn2450=true := by
  have ks : children sn2450=[sn2451,sn2456] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2451,n2456]

theorem n2457 : Phys.check 8 72 sn2457=true := by
  have ks : children sn2457=[sn2458,sn2459] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2458,n2459]

theorem n2449 : Phys.check 8 73 sn2449=true := by
  have ks : children sn2449=[sn2450,sn2457] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2450,n2457]

theorem n2460 : Phys.check 8 73 sn2460=true := by
  have ks : children sn2460=[sn2461,sn2462] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2461,n2462]

theorem n2470 : Phys.check 8 67 sn2470=true := by
  have ks : children sn2470=[sn2471,sn2472,sn2473,sn2474,sn2475] := rfl
  apply Phys.branchCertificate (f:=66) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2471,n2472,n2473,n2474,n2475]

theorem n2468 : Phys.check 8 68 sn2468=true := by
  have ks : children sn2468=[sn2469,sn2470] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2469,n2470]

theorem n2476 : Phys.check 8 68 sn2476=true := by
  have ks : children sn2476=[sn2477,sn2478] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2477,n2478]

theorem n2467 : Phys.check 8 69 sn2467=true := by
  have ks : children sn2467=[sn2468,sn2476] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2468,n2476]

theorem n2466 : Phys.check 8 70 sn2466=true := by
  have ks : children sn2466=[sn2467,sn2479] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2467,n2479]

theorem n2480 : Phys.check 8 70 sn2480=true := by
  have ks : children sn2480=[sn2481,sn2482] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2481,n2482]

theorem n2465 : Phys.check 8 71 sn2465=true := by
  have ks : children sn2465=[sn2466,sn2480] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2466,n2480]

theorem n2483 : Phys.check 8 71 sn2483=true := by
  have ks : children sn2483=[sn2484,sn2485] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2484,n2485]

theorem n2464 : Phys.check 8 72 sn2464=true := by
  have ks : children sn2464=[sn2465,sn2483] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2465,n2483]

theorem n2487 : Phys.check 8 71 sn2487=true := by
  have ks : children sn2487=[sn2488,sn2489] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2488,n2489]

theorem n2486 : Phys.check 8 72 sn2486=true := by
  have ks : children sn2486=[sn2487,sn2490] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2487,n2490]

theorem n2463 : Phys.check 8 73 sn2463=true := by
  have ks : children sn2463=[sn2464,sn2486] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2464,n2486]

theorem n2448 : Phys.check 8 74 sn2448=true := by
  have ks : children sn2448=[sn2449,sn2460,sn2463] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2449,n2460,n2463]

theorem n2373 : Phys.check 8 75 sn2373=true := by
  have ks : children sn2373=[sn2374,sn2448] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2374,n2448]

end RecamanExcursionBand.Cert8

theorem recaman_eight_height_band_certificate_group_16 :
    RecamanExcursionBand.Phys.check 8 75 (⟨2,4,4,1,[⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩ : RecamanExcursionBand.State) = true := by
  exact RecamanExcursionBand.Cert8.n2373
