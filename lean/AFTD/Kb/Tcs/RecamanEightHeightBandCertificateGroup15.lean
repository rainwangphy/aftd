import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_eight_height_band_certificate_group_15

Topic: combinatorics   Node: 427da2b293f4

Provenance: helper lemma. OP-2872. Finite root verification for the eight-height band; experiment 56733. Exact initial transitions: floor excursion, ordinary rise, credited rise, descent, descent, ordinary rise.

In the eight-height first-crossing tree, all continuations of the displayed states are safe with the displayed remaining fuel. Each state records the current height, time, area, excursion epoch, visits, recorded losses and budget used.
-/

namespace RecamanExcursionBand.Cert8
set_option Elab.async true
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn2279 : State := ⟨0,6,5,4,[⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2281 : State := ⟨0,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2282 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2285 : State := ⟨0,10,9,3,[⟨1,3,(-1)⟩,⟨2,3,(-10)⟩,⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,0,1,1⟩],6⟩
def sn2286 : State := ⟨2,10,9,3,[⟨1,3,(-1)⟩,⟨2,3,(-10)⟩,⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,0,1,1⟩],6⟩
def sn2287 : State := ⟨2,10,9,3,[⟨1,3,(-1)⟩,⟨2,3,(-10)⟩,⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,4⟩,⟨0,2,3,1⟩,⟨0,0,1,1⟩],5⟩
def sn2288 : State := ⟨2,10,9,3,[⟨1,3,(-1)⟩,⟨2,3,(-10)⟩,⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩,⟨0,0,1,1⟩],5⟩
def sn2289 : State := ⟨2,10,9,3,[⟨1,3,(-1)⟩,⟨2,3,(-10)⟩,⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,9⟩,⟨0,2,3,1⟩,⟨0,0,1,1⟩],5⟩
def sn2290 : State := ⟨2,10,9,3,[⟨1,3,(-1)⟩,⟨2,3,(-10)⟩,⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,9⟩,⟨0,2,3,1⟩,⟨0,0,1,1⟩],5⟩
def sn2284 : State := ⟨1,9,8,3,[⟨2,3,(-10)⟩,⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,0,1,1⟩],5⟩
def sn2291 : State := ⟨3,9,8,3,[⟨2,3,(-10)⟩,⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,0,1,1⟩],6⟩
def sn2283 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,0,1,1⟩],5⟩
def sn2292 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩,⟨0,0,1,1⟩],5⟩
def sn2293 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,6⟩,⟨0,0,1,1⟩],5⟩
def sn2294 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,6⟩,⟨0,0,1,1⟩],5⟩
def sn2280 : State := ⟨1,7,5,3,[⟨0,3,5⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2278 : State := ⟨0,6,5,3,[⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2297 : State := ⟨0,8,6,3,[⟨0,2,6⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2299 : State := ⟨0,10,7,2,[⟨1,2,(-3)⟩,⟨0,2,6⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2300 : State := ⟨2,10,7,2,[⟨1,2,(-3)⟩,⟨0,2,6⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2301 : State := ⟨2,10,7,2,[⟨1,2,(-3)⟩,⟨0,2,6⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,2⟩,⟨0,0,1,1⟩],5⟩
def sn2302 : State := ⟨2,10,7,2,[⟨1,2,(-3)⟩,⟨0,2,6⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,3⟩,⟨0,0,1,1⟩],5⟩
def sn2303 : State := ⟨2,10,7,2,[⟨1,2,(-3)⟩,⟨0,2,6⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,7⟩,⟨0,0,1,1⟩],5⟩
def sn2304 : State := ⟨2,10,7,2,[⟨1,2,(-3)⟩,⟨0,2,6⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,7⟩,⟨0,0,1,1⟩],5⟩
def sn2298 : State := ⟨1,9,6,2,[⟨0,2,6⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2296 : State := ⟨0,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2307 : State := ⟨0,10,9,2,[⟨1,2,(-1)⟩,⟨2,2,(-10)⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2308 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨2,2,(-10)⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2309 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨2,2,(-10)⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩,⟨0,0,1,1⟩],5⟩
def sn2310 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨2,2,(-10)⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,5⟩,⟨0,0,1,1⟩],5⟩
def sn2311 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨2,2,(-10)⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,9⟩,⟨0,0,1,1⟩],5⟩
def sn2312 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨2,2,(-10)⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,9⟩,⟨0,0,1,1⟩],5⟩
def sn2306 : State := ⟨1,9,8,2,[⟨2,2,(-10)⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2313 : State := ⟨3,9,8,2,[⟨2,2,(-10)⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2305 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2315 : State := ⟨1,9,8,2,[⟨2,2,(-10)⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],4⟩
def sn2316 : State := ⟨3,9,8,2,[⟨2,2,(-10)⟩,⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],5⟩
def sn2314 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],4⟩
def sn2317 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,2⟩,⟨0,0,1,1⟩],4⟩
def sn2318 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,6⟩,⟨0,0,1,1⟩],4⟩
def sn2319 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,6⟩,⟨0,0,1,1⟩],4⟩
def sn2295 : State := ⟨1,7,5,2,[⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2277 : State := ⟨0,6,5,2,[⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2323 : State := ⟨0,8,6,3,[⟨0,2,6⟩,⟨0,1,6⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2324 : State := ⟨1,9,6,2,[⟨0,2,6⟩,⟨0,1,6⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2322 : State := ⟨0,8,6,2,[⟨0,1,6⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2325 : State := ⟨1,9,6,1,[⟨0,1,6⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2321 : State := ⟨0,8,6,1,[⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2327 : State := ⟨1,9,8,1,[⟨2,1,(-10)⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2328 : State := ⟨3,9,8,1,[⟨2,1,(-10)⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2330 : State := ⟨2,10,11,1,[⟨3,1,(-19)⟩,⟨2,1,(-10)⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2331 : State := ⟨4,10,11,1,[⟨3,1,(-19)⟩,⟨2,1,(-10)⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2329 : State := ⟨3,9,8,1,[⟨2,1,(-10)⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2326 : State := ⟨2,8,6,1,[⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2320 : State := ⟨1,7,5,1,[⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2276 : State := ⟨0,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2336 : State := ⟨0,8,8,3,[⟨0,2,8⟩,⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2337 : State := ⟨1,9,8,2,[⟨0,2,8⟩,⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2335 : State := ⟨0,8,8,2,[⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2338 : State := ⟨1,9,8,1,[⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2334 : State := ⟨0,8,8,1,[⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2339 : State := ⟨2,8,8,1,[⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2333 : State := ⟨1,7,7,1,[⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2341 : State := ⟨2,8,10,1,[⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2342 : State := ⟨4,8,10,1,[⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2340 : State := ⟨3,7,7,1,[⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2348 : State := ⟨0,10,13,3,[⟨0,2,13⟩,⟨0,1,13⟩,⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2350 : State := ⟨0,12,14,2,[⟨1,2,2⟩,⟨0,2,13⟩,⟨0,1,13⟩,⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2351 : State := ⟨2,12,14,2,[⟨1,2,2⟩,⟨0,2,13⟩,⟨0,1,13⟩,⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
def sn2352 : State := ⟨2,12,14,2,[⟨1,2,2⟩,⟨0,2,13⟩,⟨0,1,13⟩,⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],5⟩
def sn2353 : State := ⟨2,12,14,2,[⟨1,2,2⟩,⟨0,2,13⟩,⟨0,1,13⟩,⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,10⟩,⟨0,0,1,1⟩],5⟩
def sn2354 : State := ⟨2,12,14,2,[⟨1,2,2⟩,⟨0,2,13⟩,⟨0,1,13⟩,⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,14⟩,⟨0,0,1,1⟩],5⟩
def sn2355 : State := ⟨2,12,14,2,[⟨1,2,2⟩,⟨0,2,13⟩,⟨0,1,13⟩,⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,14⟩,⟨0,0,1,1⟩],5⟩
def sn2349 : State := ⟨1,11,13,2,[⟨0,2,13⟩,⟨0,1,13⟩,⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2347 : State := ⟨0,10,13,2,[⟨0,1,13⟩,⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2356 : State := ⟨1,11,13,1,[⟨0,1,13⟩,⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2346 : State := ⟨0,10,13,1,[⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2358 : State := ⟨1,11,15,1,[⟨2,1,(-7)⟩,⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2359 : State := ⟨3,11,15,1,[⟨2,1,(-7)⟩,⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2357 : State := ⟨2,10,13,1,[⟨1,1,3⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2345 : State := ⟨1,9,12,1,[⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2361 : State := ⟨2,10,15,1,[⟨3,1,(-15)⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2362 : State := ⟨4,10,15,1,[⟨3,1,(-15)⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2360 : State := ⟨3,9,12,1,[⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2344 : State := ⟨2,8,10,1,[⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2365 : State := ⟨2,10,17,1,[⟨3,1,(-13)⟩,⟨4,1,(-22)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2366 : State := ⟨4,10,17,1,[⟨3,1,(-13)⟩,⟨4,1,(-22)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2369 : State := ⟨2,12,24,1,[⟨3,1,(-12)⟩,⟨4,1,(-23)⟩,⟨3,1,(-13)⟩,⟨4,1,(-22)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2370 : State := ⟨4,12,24,1,[⟨3,1,(-12)⟩,⟨4,1,(-23)⟩,⟨3,1,(-13)⟩,⟨4,1,(-22)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2368 : State := ⟨3,11,21,1,[⟨4,1,(-23)⟩,⟨3,1,(-13)⟩,⟨4,1,(-22)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2371 : State := ⟨5,11,21,1,[⟨4,1,(-23)⟩,⟨3,1,(-13)⟩,⟨4,1,(-22)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2367 : State := ⟨4,10,17,1,[⟨3,1,(-13)⟩,⟨4,1,(-22)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2364 : State := ⟨3,9,14,1,[⟨4,1,(-22)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2372 : State := ⟨5,9,14,1,[⟨4,1,(-22)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn2363 : State := ⟨4,8,10,1,[⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn2343 : State := ⟨3,7,7,1,[⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2332 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn2275 : State := ⟨1,5,4,1,[⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩

theorem n2279 : Phys.check 8 70 sn2279=true := by
  decide +kernel

theorem n2281 : Phys.check 8 69 sn2281=true := by
  decide +kernel

theorem n2282 : Phys.check 8 69 sn2282=true := by
  decide +kernel

theorem n2285 : Phys.check 8 67 sn2285=true := by
  decide +kernel

theorem n2286 : Phys.check 8 67 sn2286=true := by
  decide +kernel

theorem n2287 : Phys.check 8 67 sn2287=true := by
  decide +kernel

theorem n2288 : Phys.check 8 67 sn2288=true := by
  decide +kernel

theorem n2289 : Phys.check 8 67 sn2289=true := by
  decide +kernel

theorem n2290 : Phys.check 8 67 sn2290=true := by
  decide +kernel

theorem n2291 : Phys.check 8 68 sn2291=true := by
  decide +kernel

theorem n2292 : Phys.check 8 69 sn2292=true := by
  decide +kernel

theorem n2293 : Phys.check 8 69 sn2293=true := by
  decide +kernel

theorem n2294 : Phys.check 8 69 sn2294=true := by
  decide +kernel

theorem n2297 : Phys.check 8 69 sn2297=true := by
  decide +kernel

theorem n2299 : Phys.check 8 68 sn2299=true := by
  decide +kernel

theorem n2300 : Phys.check 8 68 sn2300=true := by
  decide +kernel

theorem n2301 : Phys.check 8 68 sn2301=true := by
  decide +kernel

theorem n2302 : Phys.check 8 68 sn2302=true := by
  decide +kernel

theorem n2303 : Phys.check 8 68 sn2303=true := by
  decide +kernel

theorem n2304 : Phys.check 8 68 sn2304=true := by
  decide +kernel

theorem n2307 : Phys.check 8 68 sn2307=true := by
  decide +kernel

theorem n2308 : Phys.check 8 68 sn2308=true := by
  decide +kernel

theorem n2309 : Phys.check 8 68 sn2309=true := by
  decide +kernel

theorem n2310 : Phys.check 8 68 sn2310=true := by
  decide +kernel

theorem n2311 : Phys.check 8 68 sn2311=true := by
  decide +kernel

theorem n2312 : Phys.check 8 68 sn2312=true := by
  decide +kernel

theorem n2313 : Phys.check 8 69 sn2313=true := by
  decide +kernel

theorem n2315 : Phys.check 8 69 sn2315=true := by
  decide +kernel

theorem n2316 : Phys.check 8 69 sn2316=true := by
  decide +kernel

theorem n2317 : Phys.check 8 70 sn2317=true := by
  decide +kernel

theorem n2318 : Phys.check 8 70 sn2318=true := by
  decide +kernel

theorem n2319 : Phys.check 8 70 sn2319=true := by
  decide +kernel

theorem n2323 : Phys.check 8 69 sn2323=true := by
  decide +kernel

theorem n2324 : Phys.check 8 69 sn2324=true := by
  decide +kernel

theorem n2325 : Phys.check 8 70 sn2325=true := by
  decide +kernel

theorem n2327 : Phys.check 8 70 sn2327=true := by
  decide +kernel

theorem n2328 : Phys.check 8 70 sn2328=true := by
  decide +kernel

theorem n2330 : Phys.check 8 69 sn2330=true := by
  decide +kernel

theorem n2331 : Phys.check 8 69 sn2331=true := by
  decide +kernel

theorem n2336 : Phys.check 8 69 sn2336=true := by
  decide +kernel

theorem n2337 : Phys.check 8 69 sn2337=true := by
  decide +kernel

theorem n2338 : Phys.check 8 70 sn2338=true := by
  decide +kernel

theorem n2339 : Phys.check 8 71 sn2339=true := by
  decide +kernel

theorem n2341 : Phys.check 8 71 sn2341=true := by
  decide +kernel

theorem n2342 : Phys.check 8 71 sn2342=true := by
  decide +kernel

theorem n2348 : Phys.check 8 67 sn2348=true := by
  decide +kernel

theorem n2350 : Phys.check 8 66 sn2350=true := by
  decide +kernel

theorem n2351 : Phys.check 8 66 sn2351=true := by
  decide +kernel

theorem n2352 : Phys.check 8 66 sn2352=true := by
  decide +kernel

theorem n2353 : Phys.check 8 66 sn2353=true := by
  decide +kernel

theorem n2354 : Phys.check 8 66 sn2354=true := by
  decide +kernel

theorem n2355 : Phys.check 8 66 sn2355=true := by
  decide +kernel

theorem n2356 : Phys.check 8 68 sn2356=true := by
  decide +kernel

theorem n2358 : Phys.check 8 68 sn2358=true := by
  decide +kernel

theorem n2359 : Phys.check 8 68 sn2359=true := by
  decide +kernel

theorem n2361 : Phys.check 8 69 sn2361=true := by
  decide +kernel

theorem n2362 : Phys.check 8 69 sn2362=true := by
  decide +kernel

theorem n2365 : Phys.check 8 69 sn2365=true := by
  decide +kernel

theorem n2366 : Phys.check 8 69 sn2366=true := by
  decide +kernel

theorem n2369 : Phys.check 8 67 sn2369=true := by
  decide +kernel

theorem n2370 : Phys.check 8 67 sn2370=true := by
  decide +kernel

theorem n2371 : Phys.check 8 68 sn2371=true := by
  decide +kernel

theorem n2372 : Phys.check 8 70 sn2372=true := by
  decide +kernel

theorem n2284 : Phys.check 8 68 sn2284=true := by
  have ks : children sn2284=[sn2285,sn2286,sn2287,sn2288,sn2289,sn2290] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2285,n2286,n2287,n2288,n2289,n2290]

theorem n2283 : Phys.check 8 69 sn2283=true := by
  have ks : children sn2283=[sn2284,sn2291] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2284,n2291]

theorem n2280 : Phys.check 8 70 sn2280=true := by
  have ks : children sn2280=[sn2281,sn2282,sn2283,sn2292,sn2293,sn2294] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2281,n2282,n2283,n2292,n2293,n2294]

theorem n2278 : Phys.check 8 71 sn2278=true := by
  have ks : children sn2278=[sn2279,sn2280] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2279,n2280]

theorem n2298 : Phys.check 8 69 sn2298=true := by
  have ks : children sn2298=[sn2299,sn2300,sn2301,sn2302,sn2303,sn2304] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2299,n2300,n2301,n2302,n2303,n2304]

theorem n2296 : Phys.check 8 70 sn2296=true := by
  have ks : children sn2296=[sn2297,sn2298] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2297,n2298]

theorem n2306 : Phys.check 8 69 sn2306=true := by
  have ks : children sn2306=[sn2307,sn2308,sn2309,sn2310,sn2311,sn2312] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2307,n2308,n2309,n2310,n2311,n2312]

theorem n2305 : Phys.check 8 70 sn2305=true := by
  have ks : children sn2305=[sn2306,sn2313] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2306,n2313]

theorem n2314 : Phys.check 8 70 sn2314=true := by
  have ks : children sn2314=[sn2315,sn2316] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2315,n2316]

theorem n2295 : Phys.check 8 71 sn2295=true := by
  have ks : children sn2295=[sn2296,sn2305,sn2314,sn2317,sn2318,sn2319] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2296,n2305,n2314,n2317,n2318,n2319]

theorem n2277 : Phys.check 8 72 sn2277=true := by
  have ks : children sn2277=[sn2278,sn2295] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2278,n2295]

theorem n2322 : Phys.check 8 70 sn2322=true := by
  have ks : children sn2322=[sn2323,sn2324] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2323,n2324]

theorem n2321 : Phys.check 8 71 sn2321=true := by
  have ks : children sn2321=[sn2322,sn2325] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2322,n2325]

theorem n2329 : Phys.check 8 70 sn2329=true := by
  have ks : children sn2329=[sn2330,sn2331] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2330,n2331]

theorem n2326 : Phys.check 8 71 sn2326=true := by
  have ks : children sn2326=[sn2327,sn2328,sn2329,sn2329] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2327,n2328,n2329]

theorem n2320 : Phys.check 8 72 sn2320=true := by
  have ks : children sn2320=[sn2321,sn2326] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2321,n2326]

theorem n2276 : Phys.check 8 73 sn2276=true := by
  have ks : children sn2276=[sn2277,sn2320] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2277,n2320]

theorem n2335 : Phys.check 8 70 sn2335=true := by
  have ks : children sn2335=[sn2336,sn2337] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2336,n2337]

theorem n2334 : Phys.check 8 71 sn2334=true := by
  have ks : children sn2334=[sn2335,sn2338] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2335,n2338]

theorem n2333 : Phys.check 8 72 sn2333=true := by
  have ks : children sn2333=[sn2334,sn2339] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2334,n2339]

theorem n2340 : Phys.check 8 72 sn2340=true := by
  have ks : children sn2340=[sn2341,sn2342] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2341,n2342]

theorem n2349 : Phys.check 8 67 sn2349=true := by
  have ks : children sn2349=[sn2350,sn2351,sn2352,sn2353,sn2354,sn2355] := rfl
  apply Phys.branchCertificate (f:=66) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2350,n2351,n2352,n2353,n2354,n2355]

theorem n2347 : Phys.check 8 68 sn2347=true := by
  have ks : children sn2347=[sn2348,sn2349] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2348,n2349]

theorem n2346 : Phys.check 8 69 sn2346=true := by
  have ks : children sn2346=[sn2347,sn2356] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2347,n2356]

theorem n2357 : Phys.check 8 69 sn2357=true := by
  have ks : children sn2357=[sn2358,sn2359] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2358,n2359]

theorem n2345 : Phys.check 8 70 sn2345=true := by
  have ks : children sn2345=[sn2346,sn2357] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2346,n2357]

theorem n2360 : Phys.check 8 70 sn2360=true := by
  have ks : children sn2360=[sn2361,sn2362] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2361,n2362]

theorem n2344 : Phys.check 8 71 sn2344=true := by
  have ks : children sn2344=[sn2345,sn2360] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2345,n2360]

theorem n2368 : Phys.check 8 68 sn2368=true := by
  have ks : children sn2368=[sn2369,sn2370] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2369,n2370]

theorem n2367 : Phys.check 8 69 sn2367=true := by
  have ks : children sn2367=[sn2368,sn2371] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2368,n2371]

theorem n2364 : Phys.check 8 70 sn2364=true := by
  have ks : children sn2364=[sn2365,sn2366,sn2367] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2365,n2366,n2367]

theorem n2363 : Phys.check 8 71 sn2363=true := by
  have ks : children sn2363=[sn2364,sn2372] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2364,n2372]

theorem n2343 : Phys.check 8 72 sn2343=true := by
  have ks : children sn2343=[sn2344,sn2363] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2344,n2363]

theorem n2332 : Phys.check 8 73 sn2332=true := by
  have ks : children sn2332=[sn2333,sn2340,sn2343] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2333,n2340,n2343]

theorem n2275 : Phys.check 8 74 sn2275=true := by
  have ks : children sn2275=[sn2276,sn2332] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2276,n2332]

end RecamanExcursionBand.Cert8

theorem recaman_eight_height_band_certificate_group_15 :
    RecamanExcursionBand.Phys.check 8 74 (⟨1,5,4,1,[⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩ : RecamanExcursionBand.State) = true := by
  exact RecamanExcursionBand.Cert8.n2275
