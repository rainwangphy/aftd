import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_seven_height_band_certificate_group_03

Topic: combinatorics   Node: b3a26aa30c68

Provenance: helper lemma. OP-2872. Part of the width-seven certificate checked by the physical height-band transfer theorem.

The seven-height physical search accepts each displayed state with the stated remaining fuel. These states partition branches of the finite root check.
-/

namespace RecamanExcursionBand.Cert7
set_option Elab.async true
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn273 : State := ⟨0,2,1,4,[⟨0,3,1⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn274 : State := ⟨1,3,1,3,[⟨0,3,1⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn272 : State := ⟨0,2,1,3,[⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn277 : State := ⟨0,4,2,3,[⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn278 : State := ⟨1,5,2,2,[⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn276 : State := ⟨0,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn281 : State := ⟨0,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn282 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn283 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
def sn284 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,4⟩],4⟩
def sn285 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],4⟩
def sn280 : State := ⟨1,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn286 : State := ⟨3,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn279 : State := ⟨2,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn290 : State := ⟨0,6,5,3,[⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
def sn291 : State := ⟨1,7,5,2,[⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
def sn289 : State := ⟨0,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
def sn292 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
def sn293 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,4⟩,⟨0,1,2,1⟩],3⟩
def sn295 : State := ⟨1,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],3⟩
def sn296 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
def sn294 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],3⟩
def sn288 : State := ⟨1,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
def sn297 : State := ⟨3,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
def sn287 : State := ⟨2,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
def sn298 : State := ⟨2,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],3⟩
def sn275 : State := ⟨1,3,1,2,[⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn271 : State := ⟨0,2,1,2,[⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn302 : State := ⟨0,4,2,3,[⟨0,2,2⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn304 : State := ⟨0,6,3,2,[⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn305 : State := ⟨2,6,3,2,[⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn306 : State := ⟨2,6,3,2,[⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
def sn307 : State := ⟨2,6,3,2,[⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,2⟩],4⟩
def sn308 : State := ⟨2,6,3,2,[⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],4⟩
def sn309 : State := ⟨2,6,3,2,[⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,3⟩],4⟩
def sn303 : State := ⟨1,5,2,2,[⟨0,2,2⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn301 : State := ⟨0,4,2,2,[⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn311 : State := ⟨0,6,3,1,[⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn313 : State := ⟨1,7,5,1,[⟨2,1,(-9)⟩,⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn314 : State := ⟨3,7,5,1,[⟨2,1,(-9)⟩,⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn315 : State := ⟨3,7,5,1,[⟨2,1,(-9)⟩,⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn312 : State := ⟨2,6,3,1,[⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn316 : State := ⟨2,6,3,1,[⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,2⟩],3⟩
def sn317 : State := ⟨2,6,3,1,[⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,3⟩],3⟩
def sn310 : State := ⟨1,5,2,1,[⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn300 : State := ⟨0,4,2,1,[⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn320 : State := ⟨0,6,5,1,[⟨1,1,(-1)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn321 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn322 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],3⟩
def sn323 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,5⟩],3⟩
def sn319 : State := ⟨1,5,4,1,[⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn325 : State := ⟨2,6,7,1,[⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn326 : State := ⟨4,6,7,1,[⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn324 : State := ⟨3,5,4,1,[⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn318 : State := ⟨2,4,2,1,[⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn331 : State := ⟨0,6,5,3,[⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
def sn332 : State := ⟨1,7,5,2,[⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn330 : State := ⟨0,6,5,2,[⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn333 : State := ⟨1,7,5,1,[⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn329 : State := ⟨0,6,5,1,[⟨1,1,(-1)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn334 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn328 : State := ⟨1,5,4,1,[⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
def sn337 : State := ⟨1,7,9,1,[⟨2,1,(-5)⟩,⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn338 : State := ⟨3,7,9,1,[⟨2,1,(-5)⟩,⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn340 : State := ⟨2,8,12,1,[⟨3,1,(-12)⟩,⟨2,1,(-5)⟩,⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨1,0,1,3⟩,⟨0,0,1,1⟩],3⟩
def sn341 : State := ⟨4,8,12,1,[⟨3,1,(-12)⟩,⟨2,1,(-5)⟩,⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨1,0,1,3⟩,⟨0,0,1,1⟩],4⟩
def sn339 : State := ⟨3,7,9,1,[⟨2,1,(-5)⟩,⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨1,0,1,3⟩,⟨0,0,1,1⟩],3⟩
def sn336 : State := ⟨2,6,7,1,[⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn342 : State := ⟨4,6,7,1,[⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn335 : State := ⟨3,5,4,1,[⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn327 : State := ⟨2,4,2,1,[⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
def sn343 : State := ⟨2,4,2,1,[⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,2⟩],2⟩
def sn299 : State := ⟨1,3,1,1,[⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
def sn270 : State := ⟨0,2,1,1,[⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
def sn348 : State := ⟨0,4,2,3,[⟨0,2,2⟩,⟨0,1,2⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn349 : State := ⟨1,5,2,2,[⟨0,2,2⟩,⟨0,1,2⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn347 : State := ⟨0,4,2,2,[⟨0,1,2⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn351 : State := ⟨0,6,3,1,[⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn352 : State := ⟨2,6,3,1,[⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn353 : State := ⟨2,6,3,1,[⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
def sn354 : State := ⟨2,6,3,1,[⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,2⟩],3⟩
def sn355 : State := ⟨2,6,3,1,[⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,3⟩],3⟩
def sn350 : State := ⟨1,5,2,1,[⟨0,1,2⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn346 : State := ⟨0,4,2,1,[⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn358 : State := ⟨0,6,3,1,[⟨0,0,3⟩,⟨1,0,(-3)⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn359 : State := ⟨1,7,3,0,[⟨0,0,3⟩,⟨1,0,(-3)⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn357 : State := ⟨0,6,3,0,[⟨1,0,(-3)⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn361 : State := ⟨1,7,5,0,[⟨2,0,(-9)⟩,⟨1,0,(-3)⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn362 : State := ⟨3,7,5,0,[⟨2,0,(-9)⟩,⟨1,0,(-3)⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn363 : State := ⟨3,7,5,0,[⟨2,0,(-9)⟩,⟨1,0,(-3)⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn360 : State := ⟨2,6,3,0,[⟨1,0,(-3)⟩,⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn356 : State := ⟨1,5,2,0,[⟨0,0,2⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
def sn345 : State := ⟨0,4,2,0,[⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
def sn366 : State := ⟨0,6,5,0,[⟨1,0,(-1)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn367 : State := ⟨2,6,5,0,[⟨1,0,(-1)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn365 : State := ⟨1,5,4,0,[⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
def sn368 : State := ⟨3,5,4,0,[⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn374 : State := ⟨0,8,10,2,[⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn376 : State := ⟨0,10,11,1,[⟨1,1,1⟩,⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn377 : State := ⟨2,10,11,1,[⟨1,1,1⟩,⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
def sn378 : State := ⟨2,10,11,1,[⟨1,1,1⟩,⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
def sn379 : State := ⟨2,10,11,1,[⟨1,1,1⟩,⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,10⟩],4⟩
def sn380 : State := ⟨2,10,11,1,[⟨1,1,1⟩,⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,11⟩],4⟩
def sn375 : State := ⟨1,9,10,1,[⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn373 : State := ⟨0,8,10,1,[⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
def sn381 : State := ⟨1,9,10,0,[⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn372 : State := ⟨0,8,10,0,[⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn382 : State := ⟨2,8,10,0,[⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn371 : State := ⟨1,7,9,0,[⟨2,0,(-5)⟩,⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
def sn383 : State := ⟨3,7,9,0,[⟨2,0,(-5)⟩,⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn370 : State := ⟨2,6,7,0,[⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
def sn384 : State := ⟨4,6,7,0,[⟨3,0,(-11)⟩,⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
def sn369 : State := ⟨3,5,4,0,[⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
def sn364 : State := ⟨2,4,2,0,[⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
def sn344 : State := ⟨1,3,1,0,[⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],1⟩
def sn269 : State := ⟨0,2,1,0,[⟨1,0,(-1)⟩,⟨0,0,0⟩],[],1⟩

theorem n273 : Phys.check 7 50 sn273=true := by
  decide +kernel

theorem n274 : Phys.check 7 50 sn274=true := by
  decide +kernel

theorem n277 : Phys.check 7 49 sn277=true := by
  decide +kernel

theorem n278 : Phys.check 7 49 sn278=true := by
  decide +kernel

theorem n281 : Phys.check 7 48 sn281=true := by
  decide +kernel

theorem n282 : Phys.check 7 48 sn282=true := by
  decide +kernel

theorem n283 : Phys.check 7 48 sn283=true := by
  decide +kernel

theorem n284 : Phys.check 7 48 sn284=true := by
  decide +kernel

theorem n285 : Phys.check 7 48 sn285=true := by
  decide +kernel

theorem n286 : Phys.check 7 49 sn286=true := by
  decide +kernel

theorem n290 : Phys.check 7 47 sn290=true := by
  decide +kernel

theorem n291 : Phys.check 7 47 sn291=true := by
  decide +kernel

theorem n292 : Phys.check 7 48 sn292=true := by
  decide +kernel

theorem n293 : Phys.check 7 48 sn293=true := by
  decide +kernel

theorem n295 : Phys.check 7 47 sn295=true := by
  decide +kernel

theorem n296 : Phys.check 7 47 sn296=true := by
  decide +kernel

theorem n297 : Phys.check 7 49 sn297=true := by
  decide +kernel

theorem n298 : Phys.check 7 50 sn298=true := by
  decide +kernel

theorem n302 : Phys.check 7 49 sn302=true := by
  decide +kernel

theorem n304 : Phys.check 7 48 sn304=true := by
  decide +kernel

theorem n305 : Phys.check 7 48 sn305=true := by
  decide +kernel

theorem n306 : Phys.check 7 48 sn306=true := by
  decide +kernel

theorem n307 : Phys.check 7 48 sn307=true := by
  decide +kernel

theorem n308 : Phys.check 7 48 sn308=true := by
  decide +kernel

theorem n309 : Phys.check 7 48 sn309=true := by
  decide +kernel

theorem n311 : Phys.check 7 49 sn311=true := by
  decide +kernel

theorem n313 : Phys.check 7 48 sn313=true := by
  decide +kernel

theorem n314 : Phys.check 7 48 sn314=true := by
  decide +kernel

theorem n315 : Phys.check 7 48 sn315=true := by
  decide +kernel

theorem n316 : Phys.check 7 49 sn316=true := by
  decide +kernel

theorem n317 : Phys.check 7 49 sn317=true := by
  decide +kernel

theorem n320 : Phys.check 7 49 sn320=true := by
  decide +kernel

theorem n321 : Phys.check 7 49 sn321=true := by
  decide +kernel

theorem n322 : Phys.check 7 49 sn322=true := by
  decide +kernel

theorem n323 : Phys.check 7 49 sn323=true := by
  decide +kernel

theorem n325 : Phys.check 7 49 sn325=true := by
  decide +kernel

theorem n326 : Phys.check 7 49 sn326=true := by
  decide +kernel

theorem n331 : Phys.check 7 47 sn331=true := by
  decide +kernel

theorem n332 : Phys.check 7 47 sn332=true := by
  decide +kernel

theorem n333 : Phys.check 7 48 sn333=true := by
  decide +kernel

theorem n334 : Phys.check 7 49 sn334=true := by
  decide +kernel

theorem n337 : Phys.check 7 48 sn337=true := by
  decide +kernel

theorem n338 : Phys.check 7 48 sn338=true := by
  decide +kernel

theorem n340 : Phys.check 7 47 sn340=true := by
  decide +kernel

theorem n341 : Phys.check 7 47 sn341=true := by
  decide +kernel

theorem n342 : Phys.check 7 49 sn342=true := by
  decide +kernel

theorem n343 : Phys.check 7 51 sn343=true := by
  decide +kernel

theorem n348 : Phys.check 7 49 sn348=true := by
  decide +kernel

theorem n349 : Phys.check 7 49 sn349=true := by
  decide +kernel

theorem n351 : Phys.check 7 49 sn351=true := by
  decide +kernel

theorem n352 : Phys.check 7 49 sn352=true := by
  decide +kernel

theorem n353 : Phys.check 7 49 sn353=true := by
  decide +kernel

theorem n354 : Phys.check 7 49 sn354=true := by
  decide +kernel

theorem n355 : Phys.check 7 49 sn355=true := by
  decide +kernel

theorem n358 : Phys.check 7 49 sn358=true := by
  decide +kernel

theorem n359 : Phys.check 7 49 sn359=true := by
  decide +kernel

theorem n361 : Phys.check 7 49 sn361=true := by
  decide +kernel

theorem n362 : Phys.check 7 49 sn362=true := by
  decide +kernel

theorem n363 : Phys.check 7 49 sn363=true := by
  decide +kernel

theorem n366 : Phys.check 7 50 sn366=true := by
  decide +kernel

theorem n367 : Phys.check 7 50 sn367=true := by
  decide +kernel

theorem n368 : Phys.check 7 51 sn368=true := by
  decide +kernel

theorem n374 : Phys.check 7 46 sn374=true := by
  decide +kernel

theorem n376 : Phys.check 7 45 sn376=true := by
  decide +kernel

theorem n377 : Phys.check 7 45 sn377=true := by
  decide +kernel

theorem n378 : Phys.check 7 45 sn378=true := by
  decide +kernel

theorem n379 : Phys.check 7 45 sn379=true := by
  decide +kernel

theorem n380 : Phys.check 7 45 sn380=true := by
  decide +kernel

theorem n381 : Phys.check 7 47 sn381=true := by
  decide +kernel

theorem n382 : Phys.check 7 48 sn382=true := by
  decide +kernel

theorem n383 : Phys.check 7 49 sn383=true := by
  decide +kernel

theorem n384 : Phys.check 7 50 sn384=true := by
  decide +kernel

theorem n272 : Phys.check 7 51 sn272=true := by
  have ks : children sn272=[sn273,sn274] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n273,n274]

theorem n276 : Phys.check 7 50 sn276=true := by
  have ks : children sn276=[sn277,sn278] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n277,n278]

theorem n280 : Phys.check 7 49 sn280=true := by
  have ks : children sn280=[sn281,sn282,sn283,sn284,sn285] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n281,n282,n283,n284,n285]

theorem n279 : Phys.check 7 50 sn279=true := by
  have ks : children sn279=[sn280,sn286] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n280,n286]

theorem n289 : Phys.check 7 48 sn289=true := by
  have ks : children sn289=[sn290,sn291] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n290,n291]

theorem n294 : Phys.check 7 48 sn294=true := by
  have ks : children sn294=[sn295,sn296] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n295,n296]

theorem n288 : Phys.check 7 49 sn288=true := by
  have ks : children sn288=[sn289,sn292,sn293,sn294] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n289,n292,n293,n294]

theorem n287 : Phys.check 7 50 sn287=true := by
  have ks : children sn287=[sn288,sn297] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n288,n297]

theorem n275 : Phys.check 7 51 sn275=true := by
  have ks : children sn275=[sn276,sn279,sn287,sn298] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n276,n279,n287,n298]

theorem n271 : Phys.check 7 52 sn271=true := by
  have ks : children sn271=[sn272,sn275] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n272,n275]

theorem n303 : Phys.check 7 49 sn303=true := by
  have ks : children sn303=[sn304,sn305,sn306,sn307,sn308,sn309] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n304,n305,n306,n307,n308,n309]

theorem n301 : Phys.check 7 50 sn301=true := by
  have ks : children sn301=[sn302,sn303] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n302,n303]

theorem n312 : Phys.check 7 49 sn312=true := by
  have ks : children sn312=[sn313,sn314,sn315] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n313,n314,n315]

theorem n310 : Phys.check 7 50 sn310=true := by
  have ks : children sn310=[sn311,sn312,sn316,sn317] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n311,n312,n316,n317]

theorem n300 : Phys.check 7 51 sn300=true := by
  have ks : children sn300=[sn301,sn310] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n301,n310]

theorem n319 : Phys.check 7 50 sn319=true := by
  have ks : children sn319=[sn320,sn321,sn322,sn323] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n320,n321,n322,n323]

theorem n324 : Phys.check 7 50 sn324=true := by
  have ks : children sn324=[sn325,sn326] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n325,n326]

theorem n318 : Phys.check 7 51 sn318=true := by
  have ks : children sn318=[sn319,sn324] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n319,n324]

theorem n330 : Phys.check 7 48 sn330=true := by
  have ks : children sn330=[sn331,sn332] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n331,n332]

theorem n329 : Phys.check 7 49 sn329=true := by
  have ks : children sn329=[sn330,sn333] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n330,n333]

theorem n328 : Phys.check 7 50 sn328=true := by
  have ks : children sn328=[sn329,sn334] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n329,n334]

theorem n339 : Phys.check 7 48 sn339=true := by
  have ks : children sn339=[sn340,sn341] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n340,n341]

theorem n336 : Phys.check 7 49 sn336=true := by
  have ks : children sn336=[sn337,sn338,sn339] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n337,n338,n339]

theorem n335 : Phys.check 7 50 sn335=true := by
  have ks : children sn335=[sn336,sn342] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n336,n342]

theorem n327 : Phys.check 7 51 sn327=true := by
  have ks : children sn327=[sn328,sn335] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n328,n335]

theorem n299 : Phys.check 7 52 sn299=true := by
  have ks : children sn299=[sn300,sn318,sn327,sn343] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n300,n318,n327,n343]

theorem n270 : Phys.check 7 53 sn270=true := by
  have ks : children sn270=[sn271,sn299] := rfl
  apply Phys.branchCertificate (f:=52) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n271,n299]

theorem n347 : Phys.check 7 50 sn347=true := by
  have ks : children sn347=[sn348,sn349] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n348,n349]

theorem n350 : Phys.check 7 50 sn350=true := by
  have ks : children sn350=[sn351,sn352,sn353,sn354,sn355] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n351,n352,n353,n354,n355]

theorem n346 : Phys.check 7 51 sn346=true := by
  have ks : children sn346=[sn347,sn350] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n347,n350]

theorem n357 : Phys.check 7 50 sn357=true := by
  have ks : children sn357=[sn358,sn359] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n358,n359]

theorem n360 : Phys.check 7 50 sn360=true := by
  have ks : children sn360=[sn361,sn362,sn363] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n361,n362,n363]

theorem n356 : Phys.check 7 51 sn356=true := by
  have ks : children sn356=[sn357,sn360] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n357,n360]

theorem n345 : Phys.check 7 52 sn345=true := by
  have ks : children sn345=[sn346,sn356] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n346,n356]

theorem n365 : Phys.check 7 51 sn365=true := by
  have ks : children sn365=[sn366,sn367] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n366,n367]

theorem n375 : Phys.check 7 46 sn375=true := by
  have ks : children sn375=[sn376,sn377,sn378,sn379,sn380] := rfl
  apply Phys.branchCertificate (f:=45) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n376,n377,n378,n379,n380]

theorem n373 : Phys.check 7 47 sn373=true := by
  have ks : children sn373=[sn374,sn375] := rfl
  apply Phys.branchCertificate (f:=46) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n374,n375]

theorem n372 : Phys.check 7 48 sn372=true := by
  have ks : children sn372=[sn373,sn381] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n373,n381]

theorem n371 : Phys.check 7 49 sn371=true := by
  have ks : children sn371=[sn372,sn382] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n372,n382]

theorem n370 : Phys.check 7 50 sn370=true := by
  have ks : children sn370=[sn371,sn383] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n371,n383]

theorem n369 : Phys.check 7 51 sn369=true := by
  have ks : children sn369=[sn370,sn384] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n370,n384]

theorem n364 : Phys.check 7 52 sn364=true := by
  have ks : children sn364=[sn365,sn368,sn369] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n365,n368,n369]

theorem n344 : Phys.check 7 53 sn344=true := by
  have ks : children sn344=[sn345,sn364] := rfl
  apply Phys.branchCertificate (f:=52) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n345,n364]

theorem n269 : Phys.check 7 54 sn269=true := by
  have ks : children sn269=[sn270,sn344] := rfl
  apply Phys.branchCertificate (f:=53) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n270,n344]

end RecamanExcursionBand.Cert7

theorem recaman_seven_height_band_certificate_group_03 :
    RecamanExcursionBand.Phys.check 7 54 (⟨0,2,1,0,[⟨1,0,(-1)⟩,⟨0,0,0⟩],[],1⟩ : RecamanExcursionBand.State) = true := by
  exact RecamanExcursionBand.Cert7.n269
