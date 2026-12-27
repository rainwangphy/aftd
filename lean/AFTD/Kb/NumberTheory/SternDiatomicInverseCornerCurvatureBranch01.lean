import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerThirdResponses
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerResponseParities
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerLowerTestsZero
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerPeriodicCoefficients
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFirstRow
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# stern_diatomic_inverse_corner_curvature_branch_01

Topic: elementary_number_theory   Node: 5f4619b9e417

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Second differences of the normalized shift-four Hankel determinant on quadrupling.

For a frame at DiatomicBatch.order m a with a≥4, a Raised lift t and a Tower v, suppose the boundary flag is false and the main pair of periodic rows has a representation whose first coefficient is 1 modulo two. Then the integer pairing sum totalC v is zero modulo 512.
-/

namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Raised
open Jet
variable {d : Frame n}
set_option linter.unusedVariables false
lemma checkedC01
    (t : Raised d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (v : Tower t)
    (Mv0 : Gentle v.xxx)
    (Mv1 : Gentle v.xxy)
    (Mv2 : Gentle v.xyx)
    (Mv3 : Gentle v.xyy)
    (Mv4 : Gentle v.yxx)
    (Mv5 : Gentle v.yxy)
    (Mv6 : Gentle v.yyx)
    (Mv7 : Gentle v.yyy)
    (ha : d.α=false)
    (hi : (2:ℤ) ∣ i-1) (hj : (2:ℤ) ∣ j-0)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (512:ℤ) ∣ totalC v+32*(t.zeroRow (pointX v)-1*t.f0 (pointX v)-0*t.f1 (pointX v) + (t.oneRow (pointY v)-1*t.f1 (pointY v)+0*(t.f0 (pointY v)+t.f1 (pointY v)))) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (-2) 128 (d.d3) (by decide))
     (liftEq (-1) 128 (d.d4) (by decide))
    ) (dvd_add (nullEq (-192) (krZero d 1 (by decide) (by decide)))
     (dvd_add (nullEq (96) (d.fx 1 (by decide) (by decide)))
     (nullEq (-32) (d.fy 1 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (nullEq (224) (krZero d 2 (by decide) (by decide)))
     (nullEq (-160) (d.fy 2 (by decide) (by decide)))
    ) (dvd_add (nullEq (-64) (krZero d 3 (by decide) (by decide)))
     (dvd_add (liftEq (88) 2 (t.ux (d.f 1)) (by decide))
     (liftEq (16) 2 (t.vy (d.f 1)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-24) 2 (t.a1 (d.f 1)) (by decide))
     (liftEq (60) 2 (t.a2 (d.f 1)) (by decide))
    ) (dvd_add (liftEq (56) 2 (t.b1 (d.f 1)) (by decide))
     (dvd_add (liftEq (48) 2 (t.b2 (d.f 1)) (by decide))
     (liftEq (-44) 4 (v.rxxx (d.f 1)) (by decide))
    ))) (dvd_add (dvd_add (liftEq (36) 4 (v.rxxy (d.f 1)) (by decide))
     (liftEq (-12) 4 (v.rxyy (d.f 1)) (by decide))
    ) (dvd_add (liftEq (60) 4 (v.ryxx (d.f 1)) (by decide))
     (dvd_add (liftEq (4) 4 (v.ryxy (d.f 1)) (by decide))
     (liftEq (-24) 4 (v.ryyx (d.f 1)) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (60) 4 (v.ryyy (d.f 1)) (by decide))
     (liftEq (-80) 2 (t.ux (d.f 2)) (by decide))
    ) (dvd_add (liftEq (8) 2 (t.vy (d.f 2)) (by decide))
     (dvd_add (liftEq (44) 2 (t.a1 (d.f 2)) (by decide))
     (liftEq (56) 2 (t.a2 (d.f 2)) (by decide))
    ))) (dvd_add (dvd_add (liftEq (44) 2 (t.b1 (d.f 2)) (by decide))
     (liftEq (8) 4 (v.rxxx (d.f 2)) (by decide))
    ) (dvd_add (liftEq (-60) 4 (v.rxxy (d.f 2)) (by decide))
     (dvd_add (liftEq (20) 4 (v.rxyx (d.f 2)) (by decide))
     (liftEq (56) 4 (v.rxyy (d.f 2)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (24) 4 (v.ryxx (d.f 2)) (by decide))
     (liftEq (48) 4 (v.ryxy (d.f 2)) (by decide))
    ) (dvd_add (liftEq (-40) 4 (v.ryyx (d.f 2)) (by decide))
     (dvd_add (liftEq (40) 4 (v.ryyy (d.f 2)) (by decide))
     (nullEq (80) (d.ex (d.f 3)))
    ))) (dvd_add (dvd_add (nullEq (-64) (d.ey (d.f 3)))
     (liftEq (8) 2 (t.ux (d.f 3)) (by decide))
    ) (dvd_add (liftEq (-72) 2 (t.vy (d.f 3)) (by decide))
     (dvd_add (liftEq (20) 2 (t.b1 (d.f 3)) (by decide))
     (liftEq (-32) 2 (t.b2 (d.f 3)) (by decide))
    )))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (12) 4 (v.rxxx (d.f 3)) (by decide))
     (liftEq (-12) 4 (v.rxxy (d.f 3)) (by decide))
    ) (dvd_add (liftEq (24) 4 (v.rxyx (d.f 3)) (by decide))
     (dvd_add (liftEq (-52) 4 (v.rxyy (d.f 3)) (by decide))
     (liftEq (-12) 4 (v.ryxx (d.f 3)) (by decide))
    ))) (dvd_add (dvd_add (liftEq (44) 4 (v.ryxy (d.f 3)) (by decide))
     (liftEq (8) 4 (v.ryyx (d.f 3)) (by decide))
    ) (dvd_add (liftEq (-60) 4 (v.ryyy (d.f 3)) (by decide))
     (dvd_add (nullEq (160) (d.ex t.w))
     (nullEq (96) (d.ey t.w))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-80) 2 (t.ux t.w) (by decide))
     (liftEq (-96) 2 (t.vy t.w) (by decide))
    ) (dvd_add (nullEq (-160) ((adjacent t.adj t.w).1))
     (dvd_add (liftEq (56) 2 (t.a1 t.w) (by decide))
     (liftEq (8) 2 (t.a2 t.w) (by decide))
    ))) (dvd_add (dvd_add (liftEq (32) 2 (t.b2 t.w) (by decide))
     (liftEq (48) 4 (v.rxxx t.w) (by decide))
    ) (dvd_add (liftEq (-24) 4 (v.rxxy t.w) (by decide))
     (dvd_add (liftEq (8) 4 (v.rxyx t.w) (by decide))
     (liftEq (-48) 4 (v.rxyy t.w) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (-16) 4 (v.ryxx t.w) (by decide))
     (liftEq (-64) 4 (v.ryxy t.w) (by decide))
    ) (dvd_add (liftEq (-16) 4 (v.ryyx t.w) (by decide))
     (dvd_add (liftEq (48) 4 (v.ryyy t.w) (by decide))
     (liftEq (-16) 2 (t.ux t.p) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-80) 2 (t.vy t.p) (by decide))
     (nullEq (32) ((adjacent t.adj t.p).1))
    ) (dvd_add (nullEq (-32) ((adjacent t.adj t.p).2))
     (dvd_add (liftEq (-40) 2 (t.a1 t.p) (by decide))
     (liftEq (48) 2 (t.a2 t.p) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-16) 2 (t.b1 t.p) (by decide))
     (liftEq (-8) 4 (v.rxxx t.p) (by decide))
    ) (dvd_add (liftEq (-32) 4 (v.rxxy t.p) (by decide))
     (dvd_add (liftEq (56) 4 (v.rxyx t.p) (by decide))
     (liftEq (-40) 4 (v.rxyy t.p) (by decide))
    ))) (dvd_add (dvd_add (liftEq (8) 4 (v.ryxx t.p) (by decide))
     (liftEq (-56) 4 (v.ryxy t.p) (by decide))
    ) (dvd_add (liftEq (-32) 4 (v.ryyx t.p) (by decide))
     (dvd_add (liftEq (8) 4 (v.ryyy t.p) (by decide))
     (nullEq (-128) (d.ex t.q))
    ))))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (nullEq (-224) (d.ey t.q))
     (liftEq (-64) 2 (t.ux t.q) (by decide))
    ) (dvd_add (liftEq (16) 2 (t.vy t.q) (by decide))
     (dvd_add (nullEq (160) ((adjacent t.adj t.q).1))
     (nullEq (96) ((adjacent t.adj t.q).2))
    ))) (dvd_add (dvd_add (liftEq (-56) 2 (t.a1 t.q) (by decide))
     (liftEq (56) 2 (t.a2 t.q) (by decide))
    ) (dvd_add (liftEq (40) 2 (t.b1 t.q) (by decide))
     (dvd_add (liftEq (-32) 2 (t.b2 t.q) (by decide))
     (liftEq (40) 4 (v.rxxx t.q) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-64) 4 (v.rxxy t.q) (by decide))
     (liftEq (40) 4 (v.rxyx t.q) (by decide))
    ) (dvd_add (liftEq (-56) 4 (v.rxyy t.q) (by decide))
     (dvd_add (liftEq (56) 4 (v.ryxx t.q) (by decide))
     (liftEq (24) 4 (v.ryxy t.q) (by decide))
    ))) (dvd_add (dvd_add (liftEq (32) 4 (v.ryyx t.q) (by decide))
     (liftEq (-40) 4 (v.ryyy t.q) (by decide))
    ) (dvd_add (nullEq (-112) (d.ex t.xx))
     (dvd_add (nullEq (-128) (d.ey t.xx))
     (liftEq (104) 2 (t.ux t.xx) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (-16) 2 (t.vy t.xx) (by decide))
     (nullEq (80) ((adjacent t.adj t.xx).1))
    ) (dvd_add (nullEq (16) ((adjacent t.adj t.xx).2))
     (dvd_add (liftEq (20) 2 (t.a1 t.xx) (by decide))
     (liftEq (-32) 2 (t.a2 t.xx) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-40) 2 (t.b1 t.xx) (by decide))
     (liftEq (52) 2 (t.b2 t.xx) (by decide))
    ) (dvd_add (liftEq (-52) 4 (v.rxxx t.xx) (by decide))
     (dvd_add (liftEq (-4) 4 (v.rxxy t.xx) (by decide))
     (liftEq (16) 4 (v.rxyx t.xx) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (12) 4 (v.rxyy t.xx) (by decide))
     (liftEq (20) 4 (v.ryxx t.xx) (by decide))
    ) (dvd_add (liftEq (-4) 4 (v.ryxy t.xx) (by decide))
     (dvd_add (liftEq (-40) 4 (v.ryyx t.xx) (by decide))
     (liftEq (4) 4 (v.ryyy t.xx) (by decide))
    ))) (dvd_add (dvd_add (nullEq (-80) (d.ex t.xy))
     (liftEq (-80) 2 (t.ux t.xy) (by decide))
    ) (dvd_add (liftEq (48) 2 (t.vy t.xy) (by decide))
     (dvd_add (nullEq (-48) ((adjacent t.adj t.xy).1))
     (nullEq (48) ((adjacent t.adj t.xy).2))
    )))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (24) 2 (t.a1 t.xy) (by decide))
     (liftEq (-44) 2 (t.a2 t.xy) (by decide))
    ) (dvd_add (liftEq (-16) 2 (t.b1 t.xy) (by decide))
     (dvd_add (liftEq (60) 2 (t.b2 t.xy) (by decide))
     (liftEq (44) 4 (v.rxxx t.xy) (by decide))
    ))) (dvd_add (dvd_add (liftEq (56) 4 (v.rxxy t.xy) (by decide))
     (liftEq (52) 4 (v.rxyx t.xy) (by decide))
    ) (dvd_add (liftEq (60) 4 (v.rxyy t.xy) (by decide))
     (dvd_add (liftEq (-60) 4 (v.ryxx t.xy) (by decide))
     (liftEq (4) 4 (v.ryxy t.xy) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (20) 4 (v.ryyy t.xy) (by decide))
     (nullEq (224) (d.ex t.yx))
    ) (dvd_add (liftEq (32) 2 (t.ux t.yx) (by decide))
     (dvd_add (liftEq (104) 2 (t.vy t.yx) (by decide))
     (nullEq (-80) ((adjacent t.adj t.yx).1))
    ))) (dvd_add (dvd_add (nullEq (224) ((adjacent t.adj t.yx).2))
     (liftEq (56) 2 (t.a1 t.yx) (by decide))
    ) (dvd_add (liftEq (-40) 2 (t.a2 t.yx) (by decide))
     (dvd_add (liftEq (-8) 2 (t.b1 t.yx) (by decide))
     (liftEq (-60) 2 (t.b2 t.yx) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (16) 4 (v.rxxx t.yx) (by decide))
     (liftEq (20) 4 (v.rxxy t.yx) (by decide))
    ) (dvd_add (liftEq (-4) 4 (v.rxyx t.yx) (by decide))
     (dvd_add (liftEq (32) 4 (v.rxyy t.yx) (by decide))
     (liftEq (24) 4 (v.ryxy t.yx) (by decide))
    ))) (dvd_add (dvd_add (liftEq (40) 4 (v.ryyx t.yx) (by decide))
     (nullEq (-128) (d.ex t.yy))
    ) (dvd_add (liftEq (-32) 2 (t.ux t.yy) (by decide))
     (dvd_add (nullEq (-224) ((adjacent t.adj t.yy).1))
     (nullEq (128) ((adjacent t.adj t.yy).2))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (60) 2 (t.a1 t.yy) (by decide))
     (liftEq (4) 2 (t.a2 t.yy) (by decide))
    ) (dvd_add (liftEq (-4) 2 (t.b1 t.yy) (by decide))
     (dvd_add (liftEq (60) 2 (t.b2 t.yy) (by decide))
     (liftEq (44) 4 (v.rxxx t.yy) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-36) 4 (v.rxxy t.yy) (by decide))
     (liftEq (12) 4 (v.rxyy t.yy) (by decide))
    ) (dvd_add (liftEq (-60) 4 (v.ryxx t.yy) (by decide))
     (dvd_add (liftEq (-4) 4 (v.ryxy t.yy) (by decide))
     (liftEq (24) 4 (v.ryyx t.yy) (by decide))
    )))))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (4) 4 (v.ryyy t.yy) (by decide))
     (nullEq (64) (d.ex v.xxx))
    ) (dvd_add (liftEq (56) 2 (t.ux v.xxx) (by decide))
     (dvd_add (liftEq (88) 2 (t.vy v.xxx) (by decide))
     (nullEq (-112) ((adjacent t.adj v.xxx).1))
    ))) (dvd_add (dvd_add (nullEq (64) ((adjacent t.adj v.xxx).2))
     (liftEq (-44) 2 (t.a1 v.xxx) (by decide))
    ) (dvd_add (liftEq (-28) 2 (t.a2 v.xxx) (by decide))
     (dvd_add (liftEq (-16) 2 (t.b1 v.xxx) (by decide))
     (liftEq (-44) 2 (t.b2 v.xxx) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-32) 4 (v.rxxx v.xxx) (by decide))
     (liftEq (-1) 256 ((Mv0 v.xxx).1) (by decide))
    ) (dvd_add (liftEq (-48) 4 (v.rxxy v.xxx) (by decide))
     (dvd_add (liftEq (-32) 4 (v.rxyx v.xxx) (by decide))
     (liftEq (-32) 4 (v.rxyy v.xxx) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-16) 4 (v.ryxy v.xxx) (by decide))
     (liftEq (-48) 4 (v.ryyy v.xxx) (by decide))
    ) (dvd_add (nullEq (-176) (d.ex v.xxy))
     (dvd_add (liftEq (16) 2 (t.ux v.xxy) (by decide))
     (liftEq (-72) 2 (t.vy v.xxy) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (nullEq (224) ((adjacent t.adj v.xxy).1))
     (nullEq (80) ((adjacent t.adj v.xxy).2))
    ) (dvd_add (liftEq (36) 2 (t.a1 v.xxy) (by decide))
     (dvd_add (liftEq (56) 2 (t.a2 v.xxy) (by decide))
     (liftEq (-20) 2 (t.b1 v.xxy) (by decide))
    ))) (dvd_add (dvd_add (liftEq (36) 2 (t.b2 v.xxy) (by decide))
     (liftEq (-32) 4 (v.rxxx v.xxy) (by decide))
    ) (dvd_add (liftEq (-16) 4 (v.rxxy v.xxy) (by decide))
     (dvd_add (liftEq (-32) 4 (v.ryxx v.xxy) (by decide))
     (liftEq (-16) 4 (v.ryxy v.xxy) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-64) 4 (v.ryyx v.xxy) (by decide))
     (liftEq (-16) 4 (v.ryyy v.xxy) (by decide))
    ) (dvd_add (nullEq (-16) (d.ex v.xyx))
     (dvd_add (liftEq (8) 2 (t.ux v.xyx) (by decide))
     (nullEq (-16) ((adjacent t.adj v.xyx).1))
    ))) (dvd_add (dvd_add (nullEq (-16) ((adjacent t.adj v.xyx).2))
     (liftEq (-4) 2 (t.a2 v.xyx) (by decide))
    ) (dvd_add (liftEq (4) 2 (t.b1 v.xyx) (by decide))
     (dvd_add (liftEq (-48) 4 (v.rxxx v.xyx) (by decide))
     (liftEq (-16) 4 (v.rxxy v.xyx) (by decide))
    )))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (-32) 4 (v.rxyx v.xyx) (by decide))
     (liftEq (-16) 4 (v.rxyy v.xyx) (by decide))
    ) (dvd_add (liftEq (-16) 4 (v.ryxx v.xyx) (by decide))
     (dvd_add (liftEq (-48) 4 (v.ryyx v.xyx) (by decide))
     (liftEq (-16) 4 (v.ryyy v.xyx) (by decide))
    ))) (dvd_add (dvd_add (liftEq (24) 2 (t.ux v.xyy) (by decide))
     (liftEq (24) 2 (t.vy v.xyy) (by decide))
    ) (dvd_add (nullEq (-48) ((adjacent t.adj v.xyy).1))
     (dvd_add (liftEq (-12) 2 (t.a1 v.xyy) (by decide))
     (liftEq (-12) 2 (t.a2 v.xyy) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-12) 2 (t.b2 v.xyy) (by decide))
     (liftEq (-16) 4 (v.rxxy v.xyy) (by decide))
    ) (dvd_add (liftEq (-32) 4 (v.rxyx v.xyy) (by decide))
     (dvd_add (liftEq (-1) 256 ((Mv3 v.xyy).1) (by decide))
     (liftEq (-16) 4 (v.ryxy v.xyy) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-32) 4 (v.ryyx v.xyy) (by decide))
     (liftEq (-16) 4 (v.ryyy v.xyy) (by decide))
    ) (dvd_add (liftEq (-120) 2 (t.ux v.yxx) (by decide))
     (dvd_add (liftEq (-120) 2 (t.vy v.yxx) (by decide))
     (nullEq (240) ((adjacent t.adj v.yxx).1))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (60) 2 (t.a1 v.yxx) (by decide))
     (liftEq (60) 2 (t.a2 v.yxx) (by decide))
    ) (dvd_add (liftEq (60) 2 (t.b2 v.yxx) (by decide))
     (dvd_add (liftEq (16) 4 (v.rxxx v.yxx) (by decide))
     (liftEq (-16) 4 (v.rxyy v.yxx) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-16) 4 (v.ryxx v.yxx) (by decide))
     (liftEq (16) 4 (v.ryxy v.yxx) (by decide))
    ) (dvd_add (liftEq (16) 4 (v.ryyx v.yxx) (by decide))
     (dvd_add (nullEq (96) (d.ex v.yxy))
     (liftEq (-56) 2 (t.ux v.yxy) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-8) 2 (t.vy v.yxy) (by decide))
     (nullEq (112) ((adjacent t.adj v.yxy).1))
    ) (dvd_add (nullEq (96) ((adjacent t.adj v.yxy).2))
     (dvd_add (liftEq (4) 2 (t.a1 v.yxy) (by decide))
     (liftEq (28) 2 (t.a2 v.yxy) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-24) 2 (t.b1 v.yxy) (by decide))
     (liftEq (4) 2 (t.b2 v.yxy) (by decide))
    ) (dvd_add (liftEq (-32) 4 (v.rxxy v.yxy) (by decide))
     (dvd_add (liftEq (-32) 4 (v.rxyy v.yxy) (by decide))
     (liftEq (32) 4 (v.ryxx v.yxy) (by decide))
    ))))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (-32) 4 (v.ryyy v.yxy) (by decide))
     (nullEq (-96) (d.ex v.yyx))
    ) (dvd_add (liftEq (96) 2 (t.ux v.yyx) (by decide))
     (dvd_add (liftEq (48) 2 (t.vy v.yyx) (by decide))
     (nullEq (64) ((adjacent t.adj v.yyx).1))
    ))) (dvd_add (dvd_add (nullEq (160) ((adjacent t.adj v.yyx).2))
     (liftEq (-24) 2 (t.a1 v.yyx) (by decide))
    ) (dvd_add (liftEq (16) 2 (t.a2 v.yyx) (by decide))
     (dvd_add (liftEq (-40) 2 (t.b1 v.yyx) (by decide))
     (liftEq (-24) 2 (t.b2 v.yyx) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-48) 4 (v.rxxy v.yyx) (by decide))
     (liftEq (-48) 4 (v.ryxy v.yyx) (by decide))
    ) (dvd_add (liftEq (-48) 4 (v.ryyy v.yyx) (by decide))
     (dvd_add (liftEq (8) 2 (t.ux v.yyy) (by decide))
     (liftEq (8) 2 (t.vy v.yyy) (by decide))
    ))) (dvd_add (dvd_add (nullEq (-16) ((adjacent t.adj v.yyy).1))
     (liftEq (-4) 2 (t.a1 v.yyy) (by decide))
    ) (dvd_add (liftEq (-4) 2 (t.a2 v.yyy) (by decide))
     (dvd_add (liftEq (-4) 2 (t.b2 v.yyy) (by decide))
     (liftEq (-48) 4 (v.rxxy v.yyy) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (-48) 4 (v.ryxy v.yyy) (by decide))
     (liftEq (-32) 4 (v.ryyx v.yyy) (by decide))
    ) (dvd_add (liftEq (-48) 4 (v.ryyy v.yyy) (by decide))
     (dvd_add (liftEq (-3) 64 ((strong hM 1 0 hi hj (initF d 1 (by decide))).2) (by decide))
     (liftEq (-1) 128 ((weak hM 1 0 hi hj t.w).1) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-2) 128 ((weak hM 1 0 hi hj t.w).2) (by decide))
     (liftEq (-2) 128 ((weak hM 1 0 hi hj t.p).2) (by decide))
    ) (dvd_add (liftEq (-2) 128 ((weak hM 1 0 hi hj t.q).1) (by decide))
     (dvd_add (liftEq (-2) 128 ((weak hM 1 0 hi hj t.q).2) (by decide))
     (liftEq (1) 128 ((aux4 t.toJet t.xx v.xxx v.yxx Mv0 Mv4 v.rxxx v.ryxx t.xx Ml).2) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-1) 128 ((aux4 t.toJet t.xy v.xxy v.yxy Mv1 Mv5 v.rxxy v.ryxy t.xx Ml).2) (by decide))
     (liftEq (-2) 64 ((strong hM 1 0 hi hj (init0 d.hn Ml)).1) (by decide))
    ) (dvd_add (liftEq (-3) 64 ((strong hM 1 0 hi hj (init0 d.hn Ml)).2) (by decide))
     (dvd_add (liftEq (-2) 64 ((strong hL 0 1 hk hl (init0 d.hn Ml)).1) (by decide))
     (liftEq (-2) 64 ((strong hL 0 1 hk hl (init0 d.hn Ml)).2) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-1) 64 ((strong hM 1 0 hi hj (init0 d.hn Mh)).1) (by decide))
     (liftEq (-2) 64 ((strong hM 1 0 hi hj (init0 d.hn Mh)).2) (by decide))
    ) (dvd_add (liftEq (-4) 64 ((strong hL 0 1 hk hl (init0 d.hn Mh)).1) (by decide))
     (dvd_add (liftEq (1) 128 ((aux4 t.toJet t.yy v.xyy v.yyy Mv3 Mv7 v.rxyy v.ryyy t.yx Mg).2) (by decide))
     (liftEq (-2) 64 ((strong hM 1 0 hi hj (init0 d.hn Mg)).1) (by decide))
    )))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (3) 64 ((strong hM 1 0 hi hj (init0 d.hn Mg)).2) (by decide))
     (liftEq (2) 64 ((strong hL 0 1 hk hl (init0 d.hn Mg)).1) (by decide))
    ) (dvd_add (liftEq (3) 64 ((strong hM 1 0 hi hj (init0 d.hn Mt)).1) (by decide))
     (dvd_add (liftEq (1) 64 ((strong hL 0 1 hk hl (init0 d.hn Mt)).1) (by decide))
     (liftEq (-1) 128 ((aux4 t.toJet t.xx v.xxx v.yxx Mv0 Mv4 v.rxxx v.ryxx v.xxx Mv0).1) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-1) 128 ((aux4 t.toJet t.xx v.xxx v.yxx Mv0 Mv4 v.rxxx v.ryxx v.xxx Mv0).2) (by decide))
     (liftEq (-2) 64 ((strong hM 1 0 hi hj (init0 d.hn Mv0)).1) (by decide))
    ) (dvd_add (liftEq (2) 64 ((strong hM 1 0 hi hj (init0 d.hn Mv0)).2) (by decide))
     (dvd_add (liftEq (2) 64 ((strong hL 0 1 hk hl (init0 d.hn Mv0)).1) (by decide))
     (liftEq (2) 64 ((strong hR 0 1 hm hn (init0 d.hn Mv0)).1) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (3) 64 ((strong hR 0 1 hm hn (init0 d.hn Mv0)).2) (by decide))
     (liftEq (-1) 128 ((aux4 t.toJet t.xy v.xxy v.yxy Mv1 Mv5 v.rxxy v.ryxy v.xxy Mv1).1) (by decide))
    ) (dvd_add (liftEq (-4) 64 ((strong hM 1 0 hi hj (init0 d.hn Mv1)).1) (by decide))
     (dvd_add (liftEq (3) 64 ((strong hM 1 0 hi hj (init0 d.hn Mv1)).2) (by decide))
     (liftEq (-4) 64 ((strong hL 0 1 hk hl (init0 d.hn Mv1)).2) (by decide))
    ))) (dvd_add (dvd_add (liftEq (1) 64 ((strong hR 0 1 hm hn (init0 d.hn Mv1)).2) (by decide))
     (liftEq (1) 128 ((aux4 t.toJet t.yx v.xyx v.yyx Mv2 Mv6 v.rxyx v.ryyx v.xyx Mv2).2) (by decide))
    ) (dvd_add (liftEq (2) 64 ((strong hL 0 1 hk hl (init0 d.hn Mv2)).1) (by decide))
     (dvd_add (liftEq (3) 64 ((strong hL 0 1 hk hl (init0 d.hn Mv2)).2) (by decide))
     (liftEq (1) 64 ((strong hR 0 1 hm hn (init0 d.hn Mv2)).1) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (1) 64 ((strong hR 0 1 hm hn (init0 d.hn Mv2)).2) (by decide))
     (liftEq (-1) 128 ((aux4 t.toJet t.yy v.xyy v.yyy Mv3 Mv7 v.rxyy v.ryyy v.xyy Mv3).1) (by decide))
    ) (dvd_add (liftEq (-1) 128 ((aux4 t.toJet t.yy v.xyy v.yyy Mv3 Mv7 v.rxyy v.ryyy v.xyy Mv3).2) (by decide))
     (dvd_add (liftEq (2) 64 ((strong hM 1 0 hi hj (init0 d.hn Mv3)).1) (by decide))
     (liftEq (1) 64 ((strong hR 0 1 hm hn (init0 d.hn Mv3)).2) (by decide))
    ))) (dvd_add (dvd_add (liftEq (1) 128 ((aux4 t.toJet t.xx v.xxx v.yxx Mv0 Mv4 v.rxxx v.ryxx v.yxx Mv4).2) (by decide))
     (liftEq (1) 64 ((strong hM 1 0 hi hj (init0 d.hn Mv4)).1) (by decide))
    ) (dvd_add (liftEq (-1) 64 ((strong hL 0 1 hk hl (init0 d.hn Mv4)).2) (by decide))
     (dvd_add (liftEq (1) 64 ((strong hR 0 1 hm hn (init0 d.hn Mv4)).1) (by decide))
     (liftEq (1) 128 ((aux4 t.toJet t.xy v.xxy v.yxy Mv1 Mv5 v.rxxy v.ryxy v.yxy Mv5).1) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (1) 128 ((aux4 t.toJet t.xy v.xxy v.yxy Mv1 Mv5 v.rxxy v.ryxy v.yxy Mv5).2) (by decide))
     (liftEq (3) 64 ((strong hM 1 0 hi hj (init0 d.hn Mv5)).2) (by decide))
    ) (dvd_add (liftEq (2) 64 ((strong hR 0 1 hm hn (init0 d.hn Mv5)).1) (by decide))
     (dvd_add (liftEq (2) 64 ((strong hR 0 1 hm hn (init0 d.hn Mv5)).2) (by decide))
     (liftEq (1) 128 ((aux4 t.toJet t.yx v.xyx v.yyx Mv2 Mv6 v.rxyx v.ryyx v.yyx Mv6).1) (by decide))
    ))) (dvd_add (dvd_add (liftEq (3) 64 ((strong hM 1 0 hi hj (init0 d.hn Mv6)).1) (by decide))
     (dvd_add (liftEq (-3) 64 ((strong hM 1 0 hi hj (init0 d.hn Mv6)).2) (by decide))
     (liftEq (3) 64 ((strong hR 0 1 hm hn (init0 d.hn Mv6)).2) (by decide))
    )) (dvd_add (liftEq (1) 128 ((aux4 t.toJet t.yy v.xyy v.yyy Mv3 Mv7 v.rxyy v.ryyy v.yyy Mv7).2) (by decide))
     (dvd_add (liftEq (1) 64 ((strong hM 1 0 hi hj (init0 d.hn Mv7)).1) (by decide))
     (liftEq (3) 64 ((strong hR 0 1 hm hn (init0 d.hn Mv7)).2) (by decide))
    )))))))))
  refine ⟨u+(0 + 2*d.m 5 + 2*d.m 6 + d.m 7 + 2*d.k 2 + 2*d.k 3 + 3*d.k 4 + 2*d.k 5 + d.k 6 + 3*K₀ (d.f 1) t.w + 2*K₀ (d.f 1) t.p - K₀ (d.f 1) t.q + 2*K₀ (d.f 1) t.yx + K₀ (d.f 1) v.yyy - 2*K₀ (d.f 2) t.p + K₀ (d.f 2) t.q - K₀ (d.f 2) t.xy + 3*K₀ (d.f 2) t.yx + 2*K₀ (d.f 2) v.xxx + K₀ (d.f 2) v.xyy - K₀ (d.f 2) v.yxx + K₀ (d.f 2) v.yxy - K₀ (d.f 2) v.yyx + 2*K₀ (d.f 3) t.w - K₀ (d.f 3) t.p + 2*K₀ (d.f 3) t.q - K₀ (d.f 3) t.xx - K₀ (d.f 3) t.xy + 3*K₀ (d.f 3) t.yx - K₀ (d.f 3) t.yy + 3*K₀ (d.f 3) v.xxx + K₀ (d.f 3) v.xxy + K₀ (d.f 3) v.xyx - K₀ (d.f 3) v.xyy - K₀ (d.f 3) v.yxx + 2*K₀ (d.f 3) v.yxy - K₀ (d.f 3) v.yyx - K₀ (d.f 3) v.yyy + 3*K₀ t.w t.w - 3*K₀ t.w t.p - K₀ t.w t.q + 2*K₀ t.w t.yx - K₀ t.w t.yy + 4*K₀ t.w v.xxx + K₀ t.w v.xxy + 2*K₀ t.w v.xyx - K₀ t.w v.xyy - K₀ t.w v.yxx + K₀ t.w v.yxy - K₀ t.w v.yyx + 2*K₀ t.w v.yyy - 5*K₀ t.p t.q + K₀ t.p t.xx - K₀ t.p t.xy - K₀ t.p t.yx + K₀ t.p t.yy - 2*K₀ t.p v.xxx - K₀ t.p v.xxy - K₀ t.p v.xyx - K₀ t.p v.yxx - 3*K₀ t.p v.yxy + K₀ t.p v.yyx - K₀ t.p v.yyy + 2*K₀ t.q t.q - 2*K₀ t.q t.xx - K₀ t.q t.xy + 4*K₀ t.q t.yx + 3*K₀ t.q v.xxx - K₀ t.q v.xyy + K₀ t.q v.yxy - K₀ t.q v.yyx - 2*K₀ t.q v.yyy + K₀ t.xx t.yx + 2*K₀ t.xx t.yy - K₀ t.xx v.xxx - K₀ t.xx v.xxy + K₀ t.xx v.xyx + K₀ t.xx v.yxx - K₀ t.xx v.yyx + K₀ t.xy t.yy + K₀ t.xy v.xxx + 2*K₀ t.xy v.xxy + K₀ t.xy v.xyx + K₀ t.xy v.xyy + K₀ t.xy v.yxy + K₀ t.xy v.yyx + K₀ t.xy v.yyy - K₀ t.yx t.yy + K₀ t.yx v.xyy + K₀ t.yy t.yy - K₀ v.xxx v.xxx - K₀ v.xxx v.xxy - K₀ v.xxx v.xyx + K₀ v.xxx v.yxx - K₀ v.xxy v.yyx - K₀ v.xxy v.yyy + K₀ v.xyy v.yyy + K₀ v.yxx v.yxy + K₀ v.yxx v.yyx - K₀ v.yxy v.yyy - K₀ v.yyx v.yyy + X₀ (d.f 1) t.p - X₀ (d.f 1) t.yx + X₀ (d.f 2) t.w + 2*X₀ (d.f 2) t.q + X₀ (d.f 2) t.xy - X₀ (d.f 2) t.yx - X₀ (d.f 2) t.yy + X₀ (d.f 3) t.w + 2*X₀ (d.f 3) t.q + X₀ (d.f 3) t.xy + X₀ (d.f 3) t.yy + 2*X₀ t.w t.w - X₀ t.w t.xx + X₀ t.w t.xy - X₀ t.w t.yx + X₀ t.w t.yy - X₀ t.w v.xxx - X₀ t.w v.xxy + X₀ t.w v.yxx + X₀ t.p t.p + X₀ t.p t.q - X₀ t.p t.yx - X₀ t.p t.yy + X₀ t.p v.xxx - X₀ t.p v.yxx + X₀ t.q t.q + X₀ t.q t.xy + X₀ t.q t.yx + X₀ t.q v.xxx - X₀ t.q v.yxx - X₀ t.q v.yyx + X₀ t.xx t.xx + X₀ t.xx v.xxy + X₀ v.xxx v.xxx + X₀ v.xyy v.xyy + Y₀ (d.f 1) t.w + Y₀ (d.f 1) t.p - Y₀ (d.f 1) t.q + Y₀ (d.f 2) t.w + Y₀ (d.f 2) t.p + Y₀ (d.f 2) t.q - Y₀ (d.f 2) t.xy - Y₀ (d.f 2) t.yy + Y₀ (d.f 3) t.w + 2*Y₀ (d.f 3) t.q - Y₀ (d.f 3) t.xy + Y₀ t.w t.w + Y₀ t.w t.p - Y₀ t.w t.q - Y₀ t.w t.yx - Y₀ t.w v.xxx + Y₀ t.w v.yxx + 2*Y₀ t.p t.p + Y₀ t.p t.xx + Y₀ t.p t.xy + Y₀ t.p v.yyx + 2*Y₀ t.q t.q - Y₀ t.q t.xx - Y₀ t.q t.xy + Y₀ t.q t.yx - Y₀ t.q t.yy + Y₀ t.q v.xxx - Y₀ t.q v.yxx + Y₀ t.xx t.yx + Y₀ t.xx t.yy + Y₀ t.xx v.xxy + Y₀ t.yx v.xxy - 1),?_⟩
  simp only [totalA,totalB,totalC,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,pointX,pointY,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  clear * - eq
  lia
end Raised
end
end DiatomicCube
namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Raised
open Jet
variable {d : Frame n}
set_option linter.unusedVariables false
lemma closeC01 {t : Raised d} (v : Tower t) {i j:ℤ} (h : t.FreqPair t.zeroRow t.oneRow i j)
    (I J : ℤ) (hi : (2:ℤ) ∣ i-I) (hj : (2:ℤ) ∣ j-J)
    (h0 : (512:ℤ) ∣ totalC v+32*(t.zeroRow (pointX v)-I*t.f0 (pointX v)-J*t.f1 (pointX v)+
      (t.oneRow (pointY v)-I*t.f1 (pointY v)+J*(t.f0 (pointY v)+t.f1 (pointY v)))))
    (h1 : (512:ℤ) ∣ 64*(-t.f0 (pointX v)-t.f1 (pointY v)))
    (h2 : (512:ℤ) ∣ 64*(-t.f1 (pointX v)+(t.f0 (pointY v)+t.f1 (pointY v)))) :
    (512:ℤ) ∣ totalC v := by
  obtain ⟨u,hu⟩:=hi
  obtain ⟨w,hw⟩:=hj
  obtain ⟨r,hr⟩:=h0
  obtain ⟨s,hs⟩:=h1
  obtain ⟨q,hq⟩:=h2
  obtain ⟨f,hf⟩:=(h (pointX v)).1
  obtain ⟨g,hg⟩:=(h (pointY v)).2
  rw [show i=I+2*u by omega,show j=J+2*w by omega] at hf hg
  refine ⟨r-f-g+u*s+w*q,?_⟩
  linear_combination hr-32*hf-32*hg+u*hs+w*hq
end Raised
end
end DiatomicCube

theorem stern_diatomic_inverse_corner_curvature_branch_01 {m a : ℕ} (ha : 4≤a)
    {d : DiatomicRay.Frame (DiatomicBatch.order m a)} (t : DiatomicCube.Raised d)
    (v : DiatomicCube.Tower t) (hα : d.α=false) (i j : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j) (hi : (2:ℤ) ∣ i-1) :
    (512:ℤ) ∣ DiatomicCube.Raised.totalC v := by
  obtain ⟨Ml,Mh,Mg,Mt⟩:=t.toJet.allMute (show 3≤a by omega)
  obtain ⟨k,l,hL⟩:=t.toJet.auxPair t.u t.xx t.yx Ml Mg t.a1 t.b1
  obtain ⟨p,o,hR⟩:=t.toJet.auxPair t.v t.xy t.yy Mh Mt t.a2 t.b2
  obtain ⟨hj',hk,hl,hm,hn⟩:=stern_diatomic_inverse_corner_response_parities t.toJet
    Ml Mh Mg Mt i j k l p o hM hL hR
  simp only [DiatomicCube.aa,hα,Bool.false_eq_true,if_false,if_true] at hj'
  have hj : (2:ℤ) ∣ j-0 := by omega
  have F:=stern_diatomic_inverse_corner_lower_tests_zero t Ml Mh Mg Mt v
    (v.mxxx ha) (v.mxxy ha) (v.mxyx ha) (v.mxyy ha) (v.myxx ha) (v.myxy ha) (v.myyx ha) (v.myyy ha) hα
  exact DiatomicCube.Raised.closeC01 v hM 1 0 hi hj
    (DiatomicCube.Raised.checkedC01 t Ml Mh Mg Mt i j k l p o hM hL hR v
      (v.mxxx ha) (v.mxxy ha) (v.mxyx ha) (v.mxyy ha) (v.myxx ha) (v.myxy ha) (v.myyx ha) (v.myyy ha) hα hi hj hk hl hm hn)
    F.1 F.2
