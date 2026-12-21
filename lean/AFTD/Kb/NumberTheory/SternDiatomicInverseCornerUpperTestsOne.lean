import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerThirdResponses
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerResponseParities
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerPeriodicCoefficients
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicShiftedBoundaryPairing
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFirstRow
import AFTD.Kb.Tcs.V

/-!
# stern_diatomic_inverse_corner_upper_tests_one

Topic: elementary_number_theory   Node: 5236cd99180f

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Second differences of the normalized shift-four Hankel determinant on quadrupling.

Given any frame with boundary flag true and any Raised lift whose four divided second columns have even pairings against all columns at both ordinary shifts, the two integer sums totalA, totalB of this lift are both zero modulo 512.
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
lemma checkedA10
    (t : Raised d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true)
    (hi : (2:ℤ) ∣ i-0) (hj : (2:ℤ) ∣ j-1)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (512:ℤ) ∣ t.totalA := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (-1) 128 (d.d3) (by decide))
     (liftEq (-1) 128 (d.d4) (by decide))
    ) (dvd_add (liftEq (-2) 128 (d.d5) (by decide))
     (nullEq (-64) (krZero d 1 (by decide) (by decide)))
    )) (dvd_add (dvd_add (nullEq (-224) (d.fx 1 (by decide) (by decide)))
     (nullEq (128) (d.fy 1 (by decide) (by decide)))
    ) (dvd_add (nullEq (-192) (krZero d 2 (by decide) (by decide)))
     (dvd_add (nullEq (224) (d.fy 3 (by decide) (by decide)))
     (liftEq (96) 2 (t.ux (d.f 1)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (32) 2 (t.vy (d.f 1)) (by decide))
     (liftEq (-64) 2 (t.a1 (d.f 1)) (by decide))
    ) (dvd_add (liftEq (-32) 2 (t.a2 (d.f 1)) (by decide))
     (dvd_add (liftEq (32) 2 (t.b1 (d.f 1)) (by decide))
     (liftEq (-64) 2 (t.b2 (d.f 1)) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-64) 2 (t.ux (d.f 2)) (by decide))
     (liftEq (-96) 2 (t.vy (d.f 2)) (by decide))
    ) (dvd_add (liftEq (-32) 2 (t.b1 (d.f 2)) (by decide))
     (dvd_add (liftEq (-64) 2 (t.b2 (d.f 2)) (by decide))
     (nullEq (-160) (d.ex (d.f 3)))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (nullEq (-224) (d.ey (d.f 3)))
     (liftEq (-64) 2 (t.ux (d.f 3)) (by decide))
    ) (dvd_add (liftEq (-128) 2 (t.vy (d.f 3)) (by decide))
     (dvd_add (liftEq (-64) 2 (t.a2 (d.f 3)) (by decide))
     (liftEq (32) 2 (t.b1 (d.f 3)) (by decide))
    ))) (dvd_add (dvd_add (nullEq (64) (d.ex t.w))
     (nullEq (-64) (d.ey t.w))
    ) (dvd_add (liftEq (64) 2 (t.ux t.w) (by decide))
     (dvd_add (nullEq (-192) ((adjacent t.adj t.w).1))
     (nullEq (-64) ((adjacent t.adj t.w).2))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-1) 256 ((Mh t.w).2) (by decide))
     (nullEq (128) (d.ex t.p))
    ) (dvd_add (liftEq (-128) 2 (t.ux t.p) (by decide))
     (dvd_add (liftEq (-64) 2 (t.vy t.p) (by decide))
     (nullEq (128) ((adjacent t.adj t.p).2))
    ))) (dvd_add (dvd_add (liftEq (-64) 2 (t.a1 t.p) (by decide))
     (liftEq (-64) 2 (t.a2 t.p) (by decide))
    ) (dvd_add (nullEq (-128) (d.ex t.q))
     (dvd_add (nullEq (-256) (d.ey t.q))
     (liftEq (-64) 2 (t.ux t.q) (by decide))
    )))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (-128) 2 (t.vy t.q) (by decide))
     (nullEq (128) ((adjacent t.adj t.q).1))
    ) (dvd_add (nullEq (-128) ((adjacent t.adj t.q).2))
     (dvd_add (liftEq (-64) 2 (t.a1 t.q) (by decide))
     (nullEq (-256) (d.ex t.xx))
    ))) (dvd_add (dvd_add (nullEq (-256) ((adjacent t.adj t.xx).1))
     (liftEq (-64) 2 (t.a1 t.xx) (by decide))
    ) (dvd_add (liftEq (-64) 2 (t.b1 t.xx) (by decide))
     (dvd_add (liftEq (-64) 2 (t.b2 t.xx) (by decide))
     (nullEq (-128) (d.ex t.xy))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-128) 2 (t.ux t.xy) (by decide))
     (nullEq (-128) ((adjacent t.adj t.xy).1))
    ) (dvd_add (nullEq (-256) ((adjacent t.adj t.xy).2))
     (dvd_add (liftEq (-32) 2 (t.a1 t.xy) (by decide))
     (liftEq (-64) 2 (t.a2 t.xy) (by decide))
    ))) (dvd_add (dvd_add (liftEq (32) 2 (t.b1 t.xy) (by decide))
     (liftEq (-32) 2 (t.b2 t.xy) (by decide))
    ) (dvd_add (nullEq (128) (d.ex t.yx))
     (dvd_add (nullEq (-128) (d.ey t.yx))
     (liftEq (-128) 2 (t.ux t.yx) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (64) 2 (t.vy t.yx) (by decide))
     (nullEq (128) ((adjacent t.adj t.yx).1))
    ) (dvd_add (nullEq (-256) ((adjacent t.adj t.yx).2))
     (dvd_add (liftEq (32) 2 (t.a1 t.yx) (by decide))
     (liftEq (-64) 2 (t.a2 t.yx) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-32) 2 (t.b1 t.yx) (by decide))
     (liftEq (32) 2 (t.b2 t.yx) (by decide))
    ) (dvd_add (liftEq (-2) 128 (Tail.boundary t.toLift) (by decide))
     (dvd_add (liftEq (-4) 64 ((strong hM 0 1 hi hj (initF d 1 (by decide))).1) (by decide))
     (liftEq (2) 64 ((strong hM 0 1 hi hj (initF d 1 (by decide))).2) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (1) 128 ((weak hM 0 1 hi hj t.w).1) (by decide))
     (liftEq (1) 128 ((weak hM 0 1 hi hj t.w).2) (by decide))
    ) (dvd_add (liftEq (-1) 128 ((weak hM 0 1 hi hj t.p).1) (by decide))
     (dvd_add (liftEq (-2) 128 ((weak hM 0 1 hi hj t.p).2) (by decide))
     (liftEq (1) 128 ((weak hM 0 1 hi hj t.q).1) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-1) 128 ((weak hM 0 1 hi hj t.q).2) (by decide))
     (liftEq (-4) 64 ((strong hM 0 1 hi hj (init0 d.hn Mh)).1) (by decide))
    ) (dvd_add (liftEq (-4) 64 ((strong hM 0 1 hi hj (init0 d.hn Mh)).2) (by decide))
     (dvd_add (liftEq (-4) 64 ((strong hM 0 1 hi hj (init0 d.hn Mg)).1) (by decide))
     (liftEq (-4) 64 ((strong hM 0 1 hi hj (init0 d.hn Mg)).2) (by decide))
    )))))))
  refine ⟨u+(0 + d.m 2 + 4*d.m 4 + 3*d.m 5 + 4*d.m 6 + d.m 7 + 2*d.k 2 + 2*d.k 3 + 2*d.k 4 + 5*K₀ (d.f 1) t.w + 2*K₀ (d.f 1) t.p - 4*K₀ (d.f 1) t.q - 2*K₀ (d.f 1) t.xx - 2*K₀ (d.f 1) t.xy - K₀ (d.f 1) t.yy + 3*K₀ (d.f 2) t.w - 2*K₀ (d.f 2) t.p - 2*K₀ (d.f 2) t.q - K₀ (d.f 2) t.xy - 2*K₀ (d.f 2) t.yx - K₀ (d.f 2) t.yy + 3*K₀ (d.f 3) t.w - K₀ (d.f 3) t.q - 2*K₀ (d.f 3) t.xy + 4*K₀ t.w t.w - 3*K₀ t.w t.p - K₀ t.w t.q - 3*K₀ t.w t.xy - 3*K₀ t.w t.yx + 2*K₀ t.p t.p - K₀ t.p t.xx - K₀ t.p t.xy + 2*K₀ t.q t.q - K₀ t.q t.xx + K₀ t.q t.xy + 2*K₀ t.q t.yx - K₀ t.xx t.xx - K₀ t.xx t.yy - K₀ t.xy t.xy + K₀ t.yx t.yy + 3*X₀ (d.f 1) t.p + 3*X₀ (d.f 1) t.q + X₀ (d.f 1) t.xx + X₀ (d.f 1) t.xy + X₀ (d.f 2) t.w + X₀ (d.f 2) t.q + X₀ (d.f 3) t.w + 3*X₀ (d.f 3) t.p + 3*X₀ (d.f 3) t.q + X₀ (d.f 3) t.xx + X₀ (d.f 3) t.xy + X₀ t.w t.w + X₀ t.w t.p + X₀ t.w t.q + X₀ t.w t.xy + X₀ t.w t.yx + 2*X₀ t.p t.p + 3*X₀ t.p t.q + X₀ t.p t.xx + X₀ t.p t.xy + X₀ t.q t.xy + X₀ t.q t.yx + 3*Y₀ (d.f 1) t.q + Y₀ (d.f 1) t.xx + 2*Y₀ (d.f 2) t.w + 2*Y₀ (d.f 2) t.q + Y₀ (d.f 3) t.w + Y₀ (d.f 3) t.p + 2*Y₀ (d.f 3) t.q + Y₀ (d.f 3) t.xx + Y₀ t.w t.w + Y₀ t.w t.q - Y₀ t.w t.yx + Y₀ t.p t.p + 2*Y₀ t.p t.q + Y₀ t.p t.xx + Y₀ t.p t.yx + Y₀ t.q t.xx + Y₀ t.q t.xy - 2*1),?_⟩
  simp only [totalA,totalB,totalC,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,pointX,pointY,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma checkedB10
    (t : Raised d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true)
    (hi : (2:ℤ) ∣ i-0) (hj : (2:ℤ) ∣ j-1)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (512:ℤ) ∣ t.totalB := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (1) 128 (d.d4) (by decide))
     (dvd_add (nullEq (192) (d.fy 1 (by decide) (by decide)))
     (nullEq (128) (krZero d 2 (by decide) (by decide)))
    )) (dvd_add (nullEq (192) (d.fy 2 (by decide) (by decide)))
     (dvd_add (nullEq (-128) (krZero d 3 (by decide) (by decide)))
     (nullEq (64) (d.fy 3 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (liftEq (-96) 2 (t.ux (d.f 1)) (by decide))
     (dvd_add (liftEq (-32) 2 (t.vy (d.f 1)) (by decide))
     (liftEq (-64) 2 (t.a1 (d.f 1)) (by decide))
    )) (dvd_add (liftEq (48) 2 (t.b1 (d.f 1)) (by decide))
     (dvd_add (liftEq (-48) 2 (t.b2 (d.f 1)) (by decide))
     (liftEq (96) 2 (t.ux (d.f 2)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-32) 2 (t.vy (d.f 2)) (by decide))
     (dvd_add (liftEq (48) 2 (t.a1 (d.f 2)) (by decide))
     (liftEq (48) 2 (t.a2 (d.f 2)) (by decide))
    )) (dvd_add (liftEq (-16) 2 (t.b2 (d.f 2)) (by decide))
     (dvd_add (nullEq (-192) (d.ex (d.f 3)))
     (nullEq (-128) (d.ey (d.f 3)))
    ))) (dvd_add (dvd_add (liftEq (96) 2 (t.ux (d.f 3)) (by decide))
     (dvd_add (liftEq (-48) 2 (t.a1 (d.f 3)) (by decide))
     (liftEq (-64) 2 (t.a2 (d.f 3)) (by decide))
    )) (dvd_add (dvd_add (liftEq (32) 2 (t.b2 (d.f 3)) (by decide))
     (nullEq (-256) (d.ex t.w))
    ) (dvd_add (nullEq (-256) (d.ey t.w))
     (liftEq (64) 2 (t.ux t.w) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (nullEq (-256) ((adjacent t.adj t.w).1))
     (dvd_add (liftEq (-32) 2 (t.a1 t.w) (by decide))
     (liftEq (-32) 2 (t.a2 t.w) (by decide))
    )) (dvd_add (liftEq (32) 2 (t.b2 t.w) (by decide))
     (dvd_add (nullEq (-128) (d.ex t.p))
     (nullEq (128) (d.ey t.p))
    ))) (dvd_add (dvd_add (nullEq (-256) ((adjacent t.adj t.p).1))
     (dvd_add (nullEq (128) ((adjacent t.adj t.p).2))
     (liftEq (32) 2 (t.a1 t.p) (by decide))
    )) (dvd_add (dvd_add (liftEq (-32) 2 (t.a2 t.p) (by decide))
     (liftEq (-32) 2 (t.b1 t.p) (by decide))
    ) (dvd_add (liftEq (-64) 2 (t.b2 t.p) (by decide))
     (nullEq (128) (d.ex t.q))
    )))) (dvd_add (dvd_add (dvd_add (nullEq (128) (d.ey t.q))
     (dvd_add (liftEq (-128) 2 (t.ux t.q) (by decide))
     (liftEq (-64) 2 (t.vy t.q) (by decide))
    )) (dvd_add (nullEq (-256) ((adjacent t.adj t.q).1))
     (dvd_add (nullEq (-128) ((adjacent t.adj t.q).2))
     (liftEq (-32) 2 (t.a1 t.q) (by decide))
    ))) (dvd_add (dvd_add (liftEq (32) 2 (t.b1 t.q) (by decide))
     (dvd_add (liftEq (32) 2 (t.b2 t.q) (by decide))
     (nullEq (192) (d.ex t.xx))
    )) (dvd_add (dvd_add (nullEq (-64) (d.ey t.xx))
     (liftEq (32) 2 (t.ux t.xx) (by decide))
    ) (dvd_add (nullEq (-256) ((adjacent t.adj t.xx).1))
     (nullEq (-64) ((adjacent t.adj t.xx).2))
    )))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (-64) 2 (t.a1 t.xx) (by decide))
     (dvd_add (liftEq (-16) 2 (t.a2 t.xx) (by decide))
     (liftEq (-1) 256 ((Mh t.xx).2) (by decide))
    )) (dvd_add (liftEq (-48) 2 (t.b1 t.xx) (by decide))
     (dvd_add (liftEq (-64) 2 (t.b2 t.xx) (by decide))
     (nullEq (-192) (d.ex t.xy))
    ))) (dvd_add (dvd_add (nullEq (64) (d.ey t.xy))
     (dvd_add (liftEq (96) 2 (t.ux t.xy) (by decide))
     (liftEq (-128) 2 (t.vy t.xy) (by decide))
    )) (dvd_add (nullEq (-192) ((adjacent t.adj t.xy).2))
     (dvd_add (liftEq (-48) 2 (t.a2 t.xy) (by decide))
     (liftEq (-1) 256 ((Mh t.xy).2) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (48) 2 (t.b1 t.xy) (by decide))
     (dvd_add (liftEq (-96) 2 (t.ux t.yx) (by decide))
     (liftEq (-96) 2 (t.vy t.yx) (by decide))
    )) (dvd_add (nullEq (192) ((adjacent t.adj t.yx).1))
     (dvd_add (nullEq (192) ((adjacent t.adj t.yx).2))
     (liftEq (48) 2 (t.a1 t.yx) (by decide))
    ))) (dvd_add (dvd_add (liftEq (48) 2 (t.a2 t.yx) (by decide))
     (dvd_add (liftEq (48) 2 (t.b2 t.yx) (by decide))
     (liftEq (96) 2 (t.ux t.yy) (by decide))
    )) (dvd_add (dvd_add (liftEq (96) 2 (t.vy t.yy) (by decide))
     (nullEq (-192) ((adjacent t.adj t.yy).1))
    ) (dvd_add (nullEq (-192) ((adjacent t.adj t.yy).2))
     (liftEq (-48) 2 (t.a1 t.yy) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (-48) 2 (t.a2 t.yy) (by decide))
     (dvd_add (liftEq (-48) 2 (t.b2 t.yy) (by decide))
     (liftEq (-2) 128 (Tail.boundary t.toLift) (by decide))
    )) (dvd_add (liftEq (-4) 64 ((strong hM 0 1 hi hj (initF d 1 (by decide))).1) (by decide))
     (dvd_add (liftEq (-2) 64 ((strong hM 0 1 hi hj (initF d 1 (by decide))).2) (by decide))
     (liftEq (-2) 128 ((weak hM 0 1 hi hj t.p).2) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-2) 128 ((weak hM 0 1 hi hj t.q).2) (by decide))
     (dvd_add (liftEq (-2) 64 ((strong hM 0 1 hi hj (init0 d.hn Ml)).2) (by decide))
     (liftEq (1) 64 ((strong hL 0 1 hk hl (init0 d.hn Ml)).1) (by decide))
    )) (dvd_add (dvd_add (liftEq (3) 64 ((strong hL 0 1 hk hl (init0 d.hn Ml)).2) (by decide))
     (liftEq (-1) 64 ((strong hR 0 1 hm hn (init0 d.hn Ml)).1) (by decide))
    ) (dvd_add (liftEq (-3) 64 ((strong hR 0 1 hm hn (init0 d.hn Ml)).2) (by decide))
     (liftEq (2) 64 ((strong hM 0 1 hi hj (init0 d.hn Mh)).2) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (3) 64 ((strong hL 0 1 hk hl (init0 d.hn Mh)).1) (by decide))
     (dvd_add (liftEq (3) 64 ((strong hL 0 1 hk hl (init0 d.hn Mh)).2) (by decide))
     (liftEq (-2) 64 ((strong hR 0 1 hm hn (init0 d.hn Mh)).1) (by decide))
    )) (dvd_add (liftEq (3) 64 ((strong hR 0 1 hm hn (init0 d.hn Mh)).2) (by decide))
     (dvd_add (liftEq (2) 64 ((strong hM 0 1 hi hj (init0 d.hn Mg)).1) (by decide))
     (liftEq (2) 64 ((strong hL 0 1 hk hl (init0 d.hn Mg)).1) (by decide))
    ))) (dvd_add (dvd_add (liftEq (1) 64 ((strong hL 0 1 hk hl (init0 d.hn Mg)).2) (by decide))
     (dvd_add (liftEq (2) 64 ((strong hR 0 1 hm hn (init0 d.hn Mg)).1) (by decide))
     (liftEq (-1) 64 ((strong hR 0 1 hm hn (init0 d.hn Mg)).2) (by decide))
    )) (dvd_add (dvd_add (liftEq (-2) 64 ((strong hM 0 1 hi hj (init0 d.hn Mt)).1) (by decide))
     (liftEq (3) 64 ((strong hL 0 1 hk hl (init0 d.hn Mt)).2) (by decide))
    ) (dvd_add (liftEq (3) 64 ((strong hR 0 1 hm hn (init0 d.hn Mt)).1) (by decide))
     (liftEq (2) 64 ((strong hR 0 1 hm hn (init0 d.hn Mt)).2) (by decide))
    )))))))
  refine ⟨u+(0 + d.m 2 - d.m 3 + d.m 4 + 2*d.m 6 + d.m 7 + d.k 3 + d.k 4 + d.k 5 + 3*d.k 6 + K₀ (d.f 2) t.p + 3*K₀ (d.f 2) t.xy + K₀ (d.f 2) t.yy + 3*K₀ (d.f 3) t.w + 5*K₀ (d.f 3) t.p + 3*K₀ (d.f 3) t.q - 3*K₀ (d.f 3) t.xy + K₀ (d.f 3) t.yy + 2*K₀ t.w t.w - 2*K₀ t.w t.p - 2*K₀ t.w t.q - 2*K₀ t.w t.xx + 4*K₀ t.w t.xy + 3*K₀ t.w t.yy + 3*K₀ t.p t.p + 5*K₀ t.p t.q + 2*K₀ t.p t.xx - 3*K₀ t.p t.xy - 2*K₀ t.p t.yx - 2*K₀ t.p t.yy + 4*K₀ t.q t.q + K₀ t.q t.xx - 6*K₀ t.q t.xy + 2*K₀ t.q t.yx + K₀ t.xx t.yx - K₀ t.xx t.yy + 2*K₀ t.xy t.yx + K₀ t.yx t.yy + X₀ (d.f 1) t.w + 2*X₀ (d.f 1) t.p + X₀ (d.f 1) t.q - X₀ (d.f 2) t.w - X₀ (d.f 2) t.p - X₀ (d.f 2) t.q - X₀ (d.f 2) t.xx + X₀ (d.f 2) t.yx - X₀ (d.f 2) t.yy + 2*X₀ (d.f 3) t.p + 3*X₀ (d.f 3) t.q + X₀ t.w t.p + 2*X₀ t.w t.q - X₀ t.w t.xy + X₀ t.w t.yx - X₀ t.w t.yy + X₀ t.p t.q + X₀ t.p t.xx - X₀ t.p t.yx + X₀ t.p t.yy + X₀ t.q t.q + X₀ t.q t.xy - X₀ t.q t.yx + X₀ t.q t.yy + Y₀ (d.f 1) t.w + Y₀ (d.f 1) t.p + 2*Y₀ (d.f 1) t.q + Y₀ (d.f 1) t.xx + Y₀ (d.f 2) t.w - Y₀ (d.f 2) t.p + Y₀ (d.f 2) t.xy + Y₀ (d.f 3) t.w + 2*Y₀ (d.f 3) t.p + Y₀ (d.f 3) t.q + Y₀ (d.f 3) t.xx + Y₀ t.w t.w + Y₀ t.w t.xy + Y₀ t.w t.yx - Y₀ t.w t.yy + 2*Y₀ t.p t.p + 2*Y₀ t.p t.q + Y₀ t.p t.xx - Y₀ t.p t.xy + Y₀ t.q t.q + Y₀ t.q t.xx - Y₀ t.q t.yx + Y₀ t.q t.yy + Y₀ t.xx t.xy - 1),?_⟩
  simp only [totalA,totalB,totalC,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,pointX,pointY,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega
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
lemma checkedA11
    (t : Raised d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true)
    (hi : (2:ℤ) ∣ i-1) (hj : (2:ℤ) ∣ j-0)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (512:ℤ) ∣ t.totalA := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (-1) 128 (d.d3) (by decide))
     (liftEq (-1) 128 (d.d4) (by decide))
    ) (dvd_add (nullEq (192) (krZero d 1 (by decide) (by decide)))
     (nullEq (-96) (d.fx 1 (by decide) (by decide)))
    )) (dvd_add (dvd_add (nullEq (192) (d.fy 1 (by decide) (by decide)))
     (nullEq (192) (krZero d 2 (by decide) (by decide)))
    ) (dvd_add (nullEq (-64) (d.fy 2 (by decide) (by decide)))
     (dvd_add (nullEq (-224) (d.fy 3 (by decide) (by decide)))
     (liftEq (32) 2 (t.ux (d.f 1)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (32) 2 (t.vy (d.f 1)) (by decide))
     (liftEq (-64) 2 (t.a1 (d.f 1)) (by decide))
    ) (dvd_add (liftEq (-32) 2 (t.a2 (d.f 1)) (by decide))
     (dvd_add (liftEq (32) 2 (t.b1 (d.f 1)) (by decide))
     (liftEq (-64) 2 (t.b2 (d.f 1)) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-96) 2 (t.ux (d.f 2)) (by decide))
     (liftEq (-32) 2 (t.vy (d.f 2)) (by decide))
    ) (dvd_add (liftEq (-32) 2 (t.b1 (d.f 2)) (by decide))
     (dvd_add (liftEq (-64) 2 (t.b2 (d.f 2)) (by decide))
     (nullEq (224) (d.ex (d.f 3)))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (nullEq (-224) (d.ey (d.f 3)))
     (liftEq (-32) 2 (t.ux (d.f 3)) (by decide))
    ) (dvd_add (liftEq (-32) 2 (t.vy (d.f 3)) (by decide))
     (liftEq (-32) 2 (t.b1 (d.f 3)) (by decide))
    )) (dvd_add (dvd_add (nullEq (-64) (d.ex t.w))
     (nullEq (-64) (d.ey t.w))
    ) (dvd_add (liftEq (-128) 2 (t.ux t.w) (by decide))
     (dvd_add (nullEq (192) ((adjacent t.adj t.w).1))
     (nullEq (-192) ((adjacent t.adj t.w).2))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-64) 2 (t.a2 t.w) (by decide))
     (liftEq (-1) 256 ((Mh t.w).2) (by decide))
    ) (dvd_add (nullEq (128) (d.ex t.p))
     (dvd_add (liftEq (-128) 2 (t.ux t.p) (by decide))
     (liftEq (-64) 2 (t.vy t.p) (by decide))
    ))) (dvd_add (dvd_add (nullEq (128) ((adjacent t.adj t.p).2))
     (liftEq (-64) 2 (t.a1 t.p) (by decide))
    ) (dvd_add (liftEq (-64) 2 (t.a2 t.p) (by decide))
     (dvd_add (nullEq (128) (d.ex t.q))
     (liftEq (64) 2 (t.ux t.q) (by decide))
    )))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (nullEq (128) ((adjacent t.adj t.q).1))
     (nullEq (-128) ((adjacent t.adj t.q).2))
    ) (dvd_add (liftEq (-64) 2 (t.a1 t.q) (by decide))
     (nullEq (-256) (d.ex t.xx))
    )) (dvd_add (dvd_add (nullEq (-256) ((adjacent t.adj t.xx).1))
     (liftEq (-64) 2 (t.a1 t.xx) (by decide))
    ) (dvd_add (liftEq (-64) 2 (t.b1 t.xx) (by decide))
     (dvd_add (liftEq (-64) 2 (t.b2 t.xx) (by decide))
     (nullEq (-128) (d.ex t.xy))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-128) 2 (t.ux t.xy) (by decide))
     (nullEq (-128) ((adjacent t.adj t.xy).1))
    ) (dvd_add (nullEq (-256) ((adjacent t.adj t.xy).2))
     (dvd_add (liftEq (-32) 2 (t.a1 t.xy) (by decide))
     (liftEq (-64) 2 (t.a2 t.xy) (by decide))
    ))) (dvd_add (dvd_add (liftEq (32) 2 (t.b1 t.xy) (by decide))
     (liftEq (-32) 2 (t.b2 t.xy) (by decide))
    ) (dvd_add (nullEq (128) (d.ex t.yx))
     (dvd_add (nullEq (-128) (d.ey t.yx))
     (liftEq (-128) 2 (t.ux t.yx) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (64) 2 (t.vy t.yx) (by decide))
     (nullEq (128) ((adjacent t.adj t.yx).1))
    ) (dvd_add (nullEq (-256) ((adjacent t.adj t.yx).2))
     (liftEq (32) 2 (t.a1 t.yx) (by decide))
    )) (dvd_add (dvd_add (liftEq (-64) 2 (t.a2 t.yx) (by decide))
     (liftEq (-32) 2 (t.b1 t.yx) (by decide))
    ) (dvd_add (liftEq (32) 2 (t.b2 t.yx) (by decide))
     (dvd_add (liftEq (-4) 64 ((strong hM 1 0 hi hj (initF d 1 (by decide))).1) (by decide))
     (liftEq (2) 64 ((strong hM 1 0 hi hj (initF d 1 (by decide))).2) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (1) 128 ((weak hM 1 0 hi hj t.w).1) (by decide))
     (liftEq (1) 128 ((weak hM 1 0 hi hj t.w).2) (by decide))
    ) (dvd_add (liftEq (-1) 128 ((weak hM 1 0 hi hj t.p).1) (by decide))
     (dvd_add (liftEq (-2) 128 ((weak hM 1 0 hi hj t.p).2) (by decide))
     (liftEq (1) 128 ((weak hM 1 0 hi hj t.q).1) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-1) 128 ((weak hM 1 0 hi hj t.q).2) (by decide))
     (liftEq (-4) 64 ((strong hM 1 0 hi hj (init0 d.hn Mh)).1) (by decide))
    ) (dvd_add (liftEq (-4) 64 ((strong hM 1 0 hi hj (init0 d.hn Mh)).2) (by decide))
     (dvd_add (liftEq (-4) 64 ((strong hM 1 0 hi hj (init0 d.hn Mg)).1) (by decide))
     (liftEq (-4) 64 ((strong hM 1 0 hi hj (init0 d.hn Mg)).2) (by decide))
    )))))))
  refine ⟨u+(0 + d.m 2 + 3*d.m 4 + 3*d.m 5 + 3*d.m 6 + 2*d.m 7 + d.k 2 + d.k 3 + 4*d.k 4 - d.k 5 + d.k 6 + 3*K₀ (d.f 1) t.w + 2*K₀ (d.f 1) t.q - 2*K₀ (d.f 1) t.xx - 2*K₀ (d.f 1) t.xy - K₀ (d.f 1) t.yy + K₀ (d.f 2) t.w - K₀ (d.f 2) t.p - K₀ (d.f 2) t.q + K₀ (d.f 2) t.xy - K₀ (d.f 2) t.yy + 2*K₀ (d.f 3) t.w - K₀ (d.f 3) t.p + K₀ (d.f 3) t.q - 2*K₀ (d.f 3) t.xy - 2*K₀ (d.f 3) t.yx + 2*K₀ t.w t.w - K₀ t.w t.p - K₀ t.w t.q + K₀ t.w t.yx - K₀ t.p t.p - K₀ t.p t.xx - 5*K₀ t.p t.xy - 4*K₀ t.p t.yx + K₀ t.q t.q - K₀ t.q t.xx - K₀ t.q t.xy - K₀ t.xx t.xx - K₀ t.xx t.yy - K₀ t.xy t.xy + K₀ t.yx t.yy + X₀ (d.f 1) t.w + 3*X₀ (d.f 1) t.p + 2*X₀ (d.f 1) t.q + X₀ (d.f 1) t.xx + X₀ (d.f 1) t.xy + 3*X₀ (d.f 2) t.w + 2*X₀ (d.f 3) t.w + 3*X₀ (d.f 3) t.p + X₀ (d.f 3) t.q + X₀ (d.f 3) t.xx + X₀ (d.f 3) t.xy + 2*X₀ t.w t.w + X₀ t.w t.p + X₀ t.w t.q + X₀ t.w t.xy + X₀ t.w t.yx + 2*X₀ t.p t.p + 3*X₀ t.p t.q + X₀ t.p t.xx + X₀ t.p t.xy + X₀ t.q t.xy + X₀ t.q t.yx - Y₀ (d.f 1) t.w + 2*Y₀ (d.f 1) t.q + Y₀ (d.f 1) t.xx + 2*Y₀ (d.f 2) t.w + Y₀ (d.f 2) t.q + 2*Y₀ (d.f 3) t.w + 2*Y₀ (d.f 3) t.p + Y₀ (d.f 3) t.q + Y₀ (d.f 3) t.xx + Y₀ t.w t.w - Y₀ t.w t.yx + Y₀ t.p t.p + 2*Y₀ t.p t.q + Y₀ t.p t.xx + Y₀ t.p t.yx + Y₀ t.q t.xx + Y₀ t.q t.xy),?_⟩
  simp only [totalA,totalB,totalC,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,pointX,pointY,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma checkedB11
    (t : Raised d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true)
    (hi : (2:ℤ) ∣ i-1) (hj : (2:ℤ) ∣ j-0)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (512:ℤ) ∣ t.totalB := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (1) 128 (d.d4) (by decide))
     (dvd_add (nullEq (-192) (d.fy 1 (by decide) (by decide)))
     (nullEq (128) (krZero d 2 (by decide) (by decide)))
    )) (dvd_add (nullEq (64) (d.fy 2 (by decide) (by decide)))
     (dvd_add (nullEq (128) (krZero d 3 (by decide) (by decide)))
     (nullEq (64) (d.fy 3 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (liftEq (-96) 2 (t.ux (d.f 1)) (by decide))
     (dvd_add (liftEq (32) 2 (t.vy (d.f 1)) (by decide))
     (liftEq (-64) 2 (t.a1 (d.f 1)) (by decide))
    )) (dvd_add (dvd_add (liftEq (48) 2 (t.b1 (d.f 1)) (by decide))
     (liftEq (-48) 2 (t.b2 (d.f 1)) (by decide))
    ) (dvd_add (liftEq (32) 2 (t.ux (d.f 2)) (by decide))
     (liftEq (-96) 2 (t.vy (d.f 2)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (16) 2 (t.a1 (d.f 2)) (by decide))
     (dvd_add (liftEq (-48) 2 (t.a2 (d.f 2)) (by decide))
     (liftEq (32) 2 (t.b1 (d.f 2)) (by decide))
    )) (dvd_add (liftEq (16) 2 (t.b2 (d.f 2)) (by decide))
     (dvd_add (nullEq (64) (d.ex (d.f 3)))
     (liftEq (96) 2 (t.ux (d.f 3)) (by decide))
    ))) (dvd_add (dvd_add (liftEq (64) 2 (t.vy (d.f 3)) (by decide))
     (dvd_add (liftEq (16) 2 (t.a1 (d.f 3)) (by decide))
     (liftEq (32) 2 (t.b1 (d.f 3)) (by decide))
    )) (dvd_add (dvd_add (liftEq (-64) 2 (t.b2 (d.f 3)) (by decide))
     (nullEq (-256) (d.ey t.w))
    ) (dvd_add (liftEq (64) 2 (t.ux t.w) (by decide))
     (liftEq (-128) 2 (t.vy t.w) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (nullEq (-256) ((adjacent t.adj t.w).1))
     (dvd_add (nullEq (-256) ((adjacent t.adj t.w).2))
     (liftEq (32) 2 (t.a1 t.w) (by decide))
    )) (dvd_add (liftEq (32) 2 (t.a2 t.w) (by decide))
     (dvd_add (liftEq (-64) 2 (t.b1 t.w) (by decide))
     (liftEq (-32) 2 (t.b2 t.w) (by decide))
    ))) (dvd_add (dvd_add (nullEq (128) (d.ex t.p))
     (dvd_add (nullEq (128) (d.ey t.p))
     (nullEq (-256) ((adjacent t.adj t.p).1))
    )) (dvd_add (dvd_add (nullEq (-128) ((adjacent t.adj t.p).2))
     (liftEq (-32) 2 (t.a1 t.p) (by decide))
    ) (dvd_add (liftEq (32) 2 (t.a2 t.p) (by decide))
     (liftEq (-32) 2 (t.b1 t.p) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (nullEq (128) (d.ex t.q))
     (dvd_add (nullEq (-128) (d.ey t.q))
     (liftEq (-64) 2 (t.vy t.q) (by decide))
    )) (dvd_add (nullEq (-256) ((adjacent t.adj t.q).1))
     (dvd_add (nullEq (-128) ((adjacent t.adj t.q).2))
     (liftEq (32) 2 (t.a1 t.q) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-32) 2 (t.b1 t.q) (by decide))
     (dvd_add (liftEq (-32) 2 (t.b2 t.q) (by decide))
     (nullEq (192) (d.ex t.xx))
    )) (dvd_add (dvd_add (nullEq (-64) (d.ey t.xx))
     (liftEq (32) 2 (t.ux t.xx) (by decide))
    ) (dvd_add (nullEq (-256) ((adjacent t.adj t.xx).1))
     (nullEq (-64) ((adjacent t.adj t.xx).2))
    )))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (-64) 2 (t.a1 t.xx) (by decide))
     (dvd_add (liftEq (-16) 2 (t.a2 t.xx) (by decide))
     (liftEq (-1) 256 ((Mh t.xx).2) (by decide))
    )) (dvd_add (liftEq (-48) 2 (t.b1 t.xx) (by decide))
     (dvd_add (liftEq (-64) 2 (t.b2 t.xx) (by decide))
     (nullEq (-192) (d.ex t.xy))
    ))) (dvd_add (dvd_add (nullEq (64) (d.ey t.xy))
     (dvd_add (liftEq (96) 2 (t.ux t.xy) (by decide))
     (liftEq (-128) 2 (t.vy t.xy) (by decide))
    )) (dvd_add (dvd_add (nullEq (-192) ((adjacent t.adj t.xy).2))
     (liftEq (-48) 2 (t.a2 t.xy) (by decide))
    ) (dvd_add (liftEq (-1) 256 ((Mh t.xy).2) (by decide))
     (liftEq (48) 2 (t.b1 t.xy) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (-96) 2 (t.ux t.yx) (by decide))
     (dvd_add (liftEq (-96) 2 (t.vy t.yx) (by decide))
     (nullEq (192) ((adjacent t.adj t.yx).1))
    )) (dvd_add (nullEq (192) ((adjacent t.adj t.yx).2))
     (dvd_add (liftEq (48) 2 (t.a1 t.yx) (by decide))
     (liftEq (48) 2 (t.a2 t.yx) (by decide))
    ))) (dvd_add (dvd_add (liftEq (48) 2 (t.b2 t.yx) (by decide))
     (dvd_add (nullEq (-256) (d.ey t.yy))
     (liftEq (96) 2 (t.ux t.yy) (by decide))
    )) (dvd_add (dvd_add (liftEq (-32) 2 (t.vy t.yy) (by decide))
     (nullEq (-192) ((adjacent t.adj t.yy).1))
    ) (dvd_add (nullEq (-192) ((adjacent t.adj t.yy).2))
     (liftEq (-48) 2 (t.a1 t.yy) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (liftEq (-48) 2 (t.a2 t.yy) (by decide))
     (dvd_add (liftEq (-48) 2 (t.b2 t.yy) (by decide))
     (liftEq (-2) 128 (Tail.boundary t.toLift) (by decide))
    )) (dvd_add (liftEq (-4) 64 ((strong hM 1 0 hi hj (initF d 1 (by decide))).1) (by decide))
     (dvd_add (liftEq (-2) 64 ((strong hM 1 0 hi hj (initF d 1 (by decide))).2) (by decide))
     (liftEq (-2) 128 ((weak hM 1 0 hi hj t.p).2) (by decide))
    ))) (dvd_add (dvd_add (liftEq (-2) 128 ((weak hM 1 0 hi hj t.q).2) (by decide))
     (dvd_add (liftEq (-2) 64 ((strong hM 1 0 hi hj (init0 d.hn Ml)).2) (by decide))
     (liftEq (1) 64 ((strong hL 0 1 hk hl (init0 d.hn Ml)).1) (by decide))
    )) (dvd_add (dvd_add (liftEq (3) 64 ((strong hL 0 1 hk hl (init0 d.hn Ml)).2) (by decide))
     (liftEq (-1) 64 ((strong hR 0 1 hm hn (init0 d.hn Ml)).1) (by decide))
    ) (dvd_add (liftEq (-3) 64 ((strong hR 0 1 hm hn (init0 d.hn Ml)).2) (by decide))
     (liftEq (2) 64 ((strong hM 1 0 hi hj (init0 d.hn Mh)).2) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (liftEq (3) 64 ((strong hL 0 1 hk hl (init0 d.hn Mh)).1) (by decide))
     (dvd_add (liftEq (3) 64 ((strong hL 0 1 hk hl (init0 d.hn Mh)).2) (by decide))
     (liftEq (-2) 64 ((strong hR 0 1 hm hn (init0 d.hn Mh)).1) (by decide))
    )) (dvd_add (liftEq (3) 64 ((strong hR 0 1 hm hn (init0 d.hn Mh)).2) (by decide))
     (dvd_add (liftEq (2) 64 ((strong hM 1 0 hi hj (init0 d.hn Mg)).1) (by decide))
     (liftEq (2) 64 ((strong hL 0 1 hk hl (init0 d.hn Mg)).1) (by decide))
    ))) (dvd_add (dvd_add (liftEq (1) 64 ((strong hL 0 1 hk hl (init0 d.hn Mg)).2) (by decide))
     (dvd_add (liftEq (2) 64 ((strong hR 0 1 hm hn (init0 d.hn Mg)).1) (by decide))
     (liftEq (-1) 64 ((strong hR 0 1 hm hn (init0 d.hn Mg)).2) (by decide))
    )) (dvd_add (dvd_add (liftEq (-2) 64 ((strong hM 1 0 hi hj (init0 d.hn Mt)).1) (by decide))
     (liftEq (3) 64 ((strong hL 0 1 hk hl (init0 d.hn Mt)).2) (by decide))
    ) (dvd_add (liftEq (3) 64 ((strong hR 0 1 hm hn (init0 d.hn Mt)).1) (by decide))
     (liftEq (2) 64 ((strong hR 0 1 hm hn (init0 d.hn Mt)).2) (by decide))
    )))))))
  refine ⟨u+(0 + d.m 2 + d.m 4 + d.m 5 + d.m 7 + 2*d.k 3 + 2*d.k 4 + 3*d.k 6 + 4*K₀ (d.f 1) t.w - 2*K₀ (d.f 1) t.p + 2*K₀ (d.f 1) t.q + K₀ (d.f 2) t.p - K₀ (d.f 2) t.q + K₀ (d.f 2) t.xy + K₀ (d.f 2) t.yy + K₀ (d.f 3) t.w + 3*K₀ (d.f 3) t.p + 3*K₀ (d.f 3) t.q - K₀ (d.f 3) t.xy - K₀ (d.f 3) t.yy + 2*K₀ t.w t.w - 2*K₀ t.w t.q + 4*K₀ t.w t.xy - 2*K₀ t.w t.yx + 3*K₀ t.w t.yy + K₀ t.p t.p + K₀ t.p t.q - K₀ t.p t.xy - K₀ t.p t.yx - 2*K₀ t.p t.yy - 4*K₀ t.q t.xy - 2*K₀ t.q t.yy + K₀ t.xx t.yx - K₀ t.xx t.yy + 2*K₀ t.xy t.yx + K₀ t.yx t.yy + 2*X₀ (d.f 1) t.p - X₀ (d.f 2) t.w - X₀ (d.f 2) t.p - X₀ (d.f 2) t.xx + X₀ (d.f 2) t.yx - X₀ (d.f 2) t.yy - 2*X₀ (d.f 3) t.w + X₀ (d.f 3) t.q - X₀ t.w t.xy + X₀ t.w t.yx - X₀ t.w t.yy + X₀ t.p t.p - X₀ t.p t.q + X₀ t.p t.xx - X₀ t.p t.yx + X₀ t.p t.yy + X₀ t.q t.q + X₀ t.q t.xy - X₀ t.q t.yx + X₀ t.q t.yy + 3*Y₀ (d.f 1) t.w + Y₀ (d.f 1) t.p + 3*Y₀ (d.f 1) t.q + Y₀ (d.f 1) t.xx + Y₀ (d.f 1) t.yy + 3*Y₀ (d.f 2) t.w - Y₀ (d.f 2) t.p + Y₀ (d.f 2) t.xy + Y₀ (d.f 2) t.yy + 2*Y₀ (d.f 3) t.w + Y₀ (d.f 3) t.p + 4*Y₀ (d.f 3) t.q + Y₀ (d.f 3) t.xx + Y₀ (d.f 3) t.yy + 2*Y₀ t.w t.w + Y₀ t.w t.p + Y₀ t.w t.q + Y₀ t.w t.xy + Y₀ t.w t.yx + 2*Y₀ t.p t.p + 2*Y₀ t.p t.q + Y₀ t.p t.xx - Y₀ t.p t.xy + 2*Y₀ t.q t.q + Y₀ t.q t.xx - Y₀ t.q t.yx + Y₀ t.q t.yy + Y₀ t.xx t.xy - 1),?_⟩
  simp only [totalA,totalB,totalC,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,pointX,pointY,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega
end Raised
end
end DiatomicCube

theorem stern_diatomic_inverse_corner_upper_tests_one {n : ℕ} {d : DiatomicRay.Frame n} (t : DiatomicCube.Raised d) (Ml : DiatomicCube.Jet.Gentle t.xx)
    (Mh : DiatomicCube.Jet.Gentle t.xy) (Mg : DiatomicCube.Jet.Gentle t.yx) (Mt : DiatomicCube.Jet.Gentle t.yy)
    (ha : d.α=true)
    : (512:ℤ) ∣ t.totalA ∧ (512:ℤ) ∣ t.totalB := by
  obtain ⟨i,j,hM⟩:=t.toJet.wavePair
  obtain ⟨k,l,hL⟩:=t.toJet.auxPair t.u t.xx t.yx Ml Mg t.a1 t.b1
  obtain ⟨m,o,hR⟩:=t.toJet.auxPair t.v t.xy t.yy Mh Mt t.a2 t.b2
  obtain ⟨hj',hk,hl,hm,hn⟩:=stern_diatomic_inverse_corner_response_parities t.toJet
    Ml Mh Mg Mt i j k l m o hM hL hR
  · simp only [DiatomicCube.aa,ha,Bool.false_eq_true,if_false,if_true] at hj'
    rcases (show (2:ℤ) ∣ i-0 ∨ (2:ℤ) ∣ i-1 by omega) with hi|hi
    · have hj : (2:ℤ) ∣ j-1 := by omega
      exact ⟨DiatomicCube.Raised.checkedA10 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn,
        DiatomicCube.Raised.checkedB10 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn⟩
    · have hj : (2:ℤ) ∣ j-0 := by omega
      exact ⟨DiatomicCube.Raised.checkedA11 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn,
        DiatomicCube.Raised.checkedB11 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn⟩
