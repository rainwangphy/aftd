import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerResponseParities
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerPeriodicCoefficients
import AFTD.Kb.NumberTheory.SternDiatomicShiftedBoundaryPairing
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFirstRow
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# stern_diatomic_inverse_corner_response_sum

Topic: elementary_number_theory   Node: bc9831600204

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Lower diagonal of the inverse corner under quadrupling.

In every diatomic response lift in which both ordinary pairings on each divided second response are even on all test columns, the integer total of the 33 weighted terms that evaluate the lower corner difference is 128 modulo 256.
-/

namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 4800000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace Jet
variable {d : Frame n}
set_option linter.unusedVariables false
lemma c000
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=false)
    (hi : (2:ℤ) ∣ i-0) (hj : (2:ℤ) ∣ j-0)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (256:ℤ) ∣ (t.total-128)-16*(t.zeroRow (t.z0 0 0)-0*t.f0 (t.z0 0 0)-0*t.f1 (t.z0 0 0) + (t.oneRow (t.z1 0 0)-0*t.f1 (t.z1 0 0)+0*(t.f0 (t.z1 0 0)+t.f1 (t.z1 0 0)))) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (1) 64 (d.d3) (by decide))
     (dvd_add (eqzero (8) (kr0 d 1 (by decide) (by decide)))
     (eqzero (124) (d.fx 1 (by decide) (by decide)))
    )) (dvd_add (eqzero (120) (kr0 d 2 (by decide) (by decide)))
     (dvd_add (eqzero (64) (d.fy 2 (by decide) (by decide)))
     (eqzero (64) (kr0 d 3 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (eqzero (4) (d.fy 3 (by decide) (by decide)))
     (dvd_add (scale (-24) 1 (t.ux (d.f 1)) (by decide))
     (scale (-112) 1 (t.vy (d.f 1)) (by decide))
    )) (dvd_add (dvd_add (scale (-32) 1 (t.a1 (d.f 1)) (by decide))
     (scale (24) 1 (t.a2 (d.f 1)) (by decide))
    ) (dvd_add (scale (-56) 1 (t.b1 (d.f 1)) (by decide))
     (scale (48) 1 (t.b2 (d.f 1)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-24) 1 (t.ux (d.f 2)) (by decide))
     (dvd_add (scale (-40) 1 (t.vy (d.f 2)) (by decide))
     (scale (48) 1 (t.a1 (d.f 2)) (by decide))
    )) (dvd_add (dvd_add (scale (-32) 1 (t.a2 (d.f 2)) (by decide))
     (scale (48) 1 (t.b1 (d.f 2)) (by decide))
    ) (dvd_add (scale (-16) 1 (t.b2 (d.f 2)) (by decide))
     (eqzero (-64) (d.ex (d.f 3)))
    ))) (dvd_add (dvd_add (eqzero (28) (d.ey (d.f 3)))
     (dvd_add (scale (-128) 1 (t.ux (d.f 3)) (by decide))
     (scale (32) 1 (t.vy (d.f 3)) (by decide))
    )) (dvd_add (dvd_add (scale (-16) 1 (t.a1 (d.f 3)) (by decide))
     (scale (8) 1 (t.a2 (d.f 3)) (by decide))
    ) (dvd_add (scale (-40) 1 (t.b1 (d.f 3)) (by decide))
     (scale (16) 1 (t.b2 (d.f 3)) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (eqzero (88) (d.ex t.w))
     (dvd_add (eqzero (-8) (d.ey t.w))
     (scale (-64) 1 (t.ux t.w) (by decide))
    )) (dvd_add (scale (48) 1 (t.vy t.w) (by decide))
     (dvd_add (eqzero (40) ((adjacent t.adj t.w).1))
     (eqzero (-40) ((adjacent t.adj t.w).2))
    ))) (dvd_add (dvd_add (scale (-64) 1 (t.a1 t.w) (by decide))
     (dvd_add (scale (32) 1 (t.b1 t.w) (by decide))
     (scale (-32) 1 (t.b2 t.w) (by decide))
    )) (dvd_add (dvd_add (eqzero (64) (d.ex t.p))
     (eqzero (-64) (d.ey t.p))
    ) (dvd_add (scale (-112) 1 (t.ux t.p) (by decide))
     (scale (-16) 1 (t.vy t.p) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (-80) ((adjacent t.adj t.p).1))
     (dvd_add (eqzero (-128) ((adjacent t.adj t.p).2))
     (scale (-64) 1 (t.a1 t.p) (by decide))
    )) (dvd_add (dvd_add (scale (48) 1 (t.a2 t.p) (by decide))
     (scale (-16) 1 (t.b1 t.p) (by decide))
    ) (dvd_add (scale (-64) 1 (t.b2 t.p) (by decide))
     (eqzero (112) (d.ex t.q))
    ))) (dvd_add (dvd_add (eqzero (-64) (d.ey t.q))
     (dvd_add (scale (-64) 1 (t.ux t.q) (by decide))
     (scale (-48) 1 (t.vy t.q) (by decide))
    )) (dvd_add (dvd_add (eqzero (-96) ((adjacent t.adj t.q).1))
     (eqzero (-16) ((adjacent t.adj t.q).2))
    ) (dvd_add (scale (-32) 1 (t.a1 t.q) (by decide))
     (scale (-48) 1 (t.a2 t.q) (by decide))
    )))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (16) 1 (t.b1 t.q) (by decide))
     (dvd_add (scale (-64) 1 (t.b2 t.q) (by decide))
     (eqzero (-128) (d.ey t.xx))
    )) (dvd_add (scale (64) 1 (t.ux t.xx) (by decide))
     (dvd_add (scale (-64) 1 (t.vy t.xx) (by decide))
     (eqzero (-64) ((adjacent t.adj t.xx).1))
    ))) (dvd_add (dvd_add (scale (-32) 1 (t.a1 t.xx) (by decide))
     (dvd_add (scale (-32) 1 (t.a2 t.xx) (by decide))
     (scale (-32) 1 (t.b2 t.xx) (by decide))
    )) (dvd_add (dvd_add (eqzero (-96) (d.ex t.xy))
     (scale (48) 1 (t.ux t.xy) (by decide))
    ) (dvd_add (scale (-48) 1 (t.vy t.xy) (by decide))
     (eqzero (-48) ((adjacent t.adj t.xy).1))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (-96) ((adjacent t.adj t.xy).2))
     (dvd_add (scale (24) 1 (t.a1 t.xy) (by decide))
     (scale (-24) 1 (t.a2 t.xy) (by decide))
    )) (dvd_add (dvd_add (scale (-1) 128 ((Mh t.xy).1) (by decide))
     (scale (48) 1 (t.b1 t.xy) (by decide))
    ) (dvd_add (scale (24) 1 (t.b2 t.xy) (by decide))
     (eqzero (-128) (d.ex t.yx))
    ))) (dvd_add (dvd_add (scale (-16) 1 (t.ux t.yx) (by decide))
     (dvd_add (scale (112) 1 (t.vy t.yx) (by decide))
     (eqzero (16) ((adjacent t.adj t.yx).1))
    )) (dvd_add (dvd_add (eqzero (-128) ((adjacent t.adj t.yx).2))
     (scale (-56) 1 (t.a1 t.yx) (by decide))
    ) (dvd_add (scale (8) 1 (t.a2 t.yx) (by decide))
     (scale (-64) 1 (t.b1 t.yx) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (scale (-56) 1 (t.b2 t.yx) (by decide))
     (dvd_add (scale (-96) 1 (t.ux t.yy) (by decide))
     (scale (-96) 1 (t.vy t.yy) (by decide))
    )) (dvd_add (dvd_add (eqzero (96) ((adjacent t.adj t.yy).1))
     (scale (48) 1 (t.a1 t.yy) (by decide))
    ) (dvd_add (scale (48) 1 (t.a2 t.yy) (by decide))
     (scale (48) 1 (t.b2 t.yy) (by decide))
    ))) (dvd_add (dvd_add (scale (-4) 32 ((strong hM 0 0 hi hj (initF d 1 (by decide))).1) (by decide))
     (dvd_add (scale (3) 32 ((strong hM 0 0 hi hj (initF d 1 (by decide))).2) (by decide))
     (scale (1) 64 ((weak hM 0 0 hi hj t.w).1) (by decide))
    )) (dvd_add (dvd_add (scale (1) 64 ((weak hM 0 0 hi hj t.p).1) (by decide))
     (scale (1) 64 ((weak hM 0 0 hi hj t.q).1) (by decide))
    ) (dvd_add (scale (-2) 64 ((weak hM 0 0 hi hj t.q).2) (by decide))
     (scale (-4) 32 ((strong hM 0 0 hi hj (init0 d.hn Ml)).1) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-1) 32 ((strong hL 0 1 hk hl (init0 d.hn Ml)).1) (by decide))
     (dvd_add (scale (2) 32 ((strong hL 0 1 hk hl (init0 d.hn Ml)).2) (by decide))
     (scale (-3) 32 ((strong hM 0 0 hi hj (init0 d.hn Mh)).1) (by decide))
    )) (dvd_add (dvd_add (scale (2) 32 ((strong hM 0 0 hi hj (init0 d.hn Mh)).2) (by decide))
     (scale (-2) 32 ((strong hL 0 1 hk hl (init0 d.hn Mh)).1) (by decide))
    ) (dvd_add (scale (-1) 32 ((strong hR 0 1 hm hn (init0 d.hn Mh)).1) (by decide))
     (scale (-1) 32 ((strong hR 0 1 hm hn (init0 d.hn Mh)).2) (by decide))
    ))) (dvd_add (dvd_add (scale (-1) 32 ((strong hM 0 0 hi hj (init0 d.hn Mg)).1) (by decide))
     (dvd_add (scale (3) 32 ((strong hL 0 1 hk hl (init0 d.hn Mg)).1) (by decide))
     (scale (3) 32 ((strong hL 0 1 hk hl (init0 d.hn Mg)).2) (by decide))
    )) (dvd_add (dvd_add (scale (2) 32 ((strong hR 0 1 hm hn (init0 d.hn Mg)).2) (by decide))
     (scale (2) 32 ((strong hM 0 0 hi hj (init0 d.hn Mt)).1) (by decide))
    ) (dvd_add (scale (2) 32 ((strong hR 0 1 hm hn (init0 d.hn Mt)).1) (by decide))
     (scale (3) 32 ((strong hR 0 1 hm hn (init0 d.hn Mt)).2) (by decide))
    )))))))
  refine ⟨u+(0 + d.m 3 + 2*d.m 4 + 3*d.m 5 + 2*d.m 6 + d.k 2 + d.k 3 + d.k 5 + d.k 6 + 2*K₀ (d.f 1) t.w + 3*K₀ (d.f 1) t.p - K₀ (d.f 1) t.q - 2*K₀ (d.f 1) t.yx + 3*K₀ (d.f 2) t.p + 2*K₀ (d.f 2) t.q - K₀ (d.f 2) t.xx - K₀ (d.f 2) t.xy + K₀ (d.f 2) t.yx - 2*K₀ (d.f 2) t.yy + K₀ (d.f 3) t.w - K₀ (d.f 3) t.p + 3*K₀ (d.f 3) t.q - K₀ (d.f 3) t.xx - K₀ (d.f 3) t.xy + K₀ (d.f 3) t.yx + K₀ t.w t.w - K₀ t.w t.p + 3*K₀ t.w t.yx + K₀ t.w t.yy + 2*K₀ t.p t.p + K₀ t.p t.q - K₀ t.p t.xx + 2*K₀ t.p t.xy - 3*K₀ t.p t.yx - 4*K₀ t.p t.yy + 3*K₀ t.q t.q - 3*K₀ t.q t.xx - 3*K₀ t.q t.xy + K₀ t.q t.yx - 3*K₀ t.q t.yy + K₀ t.xx t.yy + 2*K₀ t.xy t.yx + 2*K₀ t.xy t.yy - K₀ t.yx t.yx + K₀ t.yy t.yy - X₀ (d.f 1) t.w + 2*X₀ (d.f 1) t.p + X₀ (d.f 1) t.q + X₀ (d.f 1) t.yx + X₀ (d.f 2) t.w + 2*X₀ (d.f 2) t.q + X₀ (d.f 2) t.yx + X₀ (d.f 3) t.w + X₀ (d.f 3) t.q + X₀ t.w t.w + 2*X₀ t.w t.p + X₀ t.w t.q - X₀ t.w t.xx - X₀ t.w t.xy + X₀ t.w t.yy + X₀ t.p t.p + X₀ t.p t.xx + X₀ t.p t.yx - X₀ t.p t.yy + X₀ t.q t.q + X₀ t.q t.xx + X₀ t.q t.xy - X₀ t.q t.yy + X₀ t.xy t.xy + 2*Y₀ (d.f 1) t.p + Y₀ (d.f 1) t.q + Y₀ (d.f 1) t.xx + 2*Y₀ (d.f 2) t.p + 3*Y₀ (d.f 2) t.q + Y₀ (d.f 2) t.xx + Y₀ (d.f 2) t.yx + 2*Y₀ (d.f 3) t.p + 2*Y₀ (d.f 3) t.q + Y₀ (d.f 3) t.xx + Y₀ t.w t.q - Y₀ t.w t.yx + Y₀ t.w t.yy + Y₀ t.p t.p + 2*Y₀ t.p t.q - Y₀ t.p t.xy + Y₀ t.p t.yx + 2*Y₀ t.q t.q + Y₀ t.q t.xx + Y₀ t.q t.yx - Y₀ t.q t.yy),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma c001
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=false)
    (hi : (2:ℤ) ∣ i-0) (hj : (2:ℤ) ∣ j-0)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (256:ℤ) ∣ 32*(-t.f0 (t.z0 0 0)-t.f1 (t.z1 0 0)) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (eqzero (-16) (d.fy 1 (by decide) (by decide)))
     (dvd_add (eqzero (32) (kr0 d 2 (by decide) (by decide)))
     (eqzero (48) (d.fy 2 (by decide) (by decide)))
    )) (dvd_add (eqzero (-96) (kr0 d 3 (by decide) (by decide)))
     (dvd_add (eqzero (-16) (d.fy 3 (by decide) (by decide)))
     (scale (16) 1 (t.ux (d.f 2)) (by decide))
    ))) (dvd_add (dvd_add (scale (16) 1 (t.vy (d.f 2)) (by decide))
     (dvd_add (eqzero (64) (d.ey (d.f 3)))
     (scale (-64) 1 (t.ux (d.f 3)) (by decide))
    )) (dvd_add (scale (-48) 1 (t.vy (d.f 3)) (by decide))
     (dvd_add (eqzero (-128) (d.ex t.w))
     (eqzero (-32) (d.ey t.w))
    )))) (dvd_add (dvd_add (dvd_add (scale (-128) 1 (t.ux t.w) (by decide))
     (dvd_add (scale (-96) 1 (t.vy t.w) (by decide))
     (eqzero (-96) ((adjacent t.adj t.w).1))
    )) (dvd_add (scale (-64) 1 (t.a2 t.w) (by decide))
     (dvd_add (eqzero (32) (d.ex t.p))
     (eqzero (-96) (d.ey t.p))
    ))) (dvd_add (dvd_add (scale (-32) 1 (t.ux t.p) (by decide))
     (dvd_add (scale (96) 1 (t.vy t.p) (by decide))
     (eqzero (-96) (d.ey t.q))
    )) (dvd_add (scale (96) 1 (t.vy t.q) (by decide))
     (dvd_add (scale (1) 64 ((weak hM 0 0 hi hj t.w).1) (by decide))
     (scale (1) 64 ((weak hM 0 0 hi hj t.w).2) (by decide))
    )))))
  refine ⟨u+(0 - 2*K₀ (d.f 1) t.w - 2*K₀ (d.f 2) t.w - K₀ t.w t.p - K₀ t.w t.q - K₀ t.w t.xy - K₀ t.p t.p + K₀ t.p t.q + K₀ t.q t.q + X₀ (d.f 1) t.w + X₀ (d.f 2) t.w + 2*X₀ (d.f 3) t.w + X₀ t.w t.w + X₀ t.w t.q + Y₀ (d.f 1) t.w + Y₀ (d.f 3) t.w + Y₀ t.w t.w - Y₀ t.w t.p - Y₀ t.w t.q),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma c002
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=false)
    (hi : (2:ℤ) ∣ i-0) (hj : (2:ℤ) ∣ j-0)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (256:ℤ) ∣ 32*(-t.f1 (t.z0 0 0)+(t.f0 (t.z1 0 0)+t.f1 (t.z1 0 0))) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (eqzero (48) (d.fy 1 (by decide) (by decide)))
     (eqzero (-96) (kr0 d 2 (by decide) (by decide)))
    ) (dvd_add (eqzero (48) (d.fy 2 (by decide) (by decide)))
     (dvd_add (eqzero (-96) (kr0 d 3 (by decide) (by decide)))
     (eqzero (48) (d.fy 3 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (scale (-48) 1 (t.ux (d.f 2)) (by decide))
     (scale (112) 1 (t.vy (d.f 2)) (by decide))
    ) (dvd_add (scale (96) 1 (t.ux (d.f 3)) (by decide))
     (dvd_add (scale (-48) 1 (t.vy (d.f 3)) (by decide))
     (eqzero (32) (d.ex t.w))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (-128) (d.ey t.w))
     (scale (-32) 1 (t.ux t.w) (by decide))
    ) (dvd_add (scale (-128) 1 (t.vy t.w) (by decide))
     (dvd_add (eqzero (-96) ((adjacent t.adj t.w).1))
     (eqzero (-64) ((adjacent t.adj t.w).2))
    ))) (dvd_add (dvd_add (eqzero (32) (d.ey t.p))
     (dvd_add (scale (-32) 1 (t.vy t.p) (by decide))
     (eqzero (96) (d.ex t.q))
    )) (dvd_add (scale (-96) 1 (t.ux t.q) (by decide))
     (dvd_add (scale (-2) 64 (Tail.boundary t.toLift) (by decide))
     (scale (1) 64 ((weak hM 0 0 hi hj t.w).2) (by decide))
    )))))
  refine ⟨u+(0 - d.m 4 - d.m 5 - d.m 6 + 2*d.k 4 + 2*d.k 5 - 2*K₀ (d.f 2) t.w - K₀ (d.f 2) t.p + K₀ (d.f 2) t.q + K₀ (d.f 3) t.p - K₀ (d.f 3) t.q + K₀ t.w t.w - K₀ t.w t.p - 3*K₀ t.w t.q - 3*K₀ t.p t.q - X₀ (d.f 3) t.w + X₀ t.w t.q + Y₀ (d.f 1) t.w + Y₀ (d.f 3) t.w + Y₀ t.w t.w - 1),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

end Jet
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace Jet
variable {d : Frame n}
set_option linter.unusedVariables false
lemma c010
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=false)
    (hi : (2:ℤ) ∣ i-1) (hj : (2:ℤ) ∣ j-0)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (256:ℤ) ∣ (t.total-128)-16*(t.zeroRow (t.z0 1 0)-1*t.f0 (t.z0 1 0)-0*t.f1 (t.z0 1 0) + (t.oneRow (t.z1 1 0)-1*t.f1 (t.z1 1 0)+0*(t.f0 (t.z1 1 0)+t.f1 (t.z1 1 0)))) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (1) 64 (d.d3) (by decide))
     (dvd_add (eqzero (72) (kr0 d 1 (by decide) (by decide)))
     (eqzero (92) (d.fx 1 (by decide) (by decide)))
    )) (dvd_add (eqzero (120) (d.fy 1 (by decide) (by decide)))
     (dvd_add (eqzero (72) (kr0 d 2 (by decide) (by decide)))
     (eqzero (120) (d.fy 2 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (eqzero (-112) (kr0 d 3 (by decide) (by decide)))
     (dvd_add (eqzero (-36) (d.fy 3 (by decide) (by decide)))
     (scale (8) 1 (t.ux (d.f 1)) (by decide))
    )) (dvd_add (dvd_add (scale (80) 1 (t.vy (d.f 1)) (by decide))
     (scale (-32) 1 (t.a1 (d.f 1)) (by decide))
    ) (dvd_add (scale (24) 1 (t.a2 (d.f 1)) (by decide))
     (scale (-56) 1 (t.b1 (d.f 1)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (48) 1 (t.b2 (d.f 1)) (by decide))
     (dvd_add (scale (-80) 1 (t.ux (d.f 2)) (by decide))
     (scale (-16) 1 (t.vy (d.f 2)) (by decide))
    )) (dvd_add (dvd_add (scale (48) 1 (t.a1 (d.f 2)) (by decide))
     (scale (-64) 1 (t.a2 (d.f 2)) (by decide))
    ) (dvd_add (scale (48) 1 (t.b1 (d.f 2)) (by decide))
     (scale (-16) 1 (t.b2 (d.f 2)) (by decide))
    ))) (dvd_add (dvd_add (eqzero (32) (d.ex (d.f 3)))
     (dvd_add (eqzero (92) (d.ey (d.f 3)))
     (scale (-112) 1 (t.ux (d.f 3)) (by decide))
    )) (dvd_add (dvd_add (scale (-56) 1 (t.vy (d.f 3)) (by decide))
     (scale (48) 1 (t.a1 (d.f 3)) (by decide))
    ) (dvd_add (scale (-8) 1 (t.a2 (d.f 3)) (by decide))
     (scale (8) 1 (t.b1 (d.f 3)) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (scale (48) 1 (t.b2 (d.f 3)) (by decide))
     (dvd_add (eqzero (24) (d.ex t.w))
     (eqzero (104) (d.ey t.w))
    )) (dvd_add (dvd_add (scale (-64) 1 (t.ux t.w) (by decide))
     (scale (64) 1 (t.vy t.w) (by decide))
    ) (dvd_add (eqzero (56) ((adjacent t.adj t.w).1))
     (eqzero (120) ((adjacent t.adj t.w).2))
    ))) (dvd_add (dvd_add (scale (-64) 1 (t.a1 t.w) (by decide))
     (dvd_add (scale (-32) 1 (t.a2 t.w) (by decide))
     (scale (32) 1 (t.b2 t.w) (by decide))
    )) (dvd_add (dvd_add (eqzero (-48) (d.ex t.p))
     (eqzero (-48) (d.ey t.p))
    ) (dvd_add (scale (64) 1 (t.ux t.p) (by decide))
     (scale (32) 1 (t.vy t.p) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (48) ((adjacent t.adj t.p).1))
     (dvd_add (scale (-64) 1 (t.a1 t.p) (by decide))
     (scale (-48) 1 (t.a2 t.p) (by decide))
    )) (dvd_add (dvd_add (scale (16) 1 (t.b1 t.p) (by decide))
     (scale (-64) 1 (t.b2 t.p) (by decide))
    ) (dvd_add (eqzero (112) (d.ex t.q))
     (eqzero (-48) (d.ey t.q))
    ))) (dvd_add (dvd_add (scale (-64) 1 (t.vy t.q) (by decide))
     (dvd_add (eqzero (-32) ((adjacent t.adj t.q).1))
     (eqzero (112) ((adjacent t.adj t.q).2))
    )) (dvd_add (dvd_add (scale (-32) 1 (t.a1 t.q) (by decide))
     (scale (16) 1 (t.a2 t.q) (by decide))
    ) (dvd_add (scale (16) 1 (t.b1 t.q) (by decide))
     (eqzero (-128) (d.ey t.xx))
    )))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (64) 1 (t.ux t.xx) (by decide))
     (dvd_add (scale (-64) 1 (t.vy t.xx) (by decide))
     (eqzero (-64) ((adjacent t.adj t.xx).1))
    )) (dvd_add (dvd_add (scale (-32) 1 (t.a1 t.xx) (by decide))
     (scale (-32) 1 (t.a2 t.xx) (by decide))
    ) (dvd_add (scale (-32) 1 (t.b2 t.xx) (by decide))
     (eqzero (-96) (d.ex t.xy))
    ))) (dvd_add (dvd_add (eqzero (-128) (d.ey t.xy))
     (dvd_add (scale (48) 1 (t.ux t.xy) (by decide))
     (scale (80) 1 (t.vy t.xy) (by decide))
    )) (dvd_add (dvd_add (eqzero (-48) ((adjacent t.adj t.xy).1))
     (eqzero (-96) ((adjacent t.adj t.xy).2))
    ) (dvd_add (scale (24) 1 (t.a1 t.xy) (by decide))
     (scale (-24) 1 (t.a2 t.xy) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-1) 128 ((Mh t.xy).1) (by decide))
     (dvd_add (scale (48) 1 (t.b1 t.xy) (by decide))
     (scale (24) 1 (t.b2 t.xy) (by decide))
    )) (dvd_add (dvd_add (eqzero (-128) (d.ex t.yx))
     (eqzero (-128) (d.ey t.yx))
    ) (dvd_add (scale (-16) 1 (t.ux t.yx) (by decide))
     (scale (-16) 1 (t.vy t.yx) (by decide))
    ))) (dvd_add (dvd_add (eqzero (16) ((adjacent t.adj t.yx).1))
     (dvd_add (eqzero (-128) ((adjacent t.adj t.yx).2))
     (scale (-56) 1 (t.a1 t.yx) (by decide))
    )) (dvd_add (dvd_add (scale (8) 1 (t.a2 t.yx) (by decide))
     (scale (-64) 1 (t.b1 t.yx) (by decide))
    ) (dvd_add (scale (-56) 1 (t.b2 t.yx) (by decide))
     (scale (-96) 1 (t.ux t.yy) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (scale (-96) 1 (t.vy t.yy) (by decide))
     (dvd_add (eqzero (96) ((adjacent t.adj t.yy).1))
     (scale (48) 1 (t.a1 t.yy) (by decide))
    )) (dvd_add (dvd_add (scale (48) 1 (t.a2 t.yy) (by decide))
     (scale (48) 1 (t.b2 t.yy) (by decide))
    ) (dvd_add (scale (-2) 64 (Tail.boundary t.toLift) (by decide))
     (scale (2) 32 ((strong hM 1 0 hi hj (initF d 1 (by decide))).1) (by decide))
    ))) (dvd_add (dvd_add (scale (3) 32 ((strong hM 1 0 hi hj (initF d 1 (by decide))).2) (by decide))
     (dvd_add (scale (1) 64 ((weak hM 1 0 hi hj t.w).1) (by decide))
     (scale (1) 64 ((weak hM 1 0 hi hj t.p).1) (by decide))
    )) (dvd_add (dvd_add (scale (-2) 64 ((weak hM 1 0 hi hj t.p).2) (by decide))
     (scale (1) 64 ((weak hM 1 0 hi hj t.q).1) (by decide))
    ) (dvd_add (scale (-2) 64 ((weak hM 1 0 hi hj t.q).2) (by decide))
     (scale (-4) 32 ((strong hM 1 0 hi hj (init0 d.hn Ml)).1) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-1) 32 ((strong hL 0 1 hk hl (init0 d.hn Ml)).1) (by decide))
     (dvd_add (scale (2) 32 ((strong hL 0 1 hk hl (init0 d.hn Ml)).2) (by decide))
     (scale (-3) 32 ((strong hM 1 0 hi hj (init0 d.hn Mh)).1) (by decide))
    )) (dvd_add (dvd_add (scale (2) 32 ((strong hM 1 0 hi hj (init0 d.hn Mh)).2) (by decide))
     (scale (-2) 32 ((strong hL 0 1 hk hl (init0 d.hn Mh)).1) (by decide))
    ) (dvd_add (scale (-1) 32 ((strong hR 0 1 hm hn (init0 d.hn Mh)).1) (by decide))
     (scale (-1) 32 ((strong hR 0 1 hm hn (init0 d.hn Mh)).2) (by decide))
    ))) (dvd_add (dvd_add (scale (-1) 32 ((strong hM 1 0 hi hj (init0 d.hn Mg)).1) (by decide))
     (dvd_add (scale (3) 32 ((strong hL 0 1 hk hl (init0 d.hn Mg)).1) (by decide))
     (scale (3) 32 ((strong hL 0 1 hk hl (init0 d.hn Mg)).2) (by decide))
    )) (dvd_add (dvd_add (scale (2) 32 ((strong hR 0 1 hm hn (init0 d.hn Mg)).2) (by decide))
     (scale (2) 32 ((strong hM 1 0 hi hj (init0 d.hn Mt)).1) (by decide))
    ) (dvd_add (scale (2) 32 ((strong hR 0 1 hm hn (init0 d.hn Mt)).1) (by decide))
     (scale (3) 32 ((strong hR 0 1 hm hn (init0 d.hn Mt)).2) (by decide))
    )))))))
  refine ⟨u+(0 + d.m 5 + d.m 6 + d.k 2 + 3*d.k 3 + 3*d.k 4 + 2*d.k 5 + d.k 6 + 5*K₀ (d.f 1) t.p + 4*K₀ (d.f 1) t.q - 2*K₀ (d.f 1) t.yx + K₀ (d.f 2) t.w + 3*K₀ (d.f 2) t.p + 2*K₀ (d.f 2) t.q - K₀ (d.f 2) t.xx - K₀ (d.f 2) t.xy - K₀ (d.f 2) t.yx - 2*K₀ (d.f 2) t.yy + 2*K₀ (d.f 3) t.w - 2*K₀ (d.f 3) t.p + K₀ (d.f 3) t.xx + K₀ (d.f 3) t.xy + K₀ (d.f 3) t.yx - 2*K₀ t.w t.p - K₀ t.w t.q + 2*K₀ t.w t.xx + K₀ t.w t.xy + 3*K₀ t.w t.yx + K₀ t.w t.yy + 6*K₀ t.p t.p + 2*K₀ t.p t.q - 3*K₀ t.p t.xx - K₀ t.p t.xy - 3*K₀ t.p t.yx - 3*K₀ t.p t.yy + K₀ t.q t.q - 3*K₀ t.q t.xx + K₀ t.q t.xy - K₀ t.q t.yx - 2*K₀ t.q t.yy + K₀ t.xx t.yy + 2*K₀ t.xy t.yx + 2*K₀ t.xy t.yy - K₀ t.yx t.yx + K₀ t.yy t.yy + X₀ (d.f 1) t.p + X₀ (d.f 1) t.yx + 2*X₀ (d.f 2) t.w + X₀ (d.f 2) t.p + 2*X₀ (d.f 2) t.q + X₀ (d.f 2) t.yx + 2*X₀ (d.f 3) t.w + X₀ (d.f 3) t.q + X₀ t.w t.w + X₀ t.w t.p + X₀ t.w t.q - X₀ t.w t.xx - X₀ t.w t.xy + X₀ t.w t.yy + X₀ t.p t.p + X₀ t.p t.q + X₀ t.p t.xx + X₀ t.p t.yx - X₀ t.p t.yy + X₀ t.q t.xx + X₀ t.q t.xy - X₀ t.q t.yy + X₀ t.xy t.xy - 2*Y₀ (d.f 1) t.w + Y₀ (d.f 1) t.p + Y₀ (d.f 1) t.xx + Y₀ (d.f 1) t.yx - 2*Y₀ (d.f 2) t.w + Y₀ (d.f 2) t.p + 2*Y₀ (d.f 2) t.q + Y₀ (d.f 2) t.xx + 2*Y₀ (d.f 2) t.yx + Y₀ (d.f 3) t.p + Y₀ (d.f 3) t.q + Y₀ (d.f 3) t.xx + Y₀ (d.f 3) t.yx - Y₀ t.w t.xy + Y₀ t.w t.yy + Y₀ t.p t.p + 2*Y₀ t.p t.q - Y₀ t.p t.xy + Y₀ t.p t.yx + Y₀ t.q t.q + Y₀ t.q t.xx + Y₀ t.q t.yx - Y₀ t.q t.yy - 1),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma c011
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=false)
    (hi : (2:ℤ) ∣ i-1) (hj : (2:ℤ) ∣ j-0)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (256:ℤ) ∣ 32*(-t.f0 (t.z0 1 0)-t.f1 (t.z1 1 0)) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (scale (-2) 64 (d.d3) (by decide))
     (dvd_add (scale (-2) 64 (d.d6) (by decide))
     (eqzero (-16) (d.fy 1 (by decide) (by decide)))
    )) (dvd_add (eqzero (-96) (kr0 d 2 (by decide) (by decide)))
     (dvd_add (eqzero (48) (d.fy 2 (by decide) (by decide)))
     (eqzero (32) (kr0 d 3 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (eqzero (-16) (d.fy 3 (by decide) (by decide)))
     (dvd_add (scale (16) 1 (t.ux (d.f 2)) (by decide))
     (scale (-112) 1 (t.vy (d.f 2)) (by decide))
    )) (dvd_add (dvd_add (eqzero (64) (d.ey (d.f 3)))
     (scale (64) 1 (t.ux (d.f 3)) (by decide))
    ) (dvd_add (scale (-48) 1 (t.vy (d.f 3)) (by decide))
     (eqzero (-128) (d.ex t.w))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (-32) (d.ey t.w))
     (dvd_add (scale (-128) 1 (t.ux t.w) (by decide))
     (scale (-96) 1 (t.vy t.w) (by decide))
    )) (dvd_add (eqzero (-96) ((adjacent t.adj t.w).1))
     (dvd_add (scale (-64) 1 (t.a2 t.w) (by decide))
     (eqzero (32) (d.ex t.p))
    ))) (dvd_add (dvd_add (eqzero (-96) (d.ey t.p))
     (dvd_add (scale (-32) 1 (t.ux t.p) (by decide))
     (scale (96) 1 (t.vy t.p) (by decide))
    )) (dvd_add (dvd_add (eqzero (-96) (d.ey t.q))
     (scale (96) 1 (t.vy t.q) (by decide))
    ) (dvd_add (scale (1) 64 ((weak hM 1 0 hi hj t.w).1) (by decide))
     (scale (1) 64 ((weak hM 1 0 hi hj t.w).2) (by decide))
    )))))
  refine ⟨u+(0 + d.k 3 - 2*K₀ (d.f 1) t.w - K₀ (d.f 2) t.w - 2*K₀ (d.f 2) t.q - K₀ (d.f 3) t.w + 2*K₀ (d.f 3) t.p - K₀ t.w t.p - K₀ t.w t.q - K₀ t.w t.xy - K₀ t.p t.p + K₀ t.p t.q + K₀ t.q t.q + X₀ (d.f 1) t.w + X₀ (d.f 2) t.w + X₀ (d.f 3) t.w + X₀ t.w t.w + X₀ t.w t.q + Y₀ (d.f 1) t.w + Y₀ (d.f 2) t.w + Y₀ (d.f 3) t.w + Y₀ t.w t.w - Y₀ t.w t.p - Y₀ t.w t.q - 1),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma c012
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=false)
    (hi : (2:ℤ) ∣ i-1) (hj : (2:ℤ) ∣ j-0)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (256:ℤ) ∣ 32*(-t.f1 (t.z0 1 0)+(t.f0 (t.z1 1 0)+t.f1 (t.z1 1 0))) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (eqzero (48) (d.fy 1 (by decide) (by decide)))
     (eqzero (-96) (kr0 d 2 (by decide) (by decide)))
    ) (dvd_add (eqzero (48) (d.fy 2 (by decide) (by decide)))
     (dvd_add (eqzero (-96) (kr0 d 3 (by decide) (by decide)))
     (eqzero (48) (d.fy 3 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (scale (-48) 1 (t.ux (d.f 2)) (by decide))
     (scale (-16) 1 (t.vy (d.f 2)) (by decide))
    ) (dvd_add (scale (-32) 1 (t.ux (d.f 3)) (by decide))
     (dvd_add (scale (-48) 1 (t.vy (d.f 3)) (by decide))
     (eqzero (32) (d.ex t.w))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (-128) (d.ey t.w))
     (scale (-32) 1 (t.ux t.w) (by decide))
    ) (dvd_add (scale (-128) 1 (t.vy t.w) (by decide))
     (dvd_add (eqzero (-96) ((adjacent t.adj t.w).1))
     (eqzero (-64) ((adjacent t.adj t.w).2))
    ))) (dvd_add (dvd_add (eqzero (32) (d.ey t.p))
     (scale (-32) 1 (t.vy t.p) (by decide))
    ) (dvd_add (eqzero (96) (d.ex t.q))
     (dvd_add (scale (-96) 1 (t.ux t.q) (by decide))
     (scale (1) 64 ((weak hM 1 0 hi hj t.w).2) (by decide))
    )))))
  refine ⟨u+(0 - K₀ (d.f 2) t.w - K₀ (d.f 2) t.p - K₀ (d.f 2) t.q - K₀ (d.f 3) t.p - K₀ (d.f 3) t.q - 2*K₀ t.w t.q - 2*K₀ t.p t.q + X₀ t.w t.q + Y₀ (d.f 1) t.w + Y₀ (d.f 2) t.w + Y₀ (d.f 3) t.w + Y₀ t.w t.w),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

end Jet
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace Jet
variable {d : Frame n}
set_option linter.unusedVariables false
lemma c100
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true)
    (hi : (2:ℤ) ∣ i-0) (hj : (2:ℤ) ∣ j-1)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (256:ℤ) ∣ (t.total-128)-16*(t.zeroRow (t.z0 0 1)-0*t.f0 (t.z0 0 1)-1*t.f1 (t.z0 0 1) + (t.oneRow (t.z1 0 1)-0*t.f1 (t.z1 0 1)+1*(t.f0 (t.z1 0 1)+t.f1 (t.z1 0 1)))) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (-1) 64 (d.d3) (by decide))
     (dvd_add (scale (-1) 64 (d.d5) (by decide))
     (eqzero (104) (kr0 d 1 (by decide) (by decide)))
    )) (dvd_add (dvd_add (eqzero (76) (d.fx 1 (by decide) (by decide)))
     (eqzero (40) (d.fy 1 (by decide) (by decide)))
    ) (dvd_add (eqzero (-24) (kr0 d 2 (by decide) (by decide)))
     (eqzero (-24) (d.fy 2 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (eqzero (96) (kr0 d 3 (by decide) (by decide)))
     (dvd_add (eqzero (-36) (d.fy 3 (by decide) (by decide)))
     (scale (24) 1 (t.ux (d.f 1)) (by decide))
    )) (dvd_add (dvd_add (scale (96) 1 (t.vy (d.f 1)) (by decide))
     (scale (-32) 1 (t.a1 (d.f 1)) (by decide))
    ) (dvd_add (scale (-40) 1 (t.a2 (d.f 1)) (by decide))
     (scale (8) 1 (t.b1 (d.f 1)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (48) 1 (t.b2 (d.f 1)) (by decide))
     (dvd_add (scale (-128) 1 (t.ux (d.f 2)) (by decide))
     (scale (88) 1 (t.vy (d.f 2)) (by decide))
    )) (dvd_add (dvd_add (scale (32) 1 (t.a1 (d.f 2)) (by decide))
     (scale (32) 1 (t.a2 (d.f 2)) (by decide))
    ) (dvd_add (scale (-16) 1 (t.b1 (d.f 2)) (by decide))
     (scale (16) 1 (t.b2 (d.f 2)) (by decide))
    ))) (dvd_add (dvd_add (eqzero (4) (d.ex (d.f 3)))
     (dvd_add (eqzero (100) (d.ey (d.f 3)))
     (scale (8) 1 (t.ux (d.f 3)) (by decide))
    )) (dvd_add (dvd_add (scale (-8) 1 (t.vy (d.f 3)) (by decide))
     (scale (-16) 1 (t.a1 (d.f 3)) (by decide))
    ) (dvd_add (scale (48) 1 (t.a2 (d.f 3)) (by decide))
     (scale (-64) 1 (t.b1 (d.f 3)) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (scale (16) 1 (t.b2 (d.f 3)) (by decide))
     (dvd_add (eqzero (8) (d.ex t.w))
     (eqzero (-40) (d.ey t.w))
    )) (dvd_add (dvd_add (scale (16) 1 (t.ux t.w) (by decide))
     (scale (-80) 1 (t.vy t.w) (by decide))
    ) (dvd_add (eqzero (-72) ((adjacent t.adj t.w).1))
     (eqzero (120) ((adjacent t.adj t.w).2))
    ))) (dvd_add (dvd_add (scale (-64) 1 (t.a1 t.w) (by decide))
     (dvd_add (scale (32) 1 (t.b1 t.w) (by decide))
     (scale (-32) 1 (t.b2 t.w) (by decide))
    )) (dvd_add (dvd_add (eqzero (96) (d.ex t.p))
     (eqzero (32) (d.ey t.p))
    ) (dvd_add (scale (-112) 1 (t.ux t.p) (by decide))
     (scale (-64) 1 (t.vy t.p) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (32) ((adjacent t.adj t.p).1))
     (dvd_add (eqzero (80) ((adjacent t.adj t.p).2))
     (scale (-64) 1 (t.a1 t.p) (by decide))
    )) (dvd_add (dvd_add (scale (-16) 1 (t.a2 t.p) (by decide))
     (scale (48) 1 (t.b1 t.p) (by decide))
    ) (dvd_add (eqzero (-128) (d.ex t.q))
     (eqzero (112) (d.ey t.q))
    ))) (dvd_add (dvd_add (scale (48) 1 (t.ux t.q) (by decide))
     (dvd_add (scale (80) 1 (t.vy t.q) (by decide))
     (eqzero (-48) ((adjacent t.adj t.q).1))
    )) (dvd_add (dvd_add (eqzero (16) ((adjacent t.adj t.q).2))
     (scale (32) 1 (t.a1 t.q) (by decide))
    ) (dvd_add (scale (-16) 1 (t.a2 t.q) (by decide))
     (scale (-16) 1 (t.b1 t.q) (by decide))
    )))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (eqzero (-128) (d.ey t.xx))
     (dvd_add (scale (64) 1 (t.ux t.xx) (by decide))
     (scale (-64) 1 (t.vy t.xx) (by decide))
    )) (dvd_add (dvd_add (eqzero (-64) ((adjacent t.adj t.xx).1))
     (eqzero (-64) ((adjacent t.adj t.xx).2))
    ) (dvd_add (scale (-32) 1 (t.a1 t.xx) (by decide))
     (scale (-32) 1 (t.a2 t.xx) (by decide))
    ))) (dvd_add (dvd_add (scale (-32) 1 (t.b2 t.xx) (by decide))
     (dvd_add (eqzero (-96) (d.ex t.xy))
     (eqzero (32) (d.ey t.xy))
    )) (dvd_add (dvd_add (scale (48) 1 (t.ux t.xy) (by decide))
     (scale (80) 1 (t.vy t.xy) (by decide))
    ) (dvd_add (eqzero (48) ((adjacent t.adj t.xy).1))
     (eqzero (-48) ((adjacent t.adj t.xy).2))
    )))) (dvd_add (dvd_add (dvd_add (scale (24) 1 (t.a1 t.xy) (by decide))
     (dvd_add (scale (-24) 1 (t.a2 t.xy) (by decide))
     (scale (-1) 128 ((Mh t.xy).1) (by decide))
    )) (dvd_add (dvd_add (scale (48) 1 (t.b1 t.xy) (by decide))
     (scale (24) 1 (t.b2 t.xy) (by decide))
    ) (dvd_add (eqzero (-128) (d.ey t.yx))
     (scale (112) 1 (t.ux t.yx) (by decide))
    ))) (dvd_add (dvd_add (scale (112) 1 (t.vy t.yx) (by decide))
     (dvd_add (eqzero (-112) ((adjacent t.adj t.yx).1))
     (eqzero (16) ((adjacent t.adj t.yx).2))
    )) (dvd_add (dvd_add (scale (-56) 1 (t.a1 t.yx) (by decide))
     (scale (8) 1 (t.a2 t.yx) (by decide))
    ) (dvd_add (scale (-64) 1 (t.b1 t.yx) (by decide))
     (scale (-56) 1 (t.b2 t.yx) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (eqzero (-128) (d.ey t.yy))
     (dvd_add (scale (-96) 1 (t.ux t.yy) (by decide))
     (scale (32) 1 (t.vy t.yy) (by decide))
    )) (dvd_add (dvd_add (eqzero (96) ((adjacent t.adj t.yy).1))
     (eqzero (96) ((adjacent t.adj t.yy).2))
    ) (dvd_add (scale (48) 1 (t.a1 t.yy) (by decide))
     (scale (48) 1 (t.a2 t.yy) (by decide))
    ))) (dvd_add (dvd_add (scale (48) 1 (t.b2 t.yy) (by decide))
     (dvd_add (scale (3) 32 ((strong hM 0 1 hi hj (initF d 1 (by decide))).1) (by decide))
     (scale (2) 32 ((strong hM 0 1 hi hj (initF d 1 (by decide))).2) (by decide))
    )) (dvd_add (dvd_add (scale (1) 64 ((weak hM 0 1 hi hj t.w).1) (by decide))
     (scale (1) 64 ((weak hM 0 1 hi hj t.w).2) (by decide))
    ) (dvd_add (scale (1) 64 ((weak hM 0 1 hi hj t.p).1) (by decide))
     (scale (1) 64 ((weak hM 0 1 hi hj t.q).1) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-4) 32 ((strong hM 0 1 hi hj (init0 d.hn Ml)).1) (by decide))
     (dvd_add (scale (-1) 32 ((strong hL 0 1 hk hl (init0 d.hn Ml)).1) (by decide))
     (scale (2) 32 ((strong hL 0 1 hk hl (init0 d.hn Ml)).2) (by decide))
    )) (dvd_add (dvd_add (scale (-3) 32 ((strong hM 0 1 hi hj (init0 d.hn Mh)).1) (by decide))
     (scale (2) 32 ((strong hM 0 1 hi hj (init0 d.hn Mh)).2) (by decide))
    ) (dvd_add (scale (-2) 32 ((strong hL 0 1 hk hl (init0 d.hn Mh)).1) (by decide))
     (scale (-1) 32 ((strong hR 0 1 hm hn (init0 d.hn Mh)).1) (by decide))
    ))) (dvd_add (dvd_add (dvd_add (scale (-1) 32 ((strong hR 0 1 hm hn (init0 d.hn Mh)).2) (by decide))
     (scale (-1) 32 ((strong hM 0 1 hi hj (init0 d.hn Mg)).1) (by decide))
    ) (dvd_add (scale (3) 32 ((strong hL 0 1 hk hl (init0 d.hn Mg)).1) (by decide))
     (scale (3) 32 ((strong hL 0 1 hk hl (init0 d.hn Mg)).2) (by decide))
    )) (dvd_add (dvd_add (scale (2) 32 ((strong hR 0 1 hm hn (init0 d.hn Mg)).2) (by decide))
     (scale (2) 32 ((strong hM 0 1 hi hj (init0 d.hn Mt)).1) (by decide))
    ) (dvd_add (scale (2) 32 ((strong hR 0 1 hm hn (init0 d.hn Mt)).1) (by decide))
     (scale (3) 32 ((strong hR 0 1 hm hn (init0 d.hn Mt)).2) (by decide))
    )))))))
  refine ⟨u+(0 + d.m 4 + d.m 7 + d.k 2 + 4*d.k 4 + d.k 5 + 2*d.k 6 + 2*K₀ (d.f 1) t.w + 3*K₀ (d.f 1) t.p + 2*K₀ (d.f 1) t.q - K₀ (d.f 1) t.xy + K₀ (d.f 1) t.yx + 2*K₀ (d.f 2) t.w - 2*K₀ (d.f 2) t.p + 2*K₀ (d.f 2) t.q + K₀ (d.f 2) t.xy + 4*K₀ (d.f 3) t.p + 5*K₀ (d.f 3) t.q - 2*K₀ (d.f 3) t.xx + 3*K₀ t.w t.w - K₀ t.w t.p - 2*K₀ t.w t.q + K₀ t.w t.xy + 3*K₀ t.w t.yx + K₀ t.w t.yy + 2*K₀ t.p t.p + 3*K₀ t.p t.q - K₀ t.p t.xx - 3*K₀ t.p t.yy + 5*K₀ t.q t.q - 4*K₀ t.q t.xx - 3*K₀ t.q t.xy + K₀ t.q t.yy + K₀ t.xx t.yy + 2*K₀ t.xy t.yx + 2*K₀ t.xy t.yy - K₀ t.yx t.yx + K₀ t.yy t.yy + X₀ (d.f 1) t.p + X₀ (d.f 1) t.q + X₀ (d.f 2) t.w - X₀ (d.f 2) t.xx - X₀ (d.f 2) t.yx + X₀ (d.f 2) t.yy + X₀ (d.f 3) t.w + 2*X₀ (d.f 3) t.p + X₀ (d.f 3) t.q + 2*X₀ t.w t.p - X₀ t.w t.xx - X₀ t.w t.xy - X₀ t.w t.yx + X₀ t.w t.yy + X₀ t.p t.p + X₀ t.p t.xx + X₀ t.p t.yx - X₀ t.p t.yy + X₀ t.q t.q + X₀ t.q t.xx + X₀ t.q t.xy - X₀ t.q t.yy + X₀ t.xy t.xy - Y₀ (d.f 1) t.q + Y₀ (d.f 1) t.xx - Y₀ (d.f 1) t.xy + Y₀ (d.f 1) t.yx - Y₀ (d.f 2) t.q + Y₀ (d.f 2) t.xx + Y₀ (d.f 3) t.w + 2*Y₀ (d.f 3) t.p + Y₀ (d.f 3) t.q + Y₀ (d.f 3) t.xx - Y₀ (d.f 3) t.xy + Y₀ (d.f 3) t.yx + Y₀ t.w t.w - Y₀ t.w t.xy - Y₀ t.w t.yx + Y₀ t.p t.q - Y₀ t.p t.xy + Y₀ t.p t.yx + Y₀ t.q t.q + Y₀ t.q t.xx + Y₀ t.q t.yx - Y₀ t.q t.yy - 1),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma c101
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true)
    (hi : (2:ℤ) ∣ i-0) (hj : (2:ℤ) ∣ j-1)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (256:ℤ) ∣ 32*(-t.f0 (t.z0 0 1)-t.f1 (t.z1 0 1)) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (scale (-2) 64 (d.d5) (by decide))
     (dvd_add (eqzero (-32) (d.fy 1 (by decide) (by decide)))
     (eqzero (64) (kr0 d 2 (by decide) (by decide)))
    )) (dvd_add (eqzero (-96) (d.fy 2 (by decide) (by decide)))
     (dvd_add (eqzero (32) (d.fy 3 (by decide) (by decide)))
     (scale (32) 1 (t.ux (d.f 2)) (by decide))
    ))) (dvd_add (dvd_add (scale (64) 1 (t.vy (d.f 2)) (by decide))
     (dvd_add (eqzero (64) (d.ex (d.f 3)))
     (eqzero (32) (d.ey (d.f 3)))
    )) (dvd_add (scale (-32) 1 (t.ux (d.f 3)) (by decide))
     (dvd_add (scale (-64) 1 (t.vy (d.f 3)) (by decide))
     (eqzero (-128) (d.ex t.w))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (32) (d.ey t.w))
     (dvd_add (scale (-128) 1 (t.ux t.w) (by decide))
     (scale (-96) 1 (t.vy t.w) (by decide))
    )) (dvd_add (eqzero (-64) ((adjacent t.adj t.w).2))
     (dvd_add (scale (-64) 1 (t.b1 t.w) (by decide))
     (eqzero (32) (d.ex t.p))
    ))) (dvd_add (dvd_add (eqzero (-96) (d.ey t.p))
     (dvd_add (scale (-32) 1 (t.ux t.p) (by decide))
     (scale (96) 1 (t.vy t.p) (by decide))
    )) (dvd_add (dvd_add (eqzero (32) (d.ey t.q))
     (scale (-32) 1 (t.vy t.q) (by decide))
    ) (dvd_add (scale (1) 64 ((weak hM 0 1 hi hj t.w).1) (by decide))
     (scale (1) 64 ((weak hM 0 1 hi hj t.w).2) (by decide))
    )))))
  refine ⟨u+(0 + d.k 5 - d.k 6 - 2*K₀ (d.f 1) t.w + K₀ (d.f 2) t.q - 2*K₀ (d.f 3) t.w - 2*K₀ (d.f 3) t.q + K₀ t.w t.w - 2*K₀ t.w t.p - 2*K₀ t.w t.q - K₀ t.w t.yx - K₀ t.p t.p + K₀ t.p t.q - K₀ t.q t.q + X₀ (d.f 1) t.w + X₀ (d.f 2) t.w + X₀ (d.f 3) t.w + X₀ t.w t.w + Y₀ (d.f 1) t.w + Y₀ (d.f 2) t.w + Y₀ (d.f 3) t.w + Y₀ t.w t.w - 1),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma c102
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true)
    (hi : (2:ℤ) ∣ i-0) (hj : (2:ℤ) ∣ j-1)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (256:ℤ) ∣ 32*(-t.f1 (t.z0 0 1)+(t.f0 (t.z1 0 1)+t.f1 (t.z1 0 1))) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (eqzero (-16) (d.fy 1 (by decide) (by decide)))
     (dvd_add (eqzero (32) (kr0 d 2 (by decide) (by decide)))
     (eqzero (112) (d.fy 2 (by decide) (by decide)))
    )) (dvd_add (eqzero (96) (kr0 d 3 (by decide) (by decide)))
     (dvd_add (eqzero (-80) (d.fy 3 (by decide) (by decide)))
     (scale (16) 1 (t.ux (d.f 2)) (by decide))
    ))) (dvd_add (dvd_add (scale (48) 1 (t.vy (d.f 2)) (by decide))
     (dvd_add (eqzero (-96) (d.ex (d.f 3)))
     (scale (-64) 1 (t.ux (d.f 3)) (by decide))
    )) (dvd_add (dvd_add (scale (80) 1 (t.vy (d.f 3)) (by decide))
     (eqzero (96) (d.ex t.w))
    ) (dvd_add (eqzero (-128) (d.ey t.w))
     (scale (-96) 1 (t.ux t.w) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (32) ((adjacent t.adj t.w).1))
     (dvd_add (eqzero (-128) ((adjacent t.adj t.w).2))
     (scale (-64) 1 (t.b1 t.w) (by decide))
    )) (dvd_add (eqzero (-128) (d.ex t.p))
     (dvd_add (eqzero (-96) (d.ey t.p))
     (scale (-128) 1 (t.ux t.p) (by decide))
    ))) (dvd_add (dvd_add (scale (96) 1 (t.vy t.p) (by decide))
     (dvd_add (eqzero (-32) (d.ex t.q))
     (eqzero (-128) (d.ey t.q))
    )) (dvd_add (dvd_add (scale (32) 1 (t.ux t.q) (by decide))
     (scale (-128) 1 (t.vy t.q) (by decide))
    ) (dvd_add (scale (-2) 64 (Tail.boundary t.toLift) (by decide))
     (scale (1) 64 ((weak hM 0 1 hi hj t.w).2) (by decide))
    )))))
  refine ⟨u+(0 - 2*d.k 4 - 2*K₀ (d.f 1) t.p - 2*K₀ (d.f 2) t.w + K₀ (d.f 2) t.q - 2*K₀ (d.f 3) t.w - K₀ (d.f 3) t.p + K₀ (d.f 3) t.q + K₀ t.w t.w - 2*K₀ t.w t.p - K₀ t.w t.yx - 2*K₀ t.p t.p + K₀ t.p t.q - 2*K₀ t.q t.q + X₀ (d.f 1) t.p + X₀ (d.f 2) t.p + X₀ (d.f 3) t.p + X₀ t.w t.w + X₀ t.w t.p + Y₀ (d.f 1) t.w + Y₀ (d.f 1) t.q + Y₀ (d.f 2) t.q + Y₀ (d.f 3) t.w + Y₀ (d.f 3) t.q + Y₀ t.w t.q - 1),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

end Jet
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace Jet
variable {d : Frame n}
set_option linter.unusedVariables false
lemma c110
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true)
    (hi : (2:ℤ) ∣ i-1) (hj : (2:ℤ) ∣ j-0)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (256:ℤ) ∣ (t.total-128)-16*(t.zeroRow (t.z0 1 0)-1*t.f0 (t.z0 1 0)-0*t.f1 (t.z0 1 0) + (t.oneRow (t.z1 1 0)-1*t.f1 (t.z1 1 0)+0*(t.f0 (t.z1 1 0)+t.f1 (t.z1 1 0)))) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (-1) 64 (d.d3) (by decide))
     (dvd_add (scale (-1) 64 (d.d5) (by decide))
     (eqzero (-88) (kr0 d 1 (by decide) (by decide)))
    )) (dvd_add (dvd_add (eqzero (44) (d.fx 1 (by decide) (by decide)))
     (eqzero (-128) (d.fy 1 (by decide) (by decide)))
    ) (dvd_add (eqzero (-8) (kr0 d 2 (by decide) (by decide)))
     (eqzero (-64) (d.fy 2 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (eqzero (80) (kr0 d 3 (by decide) (by decide)))
     (dvd_add (eqzero (84) (d.fy 3 (by decide) (by decide)))
     (scale (56) 1 (t.ux (d.f 1)) (by decide))
    )) (dvd_add (dvd_add (scale (64) 1 (t.vy (d.f 1)) (by decide))
     (scale (-32) 1 (t.a1 (d.f 1)) (by decide))
    ) (dvd_add (scale (-40) 1 (t.a2 (d.f 1)) (by decide))
     (scale (8) 1 (t.b1 (d.f 1)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-16) 1 (t.b2 (d.f 1)) (by decide))
     (dvd_add (scale (-56) 1 (t.ux (d.f 2)) (by decide))
     (scale (-112) 1 (t.vy (d.f 2)) (by decide))
    )) (dvd_add (dvd_add (scale (-32) 1 (t.a1 (d.f 2)) (by decide))
     (scale (-48) 1 (t.a2 (d.f 2)) (by decide))
    ) (dvd_add (scale (-32) 1 (t.b1 (d.f 2)) (by decide))
     (scale (48) 1 (t.b2 (d.f 2)) (by decide))
    ))) (dvd_add (dvd_add (eqzero (84) (d.ex (d.f 3)))
     (dvd_add (eqzero (-12) (d.ey (d.f 3)))
     (scale (8) 1 (t.ux (d.f 3)) (by decide))
    )) (dvd_add (dvd_add (scale (80) 1 (t.vy (d.f 3)) (by decide))
     (scale (-16) 1 (t.a1 (d.f 3)) (by decide))
    ) (dvd_add (scale (-64) 1 (t.a2 (d.f 3)) (by decide))
     (scale (-16) 1 (t.b1 (d.f 3)) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (scale (48) 1 (t.b2 (d.f 3)) (by decide))
     (dvd_add (eqzero (88) (d.ex t.w))
     (eqzero (-8) (d.ey t.w))
    )) (dvd_add (dvd_add (scale (-64) 1 (t.vy t.w) (by decide))
     (eqzero (88) ((adjacent t.adj t.w).1))
    ) (dvd_add (eqzero (-24) ((adjacent t.adj t.w).2))
     (scale (-64) 1 (t.a1 t.w) (by decide))
    ))) (dvd_add (dvd_add (scale (32) 1 (t.a2 t.w) (by decide))
     (dvd_add (scale (32) 1 (t.b2 t.w) (by decide))
     (eqzero (48) (d.ex t.p))
    )) (dvd_add (dvd_add (eqzero (64) (d.ey t.p))
     (scale (-64) 1 (t.ux t.p) (by decide))
    ) (dvd_add (scale (-96) 1 (t.vy t.p) (by decide))
     (eqzero (32) ((adjacent t.adj t.p).1))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (32) ((adjacent t.adj t.p).2))
     (dvd_add (scale (-64) 1 (t.a1 t.p) (by decide))
     (scale (-48) 1 (t.a2 t.p) (by decide))
    )) (dvd_add (dvd_add (scale (-48) 1 (t.b1 t.p) (by decide))
     (eqzero (112) (d.ex t.q))
    ) (dvd_add (eqzero (-80) (d.ey t.q))
     (scale (-64) 1 (t.vy t.q) (by decide))
    ))) (dvd_add (dvd_add (eqzero (96) ((adjacent t.adj t.q).1))
     (dvd_add (eqzero (96) ((adjacent t.adj t.q).2))
     (scale (32) 1 (t.a1 t.q) (by decide))
    )) (dvd_add (dvd_add (scale (16) 1 (t.a2 t.q) (by decide))
     (scale (-48) 1 (t.b1 t.q) (by decide))
    ) (dvd_add (eqzero (-128) (d.ey t.xx))
     (scale (64) 1 (t.ux t.xx) (by decide))
    )))))) (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (-64) 1 (t.vy t.xx) (by decide))
     (dvd_add (eqzero (-64) ((adjacent t.adj t.xx).1))
     (eqzero (-64) ((adjacent t.adj t.xx).2))
    )) (dvd_add (dvd_add (scale (-32) 1 (t.a1 t.xx) (by decide))
     (scale (-32) 1 (t.a2 t.xx) (by decide))
    ) (dvd_add (scale (-32) 1 (t.b2 t.xx) (by decide))
     (eqzero (32) (d.ex t.xy))
    ))) (dvd_add (dvd_add (eqzero (32) (d.ey t.xy))
     (dvd_add (scale (-80) 1 (t.ux t.xy) (by decide))
     (scale (80) 1 (t.vy t.xy) (by decide))
    )) (dvd_add (dvd_add (eqzero (48) ((adjacent t.adj t.xy).1))
     (eqzero (-48) ((adjacent t.adj t.xy).2))
    ) (dvd_add (scale (24) 1 (t.a1 t.xy) (by decide))
     (scale (-24) 1 (t.a2 t.xy) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-1) 128 ((Mh t.xy).1) (by decide))
     (dvd_add (scale (48) 1 (t.b1 t.xy) (by decide))
     (scale (24) 1 (t.b2 t.xy) (by decide))
    )) (dvd_add (dvd_add (eqzero (-128) (d.ex t.yx))
     (scale (-16) 1 (t.ux t.yx) (by decide))
    ) (dvd_add (scale (-16) 1 (t.vy t.yx) (by decide))
     (eqzero (-112) ((adjacent t.adj t.yx).1))
    ))) (dvd_add (dvd_add (eqzero (16) ((adjacent t.adj t.yx).2))
     (dvd_add (scale (-56) 1 (t.a1 t.yx) (by decide))
     (scale (8) 1 (t.a2 t.yx) (by decide))
    )) (dvd_add (dvd_add (scale (-64) 1 (t.b1 t.yx) (by decide))
     (scale (-56) 1 (t.b2 t.yx) (by decide))
    ) (dvd_add (eqzero (-128) (d.ey t.yy))
     (scale (-96) 1 (t.ux t.yy) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (scale (32) 1 (t.vy t.yy) (by decide))
     (dvd_add (eqzero (96) ((adjacent t.adj t.yy).1))
     (eqzero (96) ((adjacent t.adj t.yy).2))
    )) (dvd_add (dvd_add (scale (48) 1 (t.a1 t.yy) (by decide))
     (scale (48) 1 (t.a2 t.yy) (by decide))
    ) (dvd_add (scale (48) 1 (t.b2 t.yy) (by decide))
     (scale (-2) 64 (Tail.boundary t.toLift) (by decide))
    ))) (dvd_add (dvd_add (scale (3) 32 ((strong hM 1 0 hi hj (initF d 1 (by decide))).1) (by decide))
     (dvd_add (scale (1) 64 ((weak hM 1 0 hi hj t.w).1) (by decide))
     (scale (1) 64 ((weak hM 1 0 hi hj t.p).1) (by decide))
    )) (dvd_add (dvd_add (scale (-2) 64 ((weak hM 1 0 hi hj t.p).2) (by decide))
     (scale (1) 64 ((weak hM 1 0 hi hj t.q).1) (by decide))
    ) (dvd_add (scale (-2) 64 ((weak hM 1 0 hi hj t.q).2) (by decide))
     (scale (-4) 32 ((strong hM 1 0 hi hj (init0 d.hn Ml)).1) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-1) 32 ((strong hL 0 1 hk hl (init0 d.hn Ml)).1) (by decide))
     (dvd_add (scale (2) 32 ((strong hL 0 1 hk hl (init0 d.hn Ml)).2) (by decide))
     (scale (-3) 32 ((strong hM 1 0 hi hj (init0 d.hn Mh)).1) (by decide))
    )) (dvd_add (dvd_add (scale (2) 32 ((strong hM 1 0 hi hj (init0 d.hn Mh)).2) (by decide))
     (scale (-2) 32 ((strong hL 0 1 hk hl (init0 d.hn Mh)).1) (by decide))
    ) (dvd_add (scale (-1) 32 ((strong hR 0 1 hm hn (init0 d.hn Mh)).1) (by decide))
     (scale (-1) 32 ((strong hR 0 1 hm hn (init0 d.hn Mh)).2) (by decide))
    ))) (dvd_add (dvd_add (scale (-1) 32 ((strong hM 1 0 hi hj (init0 d.hn Mg)).1) (by decide))
     (dvd_add (scale (3) 32 ((strong hL 0 1 hk hl (init0 d.hn Mg)).1) (by decide))
     (scale (3) 32 ((strong hL 0 1 hk hl (init0 d.hn Mg)).2) (by decide))
    )) (dvd_add (dvd_add (scale (2) 32 ((strong hR 0 1 hm hn (init0 d.hn Mg)).2) (by decide))
     (scale (2) 32 ((strong hM 1 0 hi hj (init0 d.hn Mt)).1) (by decide))
    ) (dvd_add (scale (2) 32 ((strong hR 0 1 hm hn (init0 d.hn Mt)).1) (by decide))
     (scale (3) 32 ((strong hR 0 1 hm hn (init0 d.hn Mt)).2) (by decide))
    )))))))
  refine ⟨u+(0 + d.m 3 + 2*d.m 4 + 2*d.m 5 + d.m 6 + 2*d.k 2 + 5*d.k 4 - d.k 5 + 3*d.k 6 + K₀ (d.f 1) t.w + 6*K₀ (d.f 1) t.p + 3*K₀ (d.f 1) t.q - K₀ (d.f 1) t.xy - K₀ (d.f 1) t.yx - K₀ (d.f 1) t.yy - K₀ (d.f 2) t.p - 2*K₀ (d.f 2) t.q + K₀ (d.f 2) t.yx + 3*K₀ (d.f 3) t.p + 4*K₀ (d.f 3) t.q - K₀ (d.f 3) t.xx - K₀ (d.f 3) t.xy - K₀ (d.f 3) t.yx - K₀ t.w t.p - 2*K₀ t.w t.q + 2*K₀ t.w t.xx + 2*K₀ t.w t.xy + 3*K₀ t.w t.yx + K₀ t.w t.yy + 4*K₀ t.p t.p - 3*K₀ t.p t.xx - 3*K₀ t.p t.xy - 4*K₀ t.p t.yx - 2*K₀ t.p t.yy + K₀ t.q t.q - 2*K₀ t.q t.xx + K₀ t.q t.xy - 2*K₀ t.q t.yx + K₀ t.xx t.yy + 2*K₀ t.xy t.yx + 2*K₀ t.xy t.yy - K₀ t.yx t.yx + K₀ t.yy t.yy + X₀ (d.f 1) t.p + X₀ (d.f 1) t.yx + X₀ (d.f 2) t.w + X₀ (d.f 2) t.p + X₀ (d.f 2) t.q - X₀ (d.f 2) t.xx + X₀ (d.f 2) t.yy + 2*X₀ (d.f 3) t.p + 2*X₀ (d.f 3) t.q + X₀ (d.f 3) t.yx + X₀ t.w t.w + 2*X₀ t.w t.p - X₀ t.w t.xx + X₀ t.w t.yy + X₀ t.p t.p + X₀ t.p t.xx + X₀ t.p t.yx - X₀ t.p t.yy + X₀ t.q t.xx + X₀ t.q t.xy - X₀ t.q t.yy + X₀ t.xy t.xy + Y₀ (d.f 1) t.w + Y₀ (d.f 1) t.p + Y₀ (d.f 1) t.q + Y₀ (d.f 1) t.xx - Y₀ (d.f 1) t.xy + Y₀ (d.f 1) t.yx + 2*Y₀ (d.f 2) t.w - Y₀ (d.f 2) t.q + Y₀ (d.f 2) t.xx - Y₀ (d.f 3) t.w + 2*Y₀ (d.f 3) t.p + 2*Y₀ (d.f 3) t.q + Y₀ (d.f 3) t.xx - Y₀ (d.f 3) t.xy + Y₀ (d.f 3) t.yx + Y₀ t.w t.w + Y₀ t.w t.p - Y₀ t.w t.xy + 2*Y₀ t.p t.p + 2*Y₀ t.p t.q - Y₀ t.p t.xy + Y₀ t.p t.yx + Y₀ t.q t.q + Y₀ t.q t.xx + Y₀ t.q t.yx - Y₀ t.q t.yy - 2*1),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma c111
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true)
    (hi : (2:ℤ) ∣ i-1) (hj : (2:ℤ) ∣ j-0)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (256:ℤ) ∣ 32*(-t.f0 (t.z0 1 0)-t.f1 (t.z1 1 0)) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (-2) 64 (d.d3) (by decide))
     (scale (-2) 64 (d.d4) (by decide))
    ) (dvd_add (eqzero (32) (d.fy 1 (by decide) (by decide)))
     (eqzero (64) (kr0 d 2 (by decide) (by decide)))
    )) (dvd_add (dvd_add (eqzero (-32) (d.fy 2 (by decide) (by decide)))
     (eqzero (64) (kr0 d 3 (by decide) (by decide)))
    ) (dvd_add (eqzero (-96) (d.fy 3 (by decide) (by decide)))
     (scale (-32) 1 (t.ux (d.f 2)) (by decide))
    ))) (dvd_add (dvd_add (dvd_add (scale (32) 1 (t.vy (d.f 2)) (by decide))
     (eqzero (-128) (d.ex (d.f 3)))
    ) (dvd_add (eqzero (32) (d.ey (d.f 3)))
     (scale (-128) 1 (t.ux (d.f 3)) (by decide))
    )) (dvd_add (dvd_add (scale (64) 1 (t.vy (d.f 3)) (by decide))
     (eqzero (64) (d.ex t.w))
    ) (dvd_add (eqzero (-96) (d.ey t.w))
     (scale (-64) 1 (t.ux t.w) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (dvd_add (scale (32) 1 (t.vy t.w) (by decide))
     (eqzero (-128) ((adjacent t.adj t.w).1))
    ) (dvd_add (eqzero (-128) ((adjacent t.adj t.w).2))
     (scale (-64) 1 (t.a2 t.w) (by decide))
    )) (dvd_add (dvd_add (scale (-64) 1 (t.b1 t.w) (by decide))
     (eqzero (32) (d.ex t.p))
    ) (dvd_add (eqzero (32) (d.ey t.p))
     (scale (-32) 1 (t.ux t.p) (by decide))
    ))) (dvd_add (dvd_add (dvd_add (scale (-32) 1 (t.vy t.p) (by decide))
     (eqzero (-128) (d.ex t.q))
    ) (dvd_add (eqzero (-96) (d.ey t.q))
     (scale (-128) 1 (t.ux t.q) (by decide))
    )) (dvd_add (dvd_add (scale (96) 1 (t.vy t.q) (by decide))
     (scale (-2) 64 (Tail.boundary t.toLift) (by decide))
    ) (dvd_add (scale (1) 64 ((weak hM 1 0 hi hj t.w).1) (by decide))
     (scale (1) 64 ((weak hM 1 0 hi hj t.w).2) (by decide))
    )))))
  refine ⟨u+(0 + d.m 4 + d.m 5 + d.m 6 - 2*d.k 4 - d.k 6 - 2*K₀ (d.f 1) t.q - 2*K₀ (d.f 2) t.w + K₀ (d.f 2) t.q - 3*K₀ (d.f 3) t.p + 2*K₀ t.w t.q - K₀ t.w t.xy - K₀ t.w t.yx - K₀ t.p t.p - 4*K₀ t.p t.q + K₀ t.q t.q + X₀ (d.f 1) t.q + X₀ (d.f 2) t.q + X₀ (d.f 3) t.w + X₀ (d.f 3) t.q + X₀ t.w t.w + 2*X₀ t.w t.q + Y₀ (d.f 1) t.w + Y₀ (d.f 2) t.w + Y₀ (d.f 3) t.w + Y₀ t.w t.p - Y₀ t.w t.q - 1),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma c112
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true)
    (hi : (2:ℤ) ∣ i-1) (hj : (2:ℤ) ∣ j-0)
    (hk : (2:ℤ) ∣ k-0) (hl : (2:ℤ) ∣ l-1) (hm : (2:ℤ) ∣ m-0) (hn : (2:ℤ) ∣ o-1) :
    (256:ℤ) ∣ 32*(-t.f1 (t.z0 1 0)+(t.f0 (t.z1 1 0)+t.f1 (t.z1 1 0))) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (eqzero (16) (d.fy 1 (by decide) (by decide)))
     (eqzero (-32) (kr0 d 2 (by decide) (by decide)))
    ) (dvd_add (eqzero (-112) (d.fy 2 (by decide) (by decide)))
     (dvd_add (eqzero (-32) (kr0 d 3 (by decide) (by decide)))
     (eqzero (-112) (d.fy 3 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (scale (-16) 1 (t.ux (d.f 2)) (by decide))
     (scale (16) 1 (t.vy (d.f 2)) (by decide))
    ) (dvd_add (eqzero (-32) (d.ex (d.f 3)))
     (dvd_add (scale (-128) 1 (t.ux (d.f 3)) (by decide))
     (scale (112) 1 (t.vy (d.f 3)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (32) (d.ex t.w))
     (eqzero (-128) (d.ey t.w))
    ) (dvd_add (scale (-32) 1 (t.ux t.w) (by decide))
     (dvd_add (scale (-128) 1 (t.vy t.w) (by decide))
     (eqzero (-32) ((adjacent t.adj t.w).1))
    ))) (dvd_add (dvd_add (eqzero (32) (d.ey t.p))
     (scale (-32) 1 (t.vy t.p) (by decide))
    ) (dvd_add (eqzero (-32) (d.ex t.q))
     (dvd_add (scale (32) 1 (t.ux t.q) (by decide))
     (scale (1) 64 ((weak hM 1 0 hi hj t.w).2) (by decide))
    )))))
  refine ⟨u+(0 + d.m 4 + d.m 5 + d.m 6 - d.k 4 - K₀ (d.f 2) t.w - K₀ (d.f 3) t.w - 2*K₀ (d.f 3) t.p + 2*K₀ (d.f 3) t.q - 2*K₀ t.w t.q + X₀ (d.f 3) t.w + Y₀ (d.f 1) t.w + 2*Y₀ (d.f 2) t.w + Y₀ (d.f 3) t.w + Y₀ t.w t.w),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

end Jet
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace Jet
variable {d : Frame n}

lemma closeForm (t : Jet d) {i j:ℤ} (h : t.FreqPair t.zeroRow t.oneRow i j)
    (I J : ℤ) (hi : (2:ℤ) ∣ i-I) (hj : (2:ℤ) ∣ j-J)
    (x y : Z n)
    (h0 : (256:ℤ) ∣ (t.total-128)-16*(t.zeroRow x-I*t.f0 x-J*t.f1 x+
      (t.oneRow y-I*t.f1 y+J*(t.f0 y+t.f1 y))))
    (h1 : (256:ℤ) ∣ 32*(-t.f0 x-t.f1 y))
    (h2 : (256:ℤ) ∣ 32*(-t.f1 x+(t.f0 y+t.f1 y))) :
    (256:ℤ) ∣ t.total-128 := by
  obtain ⟨u,hu⟩:=hi
  obtain ⟨v,hv⟩:=hj
  obtain ⟨r,hr⟩:=h0
  obtain ⟨s,hs⟩:=h1
  obtain ⟨q,hq⟩:=h2
  obtain ⟨f,hf⟩:=(h x).1
  obtain ⟨g,hg⟩:=(h y).2
  rw [show i=I+2*u by omega,show j=J+2*v by omega] at hf hg
  refine ⟨r+f+g-u*s-v*q,?_⟩
  linear_combination hr+16*hf+16*hg-u*hs-v*hq

lemma reduceSum (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy) :
    (256:ℤ) ∣ t.total-128 := by
  obtain ⟨i,j,hM⟩:=t.wavePair
  obtain ⟨k,l,hL⟩:=t.auxPair t.u t.xx t.yx Ml Mg t.a1 t.b1
  obtain ⟨m,o,hR⟩:=t.auxPair t.v t.xy t.yy Mh Mt t.a2 t.b2
  obtain ⟨hj',hk,hl,hm,hn⟩:=stern_diatomic_inverse_corner_response_parities t Ml Mh Mg Mt i j k l m o hM hL hR
  cases ha : d.α
  · simp only [aa,ha,Bool.false_eq_true,if_false,if_true] at hj'
    rcases (show (2:ℤ) ∣ i-0 ∨ (2:ℤ) ∣ i-1 by omega) with hi|hi
    · have hj : (2:ℤ) ∣ j-0 := by omega
      exact closeForm t hM 0 0 hi hj (t.z0 0 0) (t.z1 0 0)
        (c000 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn)
        (c001 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn)
        (c002 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn)
    · have hj : (2:ℤ) ∣ j-0 := by omega
      exact closeForm t hM 1 0 hi hj (t.z0 1 0) (t.z1 1 0)
        (c010 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn)
        (c011 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn)
        (c012 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn)
  · simp only [aa,ha,Bool.false_eq_true,if_false,if_true] at hj'
    rcases (show (2:ℤ) ∣ i-0 ∨ (2:ℤ) ∣ i-1 by omega) with hi|hi
    · have hj : (2:ℤ) ∣ j-1 := by omega
      exact closeForm t hM 0 1 hi hj (t.z0 0 1) (t.z1 0 1)
        (c100 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn)
        (c101 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn)
        (c102 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn)
    · have hj : (2:ℤ) ∣ j-0 := by omega
      exact closeForm t hM 1 0 hi hj (t.z0 1 0) (t.z1 1 0)
        (c110 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn)
        (c111 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn)
        (c112 t Ml Mh Mg Mt i j k l m o hM hL hR ha hi hj hk hl hm hn)

end Jet
end
end DiatomicCube

theorem stern_diatomic_inverse_corner_response_sum {n : ℕ} {d : DiatomicRay.Frame n}
    (t : DiatomicCube.Jet d) (Ml : DiatomicCube.Jet.Gentle t.xx)
    (Mh : DiatomicCube.Jet.Gentle t.xy) (Mg : DiatomicCube.Jet.Gentle t.yx) (Mt : DiatomicCube.Jet.Gentle t.yy)
    : (256:ℤ) ∣ t.total-128 := by
  exact t.reduceSum Ml Mh Mg Mt
