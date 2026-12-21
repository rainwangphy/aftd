import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerPeriodicCoefficients
import AFTD.Kb.NumberTheory.SternDiatomicShiftedBoundaryPairing
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFirstRow
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.Tcs.V

/-!
# stern_diatomic_inverse_corner_response_parities

Topic: elementary_number_theory   Node: 4c1b8f040afb

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Lower diagonal of the inverse corner under quadrupling.

In a diatomic response lift with even second-column tests, suppose the main and two auxiliary pairs of residual rows have period-three representations modulo 16 with coefficients (i,j), (k,l), (m,o), respectively. Then j has parity α(1−i), while the two auxiliary pairs both have parity (0,1).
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

def z0 (t : Jet d) (I _J : ℤ) := (2*I-1) • t.w+t.p+t.q+(aa d*I) • d.f 3
def z1 (t : Jet d) (I J : ℤ) := (2*I-1+2*J) • t.w+t.q+J • d.f 2+aa d • d.f 3
lemma kr0 (d : Frame n) (j : ℕ) (hj : 1≤j) (hu : j≤3) : K₀ d.r (d.f j)=0 := by
  rw [d.kr,d.f0 j hj hu,mul_zero]
lemma scale (c s : ℤ) {m z : ℤ} (h : m∣z) (hm : s*m=256) :
    (256:ℤ) ∣ c*z*s := by
  rw [←hm]
  obtain ⟨v,e⟩:=h
  exact ⟨c*v,by rw [e];ring⟩
lemma eqzero (c : ℤ) {x y : ℤ} (h : x=y) : (256:ℤ) ∣ c*(x-y) := by rw [h,sub_self,mul_zero];exact dvd_zero _
lemma p00
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=false) :
    (256:ℤ) ∣ 128*(j-0*(1-i)) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (eqzero (16) (d.fy 1 (by decide) (by decide)))
     (dvd_add (eqzero (-32) (kr0 d 2 (by decide) (by decide)))
     (eqzero (-48) (d.fy 2 (by decide) (by decide)))
    )) (dvd_add (dvd_add (eqzero (96) (kr0 d 3 (by decide) (by decide)))
     (eqzero (16) (d.fy 3 (by decide) (by decide)))
    ) (dvd_add (scale (-16) 1 (t.ux (d.f 2)) (by decide))
     (scale (96) 1 (t.vy (d.f 2)) (by decide))
    ))) (dvd_add (dvd_add (dvd_add (eqzero (-64) (d.ey (d.f 3)))
     (scale (-48) 1 (t.ux (d.f 3)) (by decide))
    ) (dvd_add (scale (48) 1 (t.vy (d.f 3)) (by decide))
     (eqzero (-64) (d.ex t.w))
    )) (dvd_add (dvd_add (eqzero (32) (d.ey t.w))
     (scale (64) 1 (t.ux t.w) (by decide))
    ) (dvd_add (scale (96) 1 (t.vy t.w) (by decide))
     (eqzero (96) ((adjacent t.adj t.w).1))
    )))) (dvd_add (dvd_add (dvd_add (dvd_add (eqzero (32) ((adjacent t.adj t.w).2))
     (scale (-64) 1 (t.a2 t.w) (by decide))
    ) (dvd_add (scale (-1) 128 (diag t.initW) (by decide))
     (eqzero (-32) (d.ex t.p))
    )) (dvd_add (dvd_add (eqzero (-96) (d.ey t.p))
     (scale (32) 1 (t.ux t.p) (by decide))
    ) (dvd_add (scale (96) 1 (t.vy t.p) (by decide))
     (scale (-1) 128 (diag t.initP) (by decide))
    ))) (dvd_add (dvd_add (dvd_add (eqzero (-64) (d.ex t.q))
     (eqzero (96) (d.ey t.q))
    ) (dvd_add (scale (64) 1 (t.ux t.q) (by decide))
     (scale (-96) 1 (t.vy t.q) (by decide))
    )) (dvd_add (dvd_add (scale (-1) 128 (diag t.initQ) (by decide))
     (scale (1) 64 (Tail.boundary t.toLift) (by decide))
    ) (dvd_add (scale (-1) 64 ((probe hM t.initW).1) (by decide))
     (scale (1) 64 ((probe hM t.initW).2) (by decide))
    )))))
  refine ⟨u+(0 + 2*K₀ (d.f 2) t.w + 2*K₀ (d.f 2) t.q + K₀ t.w t.w + K₀ t.w t.p + K₀ t.w t.q - K₀ t.w t.xy + K₀ t.p t.p + 3*K₀ t.p t.q - K₀ t.q t.q + X₀ (d.f 2) t.w + X₀ (d.f 3) t.w - X₀ t.w t.w + X₀ t.w t.q - Y₀ (d.f 1) t.w - Y₀ (d.f 2) t.w - Y₀ (d.f 3) t.w - Y₀ t.w t.w - Y₀ t.w t.p + Y₀ t.w t.q - 2*1 - j),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma p01
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=false) :
    (256:ℤ) ∣ 128*(k) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (-2) 64 (d.d3) (by decide))
     (dvd_add (scale (1) 64 (d.d4) (by decide))
     (eqzero (64) (kr0 d 2 (by decide) (by decide)))
    )) (dvd_add (eqzero (-128) (d.fy 2 (by decide) (by decide)))
     (dvd_add (eqzero (-128) (d.fy 3 (by decide) (by decide)))
     (scale (-128) 1 (t.ux (d.f 1)) (by decide))
    ))) (dvd_add (dvd_add (scale (-64) 1 (t.a1 (d.f 1)) (by decide))
     (dvd_add (scale (96) 1 (t.ux (d.f 2)) (by decide))
     (scale (-64) 1 (t.vy (d.f 2)) (by decide))
    )) (dvd_add (dvd_add (scale (-48) 1 (t.a1 (d.f 2)) (by decide))
     (eqzero (-64) (d.ex (d.f 3)))
    ) (dvd_add (eqzero (-128) (d.ey (d.f 3)))
     (scale (96) 1 (t.ux (d.f 3)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-128) 1 (t.vy (d.f 3)) (by decide))
     (dvd_add (scale (16) 1 (t.a1 (d.f 3)) (by decide))
     (scale (-64) 1 (t.a2 (d.f 3)) (by decide))
    )) (dvd_add (scale (16) 1 (t.b1 (d.f 3)) (by decide))
     (dvd_add (scale (-64) 1 (t.b2 (d.f 3)) (by decide))
     (eqzero (-64) (d.ex t.w))
    ))) (dvd_add (dvd_add (eqzero (-64) ((adjacent t.adj t.w).1))
     (dvd_add (eqzero (-128) ((adjacent t.adj t.w).2))
     (scale (32) 1 (t.a1 t.w) (by decide))
    )) (dvd_add (dvd_add (eqzero (-128) (d.ey t.p))
     (scale (64) 1 (t.vy t.p) (by decide))
    ) (dvd_add (eqzero (-64) ((adjacent t.adj t.p).2))
     (scale (32) 1 (t.a1 t.p) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (scale (-64) 1 (t.a2 t.p) (by decide))
     (dvd_add (scale (-64) 1 (t.b1 t.p) (by decide))
     (eqzero (-64) (d.ex t.q))
    )) (dvd_add (eqzero (-128) (d.ey t.q))
     (dvd_add (scale (-128) 1 (t.vy t.q) (by decide))
     (eqzero (-64) ((adjacent t.adj t.q).2))
    ))) (dvd_add (dvd_add (scale (32) 1 (t.a1 t.q) (by decide))
     (dvd_add (scale (32) 1 (t.b1 t.q) (by decide))
     (eqzero (-96) (d.ex t.xx))
    )) (dvd_add (dvd_add (eqzero (-96) (d.ey t.xx))
     (scale (-32) 1 (t.ux t.xx) (by decide))
    ) (dvd_add (scale (-32) 1 (t.vy t.xx) (by decide))
     (eqzero (-128) ((adjacent t.adj t.xx).2))
    )))) (dvd_add (dvd_add (dvd_add (scale (-64) 1 (t.a1 t.xx) (by decide))
     (dvd_add (scale (-64) 1 (t.b1 t.xx) (by decide))
     (scale (-64) 1 (t.b2 t.xx) (by decide))
    )) (dvd_add (dvd_add (eqzero (-128) (d.ey t.xy))
     (scale (-128) 1 (t.vy t.xy) (by decide))
    ) (dvd_add (eqzero (32) (d.ey t.yx))
     (scale (-32) 1 (t.vy t.yx) (by decide))
    ))) (dvd_add (dvd_add (eqzero (-128) (d.ey t.yy))
     (dvd_add (scale (-128) 1 (t.vy t.yy) (by decide))
     (scale (-2) 64 (Tail.boundary t.toLift) (by decide))
    )) (dvd_add (dvd_add (scale (-1) 64 ((probe hM (initF d 1 (by decide))).1) (by decide))
     (scale (-1) 64 ((probe hM (initF d 1 (by decide))).2) (by decide))
    ) (dvd_add (scale (1) 64 ((probe hL t.initW).2) (by decide))
     (scale (-2) 64 ((probe hM t.initP).1) (by decide))
    ))))))
  refine ⟨u+(0 + d.m 2 + d.m 3 + d.m 4 + 2*d.m 5 + 3*d.m 6 + 2*d.m 7 - d.k 2 - 2*d.k 5 - d.k 6 - K₀ (d.f 1) t.w - 2*K₀ (d.f 1) t.p - 2*K₀ (d.f 1) t.xx - K₀ (d.f 2) t.w + K₀ (d.f 2) t.p - 3*K₀ (d.f 2) t.q - 2*K₀ (d.f 2) t.xx - 2*K₀ (d.f 2) t.xy - 2*K₀ (d.f 2) t.yy + 2*K₀ (d.f 3) t.p - 3*K₀ (d.f 3) t.q - 2*K₀ (d.f 3) t.xy - 2*K₀ (d.f 3) t.yy + K₀ t.w t.xx - K₀ t.p t.xy - K₀ t.p t.yx - 2*K₀ t.q t.q - 2*K₀ t.q t.xy - 2*K₀ t.q t.yy - K₀ t.xx t.xx - K₀ t.xx t.yx - K₀ t.xx t.yy + X₀ (d.f 1) t.w + X₀ (d.f 1) t.p + X₀ (d.f 1) t.xx - X₀ (d.f 2) t.w + X₀ (d.f 2) t.p + X₀ (d.f 2) t.xx - X₀ (d.f 3) t.w + X₀ (d.f 3) t.q - X₀ t.w t.p + X₀ t.p t.q + X₀ t.p t.xx + Y₀ (d.f 1) t.p + Y₀ (d.f 1) t.q + Y₀ (d.f 1) t.xx + Y₀ (d.f 1) t.xy + Y₀ (d.f 1) t.yy + 2*Y₀ (d.f 2) t.w + Y₀ (d.f 2) t.p + Y₀ (d.f 2) t.q + 2*Y₀ (d.f 2) t.xx + Y₀ (d.f 2) t.xy + Y₀ (d.f 2) t.yy + 2*Y₀ (d.f 3) t.w + 2*Y₀ (d.f 3) t.q + Y₀ (d.f 3) t.xx + Y₀ (d.f 3) t.xy + Y₀ (d.f 3) t.yy - Y₀ t.w t.p + Y₀ t.w t.q + Y₀ t.w t.xy + Y₀ t.w t.yy + Y₀ t.p t.p + Y₀ t.p t.xx + Y₀ t.q t.xx - 2*1 - i - 2*j + k - l),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma p02
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=false) :
    (256:ℤ) ∣ 128*(l-1) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (1) 64 (d.d3) (by decide))
     (dvd_add (scale (-2) 64 (d.d4) (by decide))
     (eqzero (-64) (kr0 d 1 (by decide) (by decide)))
    )) (dvd_add (dvd_add (eqzero (32) (d.fx 1 (by decide) (by decide)))
     (eqzero (-96) (d.fy 1 (by decide) (by decide)))
    ) (dvd_add (eqzero (64) (kr0 d 2 (by decide) (by decide)))
     (eqzero (-32) (d.fy 2 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (dvd_add (eqzero (-64) (d.fy 3 (by decide) (by decide)))
     (scale (96) 1 (t.ux (d.f 1)) (by decide))
    ) (dvd_add (scale (-64) 1 (t.a1 (d.f 1)) (by decide))
     (scale (-64) 1 (t.ux (d.f 2)) (by decide))
    )) (dvd_add (dvd_add (scale (64) 1 (t.vy (d.f 2)) (by decide))
     (scale (-48) 1 (t.a1 (d.f 2)) (by decide))
    ) (dvd_add (scale (16) 1 (t.b1 (d.f 2)) (by decide))
     (eqzero (-96) (d.ex (d.f 3)))
    )))) (dvd_add (dvd_add (dvd_add (dvd_add (eqzero (64) (d.ey (d.f 3)))
     (scale (-96) 1 (t.ux (d.f 3)) (by decide))
    ) (dvd_add (scale (-128) 1 (t.vy (d.f 3)) (by decide))
     (scale (-64) 1 (t.a2 (d.f 3)) (by decide))
    )) (dvd_add (dvd_add (scale (16) 1 (t.b1 (d.f 3)) (by decide))
     (scale (-64) 1 (t.b2 (d.f 3)) (by decide))
    ) (dvd_add (eqzero (-128) (d.ex t.w))
     (scale (-128) 1 (t.vy t.w) (by decide))
    ))) (dvd_add (dvd_add (dvd_add (eqzero (-64) ((adjacent t.adj t.w).1))
     (eqzero (64) ((adjacent t.adj t.w).2))
    ) (dvd_add (scale (32) 1 (t.a1 t.w) (by decide))
     (scale (-64) 1 (t.a2 t.w) (by decide))
    )) (dvd_add (dvd_add (eqzero (-128) (d.ex t.p))
     (scale (-64) 1 (t.ux t.p) (by decide))
    ) (dvd_add (scale (-64) 1 (t.vy t.p) (by decide))
     (eqzero (-64) ((adjacent t.adj t.p).1))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (eqzero (64) ((adjacent t.adj t.p).2))
     (dvd_add (scale (32) 1 (t.a1 t.p) (by decide))
     (scale (-32) 1 (t.b1 t.p) (by decide))
    )) (dvd_add (dvd_add (eqzero (64) (d.ex t.q))
     (scale (-128) 1 (t.ux t.q) (by decide))
    ) (dvd_add (eqzero (64) ((adjacent t.adj t.q).1))
     (eqzero (-64) ((adjacent t.adj t.q).2))
    ))) (dvd_add (dvd_add (dvd_add (scale (-64) 1 (t.a1 t.q) (by decide))
     (scale (32) 1 (t.b1 t.q) (by decide))
    ) (dvd_add (eqzero (-96) (d.ex t.xx))
     (eqzero (-128) (d.ey t.xx))
    )) (dvd_add (dvd_add (scale (-32) 1 (t.ux t.xx) (by decide))
     (eqzero (-128) ((adjacent t.adj t.xx).2))
    ) (dvd_add (scale (-64) 1 (t.a1 t.xx) (by decide))
     (scale (-64) 1 (t.b1 t.xx) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (dvd_add (scale (-64) 1 (t.b2 t.xx) (by decide))
     (eqzero (-128) (d.ey t.xy))
    ) (dvd_add (scale (-128) 1 (t.vy t.xy) (by decide))
     (eqzero (32) (d.ex t.yx))
    )) (dvd_add (dvd_add (eqzero (32) (d.ey t.yx))
     (scale (-32) 1 (t.ux t.yx) (by decide))
    ) (dvd_add (scale (-32) 1 (t.vy t.yx) (by decide))
     (eqzero (-128) (d.ey t.yy))
    ))) (dvd_add (dvd_add (dvd_add (scale (-128) 1 (t.vy t.yy) (by decide))
     (scale (-2) 64 (Tail.boundary t.toLift) (by decide))
    ) (dvd_add (scale (-2) 64 ((probe hM (initF d 1 (by decide))).1) (by decide))
     (scale (-1) 64 ((probe hM (initF d 1 (by decide))).2) (by decide))
    )) (dvd_add (dvd_add (scale (1) 64 ((probe hL t.initW).1) (by decide))
     (scale (1) 64 ((probe hL t.initW).2) (by decide))
    ) (dvd_add (scale (-2) 64 ((probe hM t.initP).1) (by decide))
     (scale (-2) 64 ((probe hM t.initP).2) (by decide))
    ))))))
  refine ⟨u+(0 + d.m 3 + d.m 4 + 2*d.m 5 + 2*d.m 6 + d.m 7 + d.k 2 - d.k 4 - d.k 5 - d.k 6 - K₀ (d.f 1) t.w - 2*K₀ (d.f 1) t.xx - 2*K₀ (d.f 2) t.w - 2*K₀ (d.f 2) t.p - 2*K₀ (d.f 2) t.xx - 2*K₀ (d.f 2) t.xy - 2*K₀ (d.f 2) t.yy - K₀ (d.f 3) t.w - 2*K₀ (d.f 3) t.p - 2*K₀ (d.f 3) t.q - 2*K₀ (d.f 3) t.xy - 2*K₀ (d.f 3) t.yy - K₀ t.w t.p - 2*K₀ t.w t.q + K₀ t.w t.xx - K₀ t.w t.xy - K₀ t.p t.p - 3*K₀ t.p t.q - K₀ t.p t.yx - K₀ t.q t.xx - 2*K₀ t.q t.xy - 2*K₀ t.q t.yy - K₀ t.xx t.xx - K₀ t.xx t.yx - K₀ t.xx t.yy - X₀ (d.f 1) t.w + 2*X₀ (d.f 1) t.p + X₀ (d.f 1) t.q + X₀ (d.f 1) t.xx + X₀ (d.f 2) t.w + X₀ (d.f 2) t.p + X₀ (d.f 2) t.q + X₀ (d.f 2) t.xx + 2*X₀ (d.f 3) t.w + X₀ (d.f 3) t.p + X₀ (d.f 3) t.q + 2*X₀ t.w t.q + X₀ t.p t.q + X₀ t.p t.xx + Y₀ (d.f 1) t.w + Y₀ (d.f 1) t.p + Y₀ (d.f 1) t.xx + Y₀ (d.f 1) t.xy + Y₀ (d.f 1) t.yy + 2*Y₀ (d.f 2) t.xx + Y₀ (d.f 2) t.xy + Y₀ (d.f 2) t.yy + 2*Y₀ (d.f 3) t.w + Y₀ (d.f 3) t.q + Y₀ (d.f 3) t.xx + Y₀ (d.f 3) t.xy + Y₀ (d.f 3) t.yy + Y₀ t.w t.w + Y₀ t.w t.xy + Y₀ t.w t.yy + Y₀ t.p t.p + Y₀ t.p t.xx + Y₀ t.q t.xx - 1 - 3*i + j + k),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma p03
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=false) :
    (256:ℤ) ∣ 128*(m) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (-2) 64 (d.d3) (by decide))
     (scale (1) 64 (d.d4) (by decide))
    ) (dvd_add (scale (-1) 64 (d.d6) (by decide))
     (dvd_add (eqzero (-64) (kr0 d 1 (by decide) (by decide)))
     (eqzero (32) (d.fx 1 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (eqzero (96) (d.fy 1 (by decide) (by decide)))
     (eqzero (-64) (kr0 d 2 (by decide) (by decide)))
    ) (dvd_add (eqzero (-96) (d.fy 2 (by decide) (by decide)))
     (dvd_add (scale (-32) 1 (t.ux (d.f 1)) (by decide))
     (scale (-32) 1 (t.vy (d.f 1)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-64) 1 (t.ux (d.f 2)) (by decide))
     (scale (-128) 1 (t.vy (d.f 2)) (by decide))
    ) (dvd_add (scale (16) 1 (t.a2 (d.f 2)) (by decide))
     (dvd_add (eqzero (-64) (d.ex (d.f 3)))
     (eqzero (-128) (d.ey (d.f 3)))
    ))) (dvd_add (dvd_add (scale (96) 1 (t.vy (d.f 3)) (by decide))
     (scale (16) 1 (t.a2 (d.f 3)) (by decide))
    ) (dvd_add (scale (16) 1 (t.b2 (d.f 3)) (by decide))
     (dvd_add (eqzero (-64) (d.ex t.w))
     (eqzero (64) (d.ey t.w))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (eqzero (-128) ((adjacent t.adj t.w).2))
     (scale (-32) 1 (t.a2 t.w) (by decide))
    ) (dvd_add (eqzero (64) (d.ex t.p))
     (dvd_add (scale (-32) 1 (t.a2 t.p) (by decide))
     (eqzero (64) (d.ex t.q))
    ))) (dvd_add (dvd_add (eqzero (64) (d.ey t.q))
     (scale (-64) 1 (t.vy t.q) (by decide))
    ) (dvd_add (eqzero (-64) ((adjacent t.adj t.q).1))
     (dvd_add (eqzero (-64) ((adjacent t.adj t.q).2))
     (scale (32) 1 (t.a2 t.q) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-64) 1 (t.b1 t.q) (by decide))
     (scale (-32) 1 (t.b2 t.q) (by decide))
    ) (dvd_add (eqzero (32) (d.ex t.xy))
     (dvd_add (eqzero (32) (d.ey t.xy))
     (scale (-32) 1 (t.ux t.xy) (by decide))
    ))) (dvd_add (dvd_add (scale (-32) 1 (t.vy t.xy) (by decide))
     (dvd_add (eqzero (32) (d.ey t.yy))
     (scale (-32) 1 (t.vy t.yy) (by decide))
    )) (dvd_add (scale (-1) 64 ((probe hM (initF d 1 (by decide))).1) (by decide))
     (dvd_add (scale (1) 64 ((probe hR t.initW).2) (by decide))
     (scale (-2) 64 ((probe hM t.initQ).1) (by decide))
    ))))))
  refine ⟨u+(0 + d.m 4 + d.m 5 + d.m 6 - 2*d.k 4 - d.k 5 + d.k 6 + K₀ (d.f 2) t.w - K₀ (d.f 2) t.p - 2*K₀ (d.f 2) t.q + K₀ (d.f 3) t.q - K₀ t.p t.xy - K₀ t.q t.q - K₀ t.q t.yx - K₀ t.q t.yy + X₀ (d.f 2) t.w - X₀ (d.f 2) t.q - X₀ (d.f 3) t.q + X₀ t.p t.q - Y₀ (d.f 1) t.w + Y₀ (d.f 1) t.q + 2*Y₀ (d.f 2) t.w + Y₀ (d.f 2) t.q - Y₀ (d.f 3) t.w + Y₀ t.p t.q + Y₀ t.q t.q - 1 - i - 2*j + m - o),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma p04
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=false) :
    (256:ℤ) ∣ 128*(o-1) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (1) 64 (d.d3) (by decide))
     (dvd_add (scale (1) 64 (d.d4) (by decide))
     (scale (-1) 64 (d.d6) (by decide))
    )) (dvd_add (eqzero (-64) (kr0 d 1 (by decide) (by decide)))
     (dvd_add (eqzero (32) (d.fx 1 (by decide) (by decide)))
     (eqzero (64) (d.fy 1 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (eqzero (64) (kr0 d 2 (by decide) (by decide)))
     (dvd_add (eqzero (-128) (d.fy 2 (by decide) (by decide)))
     (eqzero (96) (d.fy 3 (by decide) (by decide)))
    )) (dvd_add (dvd_add (scale (-32) 1 (t.ux (d.f 1)) (by decide))
     (scale (96) 1 (t.vy (d.f 1)) (by decide))
    ) (dvd_add (scale (-64) 1 (t.a2 (d.f 1)) (by decide))
     (scale (-32) 1 (t.ux (d.f 2)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (96) 1 (t.vy (d.f 2)) (by decide))
     (dvd_add (scale (16) 1 (t.a2 (d.f 2)) (by decide))
     (scale (16) 1 (t.b2 (d.f 2)) (by decide))
    )) (dvd_add (dvd_add (eqzero (-64) (d.ex (d.f 3)))
     (eqzero (-96) (d.ey (d.f 3)))
    ) (dvd_add (scale (-64) 1 (t.ux (d.f 3)) (by decide))
     (scale (-32) 1 (t.vy (d.f 3)) (by decide))
    ))) (dvd_add (dvd_add (scale (-64) 1 (t.a1 (d.f 3)) (by decide))
     (dvd_add (scale (-64) 1 (t.a2 (d.f 3)) (by decide))
     (scale (16) 1 (t.b2 (d.f 3)) (by decide))
    )) (dvd_add (dvd_add (scale (-128) 1 (t.vy t.w) (by decide))
     (eqzero (-64) ((adjacent t.adj t.w).2))
    ) (dvd_add (scale (32) 1 (t.a2 t.w) (by decide))
     (eqzero (-64) (d.ex t.p))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (eqzero (-64) (d.ey t.p))
     (dvd_add (scale (-128) 1 (t.ux t.p) (by decide))
     (scale (-128) 1 (t.vy t.p) (by decide))
    )) (dvd_add (dvd_add (scale (-32) 1 (t.a2 t.p) (by decide))
     (scale (-32) 1 (t.b2 t.p) (by decide))
    ) (dvd_add (eqzero (-64) (d.ex t.q))
     (eqzero (64) (d.ey t.q))
    ))) (dvd_add (dvd_add (scale (64) 1 (t.ux t.q) (by decide))
     (dvd_add (scale (-64) 1 (t.vy t.q) (by decide))
     (eqzero (64) ((adjacent t.adj t.q).1))
    )) (dvd_add (dvd_add (scale (-32) 1 (t.b2 t.q) (by decide))
     (eqzero (-128) (d.ey t.xx))
    ) (dvd_add (scale (-128) 1 (t.vy t.xx) (by decide))
     (eqzero (32) (d.ex t.xy))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (-128) (d.ey t.xy))
     (dvd_add (scale (-32) 1 (t.ux t.xy) (by decide))
     (scale (-128) 1 (t.vy t.xy) (by decide))
    )) (dvd_add (dvd_add (eqzero (32) (d.ex t.yy))
     (eqzero (32) (d.ey t.yy))
    ) (dvd_add (scale (-32) 1 (t.ux t.yy) (by decide))
     (scale (-32) 1 (t.vy t.yy) (by decide))
    ))) (dvd_add (dvd_add (scale (-2) 64 (Tail.boundary t.toLift) (by decide))
     (dvd_add (scale (-1) 64 ((probe hM (initF d 1 (by decide))).1) (by decide))
     (scale (-1) 64 ((probe hM (initF d 1 (by decide))).2) (by decide))
    )) (dvd_add (dvd_add (scale (1) 64 ((probe hR t.initW).1) (by decide))
     (scale (1) 64 ((probe hR t.initW).2) (by decide))
    ) (dvd_add (scale (-2) 64 ((probe hM t.initQ).1) (by decide))
     (scale (-2) 64 ((probe hM t.initQ).2) (by decide))
    ))))))
  refine ⟨u+(0 + d.m 4 + d.m 5 + d.m 6 - d.k 5 - 2*K₀ (d.f 1) t.p + 2*K₀ (d.f 1) t.q - K₀ (d.f 1) t.xy - 2*K₀ (d.f 2) t.w - 3*K₀ (d.f 2) t.p + 2*K₀ (d.f 2) t.q - 2*K₀ (d.f 2) t.xx - 2*K₀ (d.f 2) t.xy - K₀ (d.f 3) t.w - 2*K₀ (d.f 3) t.p - K₀ (d.f 3) t.q - 2*K₀ (d.f 3) t.xx - 2*K₀ (d.f 3) t.xy - 3*K₀ t.w t.q + K₀ t.w t.xy - 2*K₀ t.p t.p - 2*K₀ t.p t.q - K₀ t.p t.xy - K₀ t.p t.yy - 2*K₀ t.q t.xx - 2*K₀ t.q t.xy - K₀ t.q t.yy + X₀ (d.f 1) t.p + X₀ (d.f 1) t.q + X₀ (d.f 2) t.p + 2*X₀ (d.f 3) t.p + X₀ (d.f 3) t.q + X₀ t.w t.p - X₀ t.w t.q + X₀ t.p t.q - Y₀ (d.f 1) t.w + Y₀ (d.f 1) t.p + Y₀ (d.f 1) t.xx + Y₀ (d.f 1) t.xy + Y₀ (d.f 2) t.w + Y₀ (d.f 2) t.p + Y₀ (d.f 2) t.xx + Y₀ (d.f 2) t.xy + Y₀ (d.f 3) t.p + Y₀ (d.f 3) t.xx + Y₀ (d.f 3) t.xy + Y₀ t.w t.w + Y₀ t.w t.p + Y₀ t.w t.xx + Y₀ t.w t.xy + Y₀ t.p t.q + Y₀ t.q t.q - 1 - 3*i + j + m),?_⟩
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
lemma p10
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true) :
    (256:ℤ) ∣ 128*(j-1*(1-i)) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (eqzero (64) (d.fy 2 (by decide) (by decide)))
     (dvd_add (eqzero (-32) (kr0 d 3 (by decide) (by decide)))
     (scale (-48) 1 (t.vy (d.f 2)) (by decide))
    )) (dvd_add (eqzero (-32) (d.ex (d.f 3)))
     (dvd_add (eqzero (32) (d.ey (d.f 3)))
     (scale (16) 1 (t.ux (d.f 3)) (by decide))
    ))) (dvd_add (dvd_add (scale (-32) 1 (t.vy (d.f 3)) (by decide))
     (dvd_add (eqzero (64) (d.ex t.w))
     (eqzero (32) (d.ey t.w))
    )) (dvd_add (scale (-64) 1 (t.ux t.w) (by decide))
     (dvd_add (scale (32) 1 (t.vy t.w) (by decide))
     (eqzero (-64) ((adjacent t.adj t.w).1))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (-96) ((adjacent t.adj t.w).2))
     (dvd_add (scale (-64) 1 (t.a2 t.w) (by decide))
     (eqzero (32) (d.ex t.p))
    )) (dvd_add (scale (-32) 1 (t.ux t.p) (by decide))
     (dvd_add (scale (-1) 128 (diag t.initP) (by decide))
     (eqzero (-96) (d.ex t.q))
    ))) (dvd_add (dvd_add (eqzero (-96) (d.ey t.q))
     (dvd_add (scale (96) 1 (t.ux t.q) (by decide))
     (scale (96) 1 (t.vy t.q) (by decide))
    )) (dvd_add (scale (-1) 128 (diag t.initQ) (by decide))
     (dvd_add (scale (-1) 64 (Tail.boundary t.toLift) (by decide))
     (scale (1) 64 ((probe hM t.initW).1) (by decide))
    )))))
  refine ⟨u+(0 - K₀ (d.f 2) t.q + K₀ (d.f 3) t.q - K₀ t.w t.p + K₀ t.w t.q - K₀ t.w t.xy + K₀ t.p t.q + 2*K₀ t.q t.q + X₀ t.w t.w - Y₀ t.w t.q - 2*1 + i + j),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma p11
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true) :
    (256:ℤ) ∣ 128*(k) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (-1) 64 (d.d3) (by decide))
     (dvd_add (scale (1) 64 (d.d4) (by decide))
     (eqzero (64) (kr0 d 1 (by decide) (by decide)))
    )) (dvd_add (dvd_add (eqzero (-32) (d.fx 1 (by decide) (by decide)))
     (eqzero (-128) (kr0 d 2 (by decide) (by decide)))
    ) (dvd_add (eqzero (64) (kr0 d 3 (by decide) (by decide)))
     (eqzero (32) (d.fy 3 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (scale (32) 1 (t.ux (d.f 1)) (by decide))
     (dvd_add (scale (96) 1 (t.vy (d.f 1)) (by decide))
     (scale (-64) 1 (t.a2 (d.f 1)) (by decide))
    )) (dvd_add (dvd_add (scale (-64) 1 (t.b2 (d.f 1)) (by decide))
     (scale (-64) 1 (t.ux (d.f 2)) (by decide))
    ) (dvd_add (scale (96) 1 (t.vy (d.f 2)) (by decide))
     (scale (-16) 1 (t.a1 (d.f 2)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-64) 1 (t.a2 (d.f 2)) (by decide))
     (dvd_add (scale (-16) 1 (t.b1 (d.f 2)) (by decide))
     (eqzero (64) (d.ey (d.f 3)))
    )) (dvd_add (dvd_add (scale (-96) 1 (t.ux (d.f 3)) (by decide))
     (scale (32) 1 (t.a1 (d.f 3)) (by decide))
    ) (dvd_add (scale (-64) 1 (t.a2 (d.f 3)) (by decide))
     (scale (-48) 1 (t.b1 (d.f 3)) (by decide))
    ))) (dvd_add (dvd_add (eqzero (64) (d.ex t.w))
     (dvd_add (eqzero (64) (d.ey t.w))
     (scale (-64) 1 (t.ux t.w) (by decide))
    )) (dvd_add (dvd_add (scale (-128) 1 (t.vy t.w) (by decide))
     (eqzero (-128) ((adjacent t.adj t.w).1))
    ) (dvd_add (eqzero (-128) ((adjacent t.adj t.w).2))
     (scale (32) 1 (t.a1 t.w) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (eqzero (-64) (d.ex t.p))
     (dvd_add (eqzero (-128) (d.ey t.p))
     (scale (-128) 1 (t.ux t.p) (by decide))
    )) (dvd_add (dvd_add (scale (-64) 1 (t.vy t.p) (by decide))
     (eqzero (-128) ((adjacent t.adj t.p).1))
    ) (dvd_add (scale (-32) 1 (t.a1 t.p) (by decide))
     (scale (-64) 1 (t.a2 t.p) (by decide))
    ))) (dvd_add (dvd_add (scale (-64) 1 (t.b1 t.p) (by decide))
     (dvd_add (eqzero (-128) (d.ex t.q))
     (eqzero (64) (d.ey t.q))
    )) (dvd_add (dvd_add (eqzero (-128) ((adjacent t.adj t.q).1))
     (eqzero (-64) ((adjacent t.adj t.q).2))
    ) (dvd_add (scale (32) 1 (t.a1 t.q) (by decide))
     (scale (32) 1 (t.b1 t.q) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-64) 1 (t.b2 t.q) (by decide))
     (dvd_add (eqzero (32) (d.ex t.xx))
     (eqzero (32) (d.ey t.xx))
    )) (dvd_add (dvd_add (scale (-32) 1 (t.ux t.xx) (by decide))
     (scale (-32) 1 (t.vy t.xx) (by decide))
    ) (dvd_add (eqzero (-128) (d.ey t.xy))
     (scale (-128) 1 (t.vy t.xy) (by decide))
    ))) (dvd_add (dvd_add (dvd_add (eqzero (-128) (d.ex t.yx))
     (eqzero (32) (d.ey t.yx))
    ) (dvd_add (scale (-128) 1 (t.ux t.yx) (by decide))
     (scale (-32) 1 (t.vy t.yx) (by decide))
    )) (dvd_add (dvd_add (scale (-2) 64 (Tail.boundary t.toLift) (by decide))
     (scale (-1) 64 ((probe hM (initF d 1 (by decide))).2) (by decide))
    ) (dvd_add (scale (1) 64 ((probe hL t.initW).2) (by decide))
     (scale (-2) 64 ((probe hM t.initP).1) (by decide))
    ))))))
  refine ⟨u+(0 + d.m 5 + d.k 5 - d.k 6 - K₀ (d.f 1) t.w - K₀ (d.f 1) t.p + K₀ (d.f 1) t.q - K₀ (d.f 1) t.xy - 2*K₀ (d.f 1) t.yx - K₀ (d.f 1) t.yy + K₀ (d.f 2) t.w - 2*K₀ (d.f 2) t.p + 3*K₀ (d.f 2) t.q - 2*K₀ (d.f 2) t.xy - 2*K₀ (d.f 3) t.w - 3*K₀ (d.f 3) t.p - 2*K₀ (d.f 3) t.xy - 2*K₀ (d.f 3) t.yx - K₀ t.w t.p - K₀ t.w t.q + K₀ t.w t.xx - 2*K₀ t.p t.p - 2*K₀ t.p t.q - K₀ t.p t.xx - K₀ t.p t.xy - 3*K₀ t.p t.yx - 2*K₀ t.q t.xy - K₀ t.q t.yy + X₀ (d.f 1) t.p + X₀ (d.f 1) t.q + X₀ (d.f 1) t.yx + X₀ (d.f 2) t.q + X₀ (d.f 2) t.yx + X₀ (d.f 3) t.p + X₀ (d.f 3) t.q + X₀ (d.f 3) t.yx + X₀ t.w t.w + X₀ t.w t.yx + X₀ t.p t.p + X₀ t.p t.q + 2*Y₀ (d.f 1) t.p + Y₀ (d.f 1) t.q + Y₀ (d.f 1) t.xy + Y₀ (d.f 2) t.p + Y₀ (d.f 2) t.xy + 2*Y₀ (d.f 3) t.p + Y₀ (d.f 3) t.xy + Y₀ t.w t.w + Y₀ t.w t.xy + Y₀ t.p t.p + Y₀ t.q t.q - 1 - i + k - l),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma p12
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true) :
    (256:ℤ) ∣ 128*(l-1) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (1) 64 (d.d3) (by decide))
     (dvd_add (scale (-2) 64 (d.d4) (by decide))
     (scale (1) 64 (d.d5) (by decide))
    )) (dvd_add (dvd_add (eqzero (96) (d.fy 1 (by decide) (by decide)))
     (eqzero (64) (kr0 d 2 (by decide) (by decide)))
    ) (dvd_add (eqzero (96) (d.fy 2 (by decide) (by decide)))
     (eqzero (-32) (d.fy 3 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (scale (32) 1 (t.vy (d.f 1)) (by decide))
     (dvd_add (scale (-64) 1 (t.a2 (d.f 1)) (by decide))
     (scale (-64) 1 (t.b2 (d.f 1)) (by decide))
    )) (dvd_add (dvd_add (scale (64) 1 (t.ux (d.f 2)) (by decide))
     (scale (-96) 1 (t.vy (d.f 2)) (by decide))
    ) (dvd_add (scale (-64) 1 (t.a2 (d.f 2)) (by decide))
     (scale (-16) 1 (t.b1 (d.f 2)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-64) 1 (t.b2 (d.f 2)) (by decide))
     (dvd_add (eqzero (-64) (d.ex (d.f 3)))
     (eqzero (96) (d.ey (d.f 3)))
    )) (dvd_add (dvd_add (scale (-128) 1 (t.ux (d.f 3)) (by decide))
     (scale (-128) 1 (t.vy (d.f 3)) (by decide))
    ) (dvd_add (scale (16) 1 (t.a1 (d.f 3)) (by decide))
     (scale (-64) 1 (t.a2 (d.f 3)) (by decide))
    ))) (dvd_add (dvd_add (scale (32) 1 (t.b1 (d.f 3)) (by decide))
     (dvd_add (eqzero (-64) (d.ey t.w))
     (eqzero (-128) ((adjacent t.adj t.w).1))
    )) (dvd_add (dvd_add (eqzero (64) ((adjacent t.adj t.w).2))
     (scale (32) 1 (t.a1 t.w) (by decide))
    ) (dvd_add (scale (-64) 1 (t.b1 t.w) (by decide))
     (eqzero (64) (d.ex t.p))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (scale (-64) 1 (t.ux t.p) (by decide))
     (dvd_add (scale (-64) 1 (t.vy t.p) (by decide))
     (eqzero (-128) ((adjacent t.adj t.p).1))
    )) (dvd_add (dvd_add (scale (32) 1 (t.a1 t.p) (by decide))
     (scale (-64) 1 (t.a2 t.p) (by decide))
    ) (dvd_add (scale (32) 1 (t.b1 t.p) (by decide))
     (scale (-64) 1 (t.b2 t.p) (by decide))
    ))) (dvd_add (dvd_add (eqzero (-64) (d.ex t.q))
     (dvd_add (eqzero (-64) (d.ey t.q))
     (scale (-128) 1 (t.ux t.q) (by decide))
    )) (dvd_add (dvd_add (scale (-128) 1 (t.vy t.q) (by decide))
     (eqzero (64) ((adjacent t.adj t.q).1))
    ) (dvd_add (eqzero (-64) ((adjacent t.adj t.q).2))
     (scale (-64) 1 (t.a1 t.q) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (scale (-32) 1 (t.b1 t.q) (by decide))
     (dvd_add (eqzero (-96) (d.ex t.xx))
     (scale (96) 1 (t.ux t.xx) (by decide))
    )) (dvd_add (dvd_add (eqzero (-128) (d.ey t.xy))
     (scale (-128) 1 (t.vy t.xy) (by decide))
    ) (dvd_add (eqzero (32) (d.ex t.yx))
     (eqzero (32) (d.ey t.yx))
    ))) (dvd_add (dvd_add (dvd_add (scale (-32) 1 (t.ux t.yx) (by decide))
     (scale (-32) 1 (t.vy t.yx) (by decide))
    ) (dvd_add (scale (-1) 64 ((probe hM (initF d 1 (by decide))).1) (by decide))
     (scale (-2) 64 ((probe hM (initF d 1 (by decide))).2) (by decide))
    )) (dvd_add (dvd_add (scale (1) 64 ((probe hL t.initW).1) (by decide))
     (scale (1) 64 ((probe hL t.initW).2) (by decide))
    ) (dvd_add (scale (-2) 64 ((probe hM t.initP).1) (by decide))
     (scale (-2) 64 ((probe hM t.initP).2) (by decide))
    ))))))
  refine ⟨u+(0 - d.m 3 + d.m 5 + 2*d.m 6 - d.k 4 - 2*d.k 6 - K₀ (d.f 1) t.w - K₀ (d.f 1) t.xy - K₀ (d.f 1) t.yy - K₀ (d.f 2) t.w + K₀ (d.f 2) t.p - 2*K₀ (d.f 2) t.q - 2*K₀ (d.f 2) t.xy - K₀ (d.f 2) t.yy - 3*K₀ (d.f 3) t.p - 4*K₀ (d.f 3) t.q + K₀ (d.f 3) t.xx - 2*K₀ (d.f 3) t.xy - K₀ t.w t.p + K₀ t.w t.xx - K₀ t.w t.yx - K₀ t.p t.p - 2*K₀ t.p t.q + 2*K₀ t.p t.xx - K₀ t.p t.xy - K₀ t.p t.yy - 2*K₀ t.q t.q - K₀ t.q t.xx - 2*K₀ t.q t.xy - K₀ t.q t.yx + 2*X₀ (d.f 1) t.q - X₀ (d.f 2) t.w - X₀ (d.f 2) t.p + 2*X₀ (d.f 2) t.q + X₀ (d.f 3) t.w + 2*X₀ (d.f 3) t.q + X₀ t.w t.q - X₀ t.w t.xx + 2*X₀ t.p t.q + Y₀ (d.f 1) t.p + 2*Y₀ (d.f 1) t.q + Y₀ (d.f 1) t.xy + 2*Y₀ (d.f 2) t.q + Y₀ (d.f 2) t.xy + 2*Y₀ (d.f 3) t.w + Y₀ (d.f 3) t.q + Y₀ (d.f 3) t.xy + Y₀ t.w t.p + Y₀ t.w t.q + Y₀ t.w t.xy + 2*Y₀ t.p t.q - i + j + k),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma p13
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true) :
    (256:ℤ) ∣ 128*(m) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (-1) 64 (d.d3) (by decide))
     (dvd_add (eqzero (-64) (kr0 d 1 (by decide) (by decide)))
     (eqzero (32) (d.fx 1 (by decide) (by decide)))
    )) (dvd_add (dvd_add (eqzero (-32) (d.fy 1 (by decide) (by decide)))
     (eqzero (-96) (d.fy 2 (by decide) (by decide)))
    ) (dvd_add (eqzero (64) (kr0 d 3 (by decide) (by decide)))
     (scale (-32) 1 (t.ux (d.f 1)) (by decide))
    ))) (dvd_add (dvd_add (scale (32) 1 (t.vy (d.f 1)) (by decide))
     (dvd_add (scale (64) 1 (t.ux (d.f 2)) (by decide))
     (scale (-32) 1 (t.vy (d.f 2)) (by decide))
    )) (dvd_add (dvd_add (scale (-64) 1 (t.a1 (d.f 2)) (by decide))
     (scale (-16) 1 (t.a2 (d.f 2)) (by decide))
    ) (dvd_add (scale (-16) 1 (t.b2 (d.f 2)) (by decide))
     (eqzero (64) (d.ex (d.f 3)))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (-128) (d.ey (d.f 3)))
     (dvd_add (scale (64) 1 (t.ux (d.f 3)) (by decide))
     (scale (-32) 1 (t.vy (d.f 3)) (by decide))
    )) (dvd_add (dvd_add (scale (-64) 1 (t.a1 (d.f 3)) (by decide))
     (scale (32) 1 (t.a2 (d.f 3)) (by decide))
    ) (dvd_add (scale (-48) 1 (t.b2 (d.f 3)) (by decide))
     (eqzero (-64) (d.ex t.w))
    ))) (dvd_add (dvd_add (dvd_add (eqzero (-64) (d.ey t.w))
     (scale (64) 1 (t.ux t.w) (by decide))
    ) (dvd_add (scale (-128) 1 (t.vy t.w) (by decide))
     (eqzero (-128) ((adjacent t.adj t.w).1))
    )) (dvd_add (dvd_add (eqzero (-64) ((adjacent t.adj t.w).2))
     (scale (32) 1 (t.a2 t.w) (by decide))
    ) (dvd_add (eqzero (64) (d.ex t.p))
     (scale (-128) 1 (t.ux t.p) (by decide))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (scale (-128) 1 (t.vy t.p) (by decide))
     (dvd_add (eqzero (-64) ((adjacent t.adj t.p).1))
     (eqzero (-128) ((adjacent t.adj t.p).2))
    )) (dvd_add (dvd_add (scale (-64) 1 (t.a1 t.p) (by decide))
     (scale (32) 1 (t.a2 t.p) (by decide))
    ) (dvd_add (scale (-64) 1 (t.b2 t.p) (by decide))
     (eqzero (-128) (d.ex t.q))
    ))) (dvd_add (dvd_add (eqzero (-64) (d.ey t.q))
     (dvd_add (scale (-128) 1 (t.ux t.q) (by decide))
     (scale (64) 1 (t.vy t.q) (by decide))
    )) (dvd_add (dvd_add (eqzero (64) ((adjacent t.adj t.q).1))
     (eqzero (64) ((adjacent t.adj t.q).2))
    ) (dvd_add (scale (-32) 1 (t.a2 t.q) (by decide))
     (scale (-32) 1 (t.b2 t.q) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (-128) (d.ex t.xx))
     (dvd_add (eqzero (-128) (d.ey t.xx))
     (scale (-128) 1 (t.ux t.xx) (by decide))
    )) (dvd_add (dvd_add (scale (-128) 1 (t.vy t.xx) (by decide))
     (eqzero (32) (d.ex t.xy))
    ) (dvd_add (eqzero (32) (d.ey t.xy))
     (scale (-32) 1 (t.ux t.xy) (by decide))
    ))) (dvd_add (dvd_add (dvd_add (scale (-32) 1 (t.vy t.xy) (by decide))
     (eqzero (-96) (d.ey t.yy))
    ) (dvd_add (scale (96) 1 (t.vy t.yy) (by decide))
     (scale (-2) 64 (Tail.boundary t.toLift) (by decide))
    )) (dvd_add (dvd_add (scale (-1) 64 ((probe hM (initF d 1 (by decide))).1) (by decide))
     (scale (-1) 64 ((probe hM (initF d 1 (by decide))).2) (by decide))
    ) (dvd_add (scale (1) 64 ((probe hR t.initW).2) (by decide))
     (scale (-2) 64 ((probe hM t.initQ).1) (by decide))
    ))))))
  refine ⟨u+(0 + d.m 5 + d.m 6 + d.m 7 + d.k 3 + d.k 4 - d.k 5 - K₀ (d.f 1) t.p - K₀ (d.f 1) t.q - 2*K₀ (d.f 1) t.xx - K₀ (d.f 2) t.w + K₀ (d.f 2) t.p - 2*K₀ (d.f 2) t.xx - K₀ (d.f 2) t.yy - K₀ (d.f 3) t.w - K₀ (d.f 3) t.p - K₀ (d.f 3) t.q - 3*K₀ (d.f 3) t.xx + K₀ t.w t.p - K₀ t.w t.q + K₀ t.w t.xy - 2*K₀ t.p t.p - 5*K₀ t.p t.q - 3*K₀ t.p t.xx - K₀ t.p t.yy + K₀ t.q t.q - 2*K₀ t.q t.xx - K₀ t.q t.xy + K₀ t.q t.yy + X₀ (d.f 1) t.p + X₀ (d.f 1) t.q + X₀ (d.f 1) t.xx - X₀ (d.f 2) t.w + X₀ (d.f 2) t.p + X₀ (d.f 2) t.q + X₀ (d.f 2) t.xx - X₀ (d.f 3) t.w + X₀ (d.f 3) t.p + X₀ (d.f 3) t.q + X₀ (d.f 3) t.xx + X₀ t.w t.p + X₀ t.w t.xx + X₀ t.p t.p + X₀ t.q t.q + Y₀ (d.f 1) t.w + Y₀ (d.f 1) t.p + Y₀ (d.f 1) t.xx + 2*Y₀ (d.f 2) t.w + Y₀ (d.f 2) t.p + Y₀ (d.f 2) t.xx + Y₀ (d.f 3) t.w + Y₀ (d.f 3) t.p + Y₀ (d.f 3) t.q + Y₀ (d.f 3) t.xx + Y₀ t.w t.w + Y₀ t.w t.p - Y₀ t.w t.q + Y₀ t.w t.xx - Y₀ t.w t.yy + Y₀ t.p t.q + Y₀ t.q t.q - 1 - i + m - o),?_⟩
  simp only [total,Lift.zeroRow,Lift.oneRow,Lift.waveX,Lift.waveY,aux0,aux1,f0,f1,
    lo0,lo1,z0,z1,Tail.Y,Lift.u,Lift.v,Frame.U,Frame.V,aa,bb,ha,Bool.false_eq_true,
    if_true,if_false,t.hw,ls,rs,left,right,ln,rn,zero_mul,mul_zero,mul_one,one_mul,
    sub_zero,zero_sub,add_zero,zero_add] at eq ⊢
  simp (disch:=decide) only [d.ff,d.xx,d.yy,Nat.reduceAdd] at eq ⊢
  simp only [DiatomicRep.symm] at eq ⊢
  omega

lemma p14
    (t : Jet d) (Ml : Gentle t.xx)
    (Mh : Gentle t.xy) (Mg : Gentle t.yx) (Mt : Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (aux0 t.xx t.yx) (aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (aux0 t.xy t.yy) (aux1 t.xy t.yy) m o)
    (ha : d.α=true) :
    (256:ℤ) ∣ 128*(o-1) := by
  obtain ⟨u,eq⟩:=(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (scale (-2) 64 (d.d3) (by decide))
     (dvd_add (scale (1) 64 (d.d5) (by decide))
     (eqzero (-128) (kr0 d 1 (by decide) (by decide)))
    )) (dvd_add (dvd_add (eqzero (64) (d.fx 1 (by decide) (by decide)))
     (eqzero (32) (d.fy 1 (by decide) (by decide)))
    ) (dvd_add (eqzero (-64) (kr0 d 2 (by decide) (by decide)))
     (eqzero (-32) (d.fy 2 (by decide) (by decide)))
    ))) (dvd_add (dvd_add (dvd_add (eqzero (32) (d.fy 3 (by decide) (by decide)))
     (scale (-64) 1 (t.ux (d.f 1)) (by decide))
    ) (dvd_add (scale (-128) 1 (t.vy (d.f 1)) (by decide))
     (scale (96) 1 (t.ux (d.f 2)) (by decide))
    )) (dvd_add (dvd_add (scale (-128) 1 (t.vy (d.f 2)) (by decide))
     (scale (-64) 1 (t.a1 (d.f 2)) (by decide))
    ) (dvd_add (scale (-64) 1 (t.b1 (d.f 2)) (by decide))
     (scale (-16) 1 (t.b2 (d.f 2)) (by decide))
    )))) (dvd_add (dvd_add (dvd_add (eqzero (-32) (d.ex (d.f 3)))
     (dvd_add (eqzero (32) (d.ey (d.f 3)))
     (scale (-128) 1 (t.ux (d.f 3)) (by decide))
    )) (dvd_add (dvd_add (scale (-64) 1 (t.a1 (d.f 3)) (by decide))
     (scale (16) 1 (t.a2 (d.f 3)) (by decide))
    ) (dvd_add (scale (-64) 1 (t.b1 (d.f 3)) (by decide))
     (scale (32) 1 (t.b2 (d.f 3)) (by decide))
    ))) (dvd_add (dvd_add (dvd_add (eqzero (-64) (d.ex t.w))
     (eqzero (-64) (d.ey t.w))
    ) (dvd_add (scale (-128) 1 (t.vy t.w) (by decide))
     (eqzero (-128) ((adjacent t.adj t.w).1))
    )) (dvd_add (dvd_add (scale (32) 1 (t.a2 t.w) (by decide))
     (scale (-64) 1 (t.b1 t.w) (by decide))
    ) (dvd_add (eqzero (-128) (d.ex t.p))
     (eqzero (64) (d.ey t.p))
    ))))) (dvd_add (dvd_add (dvd_add (dvd_add (scale (-128) 1 (t.ux t.p) (by decide))
     (dvd_add (scale (-128) 1 (t.vy t.p) (by decide))
     (eqzero (64) ((adjacent t.adj t.p).2))
    )) (dvd_add (dvd_add (scale (-64) 1 (t.a1 t.p) (by decide))
     (scale (-32) 1 (t.a2 t.p) (by decide))
    ) (dvd_add (scale (-64) 1 (t.b1 t.p) (by decide))
     (scale (-32) 1 (t.b2 t.p) (by decide))
    ))) (dvd_add (dvd_add (dvd_add (eqzero (-128) (d.ey t.q))
     (scale (64) 1 (t.ux t.q) (by decide))
    ) (dvd_add (scale (64) 1 (t.vy t.q) (by decide))
     (eqzero (-64) ((adjacent t.adj t.q).1))
    )) (dvd_add (dvd_add (scale (-64) 1 (t.a2 t.q) (by decide))
     (scale (-32) 1 (t.b2 t.q) (by decide))
    ) (dvd_add (eqzero (-128) (d.ex t.xx))
     (eqzero (-128) (d.ey t.xx))
    )))) (dvd_add (dvd_add (dvd_add (dvd_add (scale (-128) 1 (t.ux t.xx) (by decide))
     (scale (-128) 1 (t.vy t.xx) (by decide))
    ) (dvd_add (eqzero (32) (d.ex t.xy))
     (scale (-32) 1 (t.ux t.xy) (by decide))
    )) (dvd_add (dvd_add (eqzero (-128) (d.ey t.yx))
     (scale (-128) 1 (t.vy t.yx) (by decide))
    ) (dvd_add (eqzero (32) (d.ex t.yy))
     (eqzero (32) (d.ey t.yy))
    ))) (dvd_add (dvd_add (dvd_add (scale (-32) 1 (t.ux t.yy) (by decide))
     (scale (-32) 1 (t.vy t.yy) (by decide))
    ) (dvd_add (scale (-2) 64 ((probe hM (initF d 1 (by decide))).1) (by decide))
     (scale (-1) 64 ((probe hM (initF d 1 (by decide))).2) (by decide))
    )) (dvd_add (dvd_add (scale (1) 64 ((probe hR t.initW).1) (by decide))
     (scale (1) 64 ((probe hR t.initW).2) (by decide))
    ) (dvd_add (scale (-2) 64 ((probe hM t.initQ).1) (by decide))
     (scale (-2) 64 ((probe hM t.initQ).2) (by decide))
    ))))))
  refine ⟨u+(0 + 2*d.m 4 + 2*d.m 5 + 2*d.m 6 + 2*d.k 3 - 2*d.k 4 - d.k 6 - 3*K₀ (d.f 1) t.p - K₀ (d.f 1) t.q - 2*K₀ (d.f 1) t.xx + 2*K₀ (d.f 2) t.p - 3*K₀ (d.f 2) t.q - 2*K₀ (d.f 2) t.xx - 2*K₀ (d.f 2) t.yx - K₀ (d.f 3) t.w - 4*K₀ (d.f 3) t.p + K₀ (d.f 3) t.q - 3*K₀ (d.f 3) t.xx - 2*K₀ (d.f 3) t.yx - 3*K₀ t.w t.q + K₀ t.w t.xy - K₀ t.w t.yx - 2*K₀ t.p t.p - K₀ t.p t.q - 3*K₀ t.p t.xx - K₀ t.p t.xy - K₀ t.p t.yx - K₀ t.p t.yy + 2*K₀ t.q t.q - 2*K₀ t.q t.xx - K₀ t.q t.xy - 2*K₀ t.q t.yx - K₀ t.q t.yy + 2*X₀ (d.f 1) t.p + X₀ (d.f 1) t.xx - X₀ (d.f 2) t.w + 2*X₀ (d.f 2) t.p - X₀ (d.f 2) t.q + X₀ (d.f 2) t.xx + X₀ (d.f 3) t.w + 3*X₀ (d.f 3) t.p + X₀ (d.f 3) t.xx + X₀ t.w t.p - X₀ t.w t.q + X₀ t.w t.xx + X₀ t.p t.p + X₀ t.p t.q + X₀ t.q t.q + 2*Y₀ (d.f 1) t.w + Y₀ (d.f 1) t.p + Y₀ (d.f 1) t.q + Y₀ (d.f 1) t.xx + Y₀ (d.f 1) t.yx + 2*Y₀ (d.f 2) t.w + Y₀ (d.f 2) t.p + Y₀ (d.f 2) t.xx + Y₀ (d.f 2) t.yx + Y₀ (d.f 3) t.w + 2*Y₀ (d.f 3) t.p + Y₀ (d.f 3) t.xx + Y₀ (d.f 3) t.yx + Y₀ t.w t.w + 2*Y₀ t.w t.p - Y₀ t.w t.q + Y₀ t.w t.xx + Y₀ t.w t.yx + Y₀ t.p t.p + Y₀ t.p t.q + Y₀ t.q t.q - i + j + m),?_⟩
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

theorem stern_diatomic_inverse_corner_response_parities {n : ℕ} {d : DiatomicRay.Frame n}
    (t : DiatomicCube.Jet d) (Ml : DiatomicCube.Jet.Gentle t.xx)
    (Mh : DiatomicCube.Jet.Gentle t.xy) (Mg : DiatomicCube.Jet.Gentle t.yx) (Mt : DiatomicCube.Jet.Gentle t.yy)
    (i j k l m o : ℤ)
    (hM : t.FreqPair t.zeroRow t.oneRow i j)
    (hL : t.FreqPair (DiatomicCube.Jet.aux0 t.xx t.yx) (DiatomicCube.Jet.aux1 t.xx t.yx) k l)
    (hR : t.FreqPair (DiatomicCube.Jet.aux0 t.xy t.yy) (DiatomicCube.Jet.aux1 t.xy t.yy) m o)
    : (2:ℤ) ∣ j-DiatomicCube.aa d*(1-i) ∧ (2:ℤ) ∣ k-0 ∧
      (2:ℤ) ∣ l-1 ∧ (2:ℤ) ∣ m-0 ∧ (2:ℤ) ∣ o-1 := by
  cases ha : d.α
  · simp only [DiatomicCube.aa,ha,Bool.false_eq_true,if_false,if_true]
    have r0:=DiatomicCube.Jet.p00 t Ml Mh Mg Mt i j k l m o hM hL hR ha
    have r1:=DiatomicCube.Jet.p01 t Ml Mh Mg Mt i j k l m o hM hL hR ha
    have r2:=DiatomicCube.Jet.p02 t Ml Mh Mg Mt i j k l m o hM hL hR ha
    have r3:=DiatomicCube.Jet.p03 t Ml Mh Mg Mt i j k l m o hM hL hR ha
    have r4:=DiatomicCube.Jet.p04 t Ml Mh Mg Mt i j k l m o hM hL hR ha
    omega
  · simp only [DiatomicCube.aa,ha,Bool.false_eq_true,if_false,if_true]
    have r0:=DiatomicCube.Jet.p10 t Ml Mh Mg Mt i j k l m o hM hL hR ha
    have r1:=DiatomicCube.Jet.p11 t Ml Mh Mg Mt i j k l m o hM hL hR ha
    have r2:=DiatomicCube.Jet.p12 t Ml Mh Mg Mt i j k l m o hM hL hR ha
    have r3:=DiatomicCube.Jet.p13 t Ml Mh Mg Mt i j k l m o hM hL hR ha
    have r4:=DiatomicCube.Jet.p14 t Ml Mh Mg Mt i j k l m o hM hL hR ha
    omega
