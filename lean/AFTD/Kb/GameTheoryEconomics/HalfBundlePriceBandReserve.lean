import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceLaminarReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundlePricePairInterpolation
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceZoneBound
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceZoneAverage
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceSplitCertificate
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_price_band_reserve

Topic: fair_division   Node: 06f8a163bdb1

Provenance: helper lemma. OP-4146, two exceptional request menus. Extension of the laminar matching reserve argument to different row degrees.

Take two lotteries on subsets of a finite ground set with positive per-item caps b,d and 1/3 ≤ z=b+d ≤ 7/15. Grant prices vanish on the empty set. For each request covered by two grants, at least one of their prices reaches the request bid. Let the loss on a set of goods be the sum of their nonnegative costs w plus a nonnegative weight c per laminar zone times its number of hits beyond the first. Zones have size two through four. Suppose the price sum of any two disjoint grants plus M less the loss on their union is at most W. Charge a zone of size N its weight times (N−1) times the rate (1+2(z−1/3)/3)z²/2 for pairs and z/2+(z−1/3)² otherwise. If X plus z times total item costs plus all zone charges is at most 7M/6, then 6/7 times X plus the two expected bids, with the factor applying to the whole sum, is at most W.
-/

section
noncomputable section
namespace HalfBand
open Finset HalfMenus HalfZone
set_option maxHeartbeats 2400000

def scale (c : ℝ) := 1+2*(c-1/3)/3
def pairFee (c : ℝ) := scale c * c^2 / 2
def groupFee (c : ℝ) := c/2+(c-1/3)^2
def tariff (c : ℝ) (N : ℕ) := ((N:ℝ)-1) * (if N = 2 then pairFee c else groupFee c)
def one (c : ℝ) := 7/6-2*c+pairFee c
def two (c : ℝ) := 7/6-3*c+2*groupFee c
def three (c : ℝ) := 7/6-4*c+3*groupFee c
def unit (c : ℝ) := two c / 3
def excess (c : ℝ) := one c - two c

variable {c : ℝ}
lemma permit {b d : ℝ} (h : 1/3 ≤ c) (u : c ≤ 7/15) (he : c = b+d) :
    HalfScale.permits b d (scale c) := by
  have hs : 1 ≤ scale c := by unfold scale; linarith
  have hk : 0 ≤ scale c := by linarith
  refine ⟨hk,?_⟩
  intro x y z hx hy hz hr hc
  rcases le_or_gt (x+y) 1 with l|l
  · linarith only [l,mul_nonneg hk hz]
  have hx' : 0 ≤ x := by linarith
  have hy' : 0 ≤ y := by linarith
  have h1 : (x+y-c)*(x*y) ≤ (x+y)*z := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hr hy',mul_le_mul_of_nonneg_left hc hx']
  have h2 : x+y-1 ≤ x*y := by linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have ha : 0 ≤ scale c*(2-c)-5/3 := by
    unfold scale
    linarith only [mul_nonneg (show 0 ≤ c-1/3 by linarith) (show 0 ≤ 1/2-c by linarith)]
  have hb : 0 ≤ 17/6-scale c*(3-c) := by
    unfold scale
    linarith only [sq_nonneg (c-1/3),u]
  have h3 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h2 (show 0 ≤ x+y-c by linarith)).trans h1) hk
  apply le_of_mul_le_mul_left _ (show 0 < x+y by linarith)
  linarith only [h3,ha,mul_nonneg hb (show 0 ≤ 2-(x+y) by linarith),
    mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (2-(x+y)))]

lemma short (h : 1/3 ≤ c) (u : c ≤ 7/15) : scale c*c^2 ≤ groupFee c := by
  let x := (15:ℝ)/2*(c-1/3)
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y x; linarith
  apply sub_nonneg.mp
  have eq : groupFee c - (scale c*c^2) =
      (283/20250:ℝ)*x^3*y^0 +
      (383/4050:ℝ)*x^2*y^1 +
      (109/810:ℝ)*x^1*y^2 +
      (1/18:ℝ)*x^0*y^3 := by
    dsimp only [unit,excess,three,two,one,groupFee,pairFee,scale,y,x]
    ring
  rw [eq]
  positivity

lemma mix3 (h : 1/3 ≤ c) (u : c ≤ 7/15) : (1+3*scale c*c)^2 ≤ 24*scale c*groupFee c := by
  let x := (15:ℝ)/2*(c-1/3)
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y x; linarith
  apply sub_nonneg.mp
  have eq : 24*scale c*groupFee c - ((1+3*scale c*c)^2) =
      (9596/50625:ℝ)*x^4*y^0 +
      (3832/10125:ℝ)*x^3*y^1 +
      (76/405:ℝ)*x^2*y^2 := by
    dsimp only [unit,excess,three,two,one,groupFee,pairFee,scale,y,x]
    ring
  rw [eq]
  positivity

lemma mix4 (h : 1/3 ≤ c) (u : c ≤ 7/15) : (4/9+2*scale c*c)^2 ≤ 8*scale c*groupFee c := by
  let x := (15:ℝ)/2*(c-1/3)
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y x; linarith
  apply sub_nonneg.mp
  have eq : 8*scale c*groupFee c - ((4/9+2*scale c*c)^2) =
      (24464/455625:ℝ)*x^4*y^0 +
      (21544/91125:ℝ)*x^3*y^1 +
      (296/729:ℝ)*x^2*y^2 +
      (392/1215:ℝ)*x^1*y^3 +
      (8/81:ℝ)*x^0*y^4 := by
    dsimp only [unit,excess,three,two,one,groupFee,pairFee,scale,y,x]
    ring
  rw [eq]
  positivity

lemma long4 (h : 1/3 ≤ c) (u : c ≤ 7/15) : 4*c/9+scale c*c^2/7 ≤ groupFee c := by
  let x := (15:ℝ)/2*(c-1/3)
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y x; linarith
  apply sub_nonneg.mp
  have eq : groupFee c - (4*c/9+scale c*c^2/7) =
      (199/20250:ℝ)*x^3*y^0 +
      (7/810:ℝ)*x^2*y^1 +
      (1/810:ℝ)*x^1*y^2 +
      (1/378:ℝ)*x^0*y^3 := by
    dsimp only [unit,excess,three,two,one,groupFee,pairFee,scale,y,x]
    ring
  rw [eq]
  positivity

lemma order (h : 1/3 ≤ c) (u : c ≤ 7/15) : pairFee c ≤ groupFee c := by
  let x := (15:ℝ)/2*(c-1/3)
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y x; linarith
  apply sub_nonneg.mp
  have eq : groupFee c - (pairFee c) =
      (1342/10125:ℝ)*x^3*y^0 +
      (151/405:ℝ)*x^2*y^1 +
      (142/405:ℝ)*x^1*y^2 +
      (1/9:ℝ)*x^0*y^3 := by
    dsimp only [unit,excess,three,two,one,groupFee,pairFee,scale,y,x]
    ring
  rw [eq]
  positivity

lemma p3 (h : 1/3 ≤ c) (u : c ≤ 7/15) : 0 ≤ three c := by
  let x := (15:ℝ)/2*(c-1/3)
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y x; linarith
  apply sub_nonneg.mp
  have eq : three c - (0) =
      (4/75:ℝ)*x^2*y^0 +
      (1/3:ℝ)*x^1*y^1 +
      (1/3:ℝ)*x^0*y^2 := by
    dsimp only [unit,excess,three,two,one,groupFee,pairFee,scale,y,x]
    ring
  rw [eq]
  positivity

lemma e (h : 1/3 ≤ c) (u : c ≤ 7/15) : 0 ≤ excess c := by
  let x := (15:ℝ)/2*(c-1/3)
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y x; linarith
  apply sub_nonneg.mp
  have eq : excess c - (0) =
      (1681/20250:ℝ)*x^3*y^0 +
      (983/4050:ℝ)*x^2*y^1 +
      (35/162:ℝ)*x^1*y^2 +
      (1/18:ℝ)*x^0*y^3 := by
    dsimp only [unit,excess,three,two,one,groupFee,pairFee,scale,y,x]
    ring
  rw [eq]
  positivity

lemma alpha (h : 1/3 ≤ c) (u : c ≤ 7/15) : (2-4*c)*groupFee c+(3*c-1)*pairFee c ≤ (1-c)/6 := by
  let x := (15:ℝ)/2*(c-1/3)
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y x; linarith
  apply sub_nonneg.mp
  have eq : (1-c)/6 - ((2-4*c)*groupFee c+(3*c-1)*pairFee c) =
      (404/50625:ℝ)*x^4*y^0 +
      (124/10125:ℝ)*x^3*y^1 +
      (8/2025:ℝ)*x^2*y^2 := by
    dsimp only [unit,excess,three,two,one,groupFee,pairFee,scale,y,x]
    ring
  rw [eq]
  positivity

lemma ae (h : 1/3 ≤ c) (u : c ≤ 7/15) : excess c ≤ unit c := by
  let x := (15:ℝ)/2*(c-1/3)
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y x; linarith
  apply sub_nonneg.mp
  have eq : unit c - (excess c) =
      (67/10125:ℝ)*x^3*y^0 +
      (37/405:ℝ)*x^2*y^1 +
      (79/405:ℝ)*x^1*y^2 +
      (1/9:ℝ)*x^0*y^3 := by
    dsimp only [unit,excess,three,two,one,groupFee,pairFee,scale,y,x]
    ring
  rw [eq]
  positivity

lemma local0 (h : 1/3 ≤ c) (u : c ≤ 7/15) : three c ≤ 2*unit c := by
  let x := (15:ℝ)/2*(c-1/3)
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y x; linarith
  apply sub_nonneg.mp
  have eq : 2*unit c - (three c) =
      (17/135:ℝ)*x^2*y^0 +
      (7/45:ℝ)*x^1*y^1 := by
    dsimp only [unit,excess,three,two,one,groupFee,pairFee,scale,y,x]
    ring
  rw [eq]
  positivity

lemma cap0 (h : 1/3 ≤ c) (u : c ≤ 7/15) : unit c ≤ 1/6 := by
  let x := (15:ℝ)/2*(c-1/3)
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y x; linarith
  apply sub_nonneg.mp
  have eq : 1/6 - (unit c) =
      (52/675:ℝ)*x^2*y^0 +
      (4/45:ℝ)*x^1*y^1 := by
    dsimp only [unit,excess,three,two,one,groupFee,pairFee,scale,y,x]
    ring
  rw [eq]
  positivity

lemma beta00 (h : 1/3 ≤ c) (u : c ≤ 7/15) : (1-c)*unit c+(3*c-1)*excess c ≤ (1-c)/6 := by
  let x := (15:ℝ)/2*(c-1/3)
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y x; linarith
  apply sub_nonneg.mp
  have eq : (1-c)/6 - ((1-c)*unit c+(3*c-1)*excess c) =
      (133/16875:ℝ)*x^4*y^0 +
      (433/10125:ℝ)*x^3*y^1 +
      (29/405:ℝ)*x^2*y^2 +
      (1/27:ℝ)*x^1*y^3 := by
    dsimp only [unit,excess,three,two,one,groupFee,pairFee,scale,y,x]
    ring
  rw [eq]
  positivity

lemma beta10 (h : 1/3 ≤ c) (u : c ≤ 7/15) : (2-4*c)*two c+2*(3*c-1)*one c ≤ 1/3 := by
  let x := (15:ℝ)/2*(c-1/3)
  let y := 1-x
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y x; linarith
  apply sub_nonneg.mp
  have eq : 1/3 - ((2-4*c)*two c+2*(3*c-1)*one c) =
      (808/50625:ℝ)*x^4*y^0 +
      (248/10125:ℝ)*x^3*y^1 +
      (16/2025:ℝ)*x^2*y^2 := by
    dsimp only [unit,excess,three,two,one,groupFee,pairFee,scale,y,x]
    ring
  rw [eq]
  positivity

end HalfBand
end

open HalfBand
theorem half_bundle_price_band_scalars (b d c : ℝ)
    (he : c = b+d) (h : 1/3 ≤ c) (u : c ≤ 7/15) :
    HalfScale.permits b d (scale c) ∧
    pairFee c ≤ groupFee c ∧ 0 ≤ three c ∧ three c ≤ 2*unit c ∧
    0 ≤ excess c ∧ excess c ≤ unit c ∧ unit c ≤ 1/6 ∧
    (2-4*c)*groupFee c+(3*c-1)*pairFee c ≤ (1-c)/6 ∧
    (1-c)*unit c+(3*c-1)*excess c ≤ (1-c)/6 ∧
    (2-4*c)*two c+2*(3*c-1)*one c ≤ 1/3 := by
  exact ⟨permit h u he,order h u,p3 h u,local0 h u,e h u,ae h u,cap0 h u,
    alpha h u,beta00 h u,beta10 h u⟩
end

section
noncomputable section
namespace HalfBand
open Finset HalfMenus HalfZone
set_option maxHeartbeats 2000000
variable {b d c : ℝ}

lemma scale_pos (h : 1/3 ≤ c) : 0 < scale c := by unfold scale; linarith

lemma short_pay {N : ℕ} (hn : 2 ≤ N) (hu : N ≤ 4)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (h : 1/3 ≤ b+d) (u : b+d ≤ 7/15) :
    (1:ℝ) * N * ((N:ℝ)-1) * scale (b+d) * b * d ≤ tariff (b+d) N := by
  have hx := mul_le_mul_of_nonneg_left
    (show 4*b*d ≤ (b+d)^2 by linarith only [sq_nonneg (b-d)]) (scale_pos h).le
  have hnon : 0 ≤ scale (b+d)*b*d := mul_nonneg (mul_nonneg (scale_pos h).le hb) hd
  rcases (show N = 2 ∨ N = 3 ∨ N = 4 by omega) with rfl|rfl|rfl <;>
    norm_num [tariff,pairFee] <;>
    linarith only [hx,hnon,short h u]

lemma mixed_pay {N : ℕ} (hn : 3 ≤ N) (hu : N ≤ 4)
    (h : 1/3 ≤ b+d) (u : b+d ≤ 7/15) :
    (1/2:ℝ) * N * ((N:ℝ)-1) * scale (b+d) * b * d ≤ tariff (b+d) N - (N:ℝ)*b/3 := by
  have sk := scale_pos h
  rcases (show N = 3 ∨ N = 4 by omega) with rfl|rfl
  · norm_num [tariff]
    apply le_of_mul_le_mul_left _ sk
    linarith only [mix3 h u,sq_nonneg (6*scale (b+d)*b-(1+3*scale (b+d)*(b+d)))]
  · norm_num [tariff]
    apply le_of_mul_le_mul_left _ sk
    linarith only [mix4 h u,sq_nonneg (4*scale (b+d)*b-(4/9+2*scale (b+d)*(b+d)))]

lemma long_pay {N : ℕ} (hn : 3 ≤ N) (hu : N ≤ 4)
    (h : 1/3 ≤ b+d) (u : b+d ≤ 7/15) :
    (((N:ℝ)-3)/7) * N * ((N:ℝ)-1) * scale (b+d) * b * d ≤
      tariff (b+d) N - (N:ℝ)*b/3 - (N:ℝ)*d/3 := by
  rcases (show N = 3 ∨ N = 4 by omega) with rfl|rfl
  · norm_num [tariff,groupFee]
    linarith only [sq_nonneg (b+d-1/3)]
  · norm_num [tariff]
    linarith only [long4 h u,mul_nonneg (scale_pos h).le (sq_nonneg (b-d))]

private lemma large_fee {N k : ℕ} {b : ℝ} (hb : 0 ≤ b) (hk : 3 ≤ k) (hu : k ≤ 4) :
    (N:ℝ)*b*(fee k : ℝ)/k ≤ (N:ℝ)*b/3 := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have e : fee k = 1 := by unfold fee; omega
  rw [e, Nat.cast_one, mul_one]
  exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg N) hb) (by norm_num) h

private lemma apply_budget {N z w : ℕ} {b d c U K : ℝ} (hn : 2 ≤ N)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hp : 0 ≤ K) (hz : (z:ℝ) ≤ (w:ℝ)*c)
    (hu : c * N * ((N:ℝ)-1) * K * b * d ≤ U) :
    (z:ℝ) * N * ((N:ℝ)-1) * K * b * d ≤ (w:ℝ)*U := by
  have lo : (2:ℝ) ≤ N := by exact_mod_cast hn
  have nn : 0 ≤ (N:ℝ)-1 := by linarith only [lo]
  calc
    _ ≤ ((w:ℝ)*c) * N * ((N:ℝ)-1) * K * b * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz
          (Nat.cast_nonneg N)) nn) hp) hb) hd
    _ = (w:ℝ) * (c * N * ((N:ℝ)-1) * K * b * d) := by simp only [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg w)

private lemma half_ratio {z w : ℕ} (h : 2*z ≤ w) : (z:ℝ) ≤ (w:ℝ)*(1/2) := by
  have p : ((2*z : ℕ):ℝ) ≤ (w:ℝ) := Nat.cast_le.mpr h
  simp only [Nat.cast_mul, Nat.cast_ofNat] at p
  linarith only [p]

set_option maxHeartbeats 1600000 in
/-- In a zone of two to four goods the extra cost of a joint grant can be
distributed over ordered pairs of distinct goods from the two traces.
Here k and l count the traces, r their intersection and j the joint grant.
Empty traces and the case of zero distinct pairs are allowed. -/
lemma charge {N k l j r : ℕ} {b d : ℝ}
    (hn : 2 ≤ N) (hu : N ≤ 4) (hk : k ≤ N) (hl : l ≤ N)
    (hrk : r ≤ k) (hrl : r ≤ l) (hU : k+l ≤ N+r)
    (hj : j ≤ k+l-r)
    (hj' : j ≤ (k+1)/2 + l)
    (hj₂ : j ≤ k + (l+1)/2)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (h : 1/3 ≤ b+d) (u : b+d ≤ 7/15) :
    ((j-1-fee k-fee l : ℕ) : ℝ) * N * ((N:ℝ)-1) * scale (b+d) * b * d ≤
      ((k*l-r : ℕ) : ℝ) *
        (tariff (b+d) N - (N:ℝ)*b*(fee k : ℝ)/k - (N:ℝ)*d*(fee l : ℝ)/l) := by
  let z := j-1-fee k-fee l
  have zk : z ≤ k := by dsimp only [z,fee]; omega
  have zl : z ≤ l := by dsimp only [z,fee]; omega
  by_cases sk : k ≤ 2
  · have ek : fee k = 0 := by unfold fee; omega
    by_cases sl : l ≤ 2
    · have el : fee l = 0 := by unfold fee; omega
      refine apply_budget (c:=1) hn hb hd (scale_pos h).le ?_ ?_
      · rw [mul_one]
        apply Nat.cast_le.mpr
        change z ≤ k*l-r
        have zj : z ≤ j-1 := by dsimp only [z]; omega
        by_cases k2 : 2 ≤ k
        · have km := Nat.mul_le_mul_right l k2
          omega
        by_cases l2 : 2 ≤ l
        · have lm := Nat.mul_le_mul_left k l2
          omega
        by_cases k0 : k = 0
        · omega
        have e : k*l = l := by rw [show k = 1 by omega, one_mul]
        omega
      · simpa only [ek,el,Nat.cast_zero,mul_zero,zero_div,sub_zero] using
          short_pay hn hu hb hd h u
    · have l3 : 3 ≤ l := by omega
      refine apply_budget (c:=1/2) hn hb hd (scale_pos h).le ?_ ?_
      · apply half_ratio
        change 2*z ≤ k*l-r
        have lm := Nat.mul_le_mul_left k l3
        omega
      · rw [ek, Nat.cast_zero, mul_zero, zero_div, sub_zero, mul_right_comm _ b d]
        rw [add_comm b d]
        exact (mixed_pay (b:=d) (d:=b) (l3.trans hl) hu (by linarith) (by linarith)).trans
          (sub_le_sub_left (large_fee (N:=N) hd l3 (hl.trans hu)) _)
  · have k3 : 3 ≤ k := by omega
    by_cases sl : l ≤ 2
    · have el : fee l = 0 := by unfold fee; omega
      refine apply_budget (c:=1/2) hn hb hd (scale_pos h).le ?_ ?_
      · apply half_ratio
        change 2*z ≤ k*l-r
        have km := Nat.mul_le_mul_right l k3
        omega
      · rw [el, Nat.cast_zero, mul_zero, zero_div, sub_zero]
        exact (mixed_pay (k3.trans hk) hu h u).trans
          (sub_le_sub_left (large_fee (N:=N) hb k3 (hk.trans hu)) _)
    · have l3 : 3 ≤ l := by omega
      have n3 := k3.trans hk
      refine apply_budget (c:=((N:ℝ)-3)/7) hn hb hd (scale_pos h).le ?_ ?_
      · have count0 : 7*z ≤ (k*l-r)*(N-3) := by
          have km := Nat.mul_le_mul_right l k3
          have lm := Nat.mul_le_mul_left k l3
          have ek : fee k = 1 := by unfold fee; omega
          have el : fee l = 1 := by unfold fee; omega
          have zj : z = j-1-1-1 := by unfold z; rw [ek,el]
          rcases (show N = 3 ∨ N = 4 by omega) with rfl|rfl
          · rw [Nat.sub_self,mul_zero]; omega
          rw [show (4:ℕ)-3=1 by decide,mul_one]
          by_cases kl : k = 3 ∧ l = 3
          · have ekl : k*l = 9 := by rw [kl.1,kl.2]
            omega
          omega
        have count : ((7*z : ℕ) : ℝ) ≤ (((k*l-r)*(N-3) : ℕ) : ℝ) :=
          Nat.cast_le.mpr count0
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub n3] at count
        change (z:ℝ) ≤ ((k*l-r : ℕ) : ℝ) * (((N:ℝ)-3)/7)
        linarith only [count]
      · exact (long_pay n3 hu h u).trans
          (sub_le_sub (sub_le_sub_left (large_fee (N:=N) hb k3 (hk.trans hu)) _)
            (large_fee (N:=N) hd l3 (hl.trans hu)))


variable {m : ℕ}
def rest (Z : Bundle m) (b d : ℝ) (S T : Bundle m) :=
  tariff (b+d) Z.card - solo Z b S - solo Z d T

lemma single_cap {Z : Bundle m} (hn : 2 ≤ Z.card) (hu : Z.card ≤ 4)
    (hb : 0 ≤ b) (hb' : b ≤ c) (h : 1/3 ≤ c) (u : c ≤ 7/15) (S) :
    solo Z b S ≤ tariff c Z.card := by
  have hn' : (2:ℝ) ≤ Z.card := by exact_mod_cast hn
  have hk : hits Z S ≤ Z.card := card_le_card inter_subset_right
  unfold solo
  by_cases hh : hits Z S ≤ 2
  · have hf : fee (hits Z S) = 0 := by unfold fee; omega
    rw [hf,Nat.cast_zero,mul_zero,zero_div]
    have hs := scale_pos h
    have hc : 0 ≤ c := by linarith
    unfold tariff
    apply mul_nonneg (show 0 ≤ (Z.card:ℝ)-1 by linarith)
    unfold pairFee groupFee
    split <;> positivity
  have h3 : 3 ≤ hits Z S := by omega
  apply le_trans (large_fee (N:=Z.card) hb h3 (hk.trans hu))
  have ha : (3:ℝ) ≤ Z.card := by exact_mod_cast h3.trans hk
  rw [tariff,if_neg (show Z.card ≠ 2 by omega),groupFee]
  linarith only [mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg Z.card),
    mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ (Z.card:ℝ)-3 by linarith),
    mul_nonneg (show 0 ≤ (Z.card:ℝ)-1 by linarith) (sq_nonneg (c-1/3))]

lemma mixed_bound (Z : Bundle m) (hn : 2 ≤ Z.card) (hu : Z.card ≤ 4)
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (lo : 1/3 ≤ b+d) (up : b+d ≤ 7/15) (S T) :
    (Z.card:ℝ) * ((Z.card:ℝ)-1) * (scale (b+d) * (extra Z S T:ℝ)) ≤
      (((S ∩ Z).card : ℝ) * (T ∩ Z).card - ((S ∩ Z) ∩ T).card) *
        rest Z b d S T / (b*d) := by
  have hi := card_inter_le_min Z S T
  have h1 : hits Z S ≤ Z.card := card_le_card inter_subset_right
  have h2 : hits Z T ≤ Z.card := card_le_card inter_subset_right
  have h3 : both Z S T ≤ hits Z S := hi.trans (min_le_left _ _)
  have h4 : both Z S T ≤ hits Z T := hi.trans (min_le_right _ _)
  have w : both Z S T ≤ hits Z S * hits Z T := by
    by_cases hz : hits Z T = 0
    · omega
    simpa using h3.trans (show hits Z S ≤ hits Z S * hits Z T by
      simpa using Nat.mul_le_mul_left (hits Z S) (show 1 ≤ hits Z T by omega))
  have ht := charge (j:=quota Z S T) hn hu h1 h2 h3 h4 (card_add_le Z S T)
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) hb.le hd.le lo up
  rw [Nat.cast_sub w,Nat.cast_mul] at ht
  apply (le_div_iff₀ (mul_pos hb hd)).mpr
  change _ ≤ ((hits Z S:ℝ) * hits Z T - both Z S T) * _
  unfold rest solo extra
  linarith only [ht]
end HalfBand
end

open HalfZone Finset HalfMenus HalfBand
set_option maxHeartbeats 2400000

theorem half_bundle_price_band_zone
    {m : ℕ} (Z : Bundle m) (b d : ℝ) (p q : Price m)
    (hn : 2 ≤ Z.card) (hu : Z.card ≤ 4) (hb : 0 < b) (hd : 0 < d)
    (lo : 1/3 ≤ b+d) (up : b+d ≤ 7/15)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d) :
    (∑ S, (fee (hits Z S):ℝ) * p S) + (∑ T, (fee (hits Z T):ℝ) * q T) +
      scale (b+d) * (∑ S, ∑ T, (extra Z S T:ℝ) * (p S * q T)) ≤ tariff (b+d) Z.card := by
  have h2 : (2:ℝ) ≤ Z.card := by exact_mod_cast hn
  have h := half_bundle_price_zone_average Z b d (tariff (b+d) Z.card) p q
    (solo Z b) (solo Z d) (rest Z b d) hn hb hd hp hq hp' hq'
    (by simpa [solo,hits,fee] using single_cap hn hu hb.le (show b ≤ b+d by linarith) lo up ∅) (single_cap hn hu hb.le (by linarith) lo up) (single_cap hn hu hd.le (by linarith) lo up)
    (by intro S T; unfold rest; linarith)
  rw [solo_equation Z p hb,solo_equation Z q hd] at h
  apply le_of_mul_le_mul_left _ (show 0 < (Z.card:ℝ) * ((Z.card:ℝ)-1) by
    exact mul_pos (by linarith) (by linarith))
  rw [mul_add,mul_add]
  apply le_trans _ h
  apply add_le_add le_rfl
  rw [← mul_assoc,mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun T _ => ?_
  have hi := mul_le_mul_of_nonneg_right (mixed_bound Z hn hu hb hd lo up S T)
    (mul_nonneg (hp.1 S) (hq.1 T))
  simpa only [div_mul_eq_mul_div,mul_assoc] using hi
end

noncomputable section
namespace HalfBand
open Finset HalfMenus HalfTrace HalfZone
variable {m : ℕ} {c : Price m} {w : Fin m → ℝ}
set_option maxHeartbeats 2000000
lemma aggregate_band (F : Finset (Bundle m)) {b d : ℝ} {p q : Price m}
    (hz : ∀ Z ∈ F, 2 ≤ Z.card ∧ Z.card ≤ 4)
    (hc : ∀ Z ∈ F, 0 ≤ c Z) (hw : ∀ e, 0 ≤ w e)
    (hb : 0 < b) (hd : 0 < d) (lo : 1/3 ≤ b+d) (up : b+d ≤ 7/15)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d) :
    (∑ S, debit F c w S * p S) + (∑ T, debit F c w T * q T) +
      scale (b+d) * (∑ S, ∑ T, contact F c S T * (p S * q T)) ≤
      (b+d)*(∑ e, w e) + ∑ Z ∈ F, c Z * tariff (b+d) Z.card := by
  have h (Z) (hz' : Z ∈ F) := mul_le_mul_of_nonneg_left
    (half_bundle_price_band_zone Z b d p q (hz Z hz').1 (hz Z hz').2 hb hd lo up hp hq hp' hq')
    (hc Z hz')
  have z := sum_le_sum h
  have single (p : Price m) :
      (∑ S, debit F c w S * p S) = (∑ S, (∑ e ∈ S, w e)*p S) +
        ∑ Z ∈ F, c Z * ∑ S, (fee (hits Z S):ℝ)*p S := by
    simp only [debit,add_mul,sum_add_distrib,sum_mul,mul_sum,mul_assoc]
    congr 1
    rw [sum_comm]
  have joint : (∑ S, ∑ T, contact F c S T * (p S * q T)) =
      ∑ Z ∈ F, c Z * (∑ S, ∑ T, (extra Z S T:ℝ)*(p S * q T)) := by
    simp only [contact,sum_mul,mul_sum,mul_assoc]
    conv_lhs =>
      arg 2; ext S; rw [sum_comm]
    rw [sum_comm]
  rw [single,single,joint]
  simp only [mul_add,sum_add_distrib] at z
  have dist : scale (b+d) * (∑ Z ∈ F, c Z * (∑ S, ∑ T, (extra Z S T:ℝ)*(p S * q T))) =
      ∑ Z ∈ F, c Z * (scale (b+d) * (∑ S, ∑ T, (extra Z S T:ℝ)*(p S * q T))) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [dist]
  linarith only [z,item_avg hw hp',item_avg hw hq']

end HalfBand
end

open Finset HalfMenus HalfTrace HalfZone
set_option maxHeartbeats 2000000

open HalfBand

theorem half_bundle_price_band_reserve
    {m : ℕ} (b d M W X : ℝ) (p q g h u v : Price m)
    (F : Finset (Bundle m)) (c : Price m) (w : Fin m → ℝ)
    (hb : 0 < b) (hd : 0 < d) (lo : 1/3 ≤ b+d) (up : b+d ≤ 7/15)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (hl : lam F) (hz : ∀ Z ∈ F, 2 ≤ Z.card ∧ Z.card ≤ 4)
    (hc : ∀ Z ∈ F, 0 ≤ c Z) (hw : ∀ e, 0 ≤ w e)
    (hx : X + (b+d)*(∑ e, w e) + (∑ Z ∈ F, c Z * tariff (b+d) Z.card) ≤ 7/6 * M)
    (hprice : ∀ A B, Disjoint A B → M - loss F c w (A ∪ B) + g A + h B ≤ W) :
    6/7 * (X + (∑ S, u S * p S) + (∑ T, v T * q T)) ≤ W := by
  have hem : loss F c w ∅ = 0 := by simp [loss,hits]
  have he : 0 ≤ W - M := by
    have h := hprice ∅ ∅ (by simp)
    rw [empty_union,hem,hg0,hh0] at h
    linarith only [h]
  have hk : HalfScale.permits b d (scale (b+d)) := permit lo up rfl
  have h0 : debit F c w ∅ = 0 := by simp [debit,hits,fee]
  have hn (S T) : 0 ≤ contact F c S T :=
    sum_nonneg fun Z hZ => mul_nonneg (hc Z hZ) (Nat.cast_nonneg _)
  have h1 (S) : contact F c S ∅ = 0 := by
    exact sum_eq_zero fun Z _ => by rw [(cross_empty Z S).1, Nat.cast_zero, mul_zero]
  have h2 (T) : contact F c ∅ T = 0 := by
    exact sum_eq_zero fun Z _ => by rw [(cross_empty Z T).2, Nat.cast_zero, mul_zero]
  have uf (Z) (hs : Z ∈ F) := (hz Z hs).2
  have hf := forms F hl uf hc hw (g:=g) (h:=h) (E:=W-M)
    (fun A B h => by linarith only [hprice A B h])
  have hf' := forms F hl uf hc hw (g:=h) (h:=g) (E:=W-M) (by
    intro A B h
    rw [union_comm]
    linarith only [hprice B A h.symm])
  have hflip : (fun T S => contact F c S T) = contact F c := by
    funext T S
    exact sum_congr rfl fun Z _ => by rw [cross_symm Z S T]
  have step' := half_bundle_price_split_certificate b d (W-M) (scale (b+d)) p q g h u v
    (debit F c w) (debit F c w) (contact F c) hb.le hd.le he hk hp hq hp' hq'
    hg0 hh0 hs ht h0 h0 hn h1 h2 hf (by rw [hflip]; exact hf')
  have pay := aggregate_band F hz hc hw hb hd lo up hp hq hp' hq'
  linarith only [hx,step',pay]
