import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRayCurvature
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFourthGain
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerEighthGain
import AFTD.Kb.NumberTheory.DyadicStepFromFourBounds
import AFTD.Kb.NumberTheory.DyadicMinorHighDifferences
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerLowerCurvature
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFirstRowCurvature
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRaySlope
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGrowingMultiplier
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFirstRow
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerLowerSlope
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences

/-!
# stern_diatomic_filtered_growing_slope

Topic: elementary_number_theory   Node: 856c79a8602f

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Distribution of the normalized gap determinant and its consequences for the dyadic half-grid.

For natural m,t,r,a with t+10 at most 2^(r+1) and a at least (t+11)(r+1), write R(p,u) for the ratio of the half-filter determinant at shift four and order 8·2^u·(m+1)−2 to that at shift zero and order 8·2^u·(m+1), modulo 2^(p+1). If R(9,a) is divisible by 64, increasing a by 2^(t+1) increases R(t+9,a) by 2^(t+9) modulo 2^(t+10).
-/

namespace DiatomicTail
open DiatomicRatioScale DiatomicBatch DiatomicRayStep
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600

def Low (m a : ℕ) := (64:A 9) ∣ ray m a 9

lemma along {m a : ℕ} (ha : 6≤a) (h : Low m a) (j : ℕ) : Low m (a+2*j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [show a+2*(j+1)=a+2*j+2 by omega]
    have t:=slope m (a+2*j) (by omega) ih
    unfold Low
    rw [sub_eq_iff_eq_add.mp t]
    exact dvd_add (show (64:A 9) ∣ 512 from ⟨8,by decide⟩) ih

lemma base (m a p : ℕ) (ha : 8≤a) (h : Low m a) :
    (2:A p)^2 ∣ valD m 0 0 0 a p ∧ (2:A p)^3 ∣ valD m 0 1 0 a p ∧
      (2:A p)^4 ∣ valD m 1 1 0 a p := by
  have e:=lows m a (by omega)
  refine ⟨upgrade _ (reduceVal m 0 0 0 a) p 4 2 (by decide) e.1.1,
    upgrade _ (reduceVal m 0 1 0 a) p 4 3 (by decide) e.2.1.1,
    upgrade _ (reduceVal m 1 1 0 a) p 9 4 (by decide) ?_⟩
  simp only [Low,topMinor,piece] at h
  exact factor16 _ _ _ (four8 m a) (eightB m a (by omega)) h

lemma first (m a p : ℕ) (ha : 8≤a) (h : Low m a) :
    (2:A p)^4 ∣ valD m 0 0 1 a p ∧ (2:A p)^5 ∣ valD m 0 1 1 a p ∧
      (2:A p)^7 ∣ valD m 1 1 1 a p := by
  refine ⟨upgrade _ (reduceVal m 0 0 1 a) p 4 4 (by decide) (lows m a (by omega)).1.2.1,
    upgrade _ (reduceVal m 0 1 1 a) p 5 5 (by decide) ?_,
    upgrade _ (reduceVal m 1 1 1 a) p 7 7 (by decide) ?_⟩
  · change _ ∣ corner 5 m (a+2) 0 1-corner 5 m a 0 1
    rw [(stern_diatomic_inverse_corner_first_row m a (by omega)).2]
    obtain ⟨u,hu⟩:=(base m a 5 ha h).2.2
    change corner 5 m a 1 1=_ at hu
    rw [hu,←mul_assoc]
    exact dvd_mul_of_dvd_left (show (2:A 5)^5 ∣ 4*2^4 from ⟨2,by decide⟩) _
  · change _ ∣ corner 7 m (a+2) 1 1-corner 7 m a 1 1
    rw [stern_diatomic_inverse_corner_lower_slope m a (by omega)]
    exact dvd_refl _

lemma second (m a p : ℕ) (ha : 8≤a) (h : Low m a) :
    (2:A p)^7 ∣ valD m 0 0 2 a p ∧ (2:A p)^8 ∣ valD m 0 1 2 a p ∧
      (2:A p)^9 ∣ valD m 1 1 2 a p := by
  obtain ⟨x,y⟩:=stern_diatomic_inverse_corner_first_row_curvature m a ha
  have c:=stern_diatomic_inverse_corner_lower_curvature m a ha
  have b:=(base m a 8 ha h).2.2
  refine ⟨upgrade _ (reduceVal m 0 0 2 a) p 8 7 (by decide) ?_,
    upgrade _ (reduceVal m 0 1 2 a) p 8 8 (by decide) y,
    upgrade _ (reduceVal m 1 1 2 a) p 8 9 (by decide) ?_⟩
  · have e : (2:A 8)^8 ∣ valD m 0 0 2 a 8-16*corner 8 m a 1 1:=x
    have f : (2:A 8)^8 ∣ 16*corner 8 m a 1 1 := by
      rw [show (2:A 8)^8=16*2^4 by decide]
      exact mul_dvd_mul (dvd_refl _) b
    exact (pow_dvd_pow _ (by decide : 7≤8)).trans (by simpa using dvd_add e f)
  · change _ ∣ (corner 8 m (a+4) 1 1-corner 8 m (a+2) 1 1)-
        (corner 8 m (a+2) 1 1-corner 8 m a 1 1)
    rw [c]
    exact dvd_zero _

lemma secondR (m a p : ℕ) (ha : 8≤a) (h : Low m a) :
    (2:A p)^11 ∣ fd m 2 a p := by
  apply upgrade _ (reduceFD m 2 a) p 10 11 (by decide)
  change _ ∣ (ray m (a+4) 10-ray m (a+2) 10)-(ray m (a+2) 10-ray m a 10)
  rw [DiatomicCurve.curved m a ha,show (2:A 10)^11=32*2^6 by decide]
  exact mul_dvd_mul (dvd_refl _) (upgrade _ (reduceRay m a) 10 9 6 (by decide) h)
end
end DiatomicTail
namespace DiatomicTail
open DiatomicRatioScale DiatomicBatch
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
lemma fourth (m a p : ℕ) (ha : 10≤a) :
    (2:A p)^9 ∣ valD m 0 0 4 a p ∧ (2:A p)^8 ∣ valD m 0 1 4 a p ∧
      (2:A p)^10 ∣ valD m 1 1 4 a p := by
  obtain ⟨x,y,z⟩:=stern_diatomic_inverse_corner_fourth_gain m a (by omega)
  exact ⟨upgrade _ (reduceVal m 0 0 4 a) p 10 9 (by decide) x,
    upgrade _ (reduceVal m 0 1 4 a) p 10 8 (by decide) ((pow_dvd_pow _ (by decide : 8≤9)).trans y),
    upgrade _ (reduceVal m 1 1 4 a) p 10 10 (by decide) z⟩
lemma eighth (m a p : ℕ) (ha : 10≤a) :
    (2:A p)^9 ∣ valD m 0 0 8 a p ∧ (2:A p)^9 ∣ valD m 0 1 8 a p ∧
      (2:A p)^11 ∣ valD m 1 1 8 a p := by
  obtain ⟨x,y,z⟩:=stern_diatomic_inverse_corner_eighth_gain m a (by omega)
  exact ⟨upgrade _ (reduceVal m 0 0 8 a) p 10 9 (by decide) x,
    upgrade _ (reduceVal m 0 1 8 a) p 10 9 (by decide) y,
    upgrade _ (reduceVal m 1 1 8 a) p 10 11 (by decide) z⟩

lemma high (H : ∀ {R : Type} [CommRing R] (a b c : ℕ → R) (i : ℕ)
    (h0 : ∀ j : ℕ, (4:R) ∣ a (i+2*j) ∧ (8:R) ∣ b (i+2*j) ∧ (16:R) ∣ c (i+2*j))
    (h1 : ∀ j : ℕ, (16:R) ∣ (fwdDiff (2:ℕ)) a (i+2*j) ∧
      (32:R) ∣ (fwdDiff (2:ℕ)) b (i+2*j) ∧ (128:R) ∣ (fwdDiff (2:ℕ)) c (i+2*j))
    (h2 : ∀ j : ℕ, (128:R) ∣ (fwdDiff (2:ℕ))^[2] a (i+2*j) ∧
      (256:R) ∣ (fwdDiff (2:ℕ))^[2] b (i+2*j) ∧ (512:R) ∣ (fwdDiff (2:ℕ))^[2] c (i+2*j))
    (h4 : ∀ j : ℕ, (512:R) ∣ (fwdDiff (2:ℕ))^[4] a (i+2*j) ∧
      (256:R) ∣ (fwdDiff (2:ℕ))^[4] b (i+2*j) ∧ (1024:R) ∣ (fwdDiff (2:ℕ))^[4] c (i+2*j))
    (h8 : (512:R) ∣ (fwdDiff (2:ℕ))^[8] a i ∧
      (512:R) ∣ (fwdDiff (2:ℕ))^[8] b i ∧ (2048:R) ∣ (fwdDiff (2:ℕ))^[8] c i),
    let F := fun j => a j*c j-b j^2
    (4096:R) ∣ (fwdDiff (2:ℕ))^[4] F i ∧ (8192:R) ∣ (fwdDiff (2:ℕ))^[8] F i)
    (m a p : ℕ) (ha : 10≤a) (h : Low m a) :
    (4096:A p) ∣ fd m 4 a p ∧ (8192:A p) ∣ fd m 8 a p := by
  have g:=along (by omega : 6≤a) h
  have F : rays m p=fun j=>piece m 0 0 p j*piece m 1 1 p j-piece m 0 1 p j^2 := by
    funext j
    exact topMinor m j p
  unfold fd
  rw [F]
  refine H (piece m 0 0 p) (piece m 0 1 p) (piece m 1 1 p) a ?_ ?_ ?_ ?_ ?_
  · intro j
    have z := base m (a+2*j) p (by omega) (g j)
    norm_num [valD] at z
    exact z
  · intro j
    have z := first m (a+2*j) p (by omega) (g j)
    norm_num [valD] at z
    exact z
  · intro j
    have z := second m (a+2*j) p (by omega) (g j)
    norm_num [valD] at z
    exact z
  · intro j
    have z := fourth m (a+2*j) p (by omega)
    norm_num [valD] at z
    exact z
  · have z := eighth m a p ha
    norm_num [valD] at z
    exact z
end
end DiatomicTail
namespace DiatomicTail
open DiatomicRatioScale DiatomicRayStep
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
lemma scale (H : ∀ {R : Type} [CommRing R] (f : ℕ → R) (i t : ℕ)
    (h1 : (1024:R) ∣ f (i+2)-f i-512)
    (h2 : ∀ j : ℕ, (2048:R) ∣ (fwdDiff (2:ℕ))^[2] f (i+2*j))
    (h4 : ∀ j : ℕ, (4096:R) ∣ (fwdDiff (2:ℕ))^[4] f (i+2*j))
    (h8 : ∀ j : ℕ, (8192:R) ∣ (fwdDiff (2:ℕ))^[8] f (i+2*j))
    (high : ∀ k : ℕ, 16 ≤ k → k ≤ 2^t →
      (2:R)^min k (t+10) ∣ (fwdDiff (2:ℕ))^[k] f i),
    (2:R)^(t+10) ∣ f (i+2^(t+1)) - f i - 2^(t+9))
    (hhigh : ∀ m a p, 10≤a → Low m a →
      (4096:A p) ∣ fd m 4 a p ∧ (8192:A p) ∣ fd m 8 a p)
    (m t r a : ℕ) (hp : t+10≤2^(r+1)) (ha : (t+11)*(r+1)≤a) (h : Low m a) :
    ray m (a+2^(t+1)) (t+9)-ray m a (t+9) = 2^(t+9) := by
  have aa : 10≤a:=by nlinarith
  let p:=t+9
  have g1 : (1024:A p) ∣ rays m p (a+2)-rays m p a-512 := by
    have z:=upgrade (fun q=>ray m (a+2) q-ray m a q-512)
      (fun q s e=>by rw [map_sub,map_sub,reduceRay,reduceRay,map_ofNat]) p 9 10 (by decide)
      (by rw [slope m a (by omega) h,sub_self];exact dvd_zero _)
    norm_num [rays] at z
    exact z
  have tail:=along (by omega : 6≤a) h
  have g:=H (rays m p) a t g1 (fun j=>by
      have z := secondR m (a+2*j) p (by omega) (tail j)
      norm_num [fd] at z
      exact z)
    (fun j=>(hhigh m _ p (by omega) (tail j)).1) (fun j=>(hhigh m _ p (by omega) (tail j)).2)
    (by
      intro k _ _
      let b:=min k (t+10)
      apply longer m p b a _ k (min_le_left ..) a le_rfl
      intro j hj
      apply mixed m p r j b hp
      have b1 : b≤t+10:=min_le_right ..
      nlinarith)
  have nil : (2:A p)^(t+10)=0:=by
    change (2:ZMod (2^(t+10)))^(t+10)=0
    exact_mod_cast (ZMod.natCast_self (2^(t+10)))
  rw [nil,zero_dvd_iff,sub_eq_zero] at g
  exact g
end
end DiatomicTail
namespace DiatomicTail
open DiatomicRatioScale DiatomicBatch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4400

def Scaling : Prop := ∀ m t r a : ℕ, t+10≤2^(r+1) → (t+11)*(r+1)≤a → Low m a →
    ray m (a+2^(t+1)) (t+9)-ray m a (t+9) = 2^(t+9)
variable (S : Scaling)
include S
lemma iterateStep (m t r a : ℕ) (hp : t+10≤2^(r+1)) (ha : (t+11)*(r+1)≤a)
    (h : Low m a) (k : ℕ) :
    ray m (a+2^(t+1)*k) (t+9)-ray m a (t+9) = (k:A (t+9))*2^(t+9) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have g : Low m (a+2^(t+1)*k) := by
      rw [pow_succ',mul_assoc]
      exact along (by nlinarith) h _
    have e:=S m t r _ hp (by omega) g
    rw [Nat.mul_succ,←add_assoc,Nat.cast_succ]
    linear_combination e+ih

end
end DiatomicTail
namespace DiatomicTail
lemma law : Scaling :=
  scale dyadic_step_from_four_bounds (high dyadic_minor_high_differences)
end DiatomicTail

theorem stern_diatomic_filtered_growing_slope (m t r a : ℕ)
    (hp : t+10≤2^(r+1)) (ha : (t+11)*(r+1)≤a) :
    let b := fun (p i : ℕ) =>
      (((sternDiatomic i+sternDiatomic (i+1)+sternDiatomic (i+2))/2 : ℕ) : ZMod (2^(p+1)))
    let H := fun (p h n : ℕ) => (Matrix.of (fun i j : Fin n => b p (i.val+j.val+h))).det
    let R := fun p u : ℕ =>
      let n:=4*(2^(u+1)*(m+1))
      H p 4 (n-2)*Ring.inverse (H p 0 n)
    (64:ZMod 1024) ∣ R 9 a →
      R (t+9) (a+2^(t+1)) - R (t+9) a = 2^(t+9) := by
  exact DiatomicTail.law m t r a hp ha
