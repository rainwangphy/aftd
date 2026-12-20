import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.FlatObservableSpectralRounding
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.Tcs.G

/-!
# flat_observable_six_strict_gaps

Topic: quantum   Node: ac10ca06bebd

Provenance: original. Related work: OP-4066, applications of flat_observable_spectral_rounding suggested by experiments 70128, 70131 and 70141.

For any pair of natural numbers (r,m) equal to (384,6989), (2127,95002), (3914,239128), (4269,272660), (31581,5565278) or (819811,741057082) the following is impossible. Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose c is a positive real number and for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)².
-/

open scoped Matrix
namespace FlatGap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
def err (r m : ℕ) (u : ℝ) : ℝ :=
  let c := (m:ℝ)/((r+1)*r)
  let s := (Real.sqrt c)⁻¹
  let E := (r:ℝ)*c^2 + 3*c - 1
  (u+2)/(2*(u+1)^2) * (s^4*m*E) + s^3*E*(m+|c-1| *r)/2
def bound (r m : ℕ) (u : ℝ) : Prop :=
  let c := (m:ℝ)/((r+1)*r)
  let s := (Real.sqrt c)⁻¹
  let E := (r:ℝ)*c^2 + 3*c - 1
  s^4*(c*(r+1))*E ≤ (1-u^2)^2
def target (r m : ℕ) : ℝ :=
  let c := (m:ℝ)/((r+1)*r)
  let s := (Real.sqrt c)⁻¹
  (r:ℝ) + s*(m-(c-1)*r) + m*r
lemma block {r m : ℕ} (hr : 0 < r) (hm : 1 ≤ m) (u : ℝ) (n : ℕ) (hu : 0 ≤ u)
    (hu1 : u ≤ 1) (hv : bound r m u) (hlo : 2*(n:ℝ) + err r m u < target r m)
    (hhi : target r m + err r m u < 2*((n:ℝ)+1)) :
    ∀ (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (p : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2), False := by
  intro A c p ha ht hg hf
  have sc := (flat_observable_triple_energy A ha ht hg hf).1
  have h : c = (m:ℝ)/((r+1)*r) := by
    rw [eq_div_iff (by positivity),← mul_assoc]
    exact sc.symm
  have v := flat_observable_spectral_rounding hm A c p ha ht hg hf u hu hu1
  rw [h] at v
  obtain ⟨k,hk⟩ := v hv
  change |target r m - 2*(k:ℝ)| ≤ err r m u at hk
  rw [abs_le] at hk
  rcases le_or_gt k n with hkn | hnk
  · have g : (k:ℝ) ≤ n := by exact_mod_cast hkn
    linarith only [hk,hlo,g]
  · have g : (n:ℝ) + 1 ≤ k := by exact_mod_cast hnk
    linarith only [hk,hhi,g]

lemma intervals (r m : ℕ)
    (h : (r = 384 ∧ m = 6989) ∨ (r = 2127 ∧ m = 95002) ∨
      (r = 3914 ∧ m = 239128) ∨ (r = 4269 ∧ m = 272660) ∨
      (r = 31581 ∧ m = 5565278) ∨ (r = 819811 ∧ m = 741057082)) :
    ∃ (u : ℝ) (n : ℕ), 0 < r ∧ 1 ≤ m ∧ 0 ≤ u ∧ u ≤ 1 ∧ bound r m u ∧
      2*(n:ℝ) + err r m u < target r m ∧ target r m + err r m u < 2*((n:ℝ)+1) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨9/10,1358993,by decide,by decide,by norm_num,by norm_num,?_,?_,?_⟩ <;>
      simp only [bound,target,err] <;> num_ineq 55
  · refine ⟨9/10,101370750,by decide,by decide,by norm_num,by norm_num,?_,?_,?_⟩ <;>
      simp only [bound,target,err] <;> num_ineq 55
  · refine ⟨9/10,468947983,by decide,by decide,by norm_num,by norm_num,?_,?_,?_⟩ <;>
      simp only [bound,target,err] <;> num_ineq 55
  · refine ⟨9/10,583126795,by decide,by decide,by norm_num,by norm_num,?_,?_,?_⟩ <;>
      simp only [bound,target,err] <;> num_ineq 55
  · refine ⟨9/10,87915999968,by decide,by decide,by norm_num,by norm_num,?_,?_,?_⟩ <;>
      simp only [bound,target,err] <;> num_ineq 55
  · refine ⟨9/10,303774545069883,by decide,by decide,by norm_num,by norm_num,?_,?_,?_⟩ <;>
      simp only [bound,target,err] <;> num_ineq 55
end
end FlatGap

theorem flat_observable_six_strict_gaps (r m : ℕ)
    (h : (r = 384 ∧ m = 6989) ∨ (r = 2127 ∧ m = 95002) ∨
      (r = 3914 ∧ m = 239128) ∨ (r = 4269 ∧ m = 272660) ∨
      (r = 31581 ∧ m = 5565278) ∨ (r = 819811 ∧ m = 741057082)) :
    ∀ (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (p : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2), False := by
  obtain ⟨u,n,hr,hm,hu,hu1,hv,hlo,hhi⟩ := FlatGap.intervals r m h
  exact FlatGap.block hr hm u n hu hu1 hv hlo hhi
