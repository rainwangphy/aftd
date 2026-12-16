import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.JacobiFisherHarmonicSplit
import AFTD.Kb.Tcs.JacobiFisherHarmonicNonneg
import AFTD.Kb.Tcs.JacobiFisherShiftedForcing
import AFTD.Kb.Tcs.JacobiFisherHarmonicGrowth
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_harmonic_energy

Topic: combinatorics   Node: d799f146f181

Provenance: helper lemma. OP-3727. Bound on the Jacobi iterates motivated by arXiv:2612.17520, Section 4. Apply the growth estimate at each of the r successive stages, whose degrees all exceed q.

For a≥1/2, b≥1, real q>0 and 2K²≤(1−x)q² at a point of (0,1), let D specify a harmonic square generator of degree q+r. Its value times K^(2r) is at most (1−x)^r times the value of its rth harmonic lowering.
-/

open Polynomial JF
namespace JFWing
noncomputable section
set_option maxHeartbeats 1600000
variable {a b x q K : ℝ} {i : ℕ}

structure Data (a b q : ℝ) (i : ℕ) where
  f : ℝ[X]
  j : ℕ
  r : ℕ
  m : ℝ
  e : Q (a+i) (b+j) m f=0
  deg : 2*m+i+j=q+r
def Data.vol (D : Data a b q i) (x : ℝ) :=
  (rep a b D.r (q+D.r) (term i D.j D.f)).eval x
lemma Data.pos (D : Data a b q i) (ha : 1/2≤a) (hb : 1≤b)
    (hx : 0<x) (hy : x<1) : 0≤D.vol x := by
  unfold vol
  rw [←D.deg]
  exact jacobi_fisher_harmonic_nonneg a b ha (by linarith) x ⟨hx.le,hy.le⟩ _ _ _ _ _ D.e

def Data.next (D : Data a b q i) (h : 1≤D.r) : Data a b q i where
  f := R D.m D.f
  j := D.j+1
  r := D.r-1
  m := D.m-1
  e := by
    rw [Nat.cast_succ,←add_assoc b,←commute,D.e]; simp [R]
  deg := by rw [Nat.cast_sub h,Nat.cast_succ,Nat.cast_one];linarith only [D.deg]

lemma Data.dec (D : Data a b q i) (ha : 1/2≤a) (hb : 1≤b)
    (hx : 0<x) (hy : x<1) (h : 1≤D.r) : (D.next h).vol x ≤ D.vol x := by
  let k := D.r-1
  have hr : D.r=k+1 := by unfold k;omega
  have hb' : 1/2≤b := by linarith
  have good {f : ℝ[X]} {j l : ℕ} {n : ℝ} (he : Q (a+j) (b+l) n f=0)
      (v : 2*n+j+l=q+k) : 0≤(rep a b k (q+k) (term j l f)).eval x := by
    rw [←v]
    exact jacobi_fisher_harmonic_nonneg a b ha hb' x ⟨hx.le,hy.le⟩ _ _ _ _ _ he
  unfold vol
  rw [←D.deg,hr,rep,jacobi_fisher_harmonic_split _ _ ha hb' _ _ _ _ D.e,
      show 2*D.m+↑i+D.j-1=q+k by rw [D.deg,hr,Nat.cast_succ];ring]
  simp only [repadd,repmul,eval_add,eval_mul,eval_C]
  obtain ⟨pa,ua⟩ := wle ha i
  obtain ⟨pb,ub⟩ := wle hb' D.j
  have deg := D.deg
  rw [hr,Nat.cast_succ] at deg
  apply le_trans _ (le_add_of_nonneg_right ?_)
  · apply le_trans _ (le_add_of_nonneg_left ?_)
    · show (D.next h).vol x ≤ (2-w b D.j)*(D.next h).vol x
      apply le_mul_of_one_le_left ((D.next h).pos ha hb hx hy)
      have t : w b D.j ≤ 1 := by
        by_cases z : D.j=0
        · simp [z,w]
        have u : (0:ℝ)< D.j := by exact_mod_cast (show 0<D.j by omega)
        rw [w,div_le_one (by linarith)]
        linarith
      linarith
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr ua) ?_) ?_
    · apply good (n:=D.m-1) _ (by push_cast;linarith only [deg])
      rw [Nat.cast_succ,←add_assoc a,←ucomm,D.e];simp [U]
    by_cases z : i=0
    · simp [z,w]
    apply mul_nonneg pa
    apply good (n:=D.m) _ (by rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one];linarith only [deg])
    rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one,←add_sub_assoc,xcomm,sub_add_cancel,D.e]
    simp [U]
  by_cases z : D.j=0
  · simp [z,w]
  apply mul_nonneg pb
  apply good (n:=D.m) _ (by rw [Nat.cast_sub (by omega : 1≤D.j),Nat.cast_one];linarith only [deg])
  rw [Nat.cast_sub (by omega : 1≤D.j),Nat.cast_one,←add_sub_assoc,ycomm,sub_add_cancel,D.e]
  simp [R]

end
end JFWing
set_option maxHeartbeats 2400000
set_option maxRecDepth 3200

theorem jacobi_fisher_harmonic_energy {a b x q K : ℝ} {i : ℕ} (D : JFWing.Data a b q i) (ha : 1/2≤a) (hb : 1≤b)
    (hx : 0<x) (hy : x<1) (pq : 0<q) (size : 2*K^2≤(1-x)*q^2) :
    (K^2)^D.r*(JFWing.term i D.j D.f).eval x≤(1-x)^D.r*D.vol x := by
  let m := D.m
  let n := 2*D.m+i+D.j
  let z := JFWing.term i D.j D.f
  suffices ∀ r : ℕ, r≤D.r → (K^2)^r*z.eval x≤(1-x)^r*(JFWing.rep a b r n z).eval x by
    unfold JFWing.Data.vol
    rw [←D.deg]
    exact this D.r le_rfl
  intro r
  induction r with
  | zero => intro; simp [JFWing.rep]
  | succ r ih =>
    intro h
    have e : q≤n-r := by
      have : (r:ℝ)≤D.r := by exact_mod_cast (show r≤D.r by omega)
      unfold n; linarith only [this,D.deg]
    have px := sub_pos.mpr hy
    have a0 : 2*K^2 ≤ (1-x)*(n-r)^2 :=
      size.trans (mul_le_mul_of_nonneg_left (sq_le_sq₀ pq.le (pq.le.trans e) |>.mpr e) px.le)
    have u : 0≤(JFWing.rep a b r n z).eval x :=
      jacobi_fisher_harmonic_nonneg a b ha (by linarith) x ⟨hx.le,hy.le⟩ _ _ _ _ _ D.e
    have t : (n-r)^2*(JFWing.rep a b r n z).eval x ≤ 2*(JFWing.rep a b (r+1) n z).eval x :=
      jacobi_fisher_harmonic_growth ha (by linarith) hx hy D.e r
    have s : K^2*(JFWing.rep a b r n z).eval x ≤ (1-x)*(JFWing.rep a b (r+1) n z).eval x := by
      linarith only [mul_le_mul_of_nonneg_right a0 u,mul_le_mul_of_nonneg_left t px.le]
    rw [pow_succ,pow_succ (1-x)]
    linarith only [mul_le_mul_of_nonneg_left s (pow_nonneg px.le r),
      mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg K)]
