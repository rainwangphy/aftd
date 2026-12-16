import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherMixedEnergy
import AFTD.Kb.Tcs.JacobiFisherMixedBalance
import AFTD.Kb.Tcs.JacobiFisherMixedRegularity
import AFTD.Kb.Tcs.JacobiFisherMixedStart
import AFTD.Kb.Tcs.G

/-!
# jacobi_fisher_mixed_bounds

Topic: combinatorics   Node: 7b4cfb5cdc5c

Provenance: helper lemma. OP-3727. Auxiliary result for the two-parameter Jacobi iterate problem motivated by arXiv:2612.17520, Section 4. Induct first on the derivatives in the first coordinate and then on the second. The sole possibly negative neighboring row is j=1. The second-row lower bound absorbs its contribution.

If M satisfies Reg and the array F obeys the two subtraction recurrences Chain, for u≤i, v≤j, i+j≤q and j≥2 the value F(u,v,i,j) is between (1−(u+v)/(2q))M(i,j) and the smaller of 2M(i,j) and (1+v/4)M(i,j).
-/

open Finset Filter Polynomial JF
namespace JFLate
noncomputable section
set_option maxHeartbeats 1600000
variable {a b d z : ℝ} {q : ℕ} {M : ℕ → ℕ → ℝ}

def ratio (q n : ℕ) := 1-(n:ℝ)/(2*q)

lemma decstep {u v h r t : ℝ} {n i j q : ℕ}
    (pd : 0<d) (pq : 3≤q) (pr : 0≤r) (pt : 0≤t)
    (hu : ratio q n*t≤u) (hv : v≤2*h) (ph : 0≤h) (e : 4*q*r*h≤d*t) :
    ratio q (n+1)*t ≤ u-r/(d+i+j)*v := by
  have p : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have s : r/(d+i+j)*v ≤ t/(2*q) := by
    apply le_trans (mul_le_mul_of_nonneg_left hv (by positivity))
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [e,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) pt,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) pt]
  rw [show ratio q (n+1)*t = ratio q n*t-t/(2*q) by unfold ratio;push_cast;ring]
  linarith

lemma fraclo (pq : 3≤q) {n : ℕ} (l : n≤q) : (1:ℝ)/2 ≤ ratio q n := by
  have p : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have e : (n:ℝ)≤q := by exact_mod_cast l
  unfold ratio
  field_simp
  linarith

structure Chain (a b d : ℝ) (M : ℕ → ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  base : ∀ i j, F 0 0 i j=M i j
  left : ∀ u i j, u ≤ i → F (u+1) 0 (i+1) j=F u 0 (i+1) j-(a+i)/(d+i+j)*F u 0 i j
  right : ∀ u v i j, u ≤ i → v ≤ j → F u (v+1) i (j+1)=F u v i (j+1)-(b+j)/(d+i+j)*F u v i j

variable {F : ℕ → ℕ → ℕ → ℕ → ℝ}
lemma leftbd (r : Reg a b d z q M) (t : Chain a b d M F)
    (u i j : ℕ) (l : u ≤ i) (ij : i+j≤q) :
    ratio q u*M i j≤F u 0 i j ∧ F u 0 i j≤M i j := by
  induction u generalizing i with
  | zero => simp [t.base,ratio]
  | succ u ih =>
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨p,h⟩ := ih (i+1) (by omega) ij
      obtain ⟨s,b'⟩ := ih i (by omega) (by omega)
      have g : 0≤F u 0 i j := le_trans
        (mul_nonneg (le_trans (by norm_num) (fraclo r.pq (show u≤q by omega))) (r.nn i j)) s
      rw [t.left _ _ _ (by omega)]
      have d' := r.hd
      have a' := r.ha
      exact ⟨decstep r.hd r.pq (by positivity) (r.nn _ _) p (b'.trans
          (by linarith [r.nn i j])) (r.nn _ _) (r.x i j (by omega)),
        (sub_le_self _ (mul_nonneg (by positivity) g)).trans h⟩

lemma onebd (r : Reg a b d z q M) (t : Chain a b d M F)
    (u i v : ℕ) (l : u ≤ i) (l' : v≤1) (ij : i+1≤q) :
    -(b*z/d) ≤ F u v i 1 ∧ F u v i 1≤M i 1 := by
  obtain ⟨p,h⟩ := leftbd r t u i 1 l ij
  have a' := r.hb
  have d' := r.hd
  have z' := r.pz
  have g : 0 ≤ ratio q u := le_trans (by norm_num) (fraclo r.pq (by omega))
  have g1 := le_trans (mul_nonneg g (r.nn _ _)) p
  rcases (show v=0 ∨ v=1 by omega) with e|e
  · subst v
    exact ⟨le_trans (by simp; positivity) g1,h⟩
  subst v
  obtain ⟨s,h'⟩ := leftbd r t u i 0 l (by omega)
  have g2 := le_trans (mul_nonneg g (r.nn _ _)) s
  have eq := t.right u 0 i 0 l le_rfl
  simp only [Nat.cast_zero,add_zero] at eq
  rw [eq]
  refine ⟨?_,(sub_le_self _ (mul_nonneg (by positivity) g2)).trans h⟩
  have v' : b/(d+i)*F u 0 i 0 ≤ b*z/d := by
    apply le_trans (mul_le_mul_of_nonneg_left (h'.trans (r.p0 i (by omega)).2) (by positivity))
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) d' (by simp)
  linarith

end
end JFLate
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

theorem jacobi_fisher_mixed_bounds {a b d z : ℝ} {q : ℕ} {M : ℕ → ℕ → ℝ} {F : ℕ → ℕ → ℕ → ℕ → ℝ} (r : JFLate.Reg a b d z q M) (t : JFLate.Chain a b d M F)
    (u v i j : ℕ) (l : u ≤ i) (l' : v ≤ j) (ij : i+j≤q) (hj : 2 ≤ j) :
    JFLate.ratio q (u+v)*M i j≤F u v i j ∧ F u v i j≤2*M i j ∧ F u v i j≤(1+v/4:ℝ)*M i j := by
  induction v generalizing j with
  | zero =>
    obtain ⟨u1,u2⟩ := JFLate.leftbd r t u i j l ij
    exact ⟨u1,by linarith [r.nn i j],by simpa using u2⟩
  | succ v ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨s,h⟩ := ih (j+1) (by omega) ij hj
      have b' := r.hb
      have d' := r.hd
      have z' := r.pz
      have z0 := r.nn i j
      have z1 := r.nn i (j+1)
      rw [t.right u v i j l (by omega)]
      have e : F u v i j≤2*M i j ∧ (b+j)/(d+i+j)*F u v i j ≥ -(M i (j+1)/4) ∧
          (2 ≤ j → 0≤(b+j)/(d+i+j)*F u v i j) := by
        by_cases eq : j=1
        · subst j
          obtain ⟨g,p⟩ := JFLate.onebd r t u i v l (by omega) (by omega)
          refine ⟨by linarith,?_,by omega⟩
          apply le_trans _ (mul_le_mul_of_nonneg_left g (by positivity))
          rw [mul_neg,neg_le_neg_iff,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
          have h2 := r.p2 i ij
          push_cast
          linarith only [h2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) z1,z1,
            show 0≤d*M i 2 by positivity]
        obtain ⟨v1,v2⟩ := ih j (by omega) (by omega) (by omega)
        have g := JFLate.fraclo r.pq (show u+v≤q by omega)
        have p := mul_nonneg (le_trans (by norm_num) g) z0
        have hh := mul_nonneg (show 0≤(b+j)/(d+i+j) by positivity) (p.trans v1)
        exact ⟨v2.1,by linarith,fun _ => hh⟩
      refine ⟨JFLate.decstep r.hd r.pq (by positivity) z1 s e.1 z0 (r.y i j (by omega) (by omega)),?_,?_⟩
      · by_cases eq : j=1
        · have : (v:ℝ) ≤ 1 := by exact_mod_cast (show v≤1 by omega)
          linarith only [h.2,e.2.1,mul_le_mul_of_nonneg_right this z1,z1]
        linarith only [e.2.2 (by omega),h.1]
      push_cast
      linarith only [h.2,e.2.1]
