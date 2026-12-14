import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_moment_stability

Topic: classical_mechanics   Node: 9745c623658e

Provenance: helper lemma. AFTD helper for the moment comparison in OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V.

For two symmetric positive free chains with n+1 masses and spectral data V and W, suppose the reference squared frequencies x start at zero with the others at least one. Let 0 < t ≤ 1 be at most the smallest mass fraction in the reference, with max x ≤ t·2^L for a natural L. Assume the other chain also starts at zero. Suppose a positive multiple of its endpoint measure agrees through degree n with weights z on the reference grid where |zⱼ−V.pⱼ| ≤ e V.pⱼ and 0 ≤ e ≤ 1/100. If the reference contrast is at most R ≥ 0, the new contrast is at most (1+40e)^(6(2(L+1)+1)) R.
-/

namespace CradleScale
open Finset Polynomial
open CradleCuts hiding P
noncomputable section

variable {n d k L : ℕ} {x y z w v m M : Vec n} {a A : Fin n → ℝ}
    {t c e : ℝ}

def moments (k : ℕ) (x z y v : Vec n) :=
  ∀ f : ℝ[X], f.natDegree ≤ k →
    (∑ i, z i*f.eval (x i)) = ∑ i, v i*f.eval (y i)

theorem tilt (h : moments n x z y v) (hn : 0 < n) :
    moments (n-1) (n:=n) x (xf x z) y (xf y v) := by
  intro f b
  have a := h (X*f) (natDegree_mul_le.trans (by rw [natDegree_X];omega))
  unfold xf
  simp only [eval_mul,eval_X] at a
  simp_rw [mul_assoc,mul_left_comm (x _) (z _) _,mul_left_comm (y _) (v _) _]
  exact a

theorem compare_poly {p q : ℝ[X]} (m : moments k x z y v) (deg : 2*d ≤ k)
    (pw : ∀ i, 0 ≤ w i) (pz : ∀ i, 0 ≤ z i)
    (h0 : x 0 = 0) (l : ∀ i, i ≠ 0 → 1 ≤ x i)
    (mx : ∀ i, x i ≤ t*2^L) (pa : 0 < t) (ua : t ≤ 1)
    (pe : 0 ≤ e) (se : e ≤ 1/100) (ne : near e w z)
    (p0 : p.eval 0 = 1) (q0 : q.eval 0 = 1)
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d)
    (op : ort x w p d) (oq : ort y v q d)
    (pos : 0 < E v (ev y q)) (nz : w 0 ≠ 0 → t*E w (ev x p) ≤ w 0) :
    E w (ev x p) ≤ Cst e L * E v (ev y q) ∧ E v (ev y q) ≤ Cst e L * E w (ev x p) := by
  have shift (f : ℝ[X]) (b : f.natDegree ≤ d) : proj x z q f = proj y v q f := by
    have a := m (q*f) (natDegree_mul_le.trans (by omega))
    simp only [proj,eval_mul,mul_assoc] at a ⊢
    exact a
  have eq : E z (ev x q) = E v (ev y q) := by
    simpa only [E,ev,proj,pow_two,mul_assoc] using shift q dq
  have b : ort x z q d := by
    intro f h;rw [shift f h.le,oq f h]
  rw [←eq] at pos ⊢
  exact cradle_dyadic_polynomial_stability pw pz h0 l mx pa ua pe se ne p0 q0 dp dq op b pos nz

theorem cst (pe : 0 ≤ e) (L : ℕ) : 1 ≤ Cst e L :=
  one_le_pow₀ (by linarith)

theorem mirrored {r : ℕ} {u v : Fin r → ℝ} {b : ℝ}
    (um : ∀ i, u i.rev = u i) (vm : ∀ i, v i.rev = v i)
    (left : ∀ i : Fin r, 2*i.val < r → v i ≤ b*(c*u i) ∧ c*u i ≤ b*v i)
    (i : Fin r) : v i ≤ b*(c*u i) ∧ c*u i ≤ b*v i := by
  by_cases h : 2*i.val < r
  · exact left i h
  simpa only [um,vm] using left i.rev (by rw [Fin.val_rev];omega)

structure Shift (V : Spectral x m a) (W : Spectral y M A) (z : Vec n)
    (c t e : ℝ) (L : ℕ) : Prop where
  x0 : x 0 = 0
  y0 : y 0 = 0
  floor : ∀ i, i ≠ 0 → 1 ≤ x i
  mx : ∀ i, x i ≤ t*2^L
  pt : 0 < t
  ut : t ≤ 1
  start : ∀ i, t ≤ V.p 0 * m i
  pe : 0 ≤ e
  se : e ≤ 1/100
  pc : 0 < c
  ne : near e (wf V 1) z
  mom : moments n x z y (wf W c)
  mm : ∀ i, m i.rev = m i
  mm' : ∀ i, M i.rev = M i
  km : ∀ i, a i.rev = a i
  km' : ∀ i, A i.rev = A i

variable {V : Spectral x m a} {W : Spectral y M A} (h : Shift V W z c t e L)
include h
theorem wz (i) : 0 ≤ wf V 1 i ∧ 0 ≤ z i := by
  have l : 0 ≤ wf V 1 i := mul_nonneg zero_le_one (V.pp i).le
  have q := (abs_le.mp (h.ne i)).2
  exact ⟨l,by nlinarith [h.se]⟩

theorem compare_m (i) :
    M i ≤ Cst e L*(c*m i) ∧ c*m i ≤ Cst e L*M i := by
  refine mirrored h.mm h.mm' ?_ i
  intro j hj
  obtain ⟨p,p0,dp,op,fp⟩ := mass_poly V h.x0 1 j
  obtain ⟨q,q0,dq,oq,fq⟩ := mass_poly W h.y0 c j
  have pc := h.pc
  have pm := V.hm j
  have pn := W.hm j
  have r := compare_poly h.mom (by omega : 2*j.val ≤ n)
    (fun i => (wz h i).1) (fun i => (wz h i).2) h.x0 h.floor h.mx
    h.pt h.ut h.pe h.se h.ne p0 q0 dp dq op oq (by rw [fq];positivity) (by
      intro
      rw [fp,wf,one_mul,←mul_div_assoc,mul_one,div_le_iff₀ pm]
      exact h.start j)
  rw [fp,fq] at r
  obtain ⟨r1,r2⟩ := r
  field_simp at r1 r2
  constructor <;> linarith

theorem compare_k (i) :
    A i ≤ (Cst e L)^3*(c*a i) ∧ c*a i ≤ (Cst e L)^3*A i := by
  refine mirrored h.km h.km' ?_ i
  intro j hj
  obtain ⟨p,p0,dp,op,fp⟩ := spring_poly V h.x0 1 j
  obtain ⟨q,q0,dq,oq,fq⟩ := spring_poly W h.y0 c j
  have pc := h.pc
  have pm := mp V.hm j
  have pn := mp W.hm j
  have pk := V.hk j
  have pK := W.hk j
  have px (i) : 0 ≤ x i := by
    by_cases i0 : i=0
    · simp [i0,h.x0]
    linarith [h.floor i i0]
  have v : near e (xf x (wf V 1)) (xf x z) := by
    intro i
    rw [xf,xf,←mul_sub,abs_mul,abs_of_nonneg (px i)]
    linarith only [mul_le_mul_of_nonneg_left (h.ne i) (px i)]
  have r := compare_poly (w:=xf x (wf V 1)) (tilt h.mom (by omega)) (by omega : 2*j.val ≤ n-1)
    (fun i => mul_nonneg (px i) (wz h i).1) (fun i => mul_nonneg (px i) (wz h i).2)
    h.x0 h.floor h.mx h.pt h.ut h.pe h.se v p0 q0 dp dq op oq
    (by rw [fq];positivity) (by simp [xf,h.x0])
  rw [fp,fq] at r
  obtain ⟨r1,r2⟩ := r
  have c0 : 0 < Cst e L := lt_of_lt_of_le zero_lt_one (cst h.pe _)
  have s1 : mass M j ≤ Cst e L*(c*mass m j) := by
    simp only [mass,mul_sum]
    exact sum_le_sum fun i _ => (compare_m h i).1
  have s2 : c*mass m j ≤ Cst e L*mass M j := by
    simp only [mass,mul_sum]
    exact sum_le_sum fun i _ => (compare_m h i).2
  field_simp at r1 r2
  constructor
  · apply le_of_mul_le_mul_right _ (mul_pos pc (sq_pos_of_pos pm))
    linarith only [r2,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pn.le s1 2)
      (mul_pos c0 pk).le]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos pn)
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos pc pm).le s2 2) pK.le
    have q := mul_le_mul_of_nonneg_left r1 pc.le
    linarith only [q,mul_le_mul_of_nonneg_left v c0.le]
end
end CradleScale

theorem spring_chain_moment_stability{n L : ℕ}
    {x y z m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {t c e : ℝ}
    {V : CradleCuts.Spectral x m k} {W : CradleCuts.Spectral y M K}
    (h : CradleScale.Shift V W z c t e L)
    {R : ℝ} (pr : 0 ≤ R) (old : spring_chain_contrast m k ≤ R) :
    spring_chain_contrast M K ≤ (CradleScale.Cst e L)^6*R := by
  let b := CradleScale.Cst e L
  have cp := h.pc
  have bp : 1 ≤ b := CradleScale.cst h.pe L
  have b0 : 0 < b := by linarith
  rw [spring_chain_contrast_le_iff m k V.hm V.hk] at old
  rw [spring_chain_contrast_le_iff M K W.hm W.hk]
  constructor
  · intro i j
    have c1 : M i ≤ b*(c*m i) := (CradleScale.compare_m h i).1
    have c2 : c*m j ≤ b*M j := (CradleScale.compare_m h j).2
    have v : b^2 ≤ b^6 := pow_le_pow_right₀ bp (by decide)
    have w := mul_le_mul_of_nonneg_right v (mul_nonneg pr (W.hm j).le)
    linarith only [c1,mul_le_mul_of_nonneg_left c2 (mul_nonneg b0.le pr),
      mul_le_mul_of_nonneg_left (old.1 i j) (mul_pos b0 cp).le,w]
  · intro i j
    have c1 : K i ≤ b^3*(c*k i) := (CradleScale.compare_k h i).1
    have c2 : c*k j ≤ b^3*K j := (CradleScale.compare_k h j).2
    linarith only [c1,mul_le_mul_of_nonneg_left c2 (mul_nonneg (pow_nonneg b0.le 3) pr),
      mul_le_mul_of_nonneg_left (old.2 i j) (mul_pos (pow_pos b0 3) cp).le]
