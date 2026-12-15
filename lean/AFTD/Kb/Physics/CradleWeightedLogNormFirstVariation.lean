import AFTD.Prelude
import AFTD.Kb.Physics.CradleSignedReproducingPolynomialStability
import AFTD.Kb.Physics.CradleGridProjection
import AFTD.Kb.Physics.CradleLogNormFirstVariation
import AFTD.Kb.Physics.CradleDyadicPolynomialStability

/-!
# cradle_weighted_log_norm_first_variation

Topic: classical_mechanics   Node: 0b462e65b76a

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

On any finite grid x take a degree at most d polynomial p normalized to one at zero and orthogonal to lower degrees under nonnegative w, of squared norm a>0. Let K be a polynomial of lower degree or zero reproducing evaluation at zero on lower degrees for w. Suppose z≥w/2, (w−z)²≤wh, h≥0, 0≤e≤1/100 and the h-weighted squared norms of p,K are at most e²a and e²/a. Then some similarly normalized and orthogonal q for z has positive squared norm M, and log(M/a) differs from (∑zᵢp(xᵢ)²−a)/a + 2∑(zᵢ−wᵢ)p(xᵢ)Kᵢ by at most 100e².
-/

open Finset Polynomial CradleScale
set_option maxHeartbeats 2000000

theorem cradle_weighted_log_norm_first_variation {n d : ℕ} {x w z h K : Fin (n+1) → ℝ}
    {p : Polynomial ℝ} {a e : ℝ}
    (pw : ∀ i, 0 ≤ w i) (ph : ∀ i, 0 ≤ h i)
    (lo : ∀ i, w i ≤ 2*z i) (sq : ∀ i, (w i-z i)^2 ≤ w i*h i)
    (dp : p.natDegree ≤ d) (p0 : p.eval 0 = 1) (op : CradleScale.ort x w p d)
    (rep : ∃ g : Polynomial ℝ, (g = 0 ∨ g.natDegree < d) ∧ ∀ i, g.eval (x i) = K i)
    (ker : ∀ f : Polynomial ℝ, f.natDegree < d →
      (∑ i, w i*f.eval (x i)*K i) = f.eval 0)
    (pa : 0 < a) (ep : CradleScale.E w (CradleScale.ev x p) = a)
    (pe : 0 ≤ e) (se : e ≤ 1/100)
    (hp : CradleScale.E h (CradleScale.ev x p) ≤ e^2*a)
    (hk : a*CradleScale.E h K ≤ e^2)
    : ∃ q : Polynomial ℝ, q.eval 0 = 1 ∧ q.natDegree ≤ d ∧ CradleScale.ort x z q d ∧
      0 < CradleScale.E z (CradleScale.ev x q) ∧
      |Real.log (CradleScale.E z (CradleScale.ev x q) / a) -
        ((CradleScale.E z (CradleScale.ev x p) - a) / a +
          2*∑ i, (z i - w i)*p.eval (x i)*K i)| ≤ 100*e^2 := by
  have pz (i) : 0 ≤ z i := by linarith [pw i,lo i]
  obtain ⟨f,hf,oq⟩ := cradle_grid_projection (d:=d) x z pz p
  have r := ort_zero op f hf
  have l := ort_zero oq f hf
  have k : (∑ i, w i*f.eval (x i)*K i) = f.eval 0 := by
    rcases hf with e|e
    · simp [e]
    exact ker f e
  let B := E w (ev x f)
  let C := E z (ev x f)
  have bp : 0 ≤ B := CradleScale.ep pw _
  have cp : 0 ≤ C := CradleScale.ep pz _
  have bc : B ≤ 2*C := ec lo _
  have t : ∑ i, (w i-z i)*p.eval (x i)*f.eval (x i) = -C := by
    simp only [proj,eval_sub] at r l
    rw [show (∑ i, (w i-z i)*p.eval (x i)*f.eval (x i)) =
      (∑ i, w i*p.eval (x i)*f.eval (x i)) -
      (∑ i, z i*(p.eval (x i)-f.eval (x i))*f.eval (x i)) - C by
        unfold C E ev
        rw [←sum_sub_distrib,←sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring,r,l]; ring
  have c : C ≤ 2*e^2*a := by
    have b := CradleEdge.mixed pw ph sq (ev x p) (ev x f)
    unfold ev at b
    rw [t,sq_abs] at b
    have u := b.trans (mul_le_mul hp bc bp (mul_nonneg (sq_nonneg e) pa.le))
    change (-C)^2 ≤ e^2*a*(2*C) at u
    nlinarith only [u,cp,mul_nonneg (sq_nonneg e) pa.le]
  have small : |∑ i, (w i-z i)*K i*f.eval (x i)| ≤ 2*e^2 := by
    have u := CradleEdge.mixed pw ph sq K (ev x f)
    have b : B ≤ 4*e^2*a := by linarith only [bc,c]
    have g := u.trans (mul_le_mul_of_nonneg_left b (CradleScale.ep ph K))
    have t' := mul_le_mul_of_nonneg_left hk (sq_nonneg e)
    change |∑ i, (w i-z i)*K i*f.eval (x i)|^2 ≤ E h K*(4*e^2*a) at g
    nlinarith only [g,t',sq_nonneg e]
  have bridge : (∑ i, z i*(p.eval (x i)-f.eval (x i))*K i) = 0 := by
    obtain ⟨g,hg,gv⟩ := rep
    simpa only [proj,eval_sub,gv] using ort_zero oq g hg

  have sk : |∑ i, (z i-w i)*p.eval (x i)*K i| ≤ e := by
    have u := CradleEdge.mixed pw ph sq K (ev x p)
    rw [ep, mul_comm (E h K)] at u
    have u' := u.trans hk
    have eq : (∑ i, (z i-w i)*p.eval (x i)*K i) = -∑ i, (w i-z i)*K i*ev x p i := by
      rw [←sum_neg_distrib]; exact sum_congr rfl fun i _ => by unfold ev; ring
    rw [eq,abs_neg]
    nlinarith only [u',pe]
  have sp : |E z (ev x p) - a| ≤ e*a := by
    have u := CradleEdge.mixed pw ph sq (ev x p) (ev x p)
    rw [ep] at u
    have u' := u.trans (mul_le_mul_of_nonneg_right hp pa.le)
    have eq : (∑ i, (w i-z i)*ev x p i*ev x p i) = a-E z (ev x p) := by
      rw [←ep,E,E,←sum_sub_distrib];exact sum_congr rfl fun i _ => by ring
    rw [eq,abs_sub_comm] at u'
    nlinarith only [u',mul_nonneg pe pa.le]
  let H := ∑ i, (z i-w i)*p.eval (x i)*K i
  have err : |f.eval 0-H| ≤ 2*e^2 := by
    have kz : (∑ i, w i*p.eval (x i)*K i) = 0 := by
      obtain ⟨g,hg,gv⟩ := rep
      simpa only [proj,gv] using ort_zero op g hg
    have e0 : f.eval 0-H = (∑ i, (w i-z i)*K i*f.eval (x i)) := by
      rw [← k]
      unfold H
      calc
        _ = (∑ i, (w i-z i)*K i*f.eval (x i)) +
            (∑ i, w i*p.eval (x i)*K i) - ∑ i, z i*(p.eval (x i)-f.eval (x i))*K i := by
          rw [←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib]
          exact sum_congr rfl fun i _ => by ring
        _ = _ := by rw [kz,bridge];ring
    rwa [e0]
  have ff : |f.eval 0| ≤ 2*e := by
    change |H| ≤ e at sk
    have e2 : 2*e^2 ≤ e := by nlinarith only [pe,se]
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp err).1,(abs_le.mp err).2,(abs_le.mp sk).1,(abs_le.mp sk).2,e2]
  have e1 : E z (ev x (p-f)) = E z (ev x p)-C := by
    have h : E z (ev x (p-f)) = E z (ev x p) - C -
        2*(∑ i, z i*(p.eval (x i)-f.eval (x i))*f.eval (x i)) := by
      unfold C E ev
      rw [←sum_sub_distrib,mul_sum,←sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [eval_sub];ring
    simp only [proj,eval_sub] at l
    rw [h,l];ring
  let u := (p-f).eval 0
  have ue : u = 1-f.eval 0 := by simp [u,p0]
  have up : 0 < u := by linarith only [ue,(abs_le.mp ff).2,se]
  have ut : |u-1| ≤ 2*e := by simpa [ue] using ff
  let b := E z (ev x (p-f)) / a
  have ca : 0 ≤ C/a := div_nonneg cp pa.le
  have ct : C/a ≤ 2*e^2 := (div_le_iff₀ pa).mpr c
  have beq : b-1 = (E z (ev x p)-a)/a - C/a := by
    unfold b;rw [e1];field_simp;ring
  have bt : |b-1| ≤ 2*e := by
    have g : |(E z (ev x p)-a)/a| ≤ e := by rw [abs_div,abs_of_pos pa];exact (div_le_iff₀ pa).mpr sp
    rw [beq,abs_le]
    constructor <;> nlinarith only [ca,ct,pe,se,(abs_le.mp g).1,(abs_le.mp g).2]
  have bpos : 0 < b := by linarith only [(abs_le.mp bt).1,se]
  let q := Polynomial.C u⁻¹*(p-f)
  have ne : u ≠ 0 := up.ne'
  have en : E z (ev x q) = E z (ev x (p-f))/u^2 := by
    rw [E,E,sum_div]
    apply sum_congr rfl
    intro i _
    unfold ev q
    rw [eval_mul,eval_C];field_simp

  refine ⟨q,?_,?_,?_,?_,?_⟩
  · unfold q
    rw [eval_mul,eval_C];exact inv_mul_cancel₀ ne
  · apply (natDegree_C_mul_le _ _).trans
    exact natDegree_sub_le _ _ |>.trans (max_le dp (by rcases hf with h|h; simp [h]; exact h.le))
  · intro g hg
    calc
      _ = u⁻¹*proj x z (p-f) g := by
        unfold proj q
        rw [mul_sum];exact sum_congr rfl fun i _ => by rw [eval_mul,eval_C];ring
      _ = 0 := by rw [oq g hg,mul_zero]
  · rw [en]
    have a1 : 0 < E z (ev x (p-f)) := by simpa using (lt_div_iff₀ pa).mp bpos
    positivity
  have tb := CradleDrift.taylor (by linarith only [pe]) (by linarith only [se]) bt
  have tu := CradleDrift.taylor (by linarith only [pe]) (by linarith only [se]) ut
  rw [en,div_right_comm,Real.log_div bpos.ne' (pow_ne_zero 2 ne),Real.log_pow]
  change |Real.log b - ↑(2:ℕ)*Real.log u - ((E z (ev x p)-a)/a+2*H)| ≤ _
  push_cast
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp tb).1,(abs_le.mp tb).2,(abs_le.mp tu).1,
    (abs_le.mp tu).2,(abs_le.mp err).1,(abs_le.mp err).2,ue,beq,ca,ct,sq_nonneg e]
