import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherMixedEnergy
import AFTD.Kb.Tcs.JacobiFisherMixedBalance
import AFTD.Kb.Tcs.JacobiFisherMixedRegularity
import AFTD.Kb.Tcs.JacobiFisherMixedStart
import AFTD.Kb.Tcs.JacobiFisherMixedBounds
import AFTD.Kb.Tcs.JacobiFisherMixedRecursion
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_mixed_transfer

Topic: combinatorics   Node: 91d8dfe24040

Provenance: helper lemma. OP-3727. Auxiliary result for the two-parameter Jacobi iterate problem motivated by arXiv:2612.17520, Section 4. Commute each derivative through each lowering. At the shifted weights all integral terms of the Jacobi operator vanish, leaving a common positive factor. At degree q the q-fold derivatives are constant and recover the polynomial by the homogeneous binomial expansion.

For a,b>0, 2≤p, q≤p and a beta weight of positive mass, positivity at x of the displayed weighted homogeneous sum of normalized mixed derivatives of the starting square implies positivity there of the Jacobi–Fisher iterate at k=p−q.
-/

open Finset Filter Polynomial JF
namespace JFLate
noncomputable section
set_option maxHeartbeats 1600000
variable {a b : ℝ} {W : Func}
lemma expand_mix (q : ℕ) (n : ℝ) (f : ℝ[X]) (x : ℝ) :
    (∑ j ∈ range (q+1), (q.choose j:ℝ) *
      ((mix n f (q-j) j).eval x*x^(q-j)*(1-x)^j)) =
    den q (n+1)*f.eval x := by
  induction q with
  | zero => simp [mix,left,den]
  | succ q e =>
    rw [sum_choose_succ_mul (fun j i => (mix n f i j).eval x*x^i*(1-x)^j) q,
      ←sum_add_distrib,d2,mul_assoc,e.symm,mul_sum]
    apply sum_congr rfl
    intro j hj
    have lj : j≤q := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [show q+1-j=q-j+1 by omega,mU,mR,pow_succ,pow_succ,Nat.cast_sub lj]
    simp only [U,R,Y,eval_add,eval_mul,eval_C,eval_sub,eval_X,eval_one]
    ring

lemma denfac (q : ℕ) : den q ((q:ℝ)+1)=(q.factorial:ℝ) := by
  induction q with
  | zero => simp [den]
  | succ q e =>
    rw [Nat.cast_succ,d1,e,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]

def poly (W : Func) (q : ℕ) (B : ℕ → ℕ → ℝ) (x : ℝ) :=
  ∑ j ∈ range (q+1), (q.choose j:ℝ)*(B (q-j) j/V W (q-j) j 1*x^(q-j)*(1-x)^j)

lemma transport (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1)
    (p q k : ℕ) (hk : q+k≤p) :
    let f := jacobi_fisher_iterate a b p
    ∃ c : ℝ, 0<c ∧ ∀ i j : ℕ, i+j=q →
      V W i j (mix (p-(k:ℝ)) (f k) i j) = c*V W i j (mix p (f 0) i j) := by
  intro f
  induction k with
  | zero => exact ⟨1,one_pos,by intros;simp⟩
  | succ k ih =>
    obtain ⟨c,hc,t⟩ := ih (by omega)
    let n := (p:ℝ)-k
    have le : (q:ℝ)+1 ≤ n := by
      unfold n; rw [le_sub_iff_add_le];exact_mod_cast (by omega : q+1+k≤p)
    have hn : 0<n-q := by linarith
    have z : 0<n+a+b-1 := by linarith [Nat.cast_nonneg (α:=ℝ) q]
    refine ⟨(n-q)*(n+a+b-1)*c,by positivity,?_⟩
    intro i j e
    have g := (beta ha hb w pw i j).1
    rw [show f (k+1)=Q a b n (f k) by rfl,Nat.cast_succ,←sub_sub,mpass,
      Q,map_add,cmul,show V W i j (L (a+i) (b+j) (mix n (f k) i j))=0 from g (derivative _),
      zero_add,t i j e]
    have r : (q:ℝ)=i+(j:ℝ) := by exact_mod_cast e.symm
    unfold n
    rw [r]
    ring

end
end JFLate
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

theorem jacobi_fisher_mixed_transfer {a b : ℝ} {W : Func} (ha : 0<a) (hb : 0<b) (w : good W a b) (pw : 0<W 1)
    (p q : ℕ) (hp : 2≤p) (l : q≤p) (x : ℝ) :
    let f := jacobi_fisher_iterate a b p
    let t := JFLate.scaled W a b p (f 0)
    0 < JFLate.poly W q (fun i j => t i j i j) x → 0 < (f (p-q)).eval x := by
  intro f t ht
  obtain ⟨c,pc,e⟩ := JFLate.transport ha hb w pw p q (p-q) (by omega)
  have df : (f (p-q)).natDegree≤q := by
    have h := (JF.iterate a b ha hb w pw p hp (p-q) (by omega)).1
    rwa [show p-(p-q)=q by omega] at h
  rw [show (p:ℝ)-↑(p-q:ℕ)=q by rw [Nat.cast_sub l];ring] at e
  let g := JFLate.den q (p+a+b+q)
  have pg : 0<g := JFLate.dpos _ (by linarith [Nat.cast_nonneg (α:=ℝ) p])
  have z : (q.factorial:ℝ)*(f (p-q)).eval x = (c*g)*JFLate.poly W q (fun i j => t i j i j) x := by
    rw [←JFLate.denfac,←JFLate.expand_mix,JFLate.poly,mul_sum]
    apply sum_congr rfl
    intro j hj
    let i := q-j
    have eq : i+j=q := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))
    have u := e i j eq
    let z := (JFLate.mix q (f (p-q)) i j).eval x
    have m : JFLate.mix q (f (p-q)) i j = C z := by
      have s := eq_C_of_natDegree_eq_zero
        (Nat.eq_zero_of_le_zero (show (JFLate.mix q (f (p-q)) i j).natDegree≤0 by
          simpa [eq] using JFLate.mdeg q _ df i j eq.le))
      have h := congrArg (fun t : ℝ[X] => t.eval x) s
      rw [eval_C] at h
      exact s.trans (congrArg C h.symm)
    change JFLate.V W i j (JFLate.mix q (f (p-q)) i j) = c*JFLate.V W i j (JFLate.mix p (f 0) i j) at u
    rw [m,←mul_one (C _),cmul] at u
    have pv := (JFLate.beta ha hb w pw i j).2
    have v : z=c*g*(t i j i j/JFLate.V W i j 1) := by
      have h : t i j i j = JFLate.V W i j (JFLate.mix p (f 0) i j)/g := by
        unfold t JFLate.scaled g
        rw [eq,show (p:ℝ)+a+b+i+j=p+a+b+q by rw [←eq];push_cast;ring]
      rw [h]
      field_simp
      <;> linarith only [u]
    change (q.choose j:ℝ)*(z*x^i*(1-x)^j)=_
    rw [v]
    unfold i
    ring
  exact pos_of_mul_pos_right (z.symm ▸ mul_pos (mul_pos pc pg) ht)
    (by positivity : (0:ℝ)≤q.factorial)
