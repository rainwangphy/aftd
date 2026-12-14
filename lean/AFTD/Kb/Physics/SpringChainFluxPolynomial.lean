import AFTD.Prelude
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.Physics.SpringChainUniformModeSandwich
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_flux_polynomial

Topic: classical_mechanics   Node: 55b6febc4d97

Provenance: helper lemma. AFTD helper for the moment comparison in OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V.

For a positive spring chain with spectral data V, x₀ = 0, and any real c, each spring i admits a real polynomial of degree at most i, taking value one at zero and orthogonal to lower degrees for weights c xⱼ V.pⱼ. Its weighted squared sum is c kᵢ divided by the square of the sum of masses through index i.
-/

namespace CradleScale
open Finset Polynomial
open CradleCuts hiding P
noncomputable section

variable {n : ℕ} {x m : Vec n} {k : Fin n → ℝ}

def pre (i : Fin (n+1)) := univ.filter fun j => j ≤ i
theorem mem (i j : Fin (n+1)) : j ∈ pre i ↔ j ≤ i := by simp [pre]

def mass (m : Vec n) (i : Fin n) := ∑ j ∈ pre i.castSucc, m j
theorem mp (hm : ∀ j, 0 < m j) (i : Fin n) : 0 < mass m i :=
  sum_pos (fun j _ => hm j) ⟨_,(mem _ _).mpr le_rfl⟩

def F (V : Spectral x m k) (i : Fin n) := fun j =>
  ∑ l ∈ pre i.castSucc, m l * V.v l j

theorem flux (V : Spectral x m k) (i : Fin n) (j) :
    x j*F V i j = k i*(V.v i.castSucc j-V.v i.succ j) := by
  let f := fun t => V.v t j
  let g := fun t => if t ≤ i.castSucc then (1:ℝ) else 0
  have t : dotProduct g ((spring_chain_stiffness k).mulVec f) = x j * F V i j := by
    unfold F
    rw [dotProduct,pre,sum_filter,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    change g l * (∑ a, spring_chain_stiffness k l a * V.v a j) = _
    rw [V.col j l]
    unfold g;split <;> simp
  rw [← t,←CradleMean.energy,CradleModes.E,sum_eq_single i]
  · have e : ¬i.succ ≤ i.castSucc := Fin.castSucc_lt_succ.not_ge
    simp [g,f,e];ring
  · intro l _ ne
    have eq : g l.succ = g l.castSucc := by
      have a : l.succ ≤ i.castSucc ↔ l.castSucc ≤ i.castSucc := by
        change l.val+1 ≤ i.val ↔ l.val ≤ i.val
        have h := Fin.val_ne_of_ne ne
        omega
      simp [g,a]
    rw [eq,sub_self,mul_zero]
  · simp

theorem rows (V : Spectral x m k) :
    ∃ p : Fin (n+1) → ℝ[X], (∀ i, (p i).natDegree ≤ i.val) ∧
      ∀ i j, (p i).eval (x j) = V.v i j := by
  have row (i : Fin (n+1)) : ∃ p : ℝ[X], p.natDegree ≤ i.val ∧ ∀ j, p.eval (x j) = V.v i j := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      cases i using Fin.cases with
      | zero => exact ⟨1,by simp,by simp [V.init]⟩
      | succ i =>
        have e (l) : ∃ p : ℝ[X], p.natDegree ≤ i.val ∧
            (l ≤ i.castSucc → ∀ j, p.eval (x j) = V.v l j) := by
          by_cases q : l ≤ i.castSucc
          · obtain ⟨p,b,c⟩ := ih l (lt_of_le_of_lt q Fin.castSucc_lt_succ)
            exact ⟨p,b.trans q,fun _ => c⟩
          exact ⟨0,by simp,fun h => False.elim (q h)⟩
        choose p a b using e
        let A := ∑ l ∈ pre i.castSucc, C (m l)*p l
        have d : A.natDegree ≤ i.val :=
          natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_C_mul_le _ _).trans (a l)
        refine ⟨p i.castSucc-C ((k i)⁻¹)*(X*A),?_,?_⟩
        · refine (natDegree_sub_le _ _).trans (max_le ((a _).trans (by simp))
            ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)))
          rw [natDegree_X,Fin.val_succ];omega
        intro j
        have q : A.eval (x j) = F V i j := by
          unfold A F
          rw [eval_finsetSum]
          exact sum_congr rfl fun l h => by simp [b l ((mem _ _).mp h)]
        rw [eval_sub,b _ le_rfl,eval_mul,eval_C,eval_mul,eval_X,q,flux,
          ←mul_assoc,inv_mul_cancel₀ (V.hk i).ne',one_mul]
        ring
  choose p a b using row
  exact ⟨p,a,b⟩

theorem zero_moment (V : Spectral x m k) (r : ℕ) (i : Fin (n+1)) (l : r < i.val) :
    ∑ j, V.p j*V.v i j*(x j)^r = 0 := by
  induction r generalizing i with
  | zero =>
    have t := V.orth i 0
    have ne : i ≠ 0 := (Fin.pos_iff_ne_zero.mp l)
    simpa [V.init,ne] using t
  | succ r ih =>
    apply mul_left_cancel₀ (V.hm i).ne'
    rw [mul_zero]
    calc
      _ = ∑ a, spring_chain_stiffness k i a * (∑ j, V.p j*V.v a j*x j^r) := by
        simp only [mul_sum]
        rw [sum_comm (f:=fun a j => spring_chain_stiffness k i a*(V.p j*V.v a j*x j^r))]
        refine sum_congr rfl fun j _ => ?_
        have e : ∑ a, spring_chain_stiffness k i a*(V.p j*V.v a j*x j^r) =
            (∑ a, spring_chain_stiffness k i a*V.v a j)*(V.p j*x j^r) := by
          rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
        rw [e,V.col];ring
      _ = 0 := sum_eq_zero fun a _ => by
        by_cases q : r < a.val
        · rw [ih _ q,mul_zero]
        rw [CradleCuts.mirror,far _ _ _ (by omega),zero_mul]

theorem zero_poly (V : Spectral x m k) (i : Fin (n+1)) (f : ℝ[X]) (l : f.natDegree < i.val) :
    ∑ j, V.p j*V.v i j*f.eval (x j) = 0 := by
  simp_rw [eval_eq_sum_range (p:=f),mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun r hr => ?_
  have h := zero_moment V r i (by have := mem_range.mp hr;omega)
  rw [←mul_zero (f.coeff r),←h,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem Fdot (V : Spectral x m k) (i : Fin n) (l) :
    (∑ j, V.p j * V.v l j * F V i j) = if l ≤ i.castSucc then 1 else 0 := by
  calc
    _ = ∑ a ∈ pre i.castSucc, m a * (∑ j, V.p j * V.v l j * V.v a j) := by
      simp only [F,mul_sum]
      rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp_rw [V.orth]
      by_cases q : l ≤ i.castSucc
      · rw [sum_eq_single_of_mem l ((mem _ _).mpr q),if_pos q,if_pos rfl]
        · field_simp [(V.hm l).ne']
        · intro a _ h;rw [if_neg (Ne.symm h),mul_zero]
      rw [if_neg q]
      exact sum_eq_zero fun a h => by
        have e : l ≠ a := by intro e;subst a;exact q ((mem _ _).mp h)
        simp [e]

def wf (V : Spectral x m k) (c : ℝ) := fun j => c*V.p j
def xf (x w : Vec n) : Vec n := fun j => x j*w j

theorem mass_poly (V : Spectral x m k) (h0 : x 0 = 0) (c : ℝ) (i : Fin (n+1)) :
    ∃ p : ℝ[X], p.eval 0 = 1 ∧ p.natDegree ≤ i.val ∧ ort x (wf V c) p i.val ∧
      E (wf V c) (ev x p) = c/m i := by
  obtain ⟨p,d,t⟩ := rows V
  refine ⟨p i,by rw [←h0,t,V.dc],d i,?_,?_⟩
  · intro f h
    unfold proj wf
    simp_rw [t,mul_assoc]
    have r := zero_poly V i f h
    simp only [mul_assoc] at r
    rw [←mul_sum,r,mul_zero]
  · have a := V.orth i i
    rw [if_pos rfl] at a
    unfold E wf ev
    simp_rw [t,pow_two,←mul_assoc]
    rw [←mul_one (c/m i)]
    calc
      _ = c * (∑ j, V.p j * V.v i j * V.v i j) := by
        rw [mul_sum];exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [a];ring

theorem spring_poly (V : Spectral x m k) (h0 : x 0 = 0) (c : ℝ) (i : Fin n) :
    ∃ p : ℝ[X], p.eval 0 = 1 ∧ p.natDegree ≤ i.val ∧ ort x (xf x (wf V c)) p i.val ∧
      E (xf x (wf V c)) (ev x p) = c*k i/(mass m i)^2 := by
  obtain ⟨p,d,t⟩ := rows V
  let A := ∑ l ∈ pre i.castSucc, C (m l)*p l
  have y := mp V.hm i
  have u (j) : A.eval (x j) = F V i j := by
    unfold A F
    rw [eval_finsetSum]
    exact sum_congr rfl fun l h => by simp [t]
  refine ⟨C ((mass m i)⁻¹)*A,?_,?_,?_,?_⟩
  · rw [eval_mul,eval_C,←h0,u]
    have e : F V i 0 = mass m i := by simp [F,mass,V.dc]
    rw [e,inv_mul_cancel₀ y.ne']
  · refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun l h => ?_)
    exact (natDegree_C_mul_le _ _).trans ((d l).trans ((mem _ _).mp h))
  · intro f g
    have v := zero_poly V i.castSucc f g
    have w := zero_poly V i.succ f (by simp;omega)
    have e : proj x (xf x (wf V c)) (C ((mass m i)⁻¹)*A) f =
        c*k i/(mass m i)*((∑ j, V.p j * V.v i.castSucc j * f.eval (x j)) -
          ∑ j, V.p j * V.v i.succ j * f.eval (x j)) := by
      rw [proj,←sum_sub_distrib,mul_sum _ _ (c*k i/(mass m i))]
      refine sum_congr rfl fun j _ => ?_
      rw [eval_mul,eval_C,u,xf,wf]
      field_simp
      linear_combination c*V.p j*f.eval (x j)*flux V i j
    rw [e,v,w,sub_self,mul_zero]
  · calc
      _ = c*k i/(mass m i)^2*((∑ j, V.p j*V.v i.castSucc j*F V i j) -
          ∑ j, V.p j*V.v i.succ j*F V i j) := by
        rw [E,←sum_sub_distrib,mul_sum _ _ (c*k i/(mass m i)^2)]
        refine sum_congr rfl fun j _ => ?_
        rw [ev,eval_mul,eval_C,u,xf,wf]
        field_simp
        linear_combination c*V.p j*F V i j*flux V i j
      _ = _ := by rw [Fdot,Fdot,if_pos le_rfl,if_neg Fin.castSucc_lt_succ.not_ge];ring
end
end CradleScale

theorem spring_chain_flux_polynomial{n : ℕ} {x m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (h0 : x 0 = 0) (c : ℝ) (i : Fin n) :
    ∃ p : Polynomial ℝ, p.eval 0 = 1 ∧ p.natDegree ≤ i.val ∧
      CradleScale.ort x (CradleScale.xf x (CradleScale.wf V c)) p i.val ∧
      CradleScale.E (CradleScale.xf x (CradleScale.wf V c)) (CradleScale.ev x p) =
        c*k i/(CradleScale.mass m i)^2 := by
  exact CradleScale.spring_poly V h0 c i
