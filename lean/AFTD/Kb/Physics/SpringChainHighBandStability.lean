import AFTD.Prelude
import AFTD.Kb.Physics.CradleSignedReproducingPolynomialStability
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_high_band_stability

Topic: classical_mechanics   Node: 14d84805c62c

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Compare symmetric spectral data with moments through n matching after a weight change on the first grid and a positive scaling on the second. Assume the grids, scales, initial mass fraction and small parameters in the statement. Below T allow relative weight errors e, above T allow one half with total absolute error against each squared mode row at most δ divided by that mass. A simultaneous contrast bound R≤4 and bounds kᵢ≤RTmⱼ then persist up to factor ((1+40960δ)(1+40e)^(2(L+1)+1))^6.
-/

namespace CradleEdge
open CradleScale Polynomial Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n d L : ℕ} {x w z y v m M : Vec n} {k K : Fin n → ℝ}
    {p q : ℝ[X]} {a e t δ T c : ℝ}
def bridge (x w z : Vec n) (T : ℝ) := fun i => if T ≤ x i then z i else w i
def loss (x w z : Vec n) (T : ℝ) := fun i => |w i - bridge x w z T i|
def fac (δ e : ℝ) (L : ℕ) := (1+40*(1024*δ))*Cst e L

structure Move (x w z : Vec n) (T e : ℝ) : Prop where
  wp : ∀ i, 0 ≤ w i
  high : ∀ i, T ≤ x i → 2*|w i-z i| ≤ w i
  low : ∀ i, x i < T → |w i-z i| ≤ e*w i
  pt : 0 < T
  pe : 0 ≤ e
  ue : e ≤ 1/100

variable (mve : Move x w z T e)
theorem Move.pos (mve : Move x w z T e) (i) : 0 ≤ z i := by
  rcases le_or_gt T (x i) with h|h
  · linarith [mve.wp i,mve.high i h,le_abs_self (w i-z i)]
  linarith [mve.wp i,mve.low i h,le_abs_self (w i-z i),
    mul_le_mul_of_nonneg_right mve.ue (mve.wp i)]

theorem Move.side (mve : Move x w z T e) (i) :
    0 ≤ bridge x w z T i ∧ w i ≤ 2*bridge x w z T i ∧
    (w i-bridge x w z T i)^2 ≤ w i*loss x w z T i ∧
    |bridge x w z T i-z i| ≤ e*bridge x w z T i := by
  unfold loss bridge
  split_ifs with h
  · have a := mve.high i h
    refine ⟨mve.pos i,by linarith [le_abs_self (w i-z i)],?_,?_⟩
    · rw [←sq_abs,sq]
      exact mul_le_mul_of_nonneg_right (by linarith [mve.wp i]) (abs_nonneg _)
    simp [mul_nonneg mve.pe (mve.pos i)]
  simp [mve.wp i,mve.low i (not_le.mp h)];linarith [mve.wp i]

theorem Move.tilt (mve : Move x w z T e) (px : ∀ i, 0 ≤ x i) :
    Move x (xf x w) (xf x z) T e := by
  refine ⟨fun i => mul_nonneg (px i) (mve.wp i),?_,?_,mve.pt,mve.pe,mve.ue⟩
  · intro i h
    unfold xf
    rw [←mul_sub,abs_mul,abs_of_nonneg (px i)]
    linarith only [mul_le_mul_of_nonneg_left (mve.high i h) (px i)]
  intro i h
  unfold xf
  rw [←mul_sub,abs_mul,abs_of_nonneg (px i)]
  linarith only [mul_le_mul_of_nonneg_left (mve.low i h) (px i)]

theorem tilt_loss (x w z : Vec n) (T : ℝ) (px : ∀ i, 0 ≤ x i) :
    loss x (xf x w) (xf x z) T = xf x (loss x w z T) := by
  funext i
  simp only [loss,xf,bridge]
  split_ifs <;>simp [←mul_sub,abs_mul,abs_of_nonneg (px i)]

theorem both {H U V : Vec n} (hH : ∀ i, 0 ≤ H i)
    (b : ∀ i, |w i-z i| = H i) (pa : 0 < a)
    (hu : E H U ≤ e*a) (hv : a*E H V ≤ e) :
    |∑ i, (w i-z i)*U i*V i| ≤ e := by
  have h := abs_sum_le_sum_abs (fun i => (w i-z i)*U i*V i) univ
  refine h.trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  have t (i) : 2*a*|(w i-z i)*U i*V i| ≤ H i*(U i)^2 + a*(a*(H i*(V i)^2)) := by
    rw [abs_mul,abs_mul,b]
    linarith only [mul_nonneg (hH i) (sq_nonneg (|U i|-a*|V i|)) |>.trans_eq
      (show H i*(|U i|-a*|V i|)^2 =
      H i*((U i)^2-2*a*|U i| * |V i|+a^2*(V i)^2) by
        rw [sub_sq,sq_abs,mul_pow,sq_abs];ring)]
  have q := sum_le_sum (s:=univ) (fun i _ => t i)
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at q
  unfold E at hu hv
  linarith only [q,hu,mul_le_mul_of_nonneg_left hv pa.le]

theorem compare {r0 : ℕ} (mve : Move x w z T e)
    (mom : moments r0 x z y v) (deg : 2*d ≤ r0)
    (h0 : x 0=0) (floor : ∀ i, i≠0 → 1 ≤ x i)
    (mx : ∀ i, x i ≤ t*2^L) (pt : 0<t) (ut : t≤1)
    (pa : 0 < a) (ep : E w (ev x p) = a) (nz : w 0 ≠ 0 → 2*t*a ≤ w 0)
    (p0 : p.eval 0=1) (dp : p.natDegree ≤ d) (op : ort x w p d)
    (q0 : q.eval 0=1) (dq : q.natDegree ≤ d) (oq : ort y v q d) (pos : 0 < E v (ev y q))
    {U : Vec n} (rep : ∃ g : ℝ[X], (g = 0 ∨ g.natDegree < d) ∧ ∀ i, g.eval (x i) = U i)
    (ker : ∀ f : ℝ[X], f.natDegree < d → (∑ i, w i*f.eval (x i)*U i)=f.eval 0)
    (pd : 0 ≤ δ) (sd : 1024*δ ≤ 1/100)
    (hp : E (loss x w z T) (ev x p) ≤ 1024*δ*a)
    (hk : a*E (loss x w z T) U ≤ 1024*δ) :
    a ≤ fac δ e L * E v (ev y q) ∧ E v (ev y q) ≤ fac δ e L * a := by
  have ph (i) : 0 ≤ loss x w z T i := abs_nonneg _
  have sp : |∑ i, (w i-bridge x w z T i)*p.eval (x i)^2| ≤ 1024*δ*a := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hp)
    exact sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg (sq_nonneg (p.eval (x i)))]; exact le_rfl
  have sk := both ph (w:=w) (z:=bridge x w z T) (fun _ => rfl) pa hp hk
  obtain ⟨r,r0,dr,ro,ar,ra⟩ := cradle_signed_reproducing_polynomial_stability
    mve.wp ph (fun i => (mve.side i).2.1) (fun i => (mve.side i).2.2.1)
    dp p0 op rep ker pa ep (by positivity) sd hp hk sp sk
  have b0 : bridge x w z T 0 = w 0 := by rw [bridge,if_neg (by rw [h0];exact mve.pt.not_ge)]
  have start : bridge x w z T 0 ≠ 0 → t*E (bridge x w z T) (ev x r) ≤ bridge x w z T 0 := by
    rw [b0]
    intro b
    have h : E (bridge x w z T) (ev x r) ≤ 2*a := ra.trans
      (mul_le_mul_of_nonneg_right (by linarith) pa.le)
    linarith only [mul_le_mul_of_nonneg_left h pt.le,nz b]
  have c := compare_poly mom deg (fun i => (mve.side i).1) mve.pos h0 floor mx pt ut
    mve.pe mve.ue (fun i => (mve.side i).2.2.2) r0 q0 dr dq ro oq pos start
  have fl : 0 ≤ 1+40*(1024*δ) := by positivity
  have fr : 0 ≤ Cst e L := by linarith [cst mve.pe L]
  unfold fac
  constructor
  · linarith only [ar,mul_le_mul_of_nonneg_left c.1 fl]
  linarith only [c.2,mul_le_mul_of_nonneg_left ra fr]
end
end CradleEdge

namespace CradleEdge
open CradleScale Polynomial Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n L : ℕ} {x z y m M : Vec n} {k K : Fin n → ℝ}
    {e t δ T c : ℝ} {V : Spectral x m k} {W : Spectral y M K}

theorem represents (V : Spectral x m k) (i : Fin n) (f : ℝ[X]) (df : f.natDegree ≤ i.val) :
    (∑ j, V.p j*f.eval (x j)*F V i j) = f.eval 0 := by
  obtain ⟨g,dg,u⟩ := vanish (d:=i.val) (a:=0) (p:=f-C (f.eval 0))
    ((natDegree_sub_le _ _).trans (max_le df (by simp))) (by simp)
  have t (l : Fin (n+1)) (hl : i.val ≤ l.val) :
      (∑ j, V.p j*V.v l j*g.eval (x j)) = 0 := by
    rcases dg with h|h
    · simp [h]
    exact zero_poly V l g (lt_of_lt_of_le h hl)
  calc
    _ = f.eval 0*(∑ j, V.p j*V.v 0 j*F V i j) +
        k i*((∑ j, V.p j*V.v i.castSucc j*g.eval (x j)) -
          ∑ j, V.p j*V.v i.succ j*g.eval (x j)) := by
      rw [←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have r := u (x j)
      rw [eval_sub,eval_C,add_zero] at r
      rw [V.init]
      linear_combination V.p j*F V i j*r + V.p j*g.eval (x j)*flux V i j
    _ = _ := by rw [Fdot,if_pos (Fin.zero_le _),t _ le_rfl,t _ (by simp)];ring

theorem polydata (V : Spectral x m k) (i : Fin n) (h0 : x 0=0) :
    ∃ P Q : ℝ[X], P.eval 0=1 ∧ P.natDegree ≤ i.val ∧ ort x V.p P i.val ∧
      E V.p (ev x P)=1/m i.castSucc ∧ ev x P=V.v i.castSucc ∧
      Q.eval 0=1 ∧ Q.natDegree ≤ i.val ∧ ort x (xf x V.p) Q i.val ∧
      E (xf x V.p) (ev x Q)=k i/(mass m i)^2 ∧ (∀ j, Q.eval (x j)=F V i j/mass m i) ∧
      (∃ g : ℝ[X], (g=0 ∨ g.natDegree < i.val) ∧
        ∀ j, g.eval (x j) = F V i j - m i.castSucc*V.v i.castSucc j) ∧
      (∃ g : ℝ[X], (g=0 ∨ g.natDegree < i.val) ∧
        ∀ j, x j*g.eval (x j) = F V i j - mass m i*V.v i.castSucc j) := by
  obtain ⟨p,d,t⟩ := CradleScale.rows V
  let A := ∑ l ∈ pre i.castSucc, C (m l)*p l
  have y := mp V.hm i
  have u (j) : A.eval (x j) = F V i j := by
    unfold A CradleScale.F
    rw [eval_finsetSum]
    exact sum_congr rfl fun l _ => by simp [t]
  have da : A.natDegree ≤ i.val := natDegree_sum_le_of_forall_le _ _ fun l h =>
    (natDegree_C_mul_le _ _).trans ((d l).trans ((CradleScale.mem _ _).mp h))
  have dc : (p i.castSucc).eval 0 = 1 := by rw [←h0,t,V.dc]
  have dc' : A.eval 0=mass m i := by rw [←h0,u];simp [CradleScale.F,mass,V.dc]
  refine ⟨p i.castSucc,C ((mass m i)⁻¹)*A,dc,d _,?_,?_,funext (t _),?_,?_,?_,?_,?_,?_,?_⟩
  · intro f h
    simpa only [proj,t] using zero_poly V i.castSucc f h
  · simpa [E,ev,t,sq,mul_assoc] using V.orth i.castSucc i.castSucc
  · rw [eval_mul,eval_C,dc',inv_mul_cancel₀ y.ne']
  · exact (natDegree_C_mul_le _ _).trans da
  · intro f g
    have v := zero_poly V i.castSucc f g
    have w := zero_poly V i.succ f (by simp;omega)
    calc
      _ = k i/(mass m i)*((∑ j, V.p j*V.v i.castSucc j*f.eval (x j)) -
          ∑ j, V.p j*V.v i.succ j*f.eval (x j)) := by
        rw [proj,←sum_sub_distrib,mul_sum _ _ (k i/(mass m i))]
        refine sum_congr rfl fun j _ => ?_
        rw [eval_mul,eval_C,u,xf]
        field_simp
        linear_combination V.p j*f.eval (x j)*flux V i j
      _ = 0 := by rw [v,w,sub_self,mul_zero]
  · calc
      _ = k i/(mass m i)^2*((∑ j, V.p j*V.v i.castSucc j*F V i j) -
          ∑ j, V.p j*V.v i.succ j*F V i j) := by
        rw [E,←sum_sub_distrib,mul_sum _ _ (k i/(mass m i)^2)]
        refine sum_congr rfl fun j _ => ?_
        rw [ev,eval_mul,eval_C,u,xf]
        field_simp
        linear_combination V.p j*F V i j*flux V i j
      _ = _ := by rw [Fdot,Fdot,if_pos le_rfl,if_neg Fin.castSucc_lt_succ.not_ge];ring
  · intro j;rw [eval_mul,eval_C,u];ring
  · let S := (pre i.castSucc).erase i.castSucc
    let g := ∑ l ∈ S, C (m l)*p l
    refine ⟨g,?_,?_⟩
    · by_cases hi : i.val=0
      · have e : S=∅ := by
          ext l
          simp only [S,mem_erase,CradleScale.mem,notMem_empty,iff_false]
          rintro ⟨ne,h⟩
          exact ne (Fin.ext (by change l.val=i.val;have : l.val ≤ i.val := h;omega))
        left;simp [g,e]
      right
      suffices g.natDegree ≤ i.val-1 by omega
      refine natDegree_sum_le_of_forall_le _ _ fun l h => (natDegree_C_mul_le _ _).trans
        ((d l).trans ?_)
      have z := lt_of_le_of_ne ((CradleScale.mem _ _).mp (mem_of_mem_erase h)) (ne_of_mem_erase h)
      exact Nat.le_sub_one_of_lt z
    intro j
    rw [←u,←t,show A = C (m i.castSucc)*p i.castSucc+g from
      (add_sum_erase _ _ ((CradleScale.mem _ _).mpr le_rfl)).symm]
    rw [eval_add,eval_mul,eval_C];ring
  obtain ⟨g,hg,v⟩ := vanish (a:=0) (p:=A-C (mass m i)*p i.castSucc)
    ((natDegree_sub_le _ _).trans (max_le da ((natDegree_C_mul_le _ _).trans (d i.castSucc))))
    (by simp [dc,dc'])
  exact ⟨g,hg,fun j => by simpa only [add_zero,eval_sub,eval_mul,eval_C,u,t] using (v (x j)).symm⟩

end
end CradleEdge

namespace CradleEdge
open CradleScale Polynomial Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n L : ℕ} {x z y m M : Vec n} {k K : Fin n → ℝ}
    {e t δ T c : ℝ} {V : Spectral x m k} {W : Spectral y M K}

structure Control (V : Spectral x m k) (z : Vec n) (T e δ : ℝ) : Prop where
  mv : Move x V.p z T e
  pd : 0 ≤ δ
  sd : 1024*δ ≤ 1/100
  bound : ∀ i, E (loss x V.p z T) (V.v i) ≤ δ/m i
  left : ∀ i, k i ≤ 4*T*m i.castSucc
  right : ∀ i, k i ≤ 4*T*m i.succ

variable (a : Control V z T e δ)
include a

theorem weighted (f : Vec n) :
    T*E (loss x V.p z T) f ≤ E (xf x (loss x V.p z T)) f := by
  rw [E,E,mul_sum]
  apply sum_le_sum
  intro i _
  unfold xf
  rw [←mul_assoc]
  rcases le_or_gt T (x i) with h|h
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg _)) (sq_nonneg _)
  simp [loss,bridge,not_le.mpr h]

theorem fbound (i : Fin n) :
    E (xf x (loss x V.p z T)) (F V i) ≤ 16*δ*k i := by
  let h := loss x V.p z T
  have pk := V.hk i
  have pt := a.mv.pt
  have pd := a.pd
  have b (j) (l : k i ≤ 4*T*m j) : k i*E h (V.v j) ≤ 4*T*δ := by
    refine (mul_le_mul_of_nonneg_left (a.bound j) pk.le).trans ?_
    rw [←mul_div_assoc,div_le_iff₀ (V.hm j)]
    linarith only [mul_le_mul_of_nonneg_right l pd]
  have g (j) : T*(xf x h j*(F V i j)^2) ≤
      2*(k i)^2*(h j*(V.v i.castSucc j)^2+h j*(V.v i.succ j)^2) := by
    rcases le_or_gt T (x j) with t|t
    · calc
        _ ≤ (x j*F V i j)^2*h j := by
          rw [mul_pow]
          unfold xf
          have hp : 0 ≤ h j := abs_nonneg _
          have px := pt.trans_le t
          linarith only [mul_le_mul_of_nonneg_right t
            (show 0 ≤ x j*h j*(F V i j)^2 by positivity)]
        _ ≤ _ := by
          rw [flux]
          linarith only [mul_nonneg (mul_nonneg (sq_nonneg (k i)) (show 0 ≤ h j from abs_nonneg _))
            (sq_nonneg (V.v i.castSucc j+V.v i.succ j))]
    simp [xf,h,loss,bridge,not_le.mpr t]
  apply le_of_mul_le_mul_left _ pt
  have ht := sum_le_sum (s:=univ) (fun j _ => g j)
  rw [←mul_sum,←mul_sum,sum_add_distrib] at ht
  change T*E (xf x h) (F V i) ≤ 2*(k i)^2*(E h (V.v i.castSucc)+E h (V.v i.succ)) at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (b _ (a.left i)) pk.le,
    mul_le_mul_of_nonneg_left (b _ (a.right i)) pk.le]

theorem diff (i : Fin n) {r : ℝ} (hr : m i.castSucc ≤ r) :
    E (loss x V.p z T) (fun j => F V i j - r*V.v i.castSucc j) ≤
      130*δ*r^2/m i.castSucc := by
  let h := loss x V.p z T
  have pm := V.hm i.castSucc
  have pt := a.mv.pt
  have pd := a.pd
  have ff : E h (F V i) ≤ 64*δ*m i.castSucc := by
    apply le_of_mul_le_mul_left _ pt
    refine (weighted a _).trans ((fbound a i).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left (a.left i) pd]
  have g : E h (fun j => F V i j - r*V.v i.castSucc j) ≤
      2*E h (F V i) + 2*r^2*E h (V.v i.castSucc) := by
    rw [E,E,E,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (show 0 ≤ h j from abs_nonneg _) (sq_nonneg (F V i j+r*V.v i.castSucc j))]
  have b := mul_le_mul_of_nonneg_left (a.bound i.castSucc) (show 0 ≤ 2*r^2 by positivity)
  rw [←mul_div_assoc] at b
  refine g.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left ff (by norm_num : (0:ℝ) ≤ 2)) b).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pm.le hr 2) pd]

theorem bound_g (i : Fin n) (g : ℝ[X])
    (eq : ∀ j, x j*g.eval (x j) = F V i j - mass m i*V.v i.castSucc j) :
    k i/(mass m i)^2*E (xf x (loss x V.p z T)) (ev x g) ≤ 1024*δ := by
  have pm := V.hm i.castSucc
  have ps := mp V.hm i
  have pk := V.hk i
  have pt := a.mv.pt
  have pd := a.pd
  have ms : m i.castSucc ≤ mass m i :=
    single_le_sum (f:=m) (fun j _ => (V.hm j).le) ((CradleScale.mem _ _).mpr le_rfl)
  let h := loss x V.p z T
  have b : T*E (xf x h) (ev x g) ≤ E h (fun j => F V i j - mass m i*V.v i.castSucc j) := by
    rw [E,E,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [←eq,ev,xf]
    rcases le_or_gt T (x j) with b|b
    · have hp : 0 ≤ h j := abs_nonneg _
      have px := pt.trans_le b
      linarith only [mul_le_mul_of_nonneg_right b
        (show 0 ≤ x j*h j*(g.eval (x j))^2 by positivity)]
    simp [h,loss,bridge,not_le.mpr b]
  have s := (le_div_iff₀ pm).mp (b.trans (diff a i ms))
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos ps)]
  have ub : 0 ≤ E (xf x h) (ev x g) := by
    apply CradleScale.ep
    intro j
    rcases le_or_gt T (x j) with b|b
    · exact mul_nonneg (pt.le.trans b) (abs_nonneg _)
    simp [h,xf,loss,bridge,not_le.mpr b]
  linarith only [mul_le_mul_of_nonneg_right (a.left i) ub,s,
    mul_nonneg pd (sq_nonneg (mass m i))]

end
end CradleEdge

namespace CradleEdge
open CradleScale Polynomial Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 2000000
variable {n L : ℕ} {x z y m M : Vec n} {k K : Fin n → ℝ}
    {e t δ T c : ℝ} {V : Spectral x m k} {W : Spectral y M K}

structure Setup (V : Spectral x m k) (W : Spectral y M K) (z : Vec n) (T e δ c t : ℝ) (L : ℕ) : Prop extends
    Control V z T e δ where
  x0 : x 0=0
  y0 : y 0=0
  floor : ∀ i, i≠0 → 1 ≤ x i
  mx : ∀ i, x i ≤ t*2^L
  pt : 0<t
  ut : t≤1
  start : ∀ i, 2*t ≤ V.p 0*m i
  pc : 0<c
  mom : moments n x z y (wf W c)
  mm : ∀ i, m i.rev=m i
  mm' : ∀ i, M i.rev=M i
  km : ∀ i, k i.rev=k i
  km' : ∀ i, K i.rev=K i

variable (b : Setup V W z T e δ c t L)
include b
theorem transfer_m (hn : 1 ≤ n) (i) :
    M i ≤ fac δ e L*(c*m i) ∧ c*m i ≤ fac δ e L*M i := by
  refine mirrored b.mm b.mm' ?_ i
  intro j hj
  let l : Fin n := ⟨j.val,by omega⟩
  have jl : j=l.castSucc := rfl
  rw [jl]
  obtain ⟨P,Q,p0,dp,op,fp,eq,_,_,_,_,_,rep,_⟩ := polydata V l b.x0
  obtain ⟨q,q0,dq,oq,fq⟩ := mass_poly W b.y0 c l.castSucc
  have pm := V.hm l.castSucc
  have pn := W.hm l.castSucc
  have pc := b.pc
  have pd := b.pd
  let U := fun j => F V l j - m l.castSucc * V.v l.castSucc j
  have ker (f : ℝ[X]) (df : f.natDegree < l.val) :
      (∑ j, V.p j*f.eval (x j)*U j)=f.eval 0 := by
    calc
      _ = (∑ j, V.p j*f.eval (x j)*F V l j) -
          m l.castSucc*(∑ j, V.p j*V.v l.castSucc j*f.eval (x j)) := by
        rw [mul_sum,←sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by unfold U;ring
      _ = _ := by rw [represents V l f df.le,zero_poly V l.castSucc f df,mul_zero,sub_zero]
  have ep1 : E (loss x V.p z T) (ev x P) ≤ 1024*δ*(1/m l.castSucc) := by
    rw [eq]
    refine (b.bound _).trans ?_
    field_simp;linarith
  have ep2 : 1/m l.castSucc*E (loss x V.p z T) U ≤ 1024*δ := by
    refine (mul_le_mul_of_nonneg_left (diff b.toControl l le_rfl) (by positivity :
      0 ≤ 1/m l.castSucc)).trans ?_
    field_simp;linarith
  have r := CradleEdge.compare b.mv b.mom (show 2*l.val ≤ n by change 2*j.val ≤ n;omega)
    b.x0 b.floor b.mx b.pt b.ut (by positivity) fp
    (fun _ => by rw [←mul_div_assoc,mul_one,div_le_iff₀ pm];exact b.start _)
    p0 dp op q0 dq oq (by rw [fq];positivity) rep ker b.pd b.sd ep1 ep2
  rw [fq] at r
  obtain ⟨r1,r2⟩ := r
  field_simp at r1 r2
  constructor <;> linarith

omit b in
theorem factor_ge {δ e : ℝ} {L : ℕ} (pd : 0 ≤ δ) (pe : 0 ≤ e) : 1 ≤ fac δ e L := by
  exact one_le_mul_of_one_le_of_one_le (by linarith) (cst pe _)

theorem transfer_k (i) :
    K i ≤ (fac δ e L)^3*(c*k i) ∧ c*k i ≤ (fac δ e L)^3*K i := by
  refine mirrored b.km b.km' ?_ i
  intro j hj
  have hn : 1 ≤ n := by omega
  obtain ⟨P,Q,_,_,_,_,_,p0,dp,op,fp,eq,_,g,dg,eg⟩ := polydata V j b.x0
  obtain ⟨q,q0,dq,oq,fq⟩ := spring_poly W b.y0 c j
  have pc := b.pc
  have pm := mp V.hm j
  have pn := mp W.hm j
  have pk := V.hk j
  have pK := W.hk j
  have pd := b.pd
  have px (i) : 0 ≤ x i := by
    by_cases h : i=0
    · simp [h,b.x0]
    linarith [b.floor i h]
  have ker (f : ℝ[X]) (df : f.natDegree < j.val) :
      (∑ l, xf x V.p l*f.eval (x l)*ev x g l)=f.eval 0 := by
    calc
      _ = (∑ l, V.p l*f.eval (x l)*F V j l) -
          mass m j*(∑ l, V.p l*V.v j.castSucc l*f.eval (x l)) := by
        rw [mul_sum,←sum_sub_distrib]
        refine sum_congr rfl fun l _ => ?_
        unfold xf ev
        linear_combination V.p l*f.eval (x l)*eg l
      _ = _ := by rw [represents V j f df.le,zero_poly V j.castSucc f df,mul_zero,sub_zero]
  have h1 : E (loss x (xf x V.p) (xf x z) T) (ev x Q) ≤ 1024*δ*(k j/(mass m j)^2) := by
    rw [tilt_loss _ _ _ _ px]
    calc
      _ = E (xf x (loss x V.p z T)) (F V j)/(mass m j)^2 := by
        rw [E,E,sum_div]
        exact sum_congr rfl fun l _ => by rw [ev,eq];ring
      _ ≤ _ := by
        rw [←mul_div_assoc,div_le_div_iff_of_pos_right (sq_pos_of_pos pm)]
        linarith only [fbound b.toControl j,mul_nonneg pd pk.le]
  have h2 : k j/(mass m j)^2 * E (loss x (xf x V.p) (xf x z) T) (ev x g) ≤ 1024*δ := by
    rw [tilt_loss _ _ _ _ px]
    exact bound_g b.toControl j g eg
  have r := CradleEdge.compare (b.mv.tilt px) (tilt b.mom hn) (by omega : 2*j.val ≤ n-1)
    b.x0 b.floor b.mx b.pt b.ut (by positivity) fp (by simp [xf,b.x0]) p0 dp op q0 dq oq
    (by rw [fq];positivity) ⟨g,dg,fun _ => rfl⟩ ker b.pd b.sd h1 h2
  rw [fq] at r
  obtain ⟨r1,r2⟩ := r
  have c0 : 0 < fac δ e L := lt_of_lt_of_le zero_lt_one (factor_ge b.pd b.mv.pe)
  have s1 : mass M j ≤ fac δ e L*(c*mass m j) := by
    simp only [mass,mul_sum]
    exact sum_le_sum fun i _ => (transfer_m b hn i).1
  have s2 : c*mass m j ≤ fac δ e L*mass M j := by
    simp only [mass,mul_sum]
    exact sum_le_sum fun i _ => (transfer_m b hn i).2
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
end CradleEdge

open CradleScale CradleEdge

theorem spring_chain_high_band_stability {n L : ℕ} (hn : 1 ≤ n)
    {x z y m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {e t δ T c R : ℝ}
    (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    (x0 : x 0=0) (y0 : y 0=0)
    (fl : ∀ i, i≠0 → 1 ≤ x i) (mx : ∀ i, x i ≤ t*2^L)
    (pt : 0<t) (ut : t≤1) (start : ∀ i, 2*t ≤ V.p 0*m i)
    (pc : 0<c) (mom : CradleScale.moments n x z y (CradleScale.wf W c))
    (mm : ∀ i, m i.rev=m i) (mm' : ∀ i, M i.rev=M i)
    (km : ∀ i, k i.rev=k i) (km' : ∀ i, K i.rev=K i)
    (pT : 0 < T) (pe : 0 ≤ e) (se : e ≤ 1/100)
    (pd : 0 ≤ δ) (sd : 1024*δ ≤ 1/100)
    (lo : ∀ j, x j < T → |V.p j-z j| ≤ e*V.p j)
    (hi : ∀ j, T ≤ x j → 2*|V.p j-z j| ≤ V.p j)
    (bound : ∀ i, (∑ j, (if T ≤ x j then |V.p j-z j| else 0)*(V.v i j)^2) ≤ δ/m i)
    (pr : 0 ≤ R) (ur : R ≤ 4)
    (old : spring_chain_contrast m k ≤ R) (cross : ∀ i j, k i ≤ R*T*m j) :
    let b := (1+40*(1024*δ))*CradleScale.Cst e L
    spring_chain_contrast M K ≤ b^6*R ∧ ∀ i j, K i ≤ b^6*R*T*M j := by
  have bnd (i) : E (loss x V.p z T) (V.v i) ≤ δ/m i := by
    refine le_trans (le_of_eq ?_) (bound i)
    rw [E]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold loss bridge;split_ifs <;> simp
  have k4 (i j) : k i ≤ 4*T*m j :=
    (cross i j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ur pT.le) (V.hm _).le)
  let h : Setup V W z T e δ c t L :=
    ⟨⟨⟨fun i => (V.pp _).le,hi,lo,pT,pe,se⟩,pd,sd,bnd,fun i => k4 i _,fun i => k4 i _⟩,
      x0,y0,fl,mx,pt,ut,start,pc,mom,mm,mm',km,km'⟩
  let b := CradleEdge.fac δ e L
  change spring_chain_contrast M K ≤ b^6*R ∧ ∀ i j, K i ≤ b^6*R*T*M j
  have cp := h.pc
  have bp : 1 ≤ b := CradleEdge.factor_ge h.pd h.mv.pe
  have b0 : 0 < b := by linarith
  rw [spring_chain_contrast_le_iff m k V.hm V.hk] at old
  rw [spring_chain_contrast_le_iff M K W.hm W.hk]
  refine ⟨?_,?_⟩
  · constructor
    · intro i j
      have c1 : M i ≤ b*(c*m i) := (CradleEdge.transfer_m h hn i).1
      have c2 : c*m j ≤ b*M j := (CradleEdge.transfer_m h hn j).2
      have v : b^2 ≤ b^6 := pow_le_pow_right₀ bp (by decide)
      have w := mul_le_mul_of_nonneg_right v (mul_nonneg pr (W.hm j).le)
      linarith only [c1,mul_le_mul_of_nonneg_left c2 (mul_nonneg b0.le pr),
        mul_le_mul_of_nonneg_left (old.1 i j) (mul_pos b0 cp).le,w]
    · intro i j
      have c1 : K i ≤ b^3*(c*k i) := (CradleEdge.transfer_k h i).1
      have c2 : c*k j ≤ b^3*K j := (CradleEdge.transfer_k h j).2
      linarith only [c1,mul_le_mul_of_nonneg_left c2 (mul_nonneg (pow_nonneg b0.le 3) pr),
        mul_le_mul_of_nonneg_left (old.2 i j) (mul_pos (pow_pos b0 3) cp).le]
  intro i j
  have c1 : K i ≤ b^3*(c*k i) := (CradleEdge.transfer_k h i).1
  have c2 : c*m j ≤ b*M j := (CradleEdge.transfer_m h hn j).2
  have v : b^4 ≤ b^6 := pow_le_pow_right₀ bp (by decide)
  have w := mul_le_mul_of_nonneg_right v (mul_nonneg (mul_nonneg pr pT.le) (W.hm j).le)
  linarith only [c1,mul_le_mul_of_nonneg_left c2 (show 0 ≤ b^3*R*T by positivity),
    mul_le_mul_of_nonneg_left (cross i j) (mul_pos (pow_pos b0 3) cp).le,w]
