import AFTD.Prelude
import AFTD.Kb.Tcs.QubitStarLossRowEstimate
import AFTD.Kb.Tcs.QubitTracelessFrameHilbertSchmidtBessel
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# qubit_compression_loss_bad_local_minimum

Topic: quantum   Node: bb315aa619cb

Provenance: original. Related work: OP-3544, IN-2261. Theorem 1 and equations (3) and (7) of arXiv:2612.14414 give a zero-loss guarantee for at most n−2 Hermitian matrices and use local variations of the loss. The paper does not give the worst loss at a local minimum in the critical dimension. Companion estimates for the critical local minima result. Experiment 67078.

For every n≥6 there are n−1 traceless trace-orthonormal complex Hermitian n by n matrices A and two complex n by two frames Q,R with orthonormal columns. The loss at R is zero, while at Q it is (n−2)/(2(n−1)) and strictly exceeds 2/n. For all V sufficiently near Q in the matrix topology, if V has orthonormal columns then the loss at V is at least that at Q, with strict inequality when VVᴴ ≠ QQᴴ.
-/

namespace QSpur
open Matrix Complex Finset Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}

def start (m : ℕ) := firstPlane 0 (hole m)
lemma start_ok (m : ℕ) : (start m)ᴴ * start m = 1 := plane_ok _ _ (by simp [hole])

lemma start_rows (m : ℕ) :
    start m 0 = ![1,0] ∧ start m (hole m) = ![0,1] ∧ ∀ j, start m (atTail j) = 0 := by
  constructor
  · funext i
    fin_cases i <;> simp [start,firstPlane,hole,Matrix.single]
  constructor
  · funext i
    fin_cases i <;> simp [start,firstPlane,hole,Matrix.single]
  intro j
  funext i
  have h1 : (1:Fin (m+2)) ≠ j.succ.succ := by
    change (0:Fin (m+1)).succ ≠ j.succ.succ
    exact fun e => Fin.succ_ne_zero j (Fin.succ_inj.mp e.symm)
  simp [start,firstPlane,hole,atTail,Matrix.single,h1,Ne.symm (Fin.succ_ne_zero _)]

lemma start_cost (hm : 0< m) : qubit_compression_loss (family m) (start m) = base m := by
  have dp : (0:ℝ)< m := by exact_mod_cast hm
  obtain ⟨a,b,c⟩ := start_rows m
  rw [loss_star _ (start_ok _),a,b]
  have t := contrast_loss ((m:ℝ)+1) ![1,0] ![0,1]
  rw [ofReal_add,ofReal_one,ofReal_natCast] at t
  rw [← t]
  have u : ∀ x : Row, loss (outer x 0 + outer 0 x) = 0 := by
    intro x
    have e : outer x 0 = 0 := by ext; simp [outer]
    have g : outer 0 x = 0 := by ext; simp [outer]
    simp [e,g,loss,tl,en,dotR]
  simp [c,u,rho,corr,base]
  <;> field_simp <;> ring

lemma empty_cost (hm : 4 ≤ m) :
    ∃ R : Plane (m+2), Rᴴ*R=1 ∧ qubit_compression_loss (family m) R = 0 := by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  let R := firstPlane (atTail i) (atTail j)
  have e : Rᴴ * R = 1 := plane_ok _ _ (by simp [atTail,i,j])
  have x : R 0 = 0 := by funext k; simp [R,firstPlane,atTail,Matrix.single]
  have y : R (hole m) = 0 := by
    funext k
    have h1 (a : Fin m) : a.succ.succ ≠ (1:Fin (m+2)) := by
      change a.succ.succ ≠ (0:Fin (m+1)).succ
      exact fun e => Fin.succ_ne_zero a (Fin.succ_inj.mp e)
    simp [R,firstPlane,atTail,hole,Matrix.single,h1]
  refine ⟨R,e,?_⟩
  rw [loss_star _ e,x,y]
  have a : ∀ z : Row, outer 0 z=0 := by intro z; ext; simp [outer]
  have b : ∀ z : Row, outer z 0=0 := by intro z; ext; simp [outer]
  have u : tl 1 = 0 := by simpa using tl_zero 1
  simp [a,b,loss,u,en,dotR,show tl 0 = 0 by simp [tl]]

lemma trap (n : ℕ) (hn : 6 ≤ n) :
    ∃ (A : Family n) (Q R : Plane n),
      (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
      (∀ i j, (A i * A j).trace = if i=j then 1 else 0) ∧
      Qᴴ*Q=1 ∧ Rᴴ*R=1 ∧ qubit_compression_loss A R = 0 ∧
      qubit_compression_loss A Q = ((n:ℝ)-2)/(2*(n-1)) ∧
      2/(n:ℝ) < qubit_compression_loss A Q ∧
      ∀ᶠ V in 𝓝 Q, Vᴴ*V=1 → qubit_compression_loss A Q ≤ qubit_compression_loss A V ∧
        (V*Vᴴ≠Q*Qᴴ → qubit_compression_loss A Q < qubit_compression_loss A V) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2, by omega⟩
  have hm : 4 ≤ m := by omega
  have hp : 0< m := by omega
  have hr : (4:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨R,hR,hc⟩ := empty_cost hm
  refine ⟨family m,start m,R,hermStar,trStar,gramStar hp,start_ok m,hR,hc,?_,?_,?_⟩
  · rw [start_cost hp,base]
    push_cast
    ring
  · rw [start_cost hp,base]
    push_cast
    field_simp
    nlinarith
  · rw [start_cost hp]
    have c : Continuous (fun V : Plane (m+2) => rho (V (hole m))) := by
      unfold rho
      fun_prop
    have g : (m:ℝ)/(m+1) < rho (start m (hole m)) := by
      rw [(start_rows m).2.1]
      simp [rho]
      <;> rw [div_lt_iff₀ (by positivity)] <;> linarith
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds g)] with V hv
    intro h
    refine ⟨?_,fun e => strict_star V h hp hv e⟩
    apply le_trans _ (point V h hp)
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (rho_le V h 0)) (sub_nonneg.mpr (le_of_lt hv))))
        (by positivity)
end
end QSpur

theorem qubit_compression_loss_bad_local_minimum (n : ℕ) (hn : 6 ≤ n) :
    ∃ (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ) (Q R : Matrix (Fin n) (Fin 2) ℂ),
      (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
      (∀ i j, (A i * A j).trace = if i=j then 1 else 0) ∧
      Q.conjTranspose*Q=1 ∧ R.conjTranspose*R=1 ∧ qubit_compression_loss A R = 0 ∧
      qubit_compression_loss A Q = ((n:ℝ)-2)/(2*(n-1)) ∧
      2/(n:ℝ) < qubit_compression_loss A Q ∧
      ∀ᶠ V in nhds Q, V.conjTranspose*V=1 → qubit_compression_loss A Q ≤ qubit_compression_loss A V ∧
        (V*V.conjTranspose≠Q*Q.conjTranspose → qubit_compression_loss A Q < qubit_compression_loss A V) := by exact QSpur.trap n hn
