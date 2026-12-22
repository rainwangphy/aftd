import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCommutatorProjectorSecondMoment
import AFTD.Kb.Tcs.QubitFiniteProjectorCubicRule
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy

/-!
# qubit_commutator_projector_selection

Topic: quantum   Node: 1b2aa66b6dcc

Provenance: helper lemma. Helper for OP-3544 and qubit_extremal_commutator_energy_five_halves_lt. The objective is arXiv:2612.14414 Eq. (3).

For n≥1 and n−1 trace-orthonormal traceless Hermitian complex probes A, let E denote the ordered sum of squared commutator norms. For a rank-one orthogonal projector Y put K = I−Y + n times the sum of tr(AᵢY) Aᵢ − Aᵢ Y Aᵢ and d = sum of tr(AᵢY)². For any matrix B and real u one can choose Y with tr(K²) + tr(K)² − Re tr(BY) − u d at least (n² E − (n+1) Re tr B − (n−1)u)/(n(n+1)).
-/

namespace QInteraction
open Matrix Finset Complex
noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {ι : Type} [Fintype ι] {X : ι → Sq n} {w : ι → ℝ}

open scoped ComplexOrder in
lemma design (n : ℕ) :
    ∃ (X : (Fin n → Fin 4 × Fin 12) → Sq n) (w : (Fin n → Fin 4 × Fin 12) → ℝ),
    (∀ p, 0 ≤ w p) ∧ (∀ p, (X p).PosSemidef) ∧ (∀ p, 0 < w p → (X p).trace = 1) ∧
    (∀ p, line (X p)) ∧ moment X (fun p => w p) := by
  obtain ⟨Y,v,h,u,t,r,d⟩ := qubit_finite_projector_cubic_rule n
  refine ⟨Y,fun p => v p / (n+2),fun p => div_nonneg (h p) (by positivity),u,?_,r,?_⟩
  · intro p hp
    apply t p
    by_contra! z
    exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg z (by positivity))
  intro B C
  have nz : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  apply mul_left_cancel₀ nz
  calc
    _ = ∑ p, (v p:ℂ)*((B*Y p).trace*(C*Y p).trace*(((1:Sq n)*Y p).trace)) := by
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rcases (h p).eq_or_lt with z|z
      · simp [← z]
      simp only [one_mul,t p z,ofReal_div,ofReal_add,ofReal_natCast,ofReal_ofNat,mul_one]
      field_simp
    _ = _ := by rw [d]; simp [trace_mul_comm C B]; ring

lemma firstR (d : moment X (fun p => w p)) (h : ∀ p, 0 ≤ w p)
    (t : ∀ p, 0 < w p → (X p).trace=1) (B : Sq n) :
    (∑ p, w p * (B*X p).trace.re) = ((n:ℝ)+1)*B.trace.re := by
  have e := d B 1
  have q : (∑ p, (w p:ℂ) * (B*X p).trace) = ((n:ℂ)+1)*B.trace := by
    refine Eq.trans ?_ (e.trans ?_)
    · refine sum_congr rfl fun p _ => ?_
      rcases (h p).eq_or_lt with z|z
      · simp [← z]
      simp [t p z]
    simp
    ring
  simpa [re_sum,mul_re] using congrArg Complex.re q

lemma massR (d : moment X (fun p => w p)) (h : ∀ p, 0 ≤ w p)
    (t : ∀ p, 0 < w p → (X p).trace=1) :
    ∑ p, w p = ((n:ℝ)+1)*n := by
  refine Eq.trans ?_ ((firstR d h t 1).trans ?_)
  · refine sum_congr rfl fun p _ => ?_
    rcases (h p).eq_or_lt with z|z
    · simp [← z]
    simp [t p z]
  simp

def sqDiag (A : Fin (n-1) → Sq n) (Y : Sq n) : ℝ := ∑ i, (((A i*Y).trace)^2).re
lemma diagR (d : moment X (fun p => w p)) (hn : 1 ≤ n)
    (A : Fin (n-1) → Sq n) (t : ∀ i, (A i).trace=0)
    (g : ∀ i j, (A i * A j).trace = if i=j then 1 else 0) :
    (∑ p, w p * sqDiag A (X p)) = (n:ℝ)-1 := by
  have eq (i : Fin (n-1)) : (∑ p, w p * (((A i * X p).trace)^2).re) = 1 := by
    have u := congrArg Complex.re (d (A i) (A i))
    simpa only [re_sum,re_ofReal_mul,t,g,ite_true,zero_mul,zero_add,one_re,pow_two] using u
  simp only [sqDiag,mul_sum]
  rw [sum_comm]
  simp [eq, Nat.cast_sub hn]

lemma obtain_large (h : ∀ p, 0 ≤ w p) {N : ℝ} (c : ∑ p, w p=N) (l : 0<N)
    (f : ι → ℝ) : ∃ p, 0 < w p ∧ (∑ q, w q * f q) ≤ N * f p := by
  by_contra! z
  have pos : ∃ p, 0 < w p := by
    by_contra! u
    exact l.not_ge (c ▸ sum_nonpos (s:=univ) fun i _ => u i : N≤0)
  obtain ⟨p,hp⟩ := pos
  have v : (∑ i, w i * (N*f i)) < ∑ i, w i * (∑ q, w q * f q) := by
    refine sum_lt_sum (fun i _ => ?_) ⟨p,mem_univ p,mul_lt_mul_of_pos_left (z p hp) hp⟩
    rcases (h i).eq_or_lt with u|u
    · simp [← u]
    exact (mul_lt_mul_of_pos_left (z i u) u).le
  have b : (∑ i, w i * (N*f i)) = N * ∑ i, w i * f i := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [b,← sum_mul,c] at v
  exact lt_irrefl _ v
end
end QInteraction

open scoped ComplexOrder in
open QInteraction Matrix Finset Complex in
theorem qubit_commutator_projector_selection {n : ℕ} (hn : 1 ≤ n)
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i, (A i).IsHermitian) (t : ∀ i, (A i).trace=0)
    (g : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (B : Matrix (Fin n) (Fin n) ℂ) (u : ℝ) :
    ∃ Y : Matrix (Fin n) (Fin n) ℂ, Y.PosSemidef ∧ Y.trace=1 ∧ line Y ∧
      (n:ℝ)^2 * (∑ i, ∑ j, (QUniform.normC (A i) (A j)).re) -
      (n+1) * B.trace.re - u * (n-1:ℝ) ≤
      (n+1:ℝ)*n*((pair (K A Y) (K A Y)).re - (B*Y).trace.re - u*sqDiag A Y) := by
  obtain ⟨X,w,H,U,T,R,D⟩ := design n
  have l : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have e : (∑ p, w p * (pair (K A (X p)) (K A (X p))).re) =
      (n:ℝ)^2 * ∑ i, ∑ j, (QUniform.normC (A i) (A j)).re := by
    have r := congrArg Complex.re (qubit_commutator_projector_second_moment hn A h t g X _ D R)
    simpa only [← Complex.ofReal_natCast,← ofReal_pow,re_sum,re_ofReal_mul] using r
  let f := fun p => (pair (K A (X p)) (K A (X p))).re - (B*X p).trace.re - u*sqDiag A (X p)
  obtain ⟨p,hp,b⟩ := obtain_large H (massR D H T) (by positivity) f
  refine ⟨X p, U p,T p hp,R p,?_⟩
  have z : (∑ p, w p * (u*sqDiag A (X p))) = u * ∑ p, w p * sqDiag A (X p) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp only [f,mul_sub,sum_sub_distrib] at b
  rw [e,firstR D H T,z,diagR D hn A t g] at b
  simpa only [mul_sub] using b
