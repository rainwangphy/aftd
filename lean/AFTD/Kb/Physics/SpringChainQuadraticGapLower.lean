import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.G

/-!
# spring_chain_quadratic_gap_lower

Topic: classical_mechanics   Node: af2c383d9ca0

Provenance: helper lemma. AFTD helper for the construction of a separated reference in OP-3551 on arXiv:2008.01685, Sections III–V.

Let a tridiagonal real matrix on 0,…,N with N≥1 have zero diagonal and bond weights bᵢ on edges (i−1,i). Set b₀=b_{N+1}=0. Assume b₁²=b_N²=C≥N and b_{i+1}²−bᵢ²=N−2i on the interior. Let x<y be eigenvalues with eigenvectors normalized at the left endpoint. If the form of (A−xI)(A−yI) is strictly positive on nonzero vectors vanishing at the last two sites, then y−x≥2.
-/

namespace CradleSegment
open Finset
noncomputable section
abbrev Seq := ℕ → ℝ

def act (b u : Seq) (i : ℕ) := b i * u (i-1) + b (i+1)*u (i+1)
def form (N : ℕ) (b : Seq) (x y : ℝ) (w : Seq) :=
  ∑ i ∈ range (N+1), (act b w i - x*w i)*(act b w i - y*w i)
def mode (N : ℕ) (b : Seq) (x : ℝ) (u : Seq) :=
  u 0 = 1 ∧ ∀ i, i ≤ N → act b u i = x * u i
def strict (N : ℕ) (b : Seq) (x y : ℝ) :=
  ∀ w : Seq, (∃ i, i < N-1 ∧ w i ≠ 0) → w (N-1) = 0 → w N = 0 → 0 < form N b x y w
def S (u v : Seq) (k : ℕ) := ∑ i ∈ range k, u i * v i
def W (b u v : Seq) (k : ℕ) := b k * (u (k-1)*v k - v (k-1)*u k)
def J (b u v : Seq) (k : ℕ) :=
  b k * b (k+1) * (u (k-1) * v (k+1) + v (k-1)*u (k+1))

variable {N : ℕ} {b u v : Seq} {x y : ℝ}
theorem sn (u v : Seq) (k : ℕ) : S u v (k+1) = S u v k + u k*v k :=
  sum_range_succ _ _
theorem wr (b0 : b 0=0) (eu : mode N b x u) (ev : mode N b y v)
    (k : ℕ) (l : k ≤ N+1) : W b u v k = (y-x)*S u v k := by
  induction k with
  | zero => simp [W,b0,S]
  | succ k ih =>
    have hu := eu.2 k (by omega)
    have hv := ev.2 k (by omega)
    rw [sn,mul_add,←ih (by omega)]
    unfold W
    simp only [Nat.add_sub_cancel]
    unfold act at hu hv
    linear_combination u k*hv - v k*hu

theorem positive_sum (b0 : b 0=0) (eu : mode N b x u) (ev : mode N b y v)
    (lt : x < y) (sq : strict N b x y) (k : ℕ) (pk : 0 < k) (l : k ≤ N) :
    0 < S u v k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k=0
    · simp [z,sn,S,eu.1,ev.1]
    have hp := ih (by omega) (by omega)
    let w : Seq := fun i => if i < k then u i * v k - v i * u k else 0
    have high (i) (h : k ≤ i) : w i = 0 := if_neg (not_lt.mpr h)
    have low (i) (h : i ≤ k) : w i = u i*v k - v i*u k := by
      rcases h.eq_or_lt with rfl|g
      · simp [w,mul_comm]
      · exact if_pos g
    have e : b k * w (k-1) = (y-x)*S u v k := by
      rw [low _ (by omega),←wr b0 eu ev _ (by omega)];rfl
    have nz : w (k-1) ≠ 0 := fun t => by
      rw [t,mul_zero] at e
      exact (mul_pos (sub_pos.mpr lt) hp).ne e
    have good := sq w ⟨k-1,by omega,nz⟩ (high _ (by omega)) (high _ (by omega))
    let q := fun i => (act b w i - x*w i)*(act b w i - y*w i)
    have q1 (i) (hi : i < k) : q i = (y-x)^2*u k*v k*(u i*v i) := by
      have id : act b w i = x*u i*v k - y*v i*u k := by
        rw [←eu.2 i (by omega),←ev.2 i (by omega)]
        unfold act;rw [low _ (by omega),low _ (by omega)]; ring
      unfold q;rw [id,low _ hi.le]; ring
    have q2 : q k = ((y-x)*S u v k)^2 := by
      unfold q act
      rw [high k le_rfl,high (k+1) (by omega),e]
      ring
    have q3 (i) (hi : k < i) : q i = 0 := by
      simp only [q,act,high i (by omega),high (i-1) (by omega),high (i+1) (by omega)]
      ring
    have eq : form N b x y w = (y-x)^2*S u v k*S u v (k+1) := by
      change (∑ i ∈ range (N+1), q i) = _
      rw [←sum_subset (s₁:=range (k+1)) (range_mono (by omega))
        (fun i _ hi => q3 i (by rw [mem_range] at hi;omega)),sum_range_succ,q2]
      rw [sum_congr rfl (fun i hi => q1 i (mem_range.mp hi)),←mul_sum,sn]
      unfold S;ring
    rw [eq] at good
    exact pos_of_mul_pos_right good (mul_nonneg (sq_nonneg _) hp.le)

theorem local_step (eu : mode N b x u) (ev : mode N b y v) (i : ℕ) (l : i < N) :
    (y-x)*W b u v (i+1) = 2*b (i+1)^2*(u i*v i-u (i+1)*v (i+1)) +
      J b u v (i+1) - J b u v i := by
  have u0 := eu.2 i l.le
  have v0 := ev.2 i l.le
  have u1 := eu.2 (i+1) l
  have v1 := ev.2 (i+1) l
  unfold act at u0 v0 u1 v1
  unfold W J
  simp only [Nat.add_sub_cancel] at u1 v1 ⊢
  linear_combination b (i+1)*v (i+1)*u0 + b (i+1)*u (i+1)*v0 -
    b (i+1)*v i*u1 - b (i+1)*u i*v1

theorem telesc (b0 : b 0=0) (eu : mode N b x u) (ev : mode N b y v)
    {C : ℝ} (law : ∀ i : ℕ, 0 < i → i < N → b (i+1)^2 - b i^2 = (N:ℝ)-2*i)
    (init : b 1^2 = C) (k : ℕ) (pk : 0 < k) (l : k ≤ N) :
    ((y-x)^2-4)*(∑ i ∈ range k,S u v (i+1)) =
    2*(C-N) + J b u v k - 2*b k^2*(u k*v k) + 2*((N:ℝ)-2*k)*S u v k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h := local_step eu ev k l
    rw [wr b0 eu ev _ (by omega)] at h
    rw [sum_range_succ]
    by_cases z : k=0
    · subst k
      have s : S u v 1 = 1 := by simp [S,eu.1,ev.1]
      have j : J b u v 0 = 0 := by simp [J,b0]
      rw [s,j,eu.1,ev.1,init] at h
      rw [s,init,sum_range_zero]
      push_cast
      linarith only [h]
    have a := ih (by omega) (by omega)
    have p := law k (by omega) l
    rw [sn] at h ⊢
    push_cast
    linear_combination a + h + 2*u k*v k*p

end
end CradleSegment

open CradleSegment Finset

theorem spring_chain_quadratic_gap_lower {N : ℕ} {b u v : ℕ → ℝ} {x y C : ℝ}
    (p : 1 ≤ N) (b0 : b 0=0) (bn : b (N+1)=0) (c : (N:ℝ) ≤ C)
    (law : ∀ i : ℕ, 0 < i → i < N → b (i+1)^2 - b i^2 = (N:ℝ)-2*i)
    (init : b 1^2 = C) (last : b N^2 = C)
    (eu : CradleSegment.mode N b x u) (ev : CradleSegment.mode N b y v)
    (lt : x < y) (sq : CradleSegment.strict N b x y) : 2 ≤ y-x := by
    have h := telesc b0 eu ev law init N p le_rfl
    have a : S u v (N+1) = 0 := by
      have d := wr b0 eu ev (N+1) le_rfl
      rw [W,bn,zero_mul] at d
      exact (mul_eq_zero.mp d.symm).resolve_left (sub_pos.mpr lt).ne'
    have j : J b u v N = 0 := by simp [J,bn]
    rw [j,last] at h
    rw [sn] at a
    have r := positive_sum b0 eu ev lt sq N p le_rfl
    have m : 0 ≤ ((y-x)^2-4)*(∑ i ∈ range N,S u v (i+1)) := by
      rw [h]
      linarith only [mul_nonneg (sub_nonneg.mpr c) (show 0 ≤ 1+S u v N by linarith),
        congrArg (fun t : ℝ => 2*C*t) a]
    have ps : 0 < ∑ i ∈ range N,S u v (i+1) :=
      sum_pos (fun i hi => positive_sum b0 eu ev lt sq _ (by omega) (mem_range.mp hi))
        ⟨0,mem_range.mpr p⟩
    nlinarith [nonneg_of_mul_nonneg_left m ps]
