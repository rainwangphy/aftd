import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossLeOfZeroDiagonal
import AFTD.Kb.Tcs.F

/-!
# qubit_compression_loss_hollow_extremum_row_orthogonality

Topic: quantum   Node: f0f8120f0978

Provenance: helper lemma. Necessary equality condition for OP-3544, serving the dimension-three rigidity theorem. Extends the coordinate averaging proof in qubit_compression_loss_le_of_zero_diagonal.

Let a finite family of zero-diagonal Hermitian n by n matrices have total squared Frobenius norm n times (n minus one) times L. If every orthonormal two-frame has compression loss at least twice L, then for each row b the vectors of entries across the family at off-diagonal columns have Gram matrix L times the identity.
-/

namespace OP3544.Rotation
open Finset Matrix Complex
open scoped ComplexConjugate
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
variable {ι : Type*} [Fintype ι] {n : ℕ} {A : ι → Matrix (Fin n) (Fin n) ℂ}
  {a b c : Fin n} {L : ℝ}

noncomputable def rot (a b c : Fin n) (u v : ℂ) : Matrix (Fin n) (Fin 2) ℂ :=
  Matrix.of fun i j => if j = 0 then (if i = b then 1 else 0)
    else (if i = a then u else 0) + (if i = c then v else 0)

lemma col (a b c : Fin n) (u v : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (M * rot a b c u v) i 0 = M i b ∧
    (M * rot a b c u v) i 1 = M i a * u + M i c * v := by
  simp [rot,Matrix.mul_apply,mul_add,Finset.sum_add_distrib,mul_ite]

lemma block (a b c : Fin n) (u v : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    let X := (rot a b c u v)ᴴ * M * rot a b c u v
    X 0 0 = M b b ∧ X 0 1 = M b a * u + M b c * v ∧
    X 1 0 = conj u * M a b + conj v * M c b ∧
    X 1 1 = conj u * (M a a * u + M a c * v) + conj v * (M c a * u + M c c * v) := by
  have st : ∀ (p : Prop) [Decidable p] (x : ℂ), star (if p then x else 0) = if p then star x else 0 := by
    intros; split <;> simp
  let R := rot a b c u v
  have x0 : ∀ j, (Rᴴ * (M * R)) 0 j = (M * R) b j := by
    intro j
    rw [Matrix.mul_apply]
    simp [R,rot,Matrix.conjTranspose_apply,st,ite_mul]
  have x1 : ∀ j, (Rᴴ * (M * R)) 1 j = conj u * (M * R) a j + conj v * (M * R) c j := by
    intro j
    rw [Matrix.mul_apply]
    simp [R,rot,Matrix.conjTranspose_apply,st,add_mul,ite_mul,sum_add_distrib]
  dsimp only
  rw [Matrix.mul_assoc]
  exact ⟨(x0 0).trans (col a b c u v M b).1,(x0 1).trans (col a b c u v M b).2,
    (x1 0).trans (by unfold R; rw [(col a b c u v M a).1,(col a b c u v M c).1]),
    (x1 1).trans (by unfold R; rw [(col a b c u v M a).2,(col a b c u v M c).2])⟩

lemma frame (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) {u v : ℂ}
    (e : normSq u + normSq v = 1) : (rot a b c u v)ᴴ * rot a b c u v = 1 := by
  obtain ⟨x,y,z,w⟩ := block a b c u v (1 : Matrix (Fin n) (Fin n) ℂ)
  have f : conj u * u + conj v * v = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,← Complex.normSq_eq_conj_mul_self,← ofReal_add,e,ofReal_one]
  simp [Matrix.one_apply,ab,bc,ac,Ne.symm ab,Ne.symm bc,Ne.symm ac,f] at x y z w
  ext i j
  fin_cases i <;> fin_cases j <;> simp [x,y,z,w]

lemma two (X : Matrix (Fin 2) (Fin 2) ℂ) (h : X.IsHermitian) (h0 : X 0 0 = 0) :
    (((X - (X.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose *
      (X - (X.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace).re =
        2*normSq (X 0 1) + normSq (X 1 1)/2 := by
  have h10 : X 1 0 = conj (X 0 1) := (h.apply 1 0).symm
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h0, h10, Complex.normSq_apply,
    Complex.div_ofNat_re,Complex.div_ofNat_im]
  <;> ring

lemma equal_edges (h : ∀ j, (A j).IsHermitian) (hd : ∀ j i, A j i i = 0)
    (ht : ∑ j, (A j * A j).trace.re = (n:ℝ)*((n:ℝ)-1)*L)
    (hg : ∀ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ * Q = 1 → 2*L ≤ qubit_compression_loss A Q)
    (ab : a ≠ b) : ∑ j, normSq (A j a b) = L := by
  classical
  let F := fun i k : Fin n => ∑ j, normSq (A j i k)
  have lo : ∀ i k : Fin n, (if i = k then 0 else L) ≤ F i k := by
    intro i k
    by_cases ne : i = k
    · simp [F,ne,hd]
    rw [if_neg ne]
    let Q := Matrix.of fun (x : Fin n) (l : Fin 2) => if x = ![i,k] l then (1 : ℂ) else 0
    have qi : Qᴴ * Q = 1 := by
      have e := in1920_frame ![i,k] (1 : Matrix (Fin n) (Fin n) ℂ)
      rw [Matrix.mul_one] at e
      unfold Q
      rw [e]
      ext r s
      fin_cases r <;> fin_cases s <;> simp [Matrix.one_apply,ne,Ne.symm ne]
    have eq : qubit_compression_loss A Q = 2*F i k := by
      unfold qubit_compression_loss F Q
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [in1920_frame]
      rw [in1920_two _ (by simp [hd]) (by simp [hd]) (by simpa using ((h j).apply k i).symm)]
      simp
    have e := hg Q qi
    rw [eq] at e
    linarith
  have total : ∑ i, ∑ k, F i k = (n:ℝ)*((n:ℝ)-1)*L := by
    have e : ∀ j, ∑ i, ∑ k, normSq (A j i k) = (A j * A j).trace.re := by
      intro j
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← (h j).apply i k]
      simp [Complex.normSq_apply]
    unfold F
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm,Finset.sum_comm]
    simpa only [e] using ht
  have sm : ∑ i : Fin n, ∑ k : Fin n, (if i = k then 0 else L) = (n:ℝ)*((n:ℝ)-1)*L := by
    have eq : ∀ i k : Fin n, (if i = k then 0 else L) = L - (if i = k then L else 0) := by
      intros; split <;> simp
    simp_rw [eq,Finset.sum_sub_distrib]
    simp
    <;> ring
  have z := (Finset.sum_eq_sum_iff_of_le (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) fun k _ => lo i k)).mp (sm.trans total.symm) a (mem_univ _)
  have t := (Finset.sum_eq_sum_iff_of_le (s:=univ) (fun k _ => lo a k)).mp z b (mem_univ _)
  rw [if_neg ab] at t
  exact t.symm

lemma small_linear {x y : ℝ} (h : ∀ t : ℝ, 0 ≤ t*x + t^2*y) : x = 0 := by
  let c := |y| + 1
  have p : 0 < c := by unfold c; positivity
  have l : y < c := by unfold c; linarith [le_abs_self y]
  by_contra ne
  have e := h (-x/c)
  field_simp at e
  nlinarith only [e,mul_lt_mul_of_pos_left l (sq_pos_of_ne_zero ne)]

lemma diag_bound (x : ℂ) {r t : ℝ} (h : 0 ≤ r) (hr : r ≤ 1) :
    normSq ((r:ℂ) * t * (x + conj x))/2 ≤ r*t^2*(normSq (x + conj x)/2) := by
  rw [normSq_mul,normSq_mul,normSq_ofReal,normSq_ofReal]
  have e := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h hr)
    (show 0 ≤ t^2 * normSq (x + conj x) from mul_nonneg (sq_nonneg _) (normSq_nonneg _))
  nlinarith only [e]

lemma off (x y z : ℂ) (u t : ℝ) (hz : normSq z = 1) :
    normSq (x * (u:ℂ) + y * ((u:ℂ) * t * z)) =
    (u*u) * (normSq x + t^2 * normSq y + 2*t*(x*conj y*conj z).re) := by
  rw [normSq_add,normSq_mul,normSq_mul,normSq_mul,normSq_mul,normSq_ofReal,normSq_ofReal,hz]
  have e : x * (u:ℂ) * conj (y * ((u:ℂ) * t * z)) =
      ((u:ℂ)*u*t) * (x*conj y*conj z) := by simp; ring
  rw [e]
  simp
  <;> ring

lemma orth (h : ∀ j, (A j).IsHermitian) (hd : ∀ j i, A j i i = 0)
    (ht : ∑ j, (A j * A j).trace.re = (n:ℝ)*((n:ℝ)-1)*L)
    (hg : ∀ Q : Matrix (Fin n) (Fin 2) ℂ, Qᴴ * Q = 1 → 2*L ≤ qubit_compression_loss A Q)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    ∑ j, A j b a * A j c b = 0 := by
  have ba := equal_edges h hd ht hg ab.symm
  have cb := equal_edges h hd ht hg bc
  have orth' : ∀ z : ℂ, normSq z = 1 → ((∑ j, A j b a * A j c b) * conj z).re = 0 := by
    intro z hz
    let B := fun j => A j a c * z
    let d := fun j => normSq (B j + conj (B j))/2
    let f := fun j => (A j b a * A j c b * conj z).re
    have res : 4 * ∑ j, f j = 0 := by
      apply small_linear (y:=∑ j, d j)
      intro t
      let u : ℝ := (Real.sqrt (1+t^2))⁻¹
      have up : 0 < u := by unfold u; positivity
      have ue : u*u*(1+t^2) = 1 := by
        unfold u
        rw [← mul_inv,Real.mul_self_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
      have uu : u*u ≤ 1 := by nlinarith only [ue,mul_nonneg (mul_self_nonneg u) (sq_nonneg t)]
      let v := (u:ℂ)*t*z
      let Q := rot a b c u v
      have qi : Qᴴ * Q = 1 := by
        apply frame ab bc ac
        unfold v
        rw [normSq_mul,normSq_mul,hz,normSq_ofReal,normSq_ofReal]
        nlinarith only [ue]
      have all : qubit_compression_loss A Q ≤
          ∑ j, u*u * (2*(normSq (A j b a) + t^2 * normSq (A j b c) + 2*t*f j) + t^2*d j) := by
        apply sum_le_sum
        intro j _
        let X := Qᴴ * A j * Q
        have herm : X.IsHermitian := by
          unfold X Matrix.IsHermitian
          simp [Matrix.conjTranspose_mul,(h j).eq,Matrix.mul_assoc]
        obtain ⟨x,y,_,w⟩ := block a b c u v (A j)
        have ed : X 1 1 = ((u*u:ℝ):ℂ)*t*(B j + conj (B j)) := by
          unfold X Q
          rw [w, hd, hd,← (h j).apply c a]
          simp [B,v]
          <;> ring
        rw [two X herm (x.trans (hd j b)),ed]
        have eo : normSq (X 0 1) = u*u * (normSq (A j b a) + t^2 * normSq (A j b c) + 2*t*f j) := by
          unfold X Q
          rw [y,off _ _ z u t hz]
          unfold f
          rw [← (h j).apply c b]
          rfl
        rw [eo]
        have z1 := diag_bound (B j) (t:=t) (mul_self_nonneg u) uu
        unfold d
        nlinarith only [z1]
      rw [← mul_sum] at all
      simp only [sum_add_distrib,← mul_sum,ba,cb] at all
      have z1 := (hg Q qi).trans all
      apply nonneg_of_mul_nonneg_right _ (show 0 < u*u by positivity)
      nlinarith only [z1,congrArg (fun w => w*L) ue]
    rw [Finset.sum_mul,Complex.re_sum]
    change ∑ j, f j = 0
    linarith
  have u := orth' 1 (by simp)
  have v := orth' Complex.I (by simp)
  generalize (∑ j, A j b a * A j c b) = w at u v ⊢
  simp at u v
  exact Complex.ext u v

end OP3544.Rotation

theorem qubit_compression_loss_hollow_extremum_row_orthogonality
    {ι : Type*} [Fintype ι] {n : ℕ} (A : ι → Matrix (Fin n) (Fin n) ℂ) (L : ℝ)
    (h : ∀ j, (A j).IsHermitian) (hd : ∀ j i, A j i i = 0)
    (ht : ∑ j, (A j * A j).trace.re = (n:ℝ)*((n:ℝ)-1)*L)
    (hg : ∀ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 → 2*L ≤ qubit_compression_loss A Q)
    (b a c : Fin n) (ab : a ≠ b) (bc : b ≠ c) :
    ∑ j, A j b a * A j c b = if a = c then (L:ℂ) else 0 := by
  by_cases e : a = c
  · subst c
    rw [if_pos rfl,← OP3544.Rotation.equal_edges h hd ht hg (Ne.symm ab),Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (h j).apply a b]
    exact Complex.mul_conj _
  · rw [if_neg e]
    exact OP3544.Rotation.orth h hd ht hg ab bc e
