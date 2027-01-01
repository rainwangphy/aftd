import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.SahooTournamentMatrix
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.LinearPMapIsSelfAdjointSmul

/-!
# hermitian_tournament_rigidity

Topic: graphs   Node: e4f48b2b4843

Provenance: helper lemma. OP-4843, arXiv:2612.48747, Proposition 9.2 and Conjecture 9.3. Equality argument using a single arc reversal and a vertex switch accompanied by a sign change. See also the switching calculation in spectral_moore_seidel_switch_adj_quadform_le.

Suppose a tournament T has a real eigenvalue t of its Hermitian adjacency matrix that bounds every real eigenvalue of this matrix for every tournament of the same order from above. Then a permutation of the vertices puts all arcs of T in increasing order.
-/

namespace HT

open scoped ComplexOrder

noncomputable def val {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℝ :=
  (star x ⬝ᵥ A.mulVec x).re

noncomputable def len {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  (star x ⬝ᵥ x).re

theorem spectral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (_hA : A.IsHermitian) (t : ℝ) :
    t ∈ spectrum ℝ A ↔ ∃ x : Fin n → ℂ, x ≠ 0 ∧ A.mulVec x = (t : ℂ) • x := by
  rw [← spectrum.algebraMap_mem_iff ℂ, ← Matrix.spectrum_toLin',
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Module.End.HasEigenvalue.exists_hasEigenvector h
    exact ⟨x, hx.2, Module.End.HasEigenvector.apply_eq_smul hx⟩
  · rintro ⟨x, hn, hx⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := x) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨hx, hn⟩

theorem rayleigh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (t : ℝ)
    (ht : ∀ a ∈ spectrum ℝ A, a ≤ t) (x : Fin n → ℂ) :
    val A x ≤ t * len x ∧ (val A x = t * len x ↔ A.mulVec x = (t : ℂ) • x) := by
  let B : Matrix (Fin n) (Fin n) ℂ := (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A
  have act (y : Fin n → ℂ) : B.mulVec y = (t : ℂ) • y - A.mulVec y := by
    unfold B
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hB : B.IsHermitian := by
    have hs : IsSelfAdjoint (t : ℂ) := by simp [IsSelfAdjoint]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).IsHermitian := Matrix.isHermitian_one
    exact (h1.smul hs).sub hA
  have psd : B.PosSemidef := by
    apply hB.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    let u := hB.eigenvalues i
    obtain ⟨y, hy, eig⟩ := (spectral B hB u).mp (hB.eigenvalues_mem_spectrum_real i)
    rw [act] at eig
    have mem : t - u ∈ spectrum ℝ A := by
      refine (spectral A hA _).mpr ⟨y, hy, ?_⟩
      rw [Complex.ofReal_sub, sub_smul, ← eig, sub_sub_cancel]
    change (0 : ℝ) ≤ u
    exact (sub_le_self_iff t).mp (ht _ mem)
  have quad : (star x ⬝ᵥ B.mulVec x).re = t * len x - val A x := by
    unfold len val
    rw [act, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  obtain ⟨pos, imag⟩ := Complex.nonneg_iff.mp (psd.dotProduct_mulVec_nonneg x)
  rw [quad] at pos
  refine ⟨sub_nonneg.mp pos, ?_⟩
  have tight : val A x = t * len x ↔ star x ⬝ᵥ B.mulVec x = 0 := by
    constructor
    · intro h
      apply Complex.ext
      · rw [quad, h, sub_self, Complex.zero_re]
      · exact imag.symm
    · intro h
      rw [h, Complex.zero_re] at quad
      exact (sub_eq_zero.mp quad.symm).symm
  rw [tight, psd.dotProduct_mulVec_zero_iff, act, sub_eq_zero, eq_comm]

theorem finSpectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    (spectrum ℝ A).Finite := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact Set.finite_range _

end HT
namespace HT
open Finset
open scoped Classical
variable {n : ℕ} {T : Digraph (Fin n)}

lemma herm (hT : digraph_is_tournament T) : (sahoo_tournament_matrix T).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [sahoo_tournament_matrix]
  have ne : j ≠ i := Ne.symm h
  by_cases ha : T.Adj i j
  · have hb := (hT.2 i j h).mp ha
    simp [sahoo_tournament_matrix, h, ne, ha, hb, sub_eq_add_neg]
  · have hb := (hT.2 j i ne).mpr ha
    simp [sahoo_tournament_matrix, h, ne, ha, hb, sub_eq_add_neg]

def rev (T : Digraph (Fin n)) (P : Fin n → Fin n → Prop) : Digraph (Fin n) :=
  ⟨fun i j => if P i j then T.Adj j i else T.Adj i j⟩

lemma tournRev (hT : digraph_is_tournament T) (P : Fin n → Fin n → Prop)
    (hs : ∀ i j, P i j ↔ P j i) : digraph_is_tournament (rev T P) := by
  constructor
  · intro i
    simp [rev, hT.1]
  intro i j h
  by_cases hp : P i j
  · simp only [rev, if_pos hp, if_pos ((hs i j).mp hp), hT.2 j i h.symm]
  · simp only [rev, if_neg hp, if_neg (mt (hs j i).mp hp), hT.2 i j h]

def flip (T : Digraph (Fin n)) (a b : Fin n) :=
  rev T fun i j => i = a ∧ j = b ∨ i = b ∧ j = a

lemma flip_ok (hT : digraph_is_tournament T) (a b : Fin n) :
    digraph_is_tournament (flip T a b) := by
  apply tournRev hT
  intro i j
  tauto

lemma edgeRow {a b : Fin n} (hT : digraph_is_tournament T) (hab : T.Adj a b)
    (x : Fin n → ℂ) (i : Fin n) :
    (sahoo_tournament_matrix (flip T a b)).mulVec x i -
      (sahoo_tournament_matrix T).mulVec x i =
    (if i = a then -(2 * Complex.I) * x b else 0) +
    (if i = b then (2 * Complex.I) * x a else 0) := by
  have ne : a ≠ b := by rintro rfl; exact hT.1 a hab
  have nba := (hT.2 a b ne).mp hab
  unfold Matrix.mulVec dotProduct
  rw [← sum_sub_distrib]
  by_cases ha : i = a
  · subst i
    rw [sum_eq_single b]
    · simp [sahoo_tournament_matrix, flip, rev, ne, hab, nba]
      ring
    · intro j _ hj
      simp [sahoo_tournament_matrix, flip, rev, hj, ne]
    · simp
  by_cases hb : i = b
  · subst i
    rw [sum_eq_single a]
    · simp [sahoo_tournament_matrix, flip, rev, ne.symm, hab, nba]
      ring
    · intro j _ hj
      simp [sahoo_tournament_matrix, flip, rev, hj, ne.symm]
    · simp
  simp [sahoo_tournament_matrix, flip, rev, ha, hb]

noncomputable def area (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

lemma edgeGain {a b : Fin n} (hT : digraph_is_tournament T) (hab : T.Adj a b)
    (x : Fin n → ℂ) :
    val (sahoo_tournament_matrix (flip T a b)) x - val (sahoo_tournament_matrix T) x =
    4 * area (x a) (x b) := by
  unfold val
  rw [← Complex.sub_re, ← dotProduct_sub]
  simp only [dotProduct, Pi.sub_apply, edgeRow hT hab, mul_add, mul_ite, mul_zero,
    sum_add_distrib, sum_ite_eq', mem_univ, if_true, Pi.star_apply,
    Complex.star_def, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, area]
  norm_num
  ring

end HT

namespace HT
open Finset
open scoped Classical
variable {n : ℕ} {T : Digraph (Fin n)}

def swing (T : Digraph (Fin n)) (a : Fin n) := rev T fun i j => i = a ∨ j = a

lemma swing_ok (hT : digraph_is_tournament T) (a : Fin n) :
    digraph_is_tournament (swing T a) := by
  apply tournRev hT
  intro i j
  exact or_comm

def changeSign (x : Fin n → ℂ) (a : Fin n) (i : Fin n) := if i = a then -x i else x i

lemma changeLen (x : Fin n → ℂ) (a : Fin n) : len (changeSign x a) = len x := by
  unfold len dotProduct
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : i = a <;> simp [changeSign, h]

noncomputable def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

noncomputable def term (T : Digraph (Fin n)) (x : Fin n → ℂ) (i j : Fin n) : ℝ :=
  (star (x i) * (sahoo_tournament_matrix T i j * x j)).re

lemma sumTerm (T : Digraph (Fin n)) (x : Fin n → ℂ) :
    val (sahoo_tournament_matrix T) x = ∑ i, ∑ j, term T x i j := by
  simp only [val, dotProduct, Matrix.mulVec, mul_sum, Complex.re_sum, Pi.star_apply, term]

lemma swingTerm (hT : digraph_is_tournament T) (x : Fin n → ℂ) (a i j : Fin n) :
    term (swing T a) (changeSign x a) i j - term T x i j =
    (if i = a then -2 * dot (x a) (x j) else 0) +
    (if j = a then -2 * dot (x a) (x i) else 0) +
    (if i = a then if j = a then 4 * dot (x a) (x a) else 0 else 0) := by
  by_cases hi : i = a
  · subst i
    by_cases hj : j = a
    · subst j
      simp [term, sahoo_tournament_matrix]
      ring
    by_cases had : T.Adj a j
    · have h := (hT.2 a j (Ne.symm hj)).mp had
      simp [term, swing, rev, changeSign, sahoo_tournament_matrix, (Ne.symm hj), hj, had, h,
        Complex.mul_re, Complex.mul_im, dot]
      ring
    · have h := (hT.2 j a hj).mpr had
      simp [term, swing, rev, changeSign, sahoo_tournament_matrix, (Ne.symm hj), hj, had, h,
        Complex.mul_re, Complex.mul_im, dot]
      ring
  by_cases hj : j = a
  · subst j
    by_cases had : T.Adj i a
    · have h := (hT.2 i a hi).mp had
      simp [term, swing, rev, changeSign, sahoo_tournament_matrix, hi, had, h,
        Complex.mul_re, Complex.mul_im, dot]
      ring
    · have h := (hT.2 a i (Ne.symm hi)).mpr had
      simp [term, swing, rev, changeSign, sahoo_tournament_matrix, hi, had, h,
        Complex.mul_re, Complex.mul_im, dot]
      ring
  simp [term, swing, rev, changeSign, sahoo_tournament_matrix, hi, hj]

lemma swingGain (hT : digraph_is_tournament T) (x : Fin n → ℂ) (a : Fin n) :
    val (sahoo_tournament_matrix (swing T a)) (changeSign x a) -
      val (sahoo_tournament_matrix T) x =
    4 * (dot (x a) (x a) - dot (x a) (∑ i, x i)) := by
  rw [sumTerm, sumTerm, ← sum_sub_distrib]
  simp only [← sum_sub_distrib, swingTerm hT, sum_add_distrib,
    sum_ite_eq', mem_univ, if_true, sum_ite_irrel, sum_const_zero]
  simp only [dot, Complex.re_sum, Complex.im_sum, sum_add_distrib, ← mul_sum]
  ring

end HT

namespace HT
lemma dot_pos {z : ℂ} (h : z ≠ 0) : 0 < dot z z := by
  simpa [Complex.normSq_apply, dot] using (Complex.normSq_pos.mpr h)
end HT

theorem hermitian_tournament_rigidity
    {n : ℕ} (T : Digraph (Fin n)) (hT : digraph_is_tournament T) (t : ℝ)
    (ht : t ∈ spectrum ℝ (sahoo_tournament_matrix T))
    (hmax : ∀ U : Digraph (Fin n), digraph_is_tournament U →
      ∀ s ∈ spectrum ℝ (sahoo_tournament_matrix U), s ≤ t) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, T.Adj (σ i) (σ j) ↔ i < j := by
  obtain ⟨x, hx, e⟩ := (HT.spectral _ (HT.herm hT) t).mp ht
  have opt := (HT.rayleigh _ (HT.herm hT) t (hmax T hT) x).2.mpr e
  have arcs (a b : Fin n) (ab : T.Adj a b) :
      HT.area (x a) (x b) < 0 ∨ x a = 0 ∧ x b = 0 := by
    have ok := HT.flip_ok hT a b
    have test := HT.rayleigh _ (HT.herm ok) t (hmax _ ok) x
    have gain := HT.edgeGain hT ab x
    by_cases h : HT.area (x a) (x b) < 0
    · exact Or.inl h
    right
    have e' := test.2.mp (by linarith only [test.1, opt, gain, h])
    have ne : a ≠ b := by rintro rfl; exact hT.1 a ab
    have fa := HT.edgeRow hT ab x a
    have fb := HT.edgeRow hT ab x b
    simp [ne, ne.symm, e, e'] at fa fb
    exact ⟨fb, fa⟩
  have nz (a : Fin n) : x a ≠ 0 := by
    intro za
    apply hx
    funext b
    by_cases ab : a = b
    · subst b
      exact za
    by_cases adj : T.Adj a b
    · exact ((arcs a b adj).resolve_left (by simp [HT.area, za])).2
    · exact ((arcs b a ((hT.2 b a (Ne.symm ab)).mpr adj)).resolve_left (by simp [HT.area, za])).1
  let z := ∑ i, x i
  have pos (a : Fin n) : 0 < HT.dot (x a) z := by
    have ok := HT.swing_ok hT a
    have test := (HT.rayleigh _ (HT.herm ok) t (hmax _ ok) (HT.changeSign x a)).1
    rw [HT.changeLen] at test
    have gain := HT.swingGain hT x a
    have lower : HT.dot (x a) (x a) ≤ HT.dot (x a) z := by
      unfold z
      linarith
    exact (HT.dot_pos (nz a)).trans_le lower
  have zn : z ≠ 0 := by
    intro zero
    apply hx
    funext a
    have h := pos a
    simp [HT.dot, zero] at h
  let f := fun a => - HT.area z (x a) / HT.dot (x a) z
  have lt (a b : Fin n) (ab : T.Adj a b) : f a < f b := by
    have neg := (arcs a b ab).resolve_right (fun h => nz a h.1)
    apply (div_lt_div_iff₀ (pos a) (pos b)).mpr
    have h := mul_neg_of_neg_of_pos neg (HT.dot_pos zn)
    unfold HT.dot HT.area at *
    linarith only [h]
  refine ⟨Tuple.sort f, fun i j => ?_⟩
  constructor
  · intro adj
    exact lt_of_not_ge (fun le => (lt _ _ adj).not_ge (Tuple.monotone_sort f le))
  intro ij
  by_contra h
  have rev := (hT.2 _ _ ((Tuple.sort f).injective.ne ij.ne')).mpr h
  exact (lt _ _ rev).not_ge (Tuple.monotone_sort f ij.le)
