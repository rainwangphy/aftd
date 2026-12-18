import AFTD.Prelude
import AFTD.Kb.Tcs.QubitDiagonalLocalMinimumTwoBlocks
import AFTD.Kb.Tcs.QubitPolarRowImbalanceLeDispersion
import AFTD.Kb.Tcs.QubitRowDispersion
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.C

/-!
# qubit_row_dispersion_after_discarding_observables

Topic: quantum   Node: dee5865ffa6b

Provenance: helper lemma. OP-3544. IN-2261, testing the proposed local escape implication for the row-dispersion approach to the critical scalar compression problem motivated by arXiv:2612.14414 equation (3). Experiments 67017, 67019, 67023, 67024 and 67026.

Use any relabeling of n coordinates and n−1 observables, then multiply each observable by a real s satisfying n s²=1. Suppose every row Gram matrix before scaling, with diagonal entries erased, splits as a sum of row Gram matrices for D and E. If each E is Hermitian with trace of its square equal to n, row dispersion after scaling is at most the summed squared Frobenius errors of the D row Gram matrices from the identity on the complements, plus n times the size of E.
-/

namespace QKeep
open Matrix Complex Finset QPolarRow
open scoped MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ

lemma positiveTrace {A : Sq} (h : A.PosSemidef) : 0 ≤ A.trace.re :=
  h.trace_nonneg.1

lemma diff (G E W H : Sq) (hg : G.PosSemidef) (hh : E.PosSemidef)
    (e : W=G+E) (h : (1+W)*H=1-W) :
    ((1-W)*H).trace.re ≤ ((1-G)ᴴ*(1-G)).trace.re + E.trace.re := by
  have hw : W.PosSemidef := e.symm ▸ hg.add hh
  have t : (1-G)ᴴ = 1-G := by simp [hg.isHermitian.eq]
  have p := positiveTrace (posSemidef_conjTranspose_mul_self (1-G-H))
  have q := positiveTrace (hh.conjTranspose_mul_mul_same (1+H))
  have s := positiveTrace (hg.conjTranspose_mul_mul_same H)
  have id : (1-G-H)ᴴ*(1-G-H) + (1+H)ᴴ*E*(1+H) + Hᴴ*G*H =
      (1-G)ᴴ*(1-G)+E-(1-W)*H := by
    rw [conjTranspose_sub, t,conjTranspose_add,conjTranspose_one]
    have c := cost hw h
    have v := congrArg (fun M => Hᴴ * M) h
    change Hᴴ * ((1+W)*H) = Hᴴ * (1-W) at v
    rw [e] at c v ⊢
    linear_combination (norm := noncomm_ring) v
  have z := congrArg (fun M : Sq => M.trace.re) id
  simp only [trace_add,trace_sub,Complex.add_re,Complex.sub_re] at z
  linarith

lemma row_cost {B : Matrix (Fin (n-1)) (Fin n) ℂ} (i : Fin n) (hb : ∀ a, B a i = 0)
    (G E : Sq) (hg : G.PosSemidef) (he : E.PosSemidef)
    (h : Matrix.single i i (1:ℂ) + (n:ℂ) • (Bᴴ * B) = G + E) :
    let W : Sq := Matrix.single i i (1:ℂ) + (n:ℂ) • (Bᴴ * B)
    let H := (1+W)⁻¹ * (1-W)
    (∑ k, ∑ l, normSq (H k l)) + (∑ l, normSq (H i l)) +
      (n:ℝ) * (∑ j, ∑ l, normSq ((B * H) j l)) ≤
      (∑ k, ∑ l, normSq ((1-G) k l)) + E.trace.re := by
  intro W H
  let P : Sq := Matrix.single i i (1:ℂ)
  obtain ⟨_,hw,ph⟩ := transfer i hb
  change W.PosSemidef at hw
  have eq : (1+W)*H=1-W := solve hw _
  change P*H=0 at ph
  have ec : (1-W)*H = Hᴴ * H + (n:ℂ) • ((B*H)ᴴ*(B*H)) := by
    rw [← cost hw eq,Matrix.mul_assoc,Matrix.add_mul,Matrix.one_mul,
      show W*H=(n:ℂ) • (Bᴴ*(B*H)) by
        rw [show W=P+(n:ℂ) • (Bᴴ*B) from rfl,Matrix.add_mul,ph,zero_add,Matrix.smul_mul,Matrix.mul_assoc],
      Matrix.mul_add,Matrix.mul_smul,Matrix.conjTranspose_mul B H,Matrix.mul_assoc Hᴴ Bᴴ]
  have z (l) : H i l = 0 := by
    simpa [P,Matrix.single_mul_apply_same] using congrArg (fun M : Sq => M i l) ph
  have u := diff G E W H hg he h eq
  rw [ec, trace_add, trace_smul, smul_eq_mul, Complex.add_re,Complex.mul_re,
    Complex.natCast_re,Complex.natCast_im,zero_mul, sub_zero,frob,frob,frob] at u
  simpa [z] using u

end
end QKeep

namespace QCarry
open Matrix Complex Finset QWindow
open scoped MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {J T K L : Type} [Fintype J] [DecidableEq J] [Fintype T] [Fintype K] [Fintype L]
variable {n : ℕ}
local notation "Sq" => Matrix J J ℂ

def del (H : Sq) : Sq := Matrix.of fun i j => if i=j then 0 else H i j
def frame (A : T → Sq) (i : J) : Matrix T J ℂ :=
  Matrix.of fun t j => del (A t) i j
def cov (A : T → Sq) (i : J) := (frame A i)ᴴ * frame A i
def deviation (A : T → Sq) : ℝ :=
  ∑ i, ∑ k, ∑ l, normSq ((1 - (Matrix.single i i (1:ℂ) + cov A i)) k l)

lemma cov_apply (A : T → Sq) (i j k : J) :
    cov A i j k = ∑ t, conj (del (A t) i j) * del (A t) i k := by
  simp only [cov,frame, Matrix.mul_apply,conjTranspose_apply,of_apply,Complex.star_def]

lemma traceDel (H : Sq) (h : Hᴴ=H) :
    ∑ i, ∑ j, normSq (del H i j) ≤ (H * H).trace.re := by
  have e : (H * H).trace.re = ∑ i, ∑ j, normSq (H i j) := by
    rw [show H*H=H*Hᴴ by rw [h]]
    simp [Matrix.trace, Matrix.mul_apply,Complex.mul_conj]
  rw [e]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases ij : i=j <;> simp [del,ij,Complex.normSq_nonneg]

lemma trDrop (A : T → Sq) (hn : ∀ t, (A t)ᴴ=A t) (z : ℝ)
    (hz : ∀ t, (A t * A t).trace.re = z) :
    ∑ i, (cov A i).trace.re ≤ (Fintype.card T:ℝ)*z := by
  have e (i : J) : (cov A i).trace.re = ∑ t, ∑ j, normSq (del (A t) i j) := by
    simp only [Matrix.trace,diag_apply,cov_apply, Complex.re_sum]
    rw [sum_comm]
    simp [Complex.normSq_apply]
  simp_rw [e]
  rw [sum_comm, ← show ∑ _t : T, z = (Fintype.card T:ℝ)*z by simp]
  exact sum_le_sum fun t _ => (traceDel _ (hn t)).trans_eq (hz t)

def pull (e : Fin n ≃ J) (X : Sq) := X.submatrix e e
def liftFam (e : Fin n ≃ J) (f : Fin (n-1) ≃ T) (s : ℝ) (A : T → Sq) :=
  fun l : Fin (n-1) => (s:ℂ) • pull e (A (f l))

lemma pull_trace (e : Fin n ≃ J) (X : Sq) :
    (pull e X).trace = X.trace := e.sum_comp (fun i => X i i)
lemma pull_mul (e : Fin n ≃ J) (X Y : Sq) :
    pull e X * pull e Y = pull e (X * Y) := Matrix.submatrix_mul_equiv _ _ _ e _
lemma pull_one (e : Fin n ≃ J) : pull e 1 = 1 := by
  ext i j; simp [pull,Matrix.one_apply]

lemma combine (e : Fin n ≃ J) (f : Fin (n-1) ≃ T)
    (A : T → Sq) (D : K → Sq) (E : L → Sq) (s : ℝ)
    (hs : (n:ℝ)*s^2=1) (hc : ∀ i, cov A i = cov D i + cov E i)
    (i : Fin n) :
    let B : Matrix (Fin (n-1)) (Fin n) ℂ := Matrix.of fun t j => QFlat.off (liftFam e f s A t) i j
    Matrix.single i i (1:ℂ) + (n:ℂ) • (Bᴴ*B) =
      pull e (Matrix.single (e i) (e i) (1:ℂ) + cov D (e i)) + pull e (cov E (e i)) := by
  intro B
  have hb (t j) : B t j = (s:ℂ)*del (A (f t)) (e i) (e j) := by
    by_cases ij : i=j <;> simp [B, QFlat.off, liftFam, del, pull, ij]
  have hsc : (n:ℂ)*s^2=1 := by exact_mod_cast hs
  ext j k
  simp only [Matrix.add_apply,pull,submatrix_apply, Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,conjTranspose_apply,Complex.star_def,hb,map_mul,Complex.conj_ofReal]
  rw [add_assoc,← Matrix.add_apply,hc (e i) |>.symm,cov_apply,
    ← Equiv.sum_comp f (fun t => conj (del (A t) (e i) (e j)) * del (A t) (e i) (e k))]
  congr 1
  · simp [Matrix.single_apply]
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  linear_combination (norm := ring)
    (conj (del (A (f t)) (e i) (e j)) * del (A (f t)) (e i) (e k))*hsc

lemma disp (e : Fin n ≃ J) (f : Fin (n-1) ≃ T)
    (A : T → Sq) (D : K → Sq) (E : L → Sq) (s : ℝ)
    (hs : (n:ℝ)*s^2=1) (hc : ∀ i, cov A i = cov D i + cov E i)
    (hh : ∀ l, (E l)ᴴ = E l) (hz : ∀ l, (E l * E l).trace = (n:ℂ)) :
    qubit_row_dispersion (liftFam e f s A) ≤ deviation D + (Fintype.card L:ℝ)*n := by
  have he := trDrop E hh n (fun l => by rw [hz,Complex.natCast_re])
  apply le_trans _ (add_le_add le_rfl he)
  unfold deviation qubit_row_dispersion
  rw [← sum_add_distrib,← Equiv.sum_comp e]
  refine sum_le_sum fun i _ => ?_
  have hd : (Matrix.single (e i) (e i) (1:ℂ) + cov D (e i)).PosSemidef := by
    apply PosSemidef.add _ (posSemidef_conjTranspose_mul_self _)
    simpa [Matrix.single_mul_single_same] using posSemidef_conjTranspose_mul_self (Matrix.single (e i) (e i) (1:ℂ))
  have hd' := hd.submatrix (⇑e)
  have he' := (posSemidef_conjTranspose_mul_self (frame E (e i))).submatrix (⇑e)
  apply le_trans (QKeep.row_cost (B := Matrix.of fun t j => QFlat.off (liftFam e f s A t) i j)
    i (fun t => by simp [QFlat.off]) _ _ hd' he' (combine e f A D E s hs hc i))
  apply le_of_eq
  change _ + (pull e (cov E (e i))).trace.re = _
  rw [pull_trace]
  congr 1
  rw [← Equiv.sum_comp e (fun j => ∑ k, normSq ((1-(Matrix.single (e i) (e i) (1:ℂ)+cov D (e i))) j k))]
  refine sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp e (fun k => normSq ((1-(Matrix.single (e i) (e i) (1:ℂ)+cov D (e i))) (e j) k))]
  simp [Matrix.one_apply]
end
end QCarry

theorem qubit_row_dispersion_after_discarding_observables {n : ℕ} {J T K L : Type} [Fintype J] [DecidableEq J] [Fintype T] [Fintype K] [Fintype L]
    (e : Fin n ≃ J) (f : Fin (n-1) ≃ T)
    (A : T → Matrix J J ℂ) (D : K → Matrix J J ℂ) (E : L → Matrix J J ℂ) (s : ℝ)
    (hs : (n:ℝ)*s^2=1) (hc : ∀ i, QCarry.cov A i = QCarry.cov D i + QCarry.cov E i)
    (hh : ∀ l, (E l).conjTranspose = E l) (hz : ∀ l, (E l * E l).trace = (n:ℂ)) :
    qubit_row_dispersion (QCarry.liftFam e f s A) ≤ QCarry.deviation D + (Fintype.card L:ℝ)*n := by exact QCarry.disp e f A D E s hs hc hh hz
