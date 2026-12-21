import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableOvoidFamilyExists
import AFTD.Kb.Tcs.FlatTransversePair
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.FlatTransverseJordanEquality
import AFTD.Kb.Physics.LinearPMapIsSelfAdjointSmul
import AFTD.Kb.Tcs.V

/-!
# flat_transverse_sharp_attainment

Topic: quantum   Node: 1473f0633171

Provenance: original. Related work: OP-4076, nonzero equality for every k. Uses the elliptic family constructed for OP-4066, beyond the fixed-support question of arXiv:2610.36076.

For every natural k ≥ 1 put r=4^k and m=(2^k−1)(4^k+1). There exist A,B : Fin m → Matrix (Fin r) (Fin r) ℂ with flat_transverse_pair A B ((2^k−1)/r), strictly positive ∑ᵢ Re trace(Bᵢ Bᵢ), and 4r times flat_transverse_energy A B equal to 2(2^k−1) times that sum. The constants in these real expressions are evaluated in ℝ.
-/

open scoped Matrix
open Matrix Finset
namespace FlatMissing
open QOvoid
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2500
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
variable (χ : AddChar F ℂ)
def phaseRoot (p : Label F) := root (χ (dot p.1 p.2))
lemma phase_ne (p : Label F) : phaseRoot χ p ≠ 0 := by
  unfold phaseRoot root
  split <;> simp
lemma product (p q : Label F) :
    W χ p * W χ q =
      (phaseRoot χ p * phaseRoot χ q * χ (dot p.1 q.2) / phaseRoot χ (p+q)) •
      W χ (p+q) := by
  ext i j : 1
  rw [Matrix.mul_apply,sum_eq_single (i+p.1)]
  · have eq : i + p.1 + j = q.1 ↔ i+j = p.1+q.1 := by
      rw [add_comm i p.1,add_assoc]
      constructor
      · intro h
        rw [← h,shift]
      · intro h
        rw [h,shift]
    simp only [Matrix.smul_apply,smul_eq_mul,W,of_apply,shift,if_true,Prod.fst_add,
      Prod.snd_add,eq]
    split
    · have hdot : dot i (p.2+q.2) = dot i p.2 + dot i q.2 := by
        rw [dot_sym,dot_add,dot_sym p.2,dot_sym q.2]
      rw [dot_add,hdot,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
      change (phaseRoot χ p * _ * (phaseRoot χ q * _)) =
        _ * (phaseRoot χ (p+q) * _)
      rw [← mul_assoc _ (phaseRoot χ (p+q)),div_mul_cancel₀ _ (phase_ne χ _)]
      ring
    · simp
  · intro l _ hl
    have hn : i+l ≠ p.1 := by intro h; apply hl; rw [← h,shift]
    simp [W,hn]
  · simp
def offLabel (t : F) : Label F := (0,(0,t))
lemma outside (t : F) (ht : χ t = -1) :
    ¬ good χ t (offLabel t).1 (offLabel t).2 := by
  intro h
  have u := h 1
  norm_num [offLabel,arg,phase,dot,move,ht] at u
lemma signs (t : F) (ht : χ t = -1) (p q : Label F)
    (hp : good χ t p.1 p.2) (hq : good χ t q.1 q.2)
    (he : p+q=offLabel t) :
    χ (dot p.1 q.2) + χ (dot q.1 p.2) = 0 := by
  have e : arg t 1 (p+q).1 (p+q).2 =
      arg t 1 p.1 p.2 + arg t 1 q.1 q.2 + (dot p.1 q.2 + dot q.1 p.2) := by
    simp only [arg,phase,move,dot,Prod.fst_add,Prod.snd_add,one_mul,CharTwo.add_sq]
    ring
  rw [he,show arg t 1 (offLabel t).1 (offLabel t).2 = t by simp [offLabel,arg,phase,dot,move]] at e
  have f := congrArg χ e
  rw [ht,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,
    hp 1,hq 1,one_mul,one_mul] at f
  rcases sign χ (dot p.1 q.2) with h|h <;> rw [h] at f ⊢
  · linear_combination -f
  · linear_combination f
lemma ortho (hχ : χ.IsPrimitive) (t : F) (ht : χ t = -1) (p q : Label F)
    (hp : good χ t p.1 p.2) (hq : good χ t q.1 q.2) :
    ((W χ p * W χ q + W χ q * W χ p) * W χ (offLabel t)).trace = 0 := by
  rw [product, product χ q p,add_comm q p,← add_smul,Matrix.smul_mul,trace_smul,tr_prod χ hχ]
  split
  · rename_i eq
    rw [mul_comm (phaseRoot χ q) (phaseRoot χ p),← add_div,← mul_add,
      signs χ t ht p q hp hq eq,mul_zero,zero_div,zero_smul]
  · rw [smul_zero]
lemma missing (hχ : χ.IsPrimitive) (t : F) (ht : χ t = -1)
    {r m : ℕ} (e : Fin r ≃ V F) (d : Fin m ≃ ↥((domain χ t).erase 0)) :
    let X := basis χ e (offLabel t)
    let A := fun i => basis χ e (d i)
    X.IsHermitian ∧ X.trace = 0 ∧ (X*X).trace = 1 ∧
    (∀ i, (A i * X).trace = 0) ∧
    ∀ i j, ((A i * A j + A j * A i) * X).trace = 0 := by
  dsimp only
  have hy (i : Fin m) : good χ t (d i).val.1 (d i).val.2 :=
    (mem_domain χ t _ _).mp (mem_erase.mp (d i).property).2
  have nz : offLabel t ≠ 0 := by
    intro h
    apply outside χ t ht
    rw [h]
    exact good_zero χ t
  refine ⟨((herm χ _).submatrix e).smul (by simp [IsSelfAdjoint]), ?_, ?_, ?_, ?_⟩
  · rw [basis,trace_smul,tr_change,traceless χ hχ _ nz,smul_zero]
  · rw [gram χ hχ,if_pos rfl]
  · intro i
    have ne : (d i).val ≠ offLabel t := fun h => outside χ t ht (h ▸ hy i)
    rw [gram χ hχ,if_neg ne]
  · intro i j
    have h := ortho χ hχ t ht _ _ (hy i) (hy j)
    rw [Matrix.add_mul,trace_add] at h
    simp only [basis,Matrix.add_mul,trace_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.submatrix_mul_equiv,trace_smul,tr_change,← smul_add,h,smul_zero]
end
end FlatMissing
open QOvoid

theorem flat_transverse_sharp_attainment (k : ℕ) (hk : 1 ≤ k) :
    ∃ A B : Fin ((2^k - 1)*(4^k+1)) → Matrix (Fin (4^k)) (Fin (4^k)) ℂ,
      flat_transverse_pair A B (((2:ℝ)^k-1)/(4:ℝ)^k) ∧
      0 < (∑ i, (B i * B i).trace.re) ∧
      4 * (4:ℝ)^k * flat_transverse_energy A B =
        2*((2:ℝ)^k-1)*(∑ i, (B i * B i).trace.re) := by
  classical
  let F := GaloisField 2 k
  letI : Fintype F := Fintype.ofFinite F
  let χ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hχ : χ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  obtain ⟨t,ht⟩ := QOvoid.neg_exists χ hχ
  have hq : Fintype.card F = 2^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 k (by omega)
  have hr : 4^k = Fintype.card F ^ 2 := by
    rw [hq,← pow_mul,mul_comm,pow_mul]; rfl
  have hv : Fintype.card (V F) = 4^k := by rw [hr, Fintype.card_prod,sq]
  let e := (Fintype.equivFinOfCardEq hv).symm
  have hD := QOvoid.count χ hχ t ht e hr
  rw [hq] at hD
  let d := (Fintype.equivFinOfCardEq hD).symm
  obtain ⟨hc,ha,hb,hg,hf⟩ := QOvoid.family χ hχ t ht e d
  obtain ⟨hh,h0,h1,hx,hj⟩ := FlatMissing.missing χ hχ t ht e d
  obtain ⟨hpair,hsize,he⟩ := flat_transverse_jordan_equality _ ha hb hg hf _ hh h0 hx hj
  have ec : ((Fintype.card F:ℝ)-1)/(Fintype.card F:ℝ)^2 = ((2:ℝ)^k-1)/(4:ℝ)^k := by
    have hh' : (4:ℝ)^k = (Fintype.card F:ℝ)^2 := by exact_mod_cast hr
    rw [← hh', hq]
    push_cast
    rfl
  rw [ec] at hpair he
  refine ⟨_,_,hpair,?_,?_⟩
  · rw [hsize,h1,Complex.one_re]
    positivity
  · rw [mul_comm 4, mul_assoc, he]
    field_simp
