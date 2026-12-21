import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransversePair
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.FlatTransverseOvoidProducts
import AFTD.Kb.Tcs.FlatTransverseResponseOfCompression
import AFTD.Kb.Tcs.FlatTransverseSharpAttainment
import AFTD.Kb.Tcs.FlatObservableOvoidFamilyExists
import AFTD.Kb.Tcs.FlatTransverseJordanEquality
import AFTD.Kb.Tcs.FlatTransverseCenteredBound
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy

/-!
# flat_transverse_sharp_ovoid_response

Topic: quantum   Node: b4effda62ecd

Provenance: original. Related work: OP-4076 for the elliptic families from flat_observable_ovoid_family_exists. Related work: arXiv:2610.36076, Theorem 2 concerns fixed Pauli supports. Experiment 71547 suggested bounding the column operator on the kernel of contraction.

For every integer k≥3 put q=2^k, r=4^k and m=(q−1)(r+1). There are families A and B of m complex r by r matrices satisfying flat_transverse_pair A B ((q−1)/r), with N(B)>0 and 4r flat_transverse_energy A B = 2(q−1)N(B), where N(C) is the sum of Re trace(Cᵢ Cᵢ). For this same A and every family C satisfying flat_transverse_pair A C ((q−1)/r), 2(q−1)N(C) ≤ 4r flat_transverse_energy A C. Equality holds if and only if there exists a Hermitian traceless complex r by r matrix X with trace(Aᵢ X)=0 and trace((Aᵢ Aⱼ+Aⱼ Aᵢ) X)=0 for all i,j and Cᵢ=Aᵢ X+X Aᵢ for all i.
-/

open Matrix Finset QOvoid

open scoped Matrix in
theorem flat_transverse_sharp_ovoid_response (k : ℕ) (hk : 3 ≤ k) :
    ∃ A B : Fin ((2^k - 1)*(4^k+1)) → Matrix (Fin (4^k)) (Fin (4^k)) ℂ,
      flat_transverse_pair A B (((2:ℝ)^k-1)/(4:ℝ)^k) ∧
      0 < (∑ i, (B i * B i).trace.re) ∧
      4 * (4:ℝ)^k * flat_transverse_energy A B =
        2*((2:ℝ)^k-1)*(∑ i, (B i * B i).trace.re) ∧
      ∀ C : Fin ((2^k - 1)*(4^k+1)) → Matrix (Fin (4^k)) (Fin (4^k)) ℂ,
        flat_transverse_pair A C (((2:ℝ)^k-1)/(4:ℝ)^k) →
        2*((2:ℝ)^k-1)*(∑ i, (C i * C i).trace.re) ≤
          4 * (4:ℝ)^k * flat_transverse_energy A C ∧
        (4 * (4:ℝ)^k * flat_transverse_energy A C =
          2*((2:ℝ)^k-1)*(∑ i, (C i * C i).trace.re) ↔
          ∃ X : Matrix (Fin (4^k)) (Fin (4^k)) ℂ,
            X.IsHermitian ∧ X.trace = 0 ∧ (∀ i, (A i * X).trace = 0) ∧
            (∀ i j, ((A i * A j + A j * A i) * X).trace = 0) ∧
            ∀ i, C i = A i * X + X * A i) := by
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
  refine ⟨_,_,hpair,?_,?_,?_⟩
  · rw [hsize,h1,Complex.one_re]
    positivity
  · rw [mul_comm 4, mul_assoc, he]
    field_simp
  intro C hC
  have hq8 : (8:ℝ) ≤ 2^k := by
    calc
      _ = (2:ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  have eqr : (((4^k : ℕ):ℝ)) = (4:ℝ)^k := by norm_num
  have eqs : ((2:ℝ)^k)^2 = (4:ℝ)^k := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have rr : (0:ℝ) < (4:ℝ)^k := by positivity
  have hc1 : 1 < ((2:ℝ)^k-1)/(4:ℝ)^k * ((4^k:ℕ):ℝ) := by
    rw [eqr,div_mul_cancel₀ _ rr.ne']
    linarith
  have hc2 : (((2:ℝ)^k-1)/(4:ℝ)^k * ((4^k:ℕ):ℝ) + 1)^2 = ((4^k:ℕ):ℝ) := by
    rw [eqr,div_mul_cancel₀ _ rr.ne',sub_add_cancel,eqs]
  have hc3 : ((2:ℝ)^k-1)/(4:ℝ)^k+1/((4^k:ℕ):ℝ) ≤ 1/8 := by
    rw [eqr,← add_div,sub_add_cancel,div_le_div_iff₀ rr (by norm_num),one_mul,← eqs]
    nlinarith
  obtain ⟨hs,hp⟩ := flat_transverse_ovoid_products χ hχ t ht e d
  obtain ⟨hle,heq⟩ := flat_transverse_response_of_compression (by positivity) hc1 hc2 hc3 hC hs hp
  have scal (x y : ℝ) :
      (4*(4:ℝ)^k*x = 2*((2:ℝ)^k-1)*y) ↔ (4*x = 2*(((2:ℝ)^k-1)/(4:ℝ)^k)*y) := by
    rw [show 2*(((2:ℝ)^k-1)/(4:ℝ)^k)*y = 2*((2:ℝ)^k-1)*y/(4:ℝ)^k by ring,
      eq_div_iff rr.ne',mul_right_comm 4 x]
  refine ⟨?_,(scal _ _).trans heq⟩
  nth_rw 1 [mul_right_comm 4]
  rw [← div_le_iff₀ rr]
  rw [show ∀ y : ℝ, 2*((2:ℝ)^k-1)*y/(4:ℝ)^k = 2*(((2:ℝ)^k-1)/(4:ℝ)^k)*y by intro y; ring]
  exact hle
