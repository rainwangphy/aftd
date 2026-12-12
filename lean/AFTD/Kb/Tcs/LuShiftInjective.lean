import AFTD.Prelude
import AFTD.Kb.Tcs.SymB
import AFTD.Kb.Tcs.C

/-!
# lu_shift_injective

Topic: graphs   Node: 0009d62a9105

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

For nonzero K in a field, consider pairs (B,P) in LUShift.State n K. Here B is monic of positive degree less than n, deg P < deg B, B and P transform by the signs (−1)^(n+1) and (−1)^n under negating X, and B divides P(X^n−P)−K. The operation taking the monic complementary factor D and reducing X^n−P modulo D is an injective self-map of these pairs.
-/

namespace LUShift
open Polynomial
variable {F : Type} [Field F] {n : ℕ} {K : F} {B P : F[X]}
noncomputable section

def N (n : ℕ) (K : F) (P : F[X]) := P*(X^n-P)-C K

def Sign (m : ℕ) (p : F[X]) : Prop := p.comp (-X) = (-1:F[X])^m * p

structure State (n : ℕ) (K : F) (B P : F[X]) : Prop where
  monic : B.Monic
  pos : 0 < B.natDegree
  small : B.natDegree < n
  low : P.degree < B.degree
  symB : Sign (n+1) B
  symP : Sign n P
  divides : B ∣ N n K P

def factor (n : ℕ) (K : F) (B P : F[X]) : F[X] :=
  let Z := N n K P / B
  Z * C (Z.leadingCoeff)⁻¹

def shift (n : ℕ) (K : F) (s : F[X] × F[X]) : F[X] × F[X] :=
  let b := factor n K s.1 s.2
  (b,(X^n-s.2)%b)

lemma State.ne (h : State n K B P) (hK : K ≠ 0) : P ≠ 0 := by
  intro e
  have hd := h.divides
  rw [e,N,zero_mul,zero_sub,dvd_neg] at hd
  have he := degree_le_of_dvd hd (C_ne_zero.mpr hK)
  rw [degree_C hK,degree_eq_natDegree h.monic.ne_zero] at he
  exact (not_le.mpr h.pos) (by exact_mod_cast he)

lemma State.sizes (h : State n K B P) (hK : K ≠ 0) :
    N n K P ≠ 0 ∧ (N n K P).natDegree = n+P.natDegree ∧ P.natDegree < B.natDegree := by
  have hp := h.ne hK
  have hl := h.low
  rw [degree_eq_natDegree hp,degree_eq_natDegree h.monic.ne_zero] at hl
  have hl' : P.natDegree < B.natDegree := by exact_mod_cast hl
  have hn : 0 < n := h.pos.trans h.small
  have ha : (X^n-P).degree = ↑n := by
    rw [degree_sub_eq_left_of_degree_lt,degree_X_pow]
    rw [degree_X_pow,degree_eq_natDegree hp]
    exact_mod_cast hl'.trans h.small
  have hd : (N n K P).degree = ↑(n+P.natDegree) := by
    have hh : (P*(X^n-P)).degree = ↑(n+P.natDegree) := by
      rw [degree_mul,ha,degree_eq_natDegree hp,Nat.cast_add,add_comm]
    rw [N,degree_sub_eq_left_of_degree_lt,hh]
    rw [hh,degree_C hK]
    exact_mod_cast (by omega : 0 < n+P.natDegree)
  have hne : N n K P ≠ 0 := by intro e; rw [e,degree_zero] at hd;exact (WithBot.coe_ne_bot hd.symm)
  rw [degree_eq_natDegree hne] at hd
  exact ⟨hne,by exact_mod_cast hd,hl'⟩

lemma State.complement (h : State n K B P) (hK : K ≠ 0) :
    let b := factor n K B P
    b.Monic ∧ P.natDegree < b.natDegree ∧ b.natDegree < n ∧
    ∃ c : F, c ≠ 0 ∧ N n K P = C c * B * b := by
  obtain ⟨hn,hdeg,hl⟩ := h.sizes hK
  let Z := N n K P / B
  have he : B * Z = N n K P := EuclideanDomain.mul_div_cancel' h.monic.ne_zero h.divides
  have hz : Z ≠ 0 := by intro e; exact hn (by rw [← he,e,mul_zero])
  have hu := leadingCoeff_ne_zero.mpr hz
  have ht : B.natDegree + Z.natDegree = n+P.natDegree := by
    rw [← natDegree_mul h.monic.ne_zero hz,he,hdeg]
  have hh : (factor n K B P).natDegree = Z.natDegree := by
    exact natDegree_mul_C (inv_ne_zero hu)
  have hs := h.small
  refine ⟨monic_mul_leadingCoeff_inv hz,by rw [hh];omega,by rw [hh];omega,Z.leadingCoeff,hu,?_⟩
  change N n K P = C Z.leadingCoeff * B * (Z * C Z.leadingCoeff⁻¹)
  rw [show C Z.leadingCoeff * B * (Z * C Z.leadingCoeff⁻¹) =
    B * Z * (C Z.leadingCoeff * C Z.leadingCoeff⁻¹) by ring,← map_mul,mul_inv_cancel₀ hu,map_one,mul_one,he]
lemma State.other (h : State n K B P) (hK : K ≠ 0) : State n K (factor n K B P) P := by
  let b := factor n K B P
  obtain ⟨hb,hp,hs,c,hc,he⟩ := h.complement hK
  refine ⟨hb,by omega,hs,?_,?_,h.symP,by rw [he];exact dvd_mul_left _ _⟩
  · rw [degree_eq_natDegree (h.ne hK),degree_eq_natDegree hb.ne_zero]
    exact_mod_cast hp
  have hn : (N n K P).comp (-X) = N n K P := by
    have hv : ((-1:F[X])^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];simp
    rw [N,sub_comp,mul_comp,sub_comp,pow_comp,X_comp,neg_pow,h.symP,C_comp]
    linear_combination P * (X^n-P) * hv
  rw [he,mul_comp,mul_comp,C_comp,h.symB] at hn
  have hr : ((-1:F[X])^(n+1))^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];simp
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hc) h.monic.ne_zero)
  linear_combination (-1:F[X])^(n+1)*hn - C c * B * b.comp (-X) * hr

lemma State.flip (h : State n K B P) : State n K B ((X^n-P)%B) := by
  let Q := (X^n-P)%B
  have hl : Q.degree < B.degree := EuclideanDomain.mod_lt _ h.monic.ne_zero
  have hd : B ∣ X^n-P-Q := by
    exact ⟨_,(eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod (X^n-P) B)).symm⟩
  refine ⟨h.monic,h.pos,h.small,hl,h.symB,?_,?_⟩
  · obtain ⟨z,hz⟩ := hd
    have hh := congrArg (fun p : F[X] => p.comp (-X)) hz
    rw [sub_comp,sub_comp,pow_comp,X_comp,neg_pow,h.symP,mul_comp,h.symB,pow_succ] at hh
    have he : B ∣ Q.comp (-X) - (-1:F[X])^n * Q := by
      refine ⟨(-1:F[X])^n * (z+z.comp (-X)),?_⟩
      linear_combination (-1:F[X])^n * hz - hh
    apply sub_eq_zero.mp
    by_contra e
    apply not_le.mpr _ (degree_le_of_dvd he e)
    apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt _ _)
    · rw [degree_comp (by simp),degree_neg,degree_X,mul_one]
      exact hl
    · simpa [degree_mul,degree_pow] using hl
  · have he : N n K Q - N n K P = (X^n-P-Q)*(Q-P) := by unfold N;ring
    exact (dvd_sub_left h.divides).mp (he ▸ dvd_mul_of_dvd_left hd _)

end
end LUShift

namespace LUShift
open Polynomial
variable {F : Type} [Field F] {n : ℕ} {K : F} {B P D Q : F[X]}

lemma restore (h : State n K B P) : (X^n-(X^n-P)%B)%B = P := by
  have hd : B ∣ (X^n-(X^n-P)%B) - P := by
    rw [sub_right_comm]
    exact ⟨_,(eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod (X^n-P) B)).symm⟩
  rw [mod_eq_of_dvd_sub hd,(mod_eq_self_iff h.monic.ne_zero).mpr h.low]

lemma State.shifted (h : State n K B P) (hK : K ≠ 0) :
    State n K (shift n K (B,P)).1 (shift n K (B,P)).2 :=
  (h.other hK).flip

lemma State.inject (h : State n K B P) (h' : State n K D Q) (hK : K ≠ 0)
    (he : shift n K (B,P) = shift n K (D,Q)) : (B,P) = (D,Q) := by
  obtain ⟨hb,hq⟩ := Prod.mk.inj he
  change factor n K B P = factor n K D Q at hb
  change (X^n-P)%(factor n K B P) = (X^n-Q)%(factor n K D Q) at hq
  have ee : P = Q := by
    rw [← restore (h.other hK),← restore (h'.other hK),hq,hb]
  subst Q
  obtain ⟨hm,_,_,c,hc,hh⟩ := h.complement hK
  obtain ⟨_,_,_,d,_,hh'⟩ := h'.complement hK
  rw [← hb] at hh'
  have hand := mul_right_cancel₀ hm.ne_zero (hh.symm.trans hh')
  have ec := congrArg leadingCoeff hand
  simp only [leadingCoeff_mul,leadingCoeff_C,h.monic.leadingCoeff,
    h'.monic.leadingCoeff,mul_one] at ec
  subst d
  rw [mul_left_cancel₀ (C_ne_zero.mpr hc) hand]

end LUShift

open Polynomial in
theorem lu_shift_injective {F : Type} [Field F] (n : ℕ) (K : F) (hK : K ≠ 0) :
    Set.InjOn (LUShift.shift n K) {s | LUShift.State n K s.1 s.2} ∧
    Set.MapsTo (LUShift.shift n K) {s | LUShift.State n K s.1 s.2}
      {s | LUShift.State n K s.1 s.2} := by
  constructor
  · rintro ⟨B,P⟩ h ⟨D,Q⟩ h' he
    exact LUShift.State.inject h h' hK he
  · rintro ⟨B,P⟩ h
    exact LUShift.State.shifted h hK
