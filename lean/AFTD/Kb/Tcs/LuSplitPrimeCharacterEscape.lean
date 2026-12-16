import AFTD.Prelude
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuSplitPrimeTwoFifths
import AFTD.Kb.Tcs.LuWeightedPrefixGrowth
import AFTD.Kb.Tcs.LuMonicCharacterTriangle
import AFTD.Kb.Tcs.LuLogDerivativeTriangle
import AFTD.Kb.Tcs.LuMonicMarkedFactorIdentity
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.G

/-!
# lu_split_prime_character_escape

Topic: graphs   Node: 799a01905950

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Prescribing both leading coefficient windows over a fixed field. Experiments 63698, 63708, 63812. See lu_many_paired_prime_runs, lu_split_prime_supply, lu_prescribed_root_window.

Over a finite field F with 2 and K nonzero, take 2≤a and 100(a+r)≤N≤n with q^⌊a/2⌋≥100n, q the field order. Suppose χ has modulus one and is multiplicative on monic polynomials, with χ(1)=1, and both χ and its square have sum zero on all monics of each degree at least r. Some monic irreducible D of degree j with a≤j<N has two distinct solutions of H(n,K) modulo D and χ(D)≠1. This rules out containment in a proper subgroup for split primes with a specified normalization of the leading coefficients.
-/

set_option maxHeartbeats 2800000
namespace LUJet
open Polynomial Finset LUCover LUPoly LUCount Classical
noncomputable section

variable {F : Type} [Field F] [Finite F] {n j a N r : ℕ} {K : F} {χ : F[X] → ℂ}
def phase (χ : F[X] → ℂ) (P : F[X]) : ℂ := χ P * wt P
def mwt (v : F[X] × ℕ) : ℝ := (v.1.natDegree:ℝ)*((Nat.card F:ℝ)^(v.1^(v.2+1)).natDegree)⁻¹
def energy (χ : F[X] → ℂ) (j : ℕ) : ℝ :=
  2*(von (phase χ) j).re + (von (phase (fun P => χ P^2)) j).re

lemma unit_energy (z : ℂ) (u : ‖z‖=1) : -(3:ℝ)/2 ≤ 2*z.re+(z^2).re := by
  have h : z.re*z.re+z.im*z.im=1 := by
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,u,one_pow]
  rw [pow_two,Complex.mul_re]
  nlinarith [sq_nonneg (2*z.re+1)]

lemma mwt_sum (j : ℕ) : ∑ v ∈ marks F (j+1), mwt v=1 := by
  have h := congrArg Complex.re (wt_sum (F:=F) j)
  rw [von,Complex.re_sum,Complex.one_re] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro v _
  rw [←Complex.ofReal_re (mwt v)]
  simp only [mwt,wt,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_inv,Complex.ofReal_pow]

lemma transform (χ : F[X] → ℂ) (j : ℕ) :
    (von (phase χ) j).re =
      ∑ v ∈ marks F (j+1), mwt v*(χ (v.1^(v.2+1))).re := by
  rw [von,Complex.re_sum]
  apply sum_congr rfl
  intro v _
  rw [←Complex.re_ofReal_mul]
  simp only [phase,wt,mwt,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast]
  congr 1
  ring

lemma excess (unit : ∀ D : F[X], D.Monic → ‖χ D‖=1)
    (S : Finset (F[X] × ℕ)) (sub : S ⊆ marks F (j+1))
    (locked : ∀ v ∈ S, χ (v.1^(v.2+1))=1) :
    9/2 * (∑ v ∈ S, mwt v) ≤ energy χ j + 3/2 := by
  let w := fun v : F[X] × ℕ => χ (v.1^(v.2+1))
  let loss := fun v : F[X] × ℕ => 2*(mwt v*(w v).re) + mwt v*(w v^2).re + 3/2*mwt v
  calc
    _ = ∑ v ∈ S, loss v := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      simp only [loss,w,locked v hv,one_pow,Complex.one_re]
      ring
    _ ≤ ∑ v ∈ marks F (j+1), loss v := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro v hv _
      have u := unit_energy (w v) (unit _ (mark_monic hv))
      have pos : 0 ≤ mwt v := by unfold mwt;positivity
      unfold loss
      linarith only [mul_le_mul_of_nonneg_left u pos]
    _ = _ := by
      unfold loss energy
      rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,mwt_sum,transform,transform]
      unfold w
      ring

lemma rich (unit : ∀ D : F[X], D.Monic → ‖χ D‖=1)
    (many : 2*Nat.card F^(j+1) ≤ 5*(j+1)*(splitPrimes n K (j+1)).card)
    (locked : ∀ P ∈ splitPrimes n K (j+1), χ P=1) : 3/10 ≤ energy χ j := by
  let T := splitPrimes n K (j+1)
  let S := T.image (fun p => ((p,0) : F[X] × ℕ))
  have p (P) (hp : P ∈ T) := mem_primes.mp (mem_filter.mp hp).1
  have sub : S ⊆ marks F (j+1) := by
    intro v hv
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hv
    rw [idx _ _ ⟨(p _ hp).1,(p _ hp).2.1⟩,zero_add,mul_one,(p _ hp).2.2]
  have fixes (v) (hv : v ∈ S) : χ (v.1^(v.2+1))=1 := by
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hv
    simpa using locked P hp
  have t : ∑ v ∈ S, mwt v= (T.card:ℝ)*(j+1)/((Nat.card F:ℝ)^(j+1)) := by
    unfold S
    rw [sum_image (by intro P _ Q _ h;exact congrArg Prod.fst h),
      sum_congr rfl (g:=fun _ => ((j:ℝ)+1)*((Nat.card F:ℝ)^(j+1))⁻¹)
        (fun P hp => by simp [mwt,(p P hp).2.2]),sum_const,nsmul_eq_mul]
    ring
  have r := excess unit S sub fixes
  rw [t] at r
  have mx : 2*(Nat.card F:ℝ)^(j+1) ≤ 5*((j:ℝ)+1)*(T.card:ℝ) := by exact_mod_cast many
  have pos : 0<(Nat.card F:ℝ)^(j+1) := pow_pos (LUPoly.card_posR F) _
  have l : (2:ℝ)/5 ≤ (T.card:ℝ)*(j+1)/((Nat.card F:ℝ)^(j+1)) :=
    (le_div_iff₀ pos).mpr (by linarith)
  linarith

lemma scalar (one : χ 1=1) (mul : ∀ A B : F[X], A.Monic → B.Monic → χ (A*B)=χ A*χ B)
    (unit : ∀ D : F[X], D.Monic → ‖χ D‖=1)
    (zero : ∀ j, r≤j → (∑ D ∈ mons F j, χ D)=0) (N : ℕ) :
    2*(∑ i ∈ range N, ∑ j ∈ range i, (von (phase χ) j).re) ≤ (r:ℝ)*N := by
  apply lu_monic_character_triangle _ _ _ _ r _ N
  · simp [phase,wt,one]
  · intro A B ha hb
    simp only [phase,wt,mul A B ha hb,natDegree_mul ha.ne_zero hb.ne_zero,pow_add,mul_inv]
    ring
  · intro D hd
    simp [phase,wt,norm_mul,unit _ hd]
  · intro j hj
    unfold mean
    rw [sum_congr rfl (g:=fun D => χ D*((Nat.card F:ℂ)^j)⁻¹)
        (fun D h => by rw [phase,wt,(mem_mons.mp h).2]),←sum_mul,zero j hj,zero_mul]

end
end LUJet

open Polynomial LUCover LUPoly Finset in
theorem lu_split_prime_character_escape {F : Type} [Field F] [Finite F] {K : F}
    (h2 : (2:F)≠0) (hk : K≠0) {a r N n : ℕ}
    (ha : 2≤a) (hl : 100*(a+r)≤N) (hn : N≤n) (field : 100*n≤Nat.card F^(a/2))
    (χ : F[X] → ℂ) (one : χ 1=1)
    (mul : ∀ A B : F[X], A.Monic → B.Monic → χ (A*B)=χ A*χ B)
    (unit : ∀ D : F[X], D.Monic → ‖χ D‖=1)
    (zero : ∀ j, r≤j → (∑ D ∈ mons F j, χ D)=0 ∧ (∑ D ∈ mons F j, χ D^2)=0) :
    ∃ j ∈ Ico a N, ∃ D ∈ splitPrimes n K j, χ D≠1 := by
  by_contra! bad
  have p := LUJet.scalar one mul unit (r:=r) (fun j hj => (zero j hj).1) N
  have q := LUJet.scalar (χ:=fun D => χ D^2) (by simp [one])
    (fun A B ha hb => by rw [mul A B ha hb,mul_pow]) (fun D hd => by rw [norm_pow,unit D hd,one_pow])
    (r:=r) (fun j hj => (zero j hj).2) N
  have u : ∀ j, -3 ≤ LUJet.energy χ j := by
    intro j
    have t := LUJet.excess (j:=j) unit ∅ (empty_subset _) (by simp)
    rw [sum_empty] at t
    linarith
  have v : ∀ j, a≤j+1 → j+1<N → (3:ℝ)/10 ≤ LUJet.energy χ j := by
    intro j low high
    have f : 100*n ≤ Nat.card F^((j+1)/2) := field.trans (Nat.pow_le_pow_right Nat.card_pos (by omega))
    exact LUJet.rich unit (lu_split_prime_two_fifths h2 hk (ha.trans low) (by omega) f)
      (fun P hp => bad _ (mem_Ico.mpr ⟨low,high⟩) P hp)
  have w := lu_weighted_prefix_growth ha hl (LUJet.energy χ) u v
  simp only [LUJet.energy,sum_add_distrib,←mul_sum] at w
  linarith only [p,q,w]
