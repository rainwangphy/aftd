import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.G

/-!
# lu_monic_marked_factor_identity

Topic: graphs   Node: ba4ab4e7e581

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. Prime factor counts for the pooled prefix comparison, following lu_layer_growth and the polynomial sieve in lu_edge_divisor_mean.

For an arbitrary real weight G on polynomials over a finite field, m times the degree-m monic mass equals the sum over monic irreducibles p of degree j from 1 through m and monic E of degree m−j of j times (1 plus the multiplicity of p in E) times G(Ep).
-/

namespace LUMark
open Polynomial LUCount LUPoly Finset Classical
variable {F : Type} [Field F] [Finite F] {p E D : F[X]} {n j r m : ℕ} {K : F}
noncomputable section

def monicMass (G : F[X] → ℝ) (m : ℕ) := ∑ D ∈ mons F m, G D

def primeMass (G : F[X] → ℝ) (p : F[X]) (m : ℕ) :=
  ∑ D ∈ mons F m, (multiplicity p D : ℝ) * G D

lemma degree_partition (hd : D.Monic) (hm : D.natDegree ≤ m) :
    ∑ p ∈ allP F m, p.natDegree * multiplicity p D = D.natDegree := by
  induction D using WellFounded.induction (measure (natDegree (R:=F))).wf with
  | h D ih =>
  by_cases hx : IsUnit D
  · rw [hd.eq_one_of_isUnit hx,natDegree_one]
    apply sum_eq_zero
    intro p hp
    have he : multiplicity p 1=0 := multiplicity_eq_zero.mpr
      (fun h => (mem_allP.mp hp).1.2.not_isUnit (isUnit_of_dvd_one h))
    rw [he,mul_zero]
  obtain ⟨q,hq,hi,B,hb⟩ := exists_monic_irreducible_factor D hx
  have hB := hq.of_mul_monic_left (show (q*B).Monic by rwa [←hb])
  have he : D.natDegree=q.natDegree+B.natDegree := by
    rw [hb,natDegree_mul hq.ne_zero hB.ne_zero]
  have hpos := hi.natDegree_pos
  have ht : q ∈ allP F m := mem_allP.mpr ⟨⟨hq,hi⟩,by omega⟩
  have recB := ih B (show B.natDegree < D.natDegree by omega) hB (by omega)
  have hmul (p) (hp : p ∈ allP F m) :
      p.natDegree * multiplicity p D =
        (if p=q then q.natDegree else 0) + p.natDegree * multiplicity p B := by
    have h := (mem_allP.mp hp).1
    rw [hb,multiplicity_mul h.2.prime (fm h (hq.mul hB)),Nat.mul_add]
    split
    next a => simp [a]
    next a => rw [multiplicity_eq_zero.mpr (sep h ⟨hq,hi⟩ a),mul_zero]
  rw [sum_congr rfl hmul,sum_add_distrib,recB,he]
  simp [ht]

lemma mark_step (G : F[X] → ℝ) (hp : p.Monic ∧ Irreducible p) (r : ℕ) :
    primeMass G p (p.natDegree+r) =
    ∑ E ∈ mons F r, ((multiplicity p E:ℝ)+1) * G (E*p) := by
  have he (E : F[X]) (h : E.Monic) : (E*p).natDegree = p.natDegree+E.natDegree := by
    rw [natDegree_mul h.ne_zero hp.1.ne_zero,add_comm]
  have filt : primeMass G p (p.natDegree+r) =
      ∑ D ∈ (mons F (p.natDegree+r)).filter (p ∣ ·), (multiplicity p D:ℝ)*G D := by
    symm
    apply sum_subset (filter_subset ..)
    intro D hD h
    rw [multiplicity_eq_zero.mpr (by simpa [hD] using h),Nat.cast_zero,zero_mul]
  rw [filt]
  symm
  apply sum_bij' (fun E _ => E*p) (fun D _ => D/p)
  · intro E hE
    obtain ⟨h,e⟩ := mem_mons.mp hE
    exact mem_filter.mpr ⟨mem_mons.mpr ⟨h.mul hp.1,by rw [he E h,e]⟩,dvd_mul_left _ _⟩
  · intro D hD
    obtain ⟨hm,hv⟩ := mem_filter.mp hD
    obtain ⟨h,e⟩ := mem_mons.mp hm
    have eq : D/p*p=D := by rw [mul_comm];exact EuclideanDomain.mul_div_cancel' hp.1.ne_zero hv
    have hb : (D/p).Monic := hp.1.of_mul_monic_right (by rwa [eq])
    have a := he _ hb
    rw [eq,e] at a
    exact mem_mons.mpr ⟨hb,by omega⟩
  · intro E _
    exact mul_div_cancel_right₀ _ hp.1.ne_zero
  · intro D hd
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' hp.1.ne_zero (mem_filter.mp hd).2
  · intro E he
    rw [multiplicity_mul hp.2.prime (fm hp ((mem_mons.mp he).1.mul hp.1)),
      multiplicity_self,Nat.cast_add,Nat.cast_one]

lemma degree_mass (G : F[X] → ℝ) (m : ℕ) :
    (m:ℝ) * monicMass G m = ∑ j ∈ Icc 1 m, (j:ℝ) * ∑ p ∈ primes F j, primeMass G p m := by
  have h (D) (hd : D ∈ mons F m) :
      (m:ℝ) * G D = ∑ p ∈ allP F m, (p.natDegree:ℝ)*((multiplicity p D:ℝ)*G D) := by
    obtain ⟨hm,he⟩ := mem_mons.mp hd
    have e := congrArg (Nat.cast : ℕ → ℝ) ((degree_partition hm he.le).trans he)
    rw [Nat.cast_sum] at e
    rw [←e,sum_mul]
    simp only [Nat.cast_mul,mul_assoc]
  have ht (p : F[X]) (hp : p ∈ allP F m) : p.natDegree ∈ Icc 1 m :=
    mem_Icc.mpr ⟨(mem_allP.mp hp).1.2.natDegree_pos,(mem_allP.mp hp).2⟩
  rw [monicMass,mul_sum,sum_congr rfl h,sum_comm,
    ←sum_fiberwise_of_maps_to (g:=natDegree) ht]
  apply sum_congr rfl
  intro j hj
  have eq : (allP F m).filter (fun p => p.natDegree=j)=primes F j := by
    ext p
    rw [mem_filter,mem_allP,mem_primes]
    exact ⟨fun t => ⟨t.1.1.1,t.1.1.2,t.2⟩,
      fun t => ⟨⟨⟨t.1,t.2.1⟩,t.2.2.trans_le (mem_Icc.mp hj).2⟩,t.2.2⟩⟩
  rw [eq,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [(mem_primes.mp hp).2.2,primeMass,mul_sum]
end
end LUMark

open Polynomial Finset LUCount LUPoly LUMark in
theorem lu_monic_marked_factor_identity {F : Type} [Field F] [Finite F]
    (G : F[X] → ℝ) (m : ℕ) :
    (m:ℝ) * (∑ D ∈ mons F m, G D) =
      ∑ j ∈ Icc 1 m, (j:ℝ) * ∑ p ∈ primes F j,
        ∑ E ∈ mons F (m-j), ((multiplicity p E:ℝ)+1) * G (E*p) := by
  rw [←monicMass,degree_mass]
  refine sum_congr rfl fun j hj => congrArg ((j:ℝ) * ·) (sum_congr rfl fun p hp => ?_)
  obtain ⟨h,i,d⟩ := mem_primes.mp hp
  have hm : p.natDegree+(m-j)=m := by have := mem_Icc.mp hj;omega
  have eq := mark_step G ⟨h,i⟩ (m-j)
  rwa [hm] at eq
