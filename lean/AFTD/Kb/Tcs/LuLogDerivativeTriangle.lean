import AFTD.Prelude
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# lu_log_derivative_triangle

Topic: graphs   Node: f582f9420034

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Prescribing both leading coefficient windows over a fixed field. Experiments 63698, 63708, 63812. See lu_many_paired_prime_runs, lu_split_prime_supply, lu_prescribed_root_window.

For a complex polynomial P with nonzero constant coefficient, suppose a formal series G satisfies PG=P′ and all coefficients of G have modulus at most one. Twice the sum of the real parts of the prefix sums of lengths 0 through N−1 of the coefficients of G is at most N times the degree of P.
-/

set_option maxHeartbeats 2000000
namespace LUJet
open Polynomial Finset
noncomputable section

lemma geom (v : ℂ) (hv : v≠0) :
    ((X-C v : ℂ[X]) : PowerSeries ℂ) * PowerSeries.mk (fun n => (v⁻¹)^(n+1)) = -1 := by
  rw [Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_C,sub_mul]
  apply PowerSeries.ext
  intro n
  rw [map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk,map_neg,PowerSeries.coeff_one]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul,hv]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk,pow_succ _ (n+1),
      mul_comm (_^(n+1)),←mul_assoc,mul_inv_cancel₀ hv,one_mul,sub_self,if_neg (by omega),neg_zero]

lemma powers (r : ℕ) (P : ℂ[X]) (h0 : P.coeff 0≠0) (hr : P.natDegree=r)
    (G : PowerSeries ℂ) (h : (P : PowerSeries ℂ)*G=(derivative P : PowerSeries ℂ)) :
    ∃ z : Fin r → ℂ, ∀ n, PowerSeries.coeff n G = -∑ i, z i^(n+1) := by
  have nz : P≠0 := by intro e;rw [e,coeff_zero] at h0;contradiction
  induction r generalizing P G with
  | zero =>
    have e := eq_C_of_natDegree_eq_zero hr
    have z : derivative P=0 := by rw [e,derivative_C]
    rw [z,Polynomial.coe_zero] at h
    have ge := (mul_eq_zero.mp h).resolve_left (mt Polynomial.coe_eq_zero_iff.mp nz)
    exact ⟨Fin.elim0,fun n => by simp [ge]⟩
  | succ r ih =>
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_root P (by rw [degree_eq_natDegree nz,hr]; exact_mod_cast Nat.succ_ne_zero r)
    have v0 : v≠0 := by intro e;rw [e,IsRoot.def,←coeff_zero_eq_eval_zero] at hv;contradiction
    obtain ⟨B,hb⟩ := dvd_iff_isRoot.mpr hv
    let D := (X-C v : ℂ[X])
    change P=D*B at hb
    have nzs := mul_ne_zero_iff.mp (show D*B≠0 by rwa [←hb])
    have bd : B.natDegree=r := by
      rw [hb,natDegree_mul nzs.1 nzs.2,show D.natDegree=1 from natDegree_X_sub_C _] at hr
      omega
    have b0 : B.coeff 0≠0 := by
      rw [hb,mul_coeff_zero] at h0
      exact right_ne_zero_of_mul h0
    let T := PowerSeries.mk (fun n => (v⁻¹)^(n+1))
    have dg : derivative D=1 := by simp [D]
    have u : (D : PowerSeries ℂ)*T = -1 := geom v v0
    rw [hb,derivative_mul,dg,one_mul,Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_mul] at h
    have g : (B : PowerSeries ℂ)*(G+T)=(derivative B : PowerSeries ℂ) := by
      apply mul_left_cancel₀ (mt Polynomial.coe_eq_zero_iff.mp nzs.1)
      linear_combination h + (B:PowerSeries ℂ)*u
    obtain ⟨z,eg⟩ := ih B b0 bd (G+T) g nzs.2
    refine ⟨Fin.cons v⁻¹ z,?_⟩
    intro n
    have h' := eg n
    rw [map_add,show PowerSeries.coeff n T = (v⁻¹)^(n+1) from PowerSeries.coeff_mk ..] at h'
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    linear_combination h'

lemma isolate {ι : Type} (z : ι → ℂ) (S : Finset ι) (a : ℂ)
    (mem : ∃ i ∈ S, z i=a) (w : ℂ → ℂ) (hw : w a ≠ 0)
    (C : ℝ) (bd : ∀ n : ℕ, ‖∑ i ∈ S, w (z i) * z i ^ n‖ ≤ C) : ‖a‖ ≤ 1 := by
  classical
  induction S using Finset.strongInductionOn generalizing w C with
  | _ S ih =>
    by_cases same : ∀ i ∈ S, z i=a
    · by_contra h
      have sz : 0 < S.card := card_pos.mpr (by obtain ⟨i,m,_⟩ := mem; exact ⟨i,m⟩)
      have c : 0 < ‖(S.card:ℂ)*w a‖ := norm_pos_iff.mpr (mul_ne_zero (by exact_mod_cast sz.ne') hw)
      obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C / ‖(S.card:ℂ)*w a‖) (lt_of_not_ge h)
      have b := bd n
      rw [sum_congr rfl (g:=fun _ => w a*a^n) (fun i hi => by rw [same i hi]),
        sum_const,nsmul_eq_mul,←mul_assoc,norm_mul,norm_pow] at b
      exact (not_lt_of_ge b) ((div_lt_iff₀' c).mp hn)
    push Not at same
    obtain ⟨i,hi,ne⟩ := same
    have mem' : ∃ j ∈ S.erase i, z j=a := by
      obtain ⟨j,m,e⟩ := mem
      exact ⟨j,mem_erase.mpr ⟨by intro f; rw [f] at e; contradiction,m⟩,e⟩
    refine ih (S.erase i) (erase_ssubset hi) mem' (fun x => w x*(x-z i))
      (mul_ne_zero hw (sub_ne_zero.mpr (Ne.symm ne))) (C+‖z i‖*C) ?_
    intro n
    have eq : ∑ j ∈ S.erase i, w (z j)*(z j-z i)*z j^n =
        ∑ j ∈ S, w (z j)*z j^(n+1) - z i * ∑ j ∈ S, w (z j)*z j^n := by
      have s := sum_erase_add S (fun j => w (z j)*(z j-z i)*z j^n) hi
      simp only [sub_self,mul_zero,zero_mul,add_zero] at s
      rw [s,mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rw [eq]
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    exact add_le_add (bd _) (mul_le_mul_of_nonneg_left (bd n) (norm_nonneg _))

end
end LUJet

namespace LUJet
open Polynomial Finset
noncomputable section

lemma disc {z : ℂ} (hz : ‖z‖ ≤ 1) (N : ℕ) :
    ‖∑ i ∈ range N, z^i‖^2 ≤ (N:ℝ) + 2 * ∑ i ∈ range N, ∑ j ∈ range i, (z^(j+1)).re := by
  induction N with
  | zero => simp
  | succ n ih =>
    let A := ∑ i ∈ range n, z^i
    have eq : ∑ i ∈ range (n+1), z^i = 1+z*A := by
      rw [sum_range_succ',pow_zero,add_comm]
      unfold A
      rw [mul_sum]
      simp only [pow_succ']
    have u : ‖1+z*A‖^2 = 1+‖z*A‖^2+2*(z*A).re := by
      rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_add]
      simp
    have e : (z*A).re = ∑ j ∈ range n, (z^(j+1)).re := by
      unfold A
      rw [mul_sum,Complex.re_sum]
      simp only [pow_succ']
    rw [eq,u,e,sum_range_succ,Nat.cast_succ]
    have ne : ‖z*A‖^2 ≤ ‖A‖^2 := by
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hz) _
    change ‖A‖^2 ≤ _ at ih
    linarith

end
end LUJet

open Polynomial Finset LUJet in
theorem lu_log_derivative_triangle {P : ℂ[X]} (h0 : P.coeff 0≠0)
    (G : PowerSeries ℂ) (h : (P : PowerSeries ℂ)*G=(derivative P : PowerSeries ℂ))
    (bd : ∀ n, ‖PowerSeries.coeff n G‖ ≤ 1) (N : ℕ) :
    2 * (∑ i ∈ range N, ∑ j ∈ range i, (PowerSeries.coeff j G).re) ≤ (P.natDegree:ℝ)*N := by
  obtain ⟨z,e⟩ := powers _ P h0 rfl G h
  have hnorm (i : Fin P.natDegree) : ‖z i‖ ≤ 1 := by
    by_cases u : z i=0
    · simp [u]
    apply isolate z univ (z i) ⟨i,mem_univ _,rfl⟩ id u 1
    intro n
    have b := bd n
    rw [e,norm_neg] at b
    simpa only [id_eq,pow_succ'] using b
  have bound (k : Fin P.natDegree) :
      2 * (∑ i ∈ range N, ∑ j ∈ range i, -((z k)^(j+1)).re) ≤ (N:ℝ) := by
    simp only [sum_neg_distrib]
    linarith only [disc (hnorm k) N,sq_nonneg ‖∑ i ∈ range N, (z k)^i‖]
  have u := sum_le_sum (s:=univ) (fun k _ => bound k)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,←mul_sum] at u
  apply le_trans _ u
  apply le_of_eq
  congr 1
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm (s:=univ)]
  simp only [e,Complex.neg_re,Complex.re_sum,sum_neg_distrib]
