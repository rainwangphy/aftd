import AFTD.Prelude
import AFTD.Kb.Tcs.LuLogDerivativeTriangle
import AFTD.Kb.Tcs.LuMonicMarkedFactorIdentity
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.C

/-!
# lu_monic_character_triangle

Topic: graphs   Node: 4c43dd706036

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Prescribing both leading coefficient windows over a fixed field. Experiments 63698, 63708, 63812. See lu_many_paired_prime_runs, lu_split_prime_supply, lu_prescribed_root_window.

Over a finite field of size q, suppose a complex function f on monics has f(1)=1, is multiplicative and has modulus q to the negative degree. Assume the sums of f on each degree from r on vanish. Define von f j by summing deg P times f(P^u) over monic irreducible P and positive u with u deg P=j+1. Then twice the sum of real parts of the prefix sums of von f of lengths 0 through N−1 is at most rN.
-/

set_option maxHeartbeats 3000000
namespace LUJet
open Polynomial Finset LUCount LUPoly LUMark Classical
noncomputable section
variable {F : Type} [Field F] [Finite F] {p P D : F[X]} {m : ℕ}

def marks (F : Type) [Field F] [Finite F] (m : ℕ) : Finset (F[X] × ℕ) :=
  ((allP F m) ×ˢ range m).filter (fun v => v.1.natDegree*(v.2+1) = m)

lemma idx (p : F[X]) (a : ℕ) (hp : p.Monic ∧ Irreducible p) :
    (p,a) ∈ marks F m ↔ p.natDegree*(a+1)=m := by
  rw [marks,mem_filter,mem_product,mem_allP,mem_range]
  have z := Nat.mul_le_mul_right (a+1) (show 1≤p.natDegree from hp.2.natDegree_pos)
  rw [one_mul] at z
  simp only [Nat.mul_succ] at *
  exact ⟨And.right,fun h => ⟨⟨⟨hp,by omega⟩,by omega⟩,h⟩⟩

lemma fibre (D : F[X]) (hd : D.Monic) (d : D.natDegree=m) (p : F[X])
    (hp : p.Monic ∧ Irreducible p) :
    ∑ a ∈ range m, (if p^(a+1) ∣ D then p.natDegree else 0) = p.natDegree * multiplicity p D := by
  have b := natDegree_le_of_dvd (pow_multiplicity_dvd p D) hd.ne_zero
  rw [natDegree_pow,d] at b
  have u := Nat.mul_le_mul_left (multiplicity p D) (show 1≤p.natDegree from hp.2.natDegree_pos)
  rw [mul_one] at u
  have sub : (range m).filter (fun a => p^(a+1) ∣ D) = range (multiplicity p D) := by
    ext a
    rw [mem_filter,mem_range,mem_range,(fm hp hd).pow_dvd_iff_le_multiplicity]
    omega
  rw [←sum_filter,sub,sum_const,card_range,smul_eq_mul,mul_comm]

lemma mass (D : F[X]) (hd : D.Monic) (d : D.natDegree=m) :
    ∑ j ∈ range m, ∑ v ∈ marks F (j+1),
      (if v.1^(v.2+1) ∣ D then v.1.natDegree else 0) = m := by
  let S := (allP F m) ×ˢ range m
  let T := S.filter (fun v => v.1.natDegree*(v.2+1) ≤ m)
  let k := fun v : F[X] × ℕ => v.1.natDegree*(v.2+1)-1
  let w := fun v : F[X] × ℕ => if v.1^(v.2+1) ∣ D then v.1.natDegree else 0
  have eq (j) (hj : j∈range m) : marks F (j+1) = T.filter (fun v => k v=j) := by
    rw [mem_range] at hj
    ext ⟨p,a⟩
    by_cases hp : p.Monic ∧ Irreducible p
    · rw [idx _ _ hp]
      simp only [T,S,k,mem_filter,mem_product,mem_range,mem_allP]
      have z := Nat.mul_le_mul_right (a+1) (show 1≤p.natDegree from hp.2.natDegree_pos)
      rw [one_mul] at z
      simp only [Nat.mul_succ] at *
      exact ⟨fun h => ⟨⟨⟨⟨hp,by omega⟩,by omega⟩,by omega⟩,by omega⟩,fun h => by omega⟩
    simp [marks,T,S,mem_allP,hp]
  have ss : ∑ v ∈ T, w v = ∑ v ∈ S, w v := by
    apply sum_subset (filter_subset ..)
    rintro ⟨p,a⟩ hv hn
    have h : ¬ p^(a+1) ∣ D := by
      intro dvd
      have le := natDegree_le_of_dvd dvd hd.ne_zero
      rw [natDegree_pow,d,mul_comm] at le
      exact hn (mem_filter.mpr ⟨hv,le⟩)
    exact if_neg h
  have into (v) (hv : v ∈ T) : k v ∈ range m := by
    rw [mem_range]
    obtain ⟨u,l⟩ := mem_filter.mp hv
    have := mem_range.mp (mem_product.mp u).2
    unfold k
    omega
  change (∑ j ∈ range m, ∑ v ∈ marks F (j+1), w v) = m
  rw [sum_congr rfl (g:=fun j => ∑ v ∈ T.filter (fun v => k v=j), w v)
      (fun j hj => by rw [eq j hj]),sum_fiberwise_of_maps_to into,ss]
  unfold S
  rw [sum_product]
  exact (sum_congr rfl (fun p hp => fibre D hd d p (mem_allP.mp hp).1)).trans
    ((degree_partition hd d.le).trans d)

def mean (f : F[X] → ℂ) (m : ℕ) := ∑ D ∈ mons F m, f D

def von (f : F[X] → ℂ) (j : ℕ) := ∑ v ∈ marks F (j+1), (v.1.natDegree:ℂ)*f (v.1^(v.2+1))

lemma multiples (f : F[X] → ℂ) (mul : ∀ A B : F[X], A.Monic → B.Monic → f (A*B)=f A*f B)
    (hp : P.Monic) (d : P.natDegree≤ m) :
    ∑ D ∈ (mons F m).filter (P ∣ ·), f D = f P*mean f (m-P.natDegree) := by
  rw [mean,mul_sum]
  symm
  apply sum_bij' (fun E _ => P*E) (fun D _ => D/P)
  · intro E h
    obtain ⟨u,e⟩ := mem_mons.mp h
    exact mem_filter.mpr ⟨mem_mons.mpr ⟨hp.mul u,by rw [natDegree_mul hp.ne_zero u.ne_zero,e];omega⟩,
      dvd_mul_right ..⟩
  · intro D h
    obtain ⟨u,v⟩ := mem_filter.mp h
    obtain ⟨hD,e⟩ := mem_mons.mp u
    have eq := EuclideanDomain.mul_div_cancel' hp.ne_zero v
    have mon := hp.of_mul_monic_left (show (P*(D/P)).Monic by rwa [eq])
    have r := natDegree_mul hp.ne_zero mon.ne_zero
    rw [eq,e] at r
    exact mem_mons.mpr ⟨mon,by omega⟩
  · intro E _
    exact mul_div_cancel_left₀ _ hp.ne_zero
  · intro D h
    exact EuclideanDomain.mul_div_cancel' hp.ne_zero (mem_filter.mp h).2
  · intro E h
    exact (mul P E hp (mem_mons.mp h).1).symm

lemma convolution (f : F[X] → ℂ) (mul : ∀ A B : F[X], A.Monic → B.Monic → f (A*B)=f A*f B)
    (m : ℕ) :
    (m:ℂ)*mean f m = ∑ j ∈ range m, von f j * mean f (m-(j+1)) := by
  let w := fun (D : F[X]) (v : F[X] × ℕ) =>
    if v.1^(v.2+1) ∣ D then (v.1.natDegree:ℂ)*f D else 0
  have eq (D) (hd : D ∈ mons F m) : (m:ℂ)*f D =
      ∑ j ∈ range m, ∑ v ∈ marks F (j+1), w D v := by
    have h := congrArg (Nat.cast : ℕ → ℂ) (mass D (mem_mons.mp hd).1 (mem_mons.mp hd).2)
    rw [←h]
    simp only [w,Nat.cast_sum,apply_ite (Nat.cast : ℕ → ℂ),Nat.cast_zero,sum_mul,ite_mul,zero_mul]
  rw [mean,mul_sum,sum_congr rfl eq,sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm,von,sum_mul]
  apply sum_congr rfl
  rintro ⟨p,a⟩ h
  have hp := (mem_allP.mp (mem_product.mp (mem_filter.mp h).1).1).1
  have deg : (p^(a+1)).natDegree=j+1 := by rw [natDegree_pow,mul_comm,(idx _ _ hp).mp h]
  have le : (p^(a+1)).natDegree≤ m := by rw [deg];exact mem_range.mp hj
  simp only [w]
  rw [←sum_filter,←mul_sum,multiples f mul (hp.1.pow _) le,deg,mul_assoc]

end
end LUJet

namespace LUJet
open Polynomial Finset LUCount LUPoly LUMark Classical
noncomputable section
variable {F : Type} [Field F] [Finite F] {m r : ℕ}

def wt (D : F[X]) : ℂ := ((Nat.card F:ℂ)^D.natDegree)⁻¹

lemma wt_sum (j : ℕ) : von (wt (F:=F)) j = 1 := by
  have m (A B : F[X]) (ha : A.Monic) (hb : B.Monic) : wt (A*B) = wt A*wt B := by
    rw [wt,wt,wt,natDegree_mul ha.ne_zero hb.ne_zero,pow_add,mul_inv]
  have a (k : ℕ) : mean (wt (F:=F)) k=1 := by
    unfold mean
    have z : (Nat.card F:ℂ)≠0 := by exact_mod_cast (Nat.card_pos (α:=F)).ne'
    rw [sum_congr rfl (g:=fun _ => ((Nat.card F:ℂ)^k)⁻¹) (fun D h => by rw [wt,(mem_mons.mp h).2]),
      sum_const,nsmul_eq_mul,mons_card,Nat.cast_pow,mul_inv_cancel₀ (pow_ne_zero k z)]
  have u (k : ℕ) : (k:ℂ) = ∑ j ∈ range k, von (wt (F:=F)) j := by
    simpa only [a,mul_one] using convolution wt m k
  have b := u (j+1)
  rw [sum_range_succ,Nat.cast_succ] at b
  linear_combination u j - b

lemma mark_monic {v : F[X] × ℕ} (h : v ∈ marks F m) : (v.1^(v.2+1)).Monic :=
  (mem_allP.mp (mem_product.mp (mem_filter.mp h).1).1).1.1.pow _

lemma control (f : F[X] → ℂ)
    (u : ∀ D : F[X], D.Monic → ‖f D‖=((Nat.card F:ℝ)^D.natDegree)⁻¹)
    (j : ℕ) : ‖von f j‖ ≤ 1 := by
  have w := congrArg Complex.re (wt_sum (F:=F) j)
  rw [von,Complex.re_sum,Complex.one_re] at w
  apply (norm_sum_le _ _).trans
  apply le_of_eq
  refine Eq.trans ?_ w
  apply sum_congr rfl
  intro v h
  rw [norm_mul,Complex.norm_natCast,u _ (mark_monic h)]
  unfold wt
  rw [←Complex.ofReal_re ((v.1.natDegree:ℝ)*((Nat.card F:ℝ)^(v.1^(v.2+1)).natDegree)⁻¹)]
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_inv,Complex.ofReal_pow]

lemma integral (f : F[X] → ℂ)
    (mul : ∀ A B : F[X], A.Monic → B.Monic → f (A*B)=f A*f B)
    (one : f 1=1) (stop : ∀ n, r≤n → mean f n=0) :
    ∃ P : ℂ[X], P.coeff 0≠0 ∧ P.natDegree ≤ r ∧
      (P : PowerSeries ℂ)*PowerSeries.mk (von f) = (derivative P : PowerSeries ℂ) := by
  let P : ℂ[X] := ∑ i ∈ range r, monomial i (mean f i)
  have c (n) : P.coeff n=mean f n := by
    unfold P
    rw [finsetSum_coeff]
    simp only [coeff_monomial, sum_ite_eq',mem_range]
    split
    · rfl
    · exact (stop n (by omega)).symm
  have m0 : mons F 0={1} := by
    ext D
    rw [mem_singleton,mem_mons]
    exact ⟨fun h => h.1.natDegree_eq_zero.mp h.2,by rintro rfl;exact ⟨monic_one,natDegree_one⟩⟩
  have nz : P.coeff 0≠0 := by rw [c,mean,m0,sum_singleton,one]; exact one_ne_zero
  refine ⟨P,nz,?_,?_⟩
  · by_contra! b
    have z := stop P.natDegree b.le
    rw [←c] at z
    exact leadingCoeff_ne_zero.mpr (show P≠0 by intro h;rw [h,coeff_zero] at nz;contradiction) z
  apply PowerSeries.ext
  intro n
  rw [mul_comm,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.coeff_coe,coeff_derivative,c,mul_comm,←Nat.cast_succ,convolution f mul]
  apply sum_congr rfl
  intro j hj
  simp only [PowerSeries.coeff_mk,Polynomial.coeff_coe,c,show n+1-(j+1)=n-j by omega]

end
end LUJet

open Polynomial Finset LUJet in
theorem lu_monic_character_triangle {F : Type} [Field F] [Finite F]
    (f : F[X] → ℂ) (one : f 1=1)
    (mul : ∀ A B : F[X], A.Monic → B.Monic → f (A*B)=f A*f B)
    (u : ∀ D : F[X], D.Monic → ‖f D‖=((Nat.card F:ℝ)^D.natDegree)⁻¹)
    (r : ℕ) (stop : ∀ n, r≤n → mean f n=0) (N : ℕ) :
    2 * (∑ i ∈ range N, ∑ j ∈ range i, (von f j).re) ≤ (r:ℝ)*N := by
  obtain ⟨P,nz,d,g⟩ := integral f mul one stop
  have h := lu_log_derivative_triangle nz _ g (by
    intro j;rw [PowerSeries.coeff_mk];exact control f u j) N
  simp only [PowerSeries.coeff_mk] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr d) (by positivity))
