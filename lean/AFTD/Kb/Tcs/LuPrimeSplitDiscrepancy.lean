import AFTD.Prelude
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuMediumSplitConcentration
import AFTD.Kb.Tcs.LuRoughRootWindowVariance
import AFTD.Kb.Tcs.LuCollisionCover
import AFTD.Kb.Tcs.LuSeparatedTailCollision
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.G

/-!
# lu_prime_split_discrepancy

Topic: graphs   Node: c9a9f2dbdd09

Provenance: helper lemma. Helper for the OP-3475 campaign, arXiv:2612.15984, Conjecture 1. Transfer of the rough multiplier estimate to successful split tests on average over any one marked large prime.

Let q≥5 be the size of the field with 2,n,K nonzero in it. Let P,R be coprime monics with d=deg P≥r, j≥1, 2d≤j and every prime of P of degree ≥r and norm ≥4d. For every monic prime Q of degree j let A(Q) be nonzero of degree e+2(deg R+j+d)−1. Write ρ for the reduced root count for H(n,K), N(Q) for the number of those roots Y modulo PRQ passing the first r splits at A(Q), X^eY(X²). If ε≥0 and 32 q^(2r) (q−1)^r ≤ ε² ρ(P), then j times the sum of |q^r N(Q)−(q−1)^r ρ(PRQ)| over Q is at most ε q^j ρ(PR).
-/

namespace LUTransfer
open Polynomial LUCount LUPoly Finset Classical LUMark LUCover LUGap
noncomputable section

variable {I G : Type}

lemma cauchy (T : Finset I) (f : I → ℝ) :
    (∑ v ∈ T, f v)^2 ≤ (T.card:ℝ)*(∑ v ∈ T, (f v)^2) := by
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one]
    using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) f

lemma in_bins [Fintype G] (W : Finset I) (f : I → G) (T : Finset G) :
    ((Fintype.card G:ℝ) * ((W.filter fun i => f i ∈ T).card:ℝ) - (T.card:ℝ)*W.card)^2 ≤
    (T.card:ℝ)*LUWindow.variance W f := by
  let h := fun v => (Fintype.card G:ℝ)*((W.filter fun i => f i=v).card:ℝ) - W.card
  have eq : ∑ v ∈ T, ((W.filter fun i => f i=v).card:ℝ) = (W.filter fun i => f i ∈ T).card := by
    have s (v : G) (hv : v ∈ T) :
        (W.filter fun i => f i=v) = (W.filter fun i => f i ∈ T).filter fun i => f i=v := by
      ext i
      simp only [mem_filter]
      exact ⟨fun u => ⟨⟨u.1,u.2.symm ▸ hv⟩,u.2⟩,fun u => ⟨u.1.1,u.2⟩⟩
    rw [sum_congr rfl (fun v hv => congrArg (fun A : Finset I => (A.card:ℝ)) (s v hv))]
    have map : ∀ i ∈ W.filter (fun i => f i ∈ T), f i ∈ T := fun _ hi => (mem_filter.mp hi).2
    simpa using sum_fiberwise_of_maps_to map (fun _ => (1:ℝ))
  have iden : ∑ v ∈ T, h v =
      (Fintype.card G:ℝ) * ((W.filter fun i => f i ∈ T).card:ℝ) - (T.card:ℝ)*W.card := by
    unfold h
    rw [sum_sub_distrib,←mul_sum,eq,sum_const,nsmul_eq_mul]
  rw [←iden]
  apply (cauchy T h).trans
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity)

variable {F : Type} [Field F] [Fintype F] {n d j r e : ℕ} {K : F} {P R Q M U : F[X]}

def passing (n : ℕ) (K : F) (A D : F[X]) (e r : ℕ) : ℝ :=
  ((solutions n K D).filter fun Y => splitTest A (subst2 e Y) r).card

lemma sum_local (hp : P ≠ 0) (hm : M ≠ 0) (T : Finset (Fin r → F)) (n d : ℕ) (K : F) :
    ∑ V ∈ solutions n K M, (((LUWindow.localRoots n K P M V).filter fun Y =>
      headVec d r Y ∈ T).card:ℝ) =
      ((solutions n K (P*M)).filter fun Y => headVec d r Y ∈ T).card := by
  let S := (solutions n K (P*M)).filter fun Y => headVec d r Y ∈ T
  have h (Y : F[X]) (hy : Y ∈ S) : Y%M ∈ solutions n K M := by
    have dv := (mem_sol (mul_ne_zero hp hm)).mp (mem_filter.mp hy).1
    exact (mem_sol hm).mpr ⟨degree_mod_lt _ hm,H_dvd ((dvd_mul_left _ _).trans dv.2)
      (dvd_sub_comm.mp (LUPoly.rem Y M))⟩
  have eq (V : F[X]) (hv : V ∈ solutions n K M) :
      ((LUWindow.localRoots n K P M V).filter fun Y => headVec d r Y ∈ T) =
      S.filter (fun Y => Y%M=V) := by
    have c := (mem_sol hm).mp hv
    ext Y
    simp only [LUWindow.localRoots,S,mem_filter]
    constructor
    · exact fun u => ⟨⟨u.1.1,u.2⟩,eq_rem hm c.1 (dvd_sub_comm.mp u.1.2)⟩
    · intro u
      have v := LUPoly.rem Y M
      rw [u.2] at v
      exact ⟨⟨u.1.1,v⟩,u.1.2⟩
  rw [sum_congr rfl (fun v hv => congrArg (fun A : Finset F[X] => (A.card:ℝ)) (eq v hv))]
  simpa [S] using sum_fiberwise_of_maps_to (g:=fun Y => Y%M) h (fun _ => (1:ℝ))

end
end LUTransfer

namespace LUTransfer
open Polynomial LUCount LUPoly Finset Classical LUMark LUCover LUGap
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n d j r e : ℕ} {K : F} {P R Q M U : F[X]}

def cost (n r : ℕ) (K : F) (P U : F[X]) :=
  LUWindow.variance (solutions n K P) (fun A => LUCover.hash P r A U)

lemma reduced (hp : P.Monic) (hm : M.Monic) (hc : IsCoprime P M)
    (hu : P ∣ M*U-1) {A : F[X]} (a0 : A ≠ 0)
    (ha : A.natDegree+1=e+2*(M.natDegree+P.natDegree)) (hr : r ≤ P.natDegree) (n : ℕ) (K : F) :
    ((Nat.card F:ℝ)^r * passing n K A (P*M) e r -
      (((Nat.card F-1:ℕ):ℝ)^r) * rho n K (P*M))^2 ≤
      rho n K M ^ 2 * (((Nat.card F-1:ℕ):ℝ)^r) * cost n r K P U := by
  obtain ⟨T,ht,test⟩ := lu_exact_split_windows a0 ha
    (hr.trans (Nat.le_add_left P.natDegree M.natDegree))
  let d := M.natDegree+P.natDegree
  let vec := headVec (F:=F) d r
  let C := fun V => (((LUWindow.localRoots n K P M V).filter fun Y => vec Y ∈ T).card:ℝ)
  have count : passing n K A (P*M) e r = ∑ V ∈ solutions n K M, C V := by
    unfold C vec passing
    rw [sum_local hp.ne_zero hm.ne_zero]
    congr 2
    apply filter_congr
    intro Y h
    have l := ((mem_sol (hp.mul hm).ne_zero).mp h).1
    rw [degree_eq_natDegree (hp.mul hm).ne_zero,natDegree_mul hp.ne_zero hm.ne_zero,add_comm] at l
    exact test Y l
  let D := fun V => (Nat.card F:ℝ)^r*C V - (T.card:ℝ)*rho n K P
  have v (V : F[X]) (hV : V ∈ solutions n K M) :
      (D V)^2 ≤ (T.card:ℝ)*cost n r K P U := by
    have h := ((mem_sol hm.ne_zero).mp hV).2
    have w := LUWindow.reduce hp.ne_zero hm.ne_zero hc h hu r
    obtain ⟨inj,onto⟩ := LUWindow.components hp.ne_zero hm.ne_zero hc h
    have sz : (LUWindow.localRoots n K P M V).card=(solutions n K P).card :=
      (card_image_of_injOn inj).symm.trans (congrArg card onto)
    have z := in_bins (LUWindow.localRoots n K P M V) vec T
    rw [sz,Fintype.card_fun,Fintype.card_fin,←Nat.card_eq_fintype_card,Nat.cast_pow] at z
    apply le_trans _ (z.trans (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)))
    refine le_of_eq ?_
    unfold D C rho
    congr 5
    exact (filter_congr_decidable _ _ _).symm 
  have eq : ∑ V ∈ solutions n K M, D V =
      (Nat.card F:ℝ)^r * passing n K A (P*M) e r - (T.card:ℝ)*rho n K (P*M) := by
    unfold D
    rw [sum_sub_distrib,←mul_sum,←count,sum_const,nsmul_eq_mul,rho_mul n K P M hp hm hc]
    unfold rho;ring
  rw [←Nat.cast_pow (Nat.card F-1),←ht,←eq]
  apply (cauchy _ _).trans
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum v) (Nat.cast_nonneg _))
  rw [sum_const,nsmul_eq_mul]
  unfold rho
  exact le_of_eq (by ring)

lemma prime_inv (hp : P.Monic) (cp : IsCoprime P R)
    (sp : 2*P.natDegree ≤ j) (hj : 0<j) (hQ : Q ∈ primes F j) :
    IsCoprime P (R*Q) ∧ Q ∈ mons F j ∧
      ∀ p : F[X], p.Monic → Irreducible p → p ∣ Q → j/4 < p.natDegree := by
  obtain ⟨h,i,u⟩ := mem_primes.mp hQ
  have v : ¬ Q ∣ P := fun w => by
    have z := natDegree_le_of_dvd w hp.ne_zero
    omega
  refine ⟨cp.mul_right (i.coprime_iff_not_dvd.mpr v).symm,mem_mons.mpr ⟨h,u⟩,?_⟩
  intro p pm pi dv
  have eq : p=Q := by_contra fun no => sep ⟨pm,pi⟩ ⟨h,i⟩ no dv
  rw [eq,u]
  omega

end
end LUTransfer

namespace LUTransfer
open Polynomial LUCount LUPoly Finset Classical LUMark LUCover LUGap
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n d j r e : ℕ} {K : F} {P R Q M U : F[X]}

lemma costs (hq : 5 ≤ Nat.card F) (hp : P.Monic) (cp : IsCoprime P R)
    (hj : 0<j) (hr : r ≤ P.natDegree) (sp : 2*P.natDegree ≤ j)
    (medium : ∀ p : F[X], p.Monic → Irreducible p → p ∣ P →
      r ≤ p.natDegree ∧ 4*P.natDegree ≤ Nat.card F^p.natDegree) (n : ℕ) (K : F) :
    ∃ inv : F[X] → F[X], (∀ Q ∈ primes F j, P ∣ R*Q*inv Q-1) ∧
      (j:ℝ)*(∑ Q ∈ primes F j, cost n r K P (inv Q)) ≤
        8*(Nat.card F:ℝ)^j*((Nat.card F:ℝ)^r)^2 * rho n K P := by
  let inv := fun Q => if h : Q ∈ primes F j then
    (LUWindow.pick hp (R*Q) (prime_inv hp cp sp hj h).1).choose else 0
  let W := solutions n K P
  let A := small F P.natDegree
  let g := fun U i => LUCover.hash P r i U
  have hi : ∀ Q ∈ primes F j, inv Q ∈ A ∧ P ∣ R*Q*inv Q-1 := by
    intro Q h
    unfold inv
    rw [dif_pos h]
    exact (LUWindow.pick hp (R*Q) (prime_inv hp cp sp hj h).1).choose_spec
  refine ⟨inv,fun Q h => (hi Q h).2,?_⟩
  have a : Balanced A W g := LUWindow.balanced hp.ne_zero hr
    (fun p u v t => (medium p u v t).1) W
    (fun i h => ((mem_sol hp.ne_zero).mp h).1)
  have c := LUWindow.pull (l:=j/4) hq hp (by omega : 2*(j/4)+P.natDegree ≤ j)
    (fun p u v t => (medium p u v t).2)
    (fun Q h => (prime_inv hp cp sp hj h).2) inv hi (cost n r K P) (fun _ => LUWindow.positive _ _)
  have d := c.trans (mul_le_mul_of_nonneg_left (LUWindow.uniform A W g a) (by positivity))
  have l : (j:ℝ) ≤ 4*((↑(j/4:ℕ):ℝ)+1) := by exact_mod_cast (show j ≤ 4*(j/4+1) by omega)
  apply (mul_le_mul_of_nonneg_right l (sum_nonneg (fun _ _ => LUWindow.positive _ _))).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 4)).trans
  unfold A W rho
  rw [small_card,Fintype.card_fun,Fintype.card_fin,←Nat.card_eq_fintype_card,
    Nat.cast_pow,Nat.cast_pow]
  have eq : (Nat.card F:ℝ)^(j-P.natDegree) * (Nat.card F:ℝ)^P.natDegree =
      (Nat.card F:ℝ)^j := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  rw [←eq]
  exact le_of_eq (by ring)

lemma aggregate {I : Type} (S : Finset I) (f c : I → ℝ) {N q t w x y ε : ℝ}
    (N0 : 0 ≤ N) (q0 : 0 ≤ q) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (t0 : 0 ≤ t) (hε : 0 ≤ ε)
    (card : N*S.card ≤ q) (budget : N*(∑ i ∈ S, c i) ≤ 8*q*w^2*x)
    (err : ∀ i ∈ S, (f i)^2 ≤ (2*y)^2*t*c i) (size : 32*w^2*t ≤ ε^2*x) :
    N*(∑ i ∈ S, |f i|) ≤ ε*q*(x*y) := by
  have a := cauchy S (fun i => |f i|)
  simp_rw [sq_abs] at a
  have b := a.trans (mul_le_mul_of_nonneg_left (sum_le_sum err) (Nat.cast_nonneg _))
  rw [←mul_sum] at b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans
  calc
    _ = (N*S.card)*((2*y)^2*t*(N*∑ i ∈ S,c i)) := by ring
    _ ≤ q*((2*y)^2*t*(8*q*w^2*x)) := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ (2*y)^2*t)) (by positivity))
      exact mul_le_mul_of_nonneg_right card (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ q^2*x*y^2)]

end
end LUTransfer

open Polynomial LUCount LUPoly Finset Classical LUMark LUGap in
theorem lu_prime_split_discrepancy {F : Type} [Field F] [Fintype F] {K : F}
    {n j r e : ℕ} {P R : F[X]} {ε : ℝ}
    (h2 : (2:F) ≠ 0) (hn : (n:F) ≠ 0) (hk : K ≠ 0) (hq : 5 ≤ Nat.card F)
    (hp : P.Monic) (hR : R.Monic) (cp : IsCoprime P R)
    (hj : 0<j) (hr : r ≤ P.natDegree) (sp : 2*P.natDegree ≤ j)
    (medium : ∀ p : F[X], p.Monic → Irreducible p → p ∣ P →
      r ≤ p.natDegree ∧ 4*P.natDegree ≤ Nat.card F^p.natDegree)
    (A : F[X] → F[X]) (ha : ∀ Q ∈ primes F j,
      A Q ≠ 0 ∧ (A Q).natDegree+1=e+2*(R.natDegree+j+P.natDegree))
    (hε : 0 ≤ ε) (size : 32*((Nat.card F:ℝ)^r)^2*((Nat.card F-1:ℕ):ℝ)^r ≤ ε^2*rho n K P) :
    (j:ℝ)*(∑ Q ∈ primes F j,
      |(Nat.card F:ℝ)^r * (((solutions n K (P*(R*Q))).filter fun Y =>
        splitTest (A Q) (subst2 e Y) r).card:ℝ) -
        ((Nat.card F-1:ℕ):ℝ)^r * rho n K (P*(R*Q))|) ≤
          ε*(Nat.card F:ℝ)^j*rho n K (P*R) := by
  obtain ⟨inv,u,cost⟩ := LUTransfer.costs hq hp cp hj hr sp medium n K
  rw [rho_mul _ _ _ _ hp hR cp]
  refine LUTransfer.aggregate (primes F j) (fun Q => (Nat.card F:ℝ)^r *
    LUTransfer.passing n K (A Q) (P*(R*Q)) e r -
    ((Nat.card F-1:ℕ):ℝ)^r * rho n K (P*(R*Q))) (fun Q => LUTransfer.cost n r K P (inv Q))
    (Nat.cast_nonneg j) (by positivity) (rho_pos n K P) (rho_pos n K R) (by positivity) hε
    (by exact_mod_cast LUCount.upper F j hj) cost ?_ size
  intro Q hQ
  obtain ⟨qm,qi,dq⟩ := mem_primes.mp hQ
  have t := (LUTransfer.prime_inv hp cp sp hj hQ).1
  obtain ⟨a0,ad⟩ := ha Q hQ
  rw [←dq,←natDegree_mul hR.ne_zero qm.ne_zero] at ad
  apply (LUTransfer.reduced hp (hR.mul qm) t (u Q hQ) a0 ad hr n K).trans
  have v : rho n K (R*Q) ≤ 2*rho n K R := by
    simpa [rootWeight] using LUMedium.local_le h2 hn hk ⟨qm,qi⟩ hR 0
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (rho_pos ..) v 2) (by positivity)) (LUWindow.positive ..)
