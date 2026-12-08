import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarFiveLargeObjectiveDetectsPrimitiveCircuit
import AFTD.Kb.NumberTheory.PrimitiveSignedBoxTriangleBound
import AFTD.Kb.NumberTheory.IntegerSquareTriangleDeterminantBound
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.PlanarCircuitObjective
import AFTD.Kb.NumberTheory.PlanarFiveIntegralKernel
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.IntBoxTwo

/-!
# extremal_five_square_atom_point_on_maximal_triangle

Topic: elementary_number_theory   Node: 4b5da444fb74

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

If a five-point atom of rank two were of conjectured extremal length B, every marked support point would belong to a primitive support triangle of signed area B.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

private theorem square_pair_minor_bound (m : ℕ) (p q : ℤ×ℤ) (hp : p ∈ int_box_two m) (hq : q ∈ int_box_two m) :
    |davenport_det p q| ≤ 2*(m:ℤ)^2 := by
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at hp hq
  have x := (abs_mul p.1 q.2).trans_le (mul_le_mul (abs_le.mpr hp.1) (abs_le.mpr hq.2) (abs_nonneg _) (by positivity))
  have y := (abs_mul p.2 q.1).trans_le (mul_le_mul (abs_le.mpr hp.2) (abs_le.mpr hq.1) (abs_nonneg _) (by positivity))
  have t := abs_sub (p.1*q.2) (p.2*q.1)
  dsimp [davenport_det]
  nlinarith only [x,y,t]

private theorem square_perturbed_length_parallel_witness (m : ℕ) (a b : ℤ×ℤ)
    (ha : a ∈ int_box_two m) (hb : b ∈ int_box_two m) (ab : a ≠ b) (z : davenport_det a b = 0)
    (K B z₁ z₂ : ℤ) (hk : 2*(m:ℤ) < K) (big : 2*(m:ℤ) < B)
    (l₁ : 0 ≤ z₁) (h₁ : z₁ ≤ 1) (l₂ : 0 ≤ z₂) (h₂ : z₂ ≤ 1) :
    ∃ u v : ℤ,u*a.1+v*b.1 = 0 ∧ u*a.2+v*b.2 = 0 ∧
      0 < u*(K+z₁)+v*(K+z₂) ∧ u*(K+z₁)+v*(K+z₂) < K*B := by
  simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at ha hb
  have choose (u v : ℤ) (xu : u*a.1+v*b.1 = 0) (yu : u*a.2+v*b.2 = 0)
      (ne : u+v ≠ 0) (cu : -(m:ℤ) ≤ u ∧ u ≤ m) (cv : -(m:ℤ) ≤ v ∧ v ≤ m) :
      ∃ u v : ℤ,u*a.1+v*b.1 = 0 ∧ u*a.2+v*b.2 = 0 ∧
        0 < u*(K+z₁)+v*(K+z₂) ∧ u*(K+z₁)+v*(K+z₂) < K*B := by
    have one (u v : ℤ) (pp : 0 < u+v) (cu : -(m:ℤ) ≤ u ∧ u ≤ m) (cv : -(m:ℤ) ≤ v ∧ v ≤ m) :
        0 < u*(K+z₁)+v*(K+z₂) ∧ u*(K+z₁)+v*(K+z₂) < K*B := by
      have err : -(2*(m:ℤ)) ≤ u*z₁+v*z₂ ∧ u*z₁+v*z₂ ≤ 2*(m:ℤ) := by
        interval_cases z₁ <;> interval_cases z₂ <;> simp <;> omega
      have kp : 0 ≤ K := by omega
      have lt := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ u+v by omega) kp
      have ht := mul_le_mul_of_nonneg_left (show u+v+1 ≤ B by omega) kp
      constructor <;> nlinarith only [err.1,err.2,lt,ht,hk]
    by_cases p : 0 < u+v
    · exact ⟨u,v,xu,yu,one u v p cu cv⟩
    · exact ⟨-u,-v,by linear_combination -xu,by linear_combination -yu,one (-u) (-v) (by omega)
        (by constructor <;> omega) (by constructor <;> omega)⟩
  dsimp [davenport_det] at z
  by_cases eq : a.1 = b.1
  · have ne : a.2 ≠ b.2 := fun h => ab (Prod.ext eq h)
    exact choose b.2 (-a.2) (by linear_combination z) (by ring) (by omega) hb.2 (by constructor <;> omega)
  · exact choose b.1 (-a.1) (by ring) (by linear_combination -z) (by omega) hb.1 (by constructor <;> omega)

theorem extremal_five_square_atom_point_on_maximal_triangle
    (m : ℕ) (hm : 2 ≤ m) (P : Fin 5 → ℤ×ℤ) (inj : Function.Injective P)
    (box : ∀ i,P i ∈ int_box_two m) (c : Fin 5 → ℕ) (cp : ∀ i,0 < c i)
    (zero : (fun i => (c i:ℤ)) ∈ planar_five_integral_kernel P)
    (minimal : ∀ y ∈ planar_five_integral_kernel P,(∀ i,0 ≤ y i ∧ y i ≤ c i) → y = 0 ∨ y = (fun i => (c i:ℤ)))
    (r s : Fin 5) (rank : davenport_det (P r) (P s) ≠ 0)
    (len : ∑ i,c i = 4*m^2-nat_least_prime_not_dvd m) (j : Fin 5) :
    ∃ a b i : Fin 5,(j = a ∨ j = b ∨ j = i) ∧ 0 < davenport_det (P a) (P b) ∧ i ≠ a ∧ i ≠ b ∧
      davenport_triangle_weight (P a) (P b) (P i) = 1 ∧
      ((P b).1-(P a).1)*((P i).2-(P a).2)-((P b).2-(P a).2)*((P i).1-(P a).1) = 
        ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ) := by
  classical
  let M : ℤ := 4*(m:ℤ)^2
  let B : ℤ := ((4*m^2-nat_least_prime_not_dvd m:ℕ):ℤ)
  let K : ℤ := 100*(m:ℤ)^2+100
  let q : ℤ := nat_least_prime_not_dvd m
  have qs := (nat_least_prime_not_dvd_spec_and_bounds m hm).2.2
  have small : nat_least_prime_not_dvd m ≤ 4*m^2 := by omega
  have bq : B = M-q := by dsimp [B,M,q];push_cast [small];ring
  have mq : q < (m:ℤ)^2 := by
    by_cases eq : m = 2
    · subst m
      have h : nat_least_prime_not_dvd 2 ≤ 3 := Nat.sInf_le
        (s:={p:ℕ | p.Prime ∧ ¬ p ∣ 2}) (show (3:ℕ).Prime ∧ ¬3 ∣ 2 by decide)
      dsimp [q];norm_num;omega
    · have zz : 2*(m:ℤ) < (m:ℤ)^2 := by nlinarith only [mul_pos (show (0:ℤ) < m by omega) (show 0 < (m:ℤ)-2 by omega)]
      apply lt_of_le_of_lt _ zz;dsimp [q];exact_mod_cast qs.1
  have gap : 3*M < 4*B := by dsimp [M] at bq ⊢;omega
  have big : 2*(m:ℤ) < B := by dsimp [M] at bq;nlinarith only [mq,bq,sq_nonneg ((m:ℤ)-1),show (2:ℤ) ≤ m by exact_mod_cast hm]
  have kh : 2*(m:ℤ) < K := by dsimp [K];nlinarith only [sq_nonneg ((m:ℤ)-1),show (2:ℤ) ≤ m by exact_mod_cast hm]
  have kp : 0 < K := by omega
  let z (i : Fin 5) : ℤ := if i = j then 1 else 0
  let w (i : Fin 5) := K+z i
  let L := K*B+(c j:ℤ)
  let bound := K*M+6*(m:ℤ)^2
  have zm (i) : 0 ≤ z i ∧ z i ≤ 1 := by dsimp [z];split <;> decide
  have len' : ∑ i,(c i:ℤ)*w i = L := by
    have sc : (∑ i,(c i:ℤ)) = B := by dsimp [B];exact_mod_cast len
    simp [w,z,L,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,sc,mul_comm]
  have large : 6 ≤ bound := by
    have ms : 1 ≤ (m:ℤ)^2 := by nlinarith only [sq_nonneg ((m:ℤ)-1),show (2:ℤ) ≤ m by exact_mod_cast hm]
    dsimp [bound,M];nlinarith only [ms,mul_nonneg kp.le (sq_nonneg (m:ℤ))]
  have ll : 3*bound < 4*L := by
    have h := mul_le_mul_of_nonneg_left (show 3*M+1 ≤ 4*B by omega) kp.le
    have ek : 18*(m:ℤ)^2 < K := by dsimp [K];nlinarith only [sq_nonneg (m:ℤ)]
    dsimp [L,bound];nlinarith only [h,ek,Nat.cast_nonneg (α:=ℤ) (c j)]
  let A (a b i : Fin 5) := ((P b).1-(P a).1)*((P i).2-(P a).2)-((P b).2-(P a).2)*((P i).1-(P a).1)
  let err (a b i : Fin 5) := planar_circuit_objective P z a b i
  have decomp (a b i) : planar_circuit_objective P w a b i = K*A a b i+err a b i := by
    dsimp [w,A,err,planar_circuit_objective,davenport_det];ring
  have error (a b i) : err a b i ≤ 6*(m:ℤ)^2 := by
    have h (k p t) : z k*davenport_det (P p) (P t) ≤ 2*(m:ℤ)^2 := by
      have e := square_pair_minor_bound m (P p) (P t) (box p) (box t)
      rw [abs_le] at e
      dsimp [z];split <;> simp <;> nlinarith only [e.2,sq_nonneg (m:ℤ)]
    dsimp [err,planar_circuit_objective];linarith only [h a b i,h b i a,h i a b]
  have bb (i) : -(m:ℤ) ≤ (P i).1 ∧ (P i).1 ≤ m ∧ -(m:ℤ) ≤ (P i).2 ∧ (P i).2 ≤ m := by
    have h := box i;simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  obtain ⟨a,b,i,det,ia,ib,pr,hit⟩ := planar_five_large_objective_detects_primitive_circuit P c cp zero minimal r s rank w L bound
    large ll len' (by
      intro a b i
      have h : A a b i ≤ M := (le_abs_self _).trans (integer_square_triangle_determinant_bound m
        (by positivity) (P a) (P b) (P i) (bb a) (bb b) (bb i))
      rw [decomp];exact add_le_add (mul_le_mul_of_nonneg_left h kp.le) (error a b i)) (by
      intro a b ab d
      obtain ⟨u,v,xx,yy,lo,hi⟩ := square_perturbed_length_parallel_witness m (P a) (P b) (box a) (box b)
        (inj.ne ab) d K B (z a) (z b) kh big (zm a).1 (zm a).2 (zm b).1 (zm b).2
      exact ⟨u,v,xx,yy,lo,hi.trans_le (by dsimp [L];omega)⟩)
  rw [decomp] at hit
  have max := primitive_signed_box_triangle_bound m hm (P a) (P b) (P i) (box a) (box b) (box i) pr
  have up : A a b i ≤ B := by
    have e : ((A a b i).natAbs:ℤ) ≤ B := by dsimp [B];exact_mod_cast max
    rw [Int.natCast_natAbs] at e;exact (le_abs_self _).trans e
  have e := error a b i
  have ek : 6*(m:ℤ)^2 < K := by dsimp [K];nlinarith only [sq_nonneg (m:ℤ)]
  have eq : A a b i = B := by
    apply le_antisymm up;by_contra! t
    have h := mul_le_mul_of_nonneg_left (show A a b i+1 ≤ B by omega) kp.le
    dsimp [L] at hit
    nlinarith only [h,ek,hit,e,Nat.cast_nonneg (α:=ℤ) (c j)]
  have mem : j = a ∨ j = b ∨ j = i := by
    by_contra! no
    have zero : err a b i = 0 := by
      simp [err,planar_circuit_objective,z,Ne.symm no.1,Ne.symm no.2.1,Ne.symm no.2.2]
    rw [eq,zero,add_zero] at hit
    dsimp [L] at hit
    have := cp j;omega
  exact ⟨a,b,i,mem,det,ia,ib,pr,eq⟩
