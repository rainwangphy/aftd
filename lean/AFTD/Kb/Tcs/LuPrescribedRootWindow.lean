import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuCollisionCover
import AFTD.Kb.Tcs.LuSeparatedTailCollision

/-!
# lu_prescribed_root_window

Topic: graphs   Node: 040c92dfed21

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Prescribing the initial coefficients of compressed roots via two families of choices at split primes. See experiment 61088.

Fix a nonzero polynomial P and r≤deg P. Suppose a and b are families indexed by W such that each distinct pair in each family is Separate at r and every a_i+b_j is a root of H n K modulo P. Let S be residues modulo P, each the inverse of a soluble monic Q of degree m. If |S||W|>2 q^(deg P+r), some such monic Q admits roots of H modulo QP with every prescribed r highest coefficients among the m+deg P coefficient positions.
-/

namespace LUCover
open Polynomial LUCount LUPoly Finset Classical
variable {F I : Type} [Field F] [Fintype F] {P : F[X]} {r : ℕ}
noncomputable section

lemma balanced_mem (p0 : P ≠ 0) (hr : r ≤ P.natDegree)
    (W : Finset I) (a : I → F[X])
    (hs : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Separate P r (a i) (a j)) :
    Balanced (small F P.natDegree) W (fun U i => LUCover.hash P r (a i) U) := by
  intro i hi j hj ne
  rw [Fintype.card_fun,Fintype.card_fin,←Nat.card_eq_fintype_card,small_card]
  have z := Nat.mul_le_mul_left (Nat.card F ^ r) (lu_separated_tail_collision p0 (hs i hi j hj ne))
  rw [←pow_add,Nat.add_sub_of_le hr] at z
  apply le_trans _ z
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro X hX
  simpa only [mem_filter] using hX

lemma cover (p0 : P ≠ 0) (hr : r ≤ P.natDegree) (S : Finset F[X])
    (hs : S ⊆ small F P.natDegree) (W : Finset I) (a b : I → F[X])
    (ha : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Separate P r (a i) (a j))
    (hb : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Separate P r (b i) (b j))
    (sz : 2*Nat.card F^P.natDegree*Nat.card F^r < S.card*W.card) :
    ∃ U ∈ S, ∀ Z : F[X], ∃ i ∈ W, ∃ j ∈ W,
      headVec P.natDegree r ((U*(a i+b j))%P) = headVec P.natDegree r Z := by
  have l := lu_collision_cover (small F P.natDegree) S hs W _ _
    (balanced_mem p0 hr W a ha) (balanced_mem p0 hr W b hb)
    (by rwa [Fintype.card_fun,Fintype.card_fin,←Nat.card_eq_fintype_card,small_card])
  obtain ⟨U,hU,h⟩ := l
  refine ⟨U,hU,fun Z => ?_⟩
  obtain ⟨i,hi,j,hj,e⟩ := h (headVec P.natDegree r Z)
  refine ⟨i,hi,j,hj,?_⟩
  ext k
  rw [mul_add,Polynomial.add_mod]
  simpa only [headVec,LUCover.hash,coeff_add,Pi.add_apply] using congrFun e k

omit [Fintype F] in
lemma div_vec {Q V L : F[X]} (_p0 : P ≠ 0) (q0 : Q ≠ 0)
    (hl : L.degree < ↑(Q.natDegree+P.natDegree)) (hv : V.degree < Q.degree) :
    ((L-V)/Q).degree < ↑P.natDegree := by
  apply div_lt q0
  rw [degree_eq_natDegree q0] at hv
  exact (degree_sub_le ..).trans_lt (max_lt hl (hv.trans_le (by exact_mod_cast Nat.le_add_right ..)))

omit [Fintype F] in
lemma lift_difference {Q V L Z : F[X]} (q0 : Q ≠ 0)
    (hd : (Z-(L-V)/Q).degree < ↑(P.natDegree-r)) :
    (V+Q*Z-L).degree < ↑(Q.natDegree+(P.natDegree-r)) := by
  have eq : V+Q*Z-L=Q*(Z-(L-V)/Q) - (L-V)%Q := by
    linear_combination EuclideanDomain.div_add_mod (L-V) Q
  rw [eq]
  apply (degree_sub_le ..).trans_lt
  refine max_lt ?_ ?_
  · rw [degree_mul,degree_eq_natDegree q0,Nat.cast_add]
    exact WithBot.add_lt_add_left (WithBot.coe_ne_bot) hd
  · have h := degree_mod_lt (L-V) q0
    rw [degree_eq_natDegree q0] at h
    exact h.trans_le (by exact_mod_cast Nat.le_add_right ..)
end
end LUCover

open Polynomial LUCount LUPoly Finset Classical LUCover in
theorem lu_prescribed_root_window {F I : Type} [Field F] [Fintype F]
    {n r m : ℕ} {K : F} {P : F[X]} (p0 : P ≠ 0) (hr : r ≤ P.natDegree)
    (S : Finset F[X]) (hs : S ⊆ small F P.natDegree) (W : Finset I) (a b : I → F[X])
    (ha : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Separate P r (a i) (a j))
    (hb : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Separate P r (b i) (b j))
    (hh : ∀ i ∈ W, ∀ j ∈ W, P ∣ H n K (a i+b j))
    (sol : ∀ U ∈ S, ∃ Q V : F[X], Q.Monic ∧ Q.natDegree=m ∧ P ∣ Q*U-1 ∧
      V.degree < Q.degree ∧ Q ∣ H n K V)
    (sz : 2*Nat.card F^P.natDegree*Nat.card F^r < S.card*W.card) :
    ∃ Q : F[X], Q.Monic ∧ Q.natDegree=m ∧
      ∀ L : F[X], L.degree < ↑(m+P.natDegree) →
        ∃ Y ∈ solutions n K (Q*P), (Y-L).degree < ↑(m+(P.natDegree-r)) := by
  obtain ⟨U,hU,hu⟩ := cover p0 hr S hs W a b ha hb sz
  obtain ⟨Q,V,hq,e,inv,hv,qv⟩ := sol U hU
  refine ⟨Q,hq,e,?_⟩
  subst m
  intro L hl
  let Z := (L-V)/Q+((U*V)%P)
  obtain ⟨i,hi,j,hj,he⟩ := hu Z
  let A := a i+b j
  let D := (U*A)%P-(U*V)%P
  have l (B : F[X]) : (B%P).degree < ↑P.natDegree := by
    rw [←degree_eq_natDegree p0]
    exact degree_mod_lt _ p0
  have z : Z.degree < ↑P.natDegree := (degree_add_le ..).trans_lt
    (max_lt (div_vec p0 hq.ne_zero hl hv) (l _))
  have r' : (D-(L-V)/Q).degree < ↑(P.natDegree-r) := by
    have t := head_diff (l (U*A)) z he
    have ty : D-(L-V)/Q=(U*A)%P-Z := by unfold D Z;ring
    rwa [ty]
  let Y := V+Q*D
  have y : (Y-L).degree < ↑(Q.natDegree+(P.natDegree-r)) := lift_difference hq.ne_zero r'
  have d : Y.degree < (Q*P).degree := by
    rw [degree_mul,degree_eq_natDegree hq.ne_zero,degree_eq_natDegree p0,←Nat.cast_add]
    have h : (Y-L).degree < ↑(Q.natDegree+P.natDegree) := y.trans_le (by exact_mod_cast Nat.add_le_add_left (Nat.sub_le ..) _)
    simpa using (degree_add_le (Y-L) L).trans_lt (max_lt h hl)
  refine ⟨Y,(mem_sol (mul_ne_zero hq.ne_zero p0)).mpr ⟨d,?_⟩,y⟩
  have c : IsCoprime Q P := by
    obtain ⟨B,hB⟩ := inv
    exact ⟨U,-B,by linear_combination hB⟩
  apply c.mul_dvd
  · exact LUCount.H_dvd qv (show Q ∣ Y-V from ⟨D,by unfold Y;ring⟩)
  · have v : P ∣ A-Y := by
      obtain ⟨C,hC⟩ := inv
      obtain ⟨T,hT⟩ := LUPoly.rem (U*A) P
      obtain ⟨R,hR⟩ := LUPoly.rem (U*V) P
      exact ⟨Q*(T-R)-C*(A-V),by unfold Y D;linear_combination Q*hT-Q*hR-(A-V)*hC⟩
    exact LUCount.H_dvd (hh _ hi _ hj) (dvd_sub_comm.mp v)
