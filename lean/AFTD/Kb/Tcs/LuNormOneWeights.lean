import AFTD.Prelude
import AFTD.Kb.Tcs.LuOrbitTrace
import AFTD.Kb.Tcs.LuDyadicLift
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_norm_one_weights

Topic: graphs   Node: 831c67bb3267

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let F be a finite field with q elements and n a proper divisor of q+1 with n ≥ 3. Then there is a list of n nonzero elements of F such that the reverse product of the steps with rows (x,−c) and (1,0) has trace x^n for every nonconstant polynomial x over F.
-/

namespace LUTorus
open Polynomial Finset
variable {F E : Type} [Field F] [Field E] [Fintype F] [Algebra F E]

theorem descend (F : Type) [Field F] [Fintype F] [Algebra F E]
    (y : E) (hy : y^Fintype.card F = y) : ∃ a : F, algebraMap F E a = y := by
  classical
  let S := Finset.univ.image (algebraMap F E)
  let p : E[X] := X^(Fintype.card F) - X
  have hd : p.natDegree = Fintype.card F :=
    FiniteField.X_pow_card_sub_X_natDegree_eq E Fintype.one_lt_card
  have hne : p ≠ 0 := by
    intro e
    have hh : 1 < p.natDegree := by rw [hd]; exact Fintype.one_lt_card
    simp [e] at hh
  by_contra! h
  have hs : y ∉ S := by simpa [S] using h
  have hl : (insert y S).card ≤ p.natDegree := by
    apply card_le_degree_of_subset_roots
    intro t ht
    rw [mem_roots hne]
    change p.eval t = 0
    simp only [p,eval_sub,eval_X,eval_pow,sub_eq_zero]
    change t ∈ insert y S at ht
    rcases mem_insert.mp ht with e|e
    · exact e.symm ▸ hy
    · obtain ⟨a,_,rfl⟩ := mem_image.mp e
      rw [← map_pow,FiniteField.pow_card]
  rw [card_insert_of_notMem hs,hd] at hl
  have hc : S.card = Fintype.card F := by
    unfold S
    rw [card_image_of_injective _ (algebraMap F E).injective,card_univ]
  omega

theorem ratio (F : Type) [Field F] [Fintype F] [Algebra F E]
    (u v : E) (hu : u^(Fintype.card F+1)=1) (hv : v^(Fintype.card F+1)=1)
    (hu' : u ≠ 1) (hv' : v ≠ 1) (h : u+v ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ algebraMap F E c * ((1-u)*(1-v)) = u+v := by
  let d := (u+v)/((1-u)*(1-v))
  have hu0 : u ≠ 0 := fun e => by simp [e] at hu
  have hv0 : v ≠ 0 := fun e => by simp [e] at hv
  have hud := sub_ne_zero.mpr hu'.symm
  have hvd := sub_ne_zero.mpr hv'.symm
  rw [pow_succ] at hu hv
  have e : d^Fintype.card F = d := by
    change FiniteField.frobeniusAlgHom F E d = d
    unfold d
    rw [map_div₀,map_add,map_mul,map_sub,map_sub,map_one,FiniteField.coe_frobeniusAlgHom]
    dsimp only
    rw [eq_inv_of_mul_eq_one_left hu,eq_inv_of_mul_eq_one_left hv]
    rw [show (1:E)-u⁻¹ = -(1-u)/u by field_simp;ring,
        show (1:E)-v⁻¹ = -(1-v)/v by field_simp;ring]
    field_simp
    ring
  obtain ⟨c,hc⟩ := descend F d e
  refine ⟨c,?_,?_⟩
  · intro h0
    rw [h0,map_zero] at hc
    exact div_ne_zero h (mul_ne_zero hud hvd) hc.symm
  · rw [hc]
    exact div_mul_cancel₀ _ (mul_ne_zero hud hvd)

end LUTorus

namespace LUTorus
open Polynomial
variable {F E : Type} [Field F] [Field E] [Fintype F] [Algebra F E]
noncomputable section

def H {R : Type} [CommRing R] (b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1-b,0;0,1]

omit [Fintype F] in
theorem local_step (x : F[X]) (b z h : E) (c : F) (hh : h*z = z+1)
    (hc : algebraMap F E c * ((1-b)*(1-b*z)) = b+b*z) :
    B (x.map (algebraMap F E)) (C h) (C (b*z)) * H (C b) =
      (1-C b) • (H (C (b*z)) * (mapRingHom (algebraMap F E)).mapMatrix (LUJac.M x c)) := by
  have e : -(h*(b*z)) = -((1-b)*(1-b*z)*algebraMap F E c) := by
    linear_combination hc - b * hh
  have ee := congrArg (C : E →+* E[X]) e
  simp only [map_neg,map_mul,map_sub,map_one] at ee
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [B,H,LUJac.M,RingHom.mapMatrix_apply,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  all_goals first | ring1 | linear_combination -ee

theorem chain (F : Type) [Field F] [Fintype F] [Algebra F E]
    (n : ℕ) (z h b : E) (hz : z^n = 1) (hz' : z^(Fintype.card F+1) = 1)
    (hz1 : z+1 ≠ 0) (hh : h*z = z+1) (hb : b^n ≠ 1) (hb' : b^(Fintype.card F+1) = 1)
    (m : ℕ) :
    ∃ w : List F, w.length = m ∧ (∀ c ∈ w, c ≠ 0) ∧
      L (C z) (C b) m ≠ 0 ∧ ∀ x : F[X],
      Q (x.map (algebraMap F E)) (C h) (C z) (C (b*z)) m * H (C b) =
      L (C z) (C b) m • (H (C (b*z^m)) *
        (mapRingHom (algebraMap F E)).mapMatrix (LUJac.P x w)) := by
  induction m generalizing b with
  | zero => exact ⟨[],rfl,by simp,by simp [L],by simp [Q,LUJac.P,L]⟩
  | succ m ih =>
    have hv : (b*z)^n ≠ 1 := by rw [mul_pow,hz,mul_one];exact hb
    have hv' : (b*z)^(Fintype.card F+1) = 1 := by rw [mul_pow,hb',hz',one_mul]
    have hu : b ≠ 1 := fun e => hb (by rw [e,one_pow])
    have hu' : b*z ≠ 1 := fun e => hv (by rw [e,one_pow])
    have hb0 : b ≠ 0 := fun e => by simp [e] at hb'
    have hsum : b + b*z ≠ 0 := by rw [show b+b*z=b*(z+1) by ring];exact mul_ne_zero hb0 hz1
    obtain ⟨c,hc,he⟩ := ratio F b (b*z) hb' hv' hu hu' hsum
    obtain ⟨w,hl,hw,hL,hQ⟩ := ih (b*z) hv hv'
    have hC : 1-C b ≠ (0:E[X]) := by rw [← map_one C,← map_sub];exact C_ne_zero.mpr (sub_ne_zero.mpr hu.symm)
    refine ⟨c::w,by simp [hl],List.forall_mem_cons.mpr ⟨hc,hw⟩,?_,?_⟩
    · rw [L,← map_mul]; exact mul_ne_zero hL hC
    · intro x
      rw [Q,Matrix.mul_assoc,local_step x b z h c hh he,Matrix.mul_smul,← Matrix.mul_assoc,
        ← map_mul C (b*z),hQ,Matrix.smul_mul,smul_smul,L,← map_mul C b z,
        mul_comm (1-C b),LUJac.P,_root_.map_mul (mapRingHom (algebraMap F E)).mapMatrix,
        pow_succ',← mul_assoc b z,Matrix.mul_assoc]

omit [Fintype F] in
theorem orbit_valid {n : ℕ} (hn : 3 ≤ n) (z h b : E)
    (hz : IsPrimitiveRoot z n) (hb : b^n ≠ 1)
    (w : List F) (hl : w.length = n) (hw : ∀ c ∈ w, c ≠ 0)
    (hL : L (C z) (C b) n ≠ 0)
    (hQ : ∀ x : F[X],
      Q (x.map (algebraMap F E)) (C h) (C z) (C (b*z)) n * H (C b) =
      L (C z) (C b) n • (H (C (b*z^n)) *
        (mapRingHom (algebraMap F E)).mapMatrix (LUJac.P x w))) :
    LUJac.Valid w := by
  refine ⟨hw,?_⟩
  intro x _
  have hz' : IsPrimitiveRoot (C z) n := hz.map_of_injective C_injective
  have he := hQ x
  rw [hz.pow_eq_one,mul_one,← Matrix.mul_smul] at he
  have hd : (H (C b)).det ≠ 0 := by
    simp [H,Matrix.det_fin_two,sub_eq_zero]
    intro e
    have h : b = 1 := C_injective (by rw [map_one]; exact e.symm)
    exact hb (by rw [h,one_pow])
  have ht := LUJac.trace_similar _ _ _ he hd
  have hl' : L (C z) (C (b*z)) n = L (C z) (C b) n := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    rw [map_mul]
    have e := lrotate (C z) (C b*C z) m
    rw [mul_assoc,← pow_succ',hz'.pow_eq_one,mul_one] at e
    rw [L,← e,L,mul_comm]
  rw [lu_orbit_trace _ _ _ _ n (by omega) hz',hl',Matrix.trace_smul,smul_eq_mul,mul_comm] at ht
  apply (map_injective (algebraMap F E) (algebraMap F E).injective)
  simpa [Matrix.trace_fin_two,RingHom.mapMatrix_apply,hl] using (mul_left_cancel₀ hL ht).symm

end
end LUTorus

theorem lu_norm_one_weights (F : Type) [Field F] [Finite F] (n : ℕ) (hn : 3 ≤ n)
    (hd : n ∣ Nat.card F + 1) (hl : n < Nat.card F + 1) :
    ∃ w : List F, w.length = n ∧ LUJac.Valid w := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hd hl
  let q := Fintype.card F
  have hq : ((q+1 : ℕ) : F) ≠ 0 := by simp [q]
  let : NeZero ((q+1 : ℕ) : F) := ⟨hq⟩
  let : NeZero (n : F) := ⟨by
    obtain ⟨j,hj⟩ := hd
    intro e; apply hq
    rw [show q+1=n*j from hj,Nat.cast_mul,e,zero_mul]⟩
  let E := AlgebraicClosure F
  obtain ⟨b,hb⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (q+1)
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) n
  have hz0 := hz.ne_zero (by omega)
  have hzn : z+1 ≠ 0 := by
    intro e
    apply hz.pow_ne_one_of_pos_of_lt (l:=2) (by decide) (by omega)
    rw [show z = -1 by exact eq_neg_of_add_eq_zero_left e]; simp
  let h : E := (z+1)/z
  have hb' := hb.pow_ne_one_of_pos_of_lt (by omega : n ≠ 0) hl
  obtain ⟨w,hw,h0,hL,hQ⟩ := LUTorus.chain F n z h b hz.pow_eq_one
    ((hz.pow_eq_one_iff_dvd _).mpr hd) hzn (div_mul_cancel₀ _ hz0) hb' hb.pow_eq_one n
  exact ⟨w,hw,LUTorus.orbit_valid hn z h b hz hb' w hw h0 hL hQ⟩
