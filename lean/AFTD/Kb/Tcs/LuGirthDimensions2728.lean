import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuLengthSixteen
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuSignedTraceGirth
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuMixedPowerWord
import AFTD.Kb.Tcs.LuTraceProductPrimePowers

/-!
# lu_girth_dimensions_27_28

Topic: graphs   Node: 9f7d92e9a79d

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. Compare https://mathdiscoveries.org/results/lazebnik-ustimenko (v5 of 2026-12-07, Theorem 18 and second open problem).

Let F be a field (F : Type, [Field F]) such that either F is infinite or 4 ≤ Nat.card F. Let k be a natural number satisfying k = 27 or k = 28. Then the girth (SimpleGraph.girth) of lazebnik_ustimenko_lambda_graph F k is 32.
-/

namespace LUJac
open Polynomial
variable {F : Type} [Field F]

theorem regular_large (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) (h5 : (5:F) ≠ 0)
    (h7 : (7:F) ≠ 0) : ∃ t : F, Regular t := by
  let bad (t : F) := (t)*(t-1)*(t+1)*(t^2+1)*(t^2-2*t-1)*(t^2+2*t-1)*(t^4-4*t^3-6*t^2-4*t+1)*(t^4+4*t^3-6*t^2+4*t+1)*(t^6+11*t^4-8*t^3-5*t^2+8*t+1)*(t^6+8*t^5-5*t^4-8*t^3+11*t^2+1)
  have he (t : F) : Regular t ↔ bad t ≠ 0 := by
    simp only [Regular,bad,mul_ne_zero_iff,and_assoc]
  by_contra! hn
  have hA : bad (-2) = 0 := by simpa [he] using hn (-2)
  have hB : bad 4 = 0 := by simpa [he] using hn 4
  unfold bad at hA hB
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 h3)) h5) h7
  linear_combination (-30241568145219) * hA + (-806999) * hB

theorem regular_three (hc : Infinite F ∨ 4 ≤ Nat.card F)
    (h3 : (3:F) = 0) (hn : ¬ ∃ i : F, i^2 = -1) : ∃ t : F, Regular t := by
  classical
  have ht : ∃ t : F, t^3 ≠ t := by
    rcases hc with h|hc
    · let := h
      obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset ({0,1,-1} : Finset F)
      simp at hu
      refine ⟨u, sub_ne_zero.mp ?_⟩
      rw [show u^3-u = u*(u-1)*(u+1) by ring]
      exact mul_ne_zero (mul_ne_zero hu.1 (sub_ne_zero.mpr hu.2.1))
        (by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr hu.2.2)
    let : Finite F := Nat.finite_of_card_ne_zero (by omega)
    let := Fintype.ofFinite F
    have hc : 3 < Nat.card F := hc
    by_contra! h
    have e := eq_zero_of_natDegree_lt_card_of_eval_eq_zero ((X:F[X])^3-X)
      Function.injective_id (by simp [h]) (by
        rw [Nat.card_eq_fintype_card] at hc
        exact lt_of_le_of_lt (natDegree_sub_le ..) (by simpa using hc))
    have hh := congrArg (fun p : F[X] => p.coeff 3) e
    simp [coeff_sub, coeff_X_pow, coeff_X] at hh
  obtain ⟨t,ht⟩ := ht
  have nz : t*(t-1)*(t+1) ≠ 0 := by
    convert sub_ne_zero.mpr ht using 1
    ring
  simp only [mul_ne_zero_iff] at nz
  refine ⟨t,nz.1.1,nz.1.2,nz.2,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    apply hn
    refine ⟨t,?_⟩
    linear_combination (1) * h + (0) * h3
  · intro h
    apply hn
    refine ⟨1-t,?_⟩
    linear_combination (1) * h + (1) * h3
  · intro h
    apply hn
    refine ⟨t+1,?_⟩
    linear_combination (1) * h + (1) * h3
  · intro h
    apply pow_ne_zero 4 nz.1.2
    linear_combination h + (4*t^2) * h3
  · intro h
    apply pow_ne_zero 4 nz.2
    linear_combination h + (4*t^2) * h3
  · intro h
    apply hn
    refine ⟨t^5-t^4-t^3-t^2-t+1,?_⟩
    linear_combination (t^4+t^3-1) * h + (-t^9-4*t^8-t^7+5*t^6+t^5+t^4-3*t^3-2*t^2+2*t+1) * h3
  · intro h
    apply hn
    refine ⟨t^5-t^4+t^3-t^2,?_⟩
    linear_combination (t^4-t^3+t^2+1) * h + (-3*t^9+5*t^8-3*t^7-4*t^6+3*t^5-2*t^4+3*t^3-4*t^2) * h3
end LUJac

namespace LUJac
open Polynomial
def B4 {R : Type} [CommRing R] (x a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a*b*c*d*x^4+(a*b+a*d+c*d)*x^2+1, b*c*d*x^3+(b+d)*x;
     a*b*c*x^3+(a+c)*x, b*c*x^2+1]

theorem block4 {F : Type} [Field F] (a b c d : F) :
    lu_transfer [a,b,c,d] = B4 X (C a) (C b) (C c) (C d) := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [lu_transfer,B4] <;> ring

theorem test5 {R : Type} [CommRing R] (x : R) (hp : (5:R) = 0) :
    let m := (B4 x (1) (1) (2) (2) * B4 x (2) (1) (1) (-2)) *
      (B4 x (-1) (1) (-2) (1) * B4 x (1) (1) (-2) (2))
    x^16 ∣ m 0 0 - m 1 1 := by
  dsimp only
  refine ⟨-2,?_⟩
  simp [B4]
  linear_combination (26*x^16-104*x^12-24*x^10+46*x^8-12*x^6+10*x^4-4*x^2) * hp

theorem small5 {F : Type} [Field F] (hp : (5:F) = 0) (h2 : (2:F) ≠ 0) :
    ∃ w : List F, w.length = 16 ∧ (∀ a ∈ w, a ≠ 0) ∧
      X ^ w.length ∣ lu_transfer w 0 0 - lu_transfer w 1 1 := by
  refine ⟨([1,1,-2,2] ++ [-1,1,-2,1]) ++
          ([2,1,1,-2] ++ [1,1,2,2]), rfl, ?_, ?_⟩
  · simp [h2]
  · have hp' : (5:F[X]) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (C : F →+* F[X]) hp
    simp only [List.length_append,List.length_cons,List.length_nil, lu_transfer_append,block4,
      map_one,map_neg,map_ofNat]
    exact test5 X hp'

theorem test7 {R : Type} [CommRing R] (x : R) (hp : (7:R) = 0) :
    let m := (B4 x (-3) (2) (3) (3) * B4 x (2) (-2) (3) (2)) *
      (B4 x (-3) (-1) (-1) (-3) * B4 x (1) (1) (2) (1))
    x^16 ∣ m 0 0 - m 1 1 := by
  dsimp only
  refine ⟨-3,?_⟩
  simp [B4]
  linear_combination (3333*x^16+8424*x^14+2808*x^12-3474*x^10+138*x^8-36*x^6+6*x^4+6*x^2) * hp

theorem small7 {F : Type} [Field F] (hp : (7:F) = 0) (h2 : (2:F) ≠ 0) :
    ∃ w : List F, w.length = 16 ∧ (∀ a ∈ w, a ≠ 0) ∧
      X ^ w.length ∣ lu_transfer w 0 0 - lu_transfer w 1 1 := by
  have h3 : (3:F) ≠ 0 := by intro e; apply one_ne_zero (α:=F); linear_combination hp - 2*e
  refine ⟨([1,1,2,1] ++ [-3,-1,-1,-3]) ++
          ([2,-2,3,2] ++ [-3,2,3,3]), rfl, ?_, ?_⟩
  · simp [h2,h3]
  · have hp' : (7:F[X]) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (C : F →+* F[X]) hp
    simp only [List.length_append,List.length_cons,List.length_nil, lu_transfer_append,block4,
      map_one,map_neg,map_ofNat]
    exact test7 X hp'

theorem test3 {R : Type} [CommRing R] (x : R) (hp : (3:R) = 0) (i : R) (hi : i^2 = -1) :
    let m := (B4 x (i+1) (1) (i) (-i-1) * B4 x (-i) (1) (i+1) (1-i)) *
      (B4 x (1-i) (1) (i) (-i) * B4 x (1) (1) (i) (i+1))
    x^16 ∣ m 0 0 - m 1 1 := by
  dsimp only
  refine ⟨-1,?_⟩
  have e0 : B4 x (1-i) (1) (i) (-i) * B4 x (1) (1) (i) (i+1) =
      !![-i*x^8-i*x^6-i*x^4+x^6+x^4+x^2+1,-i*x^7-i*x^3+x^5-x^3;i*x^5-i*x^3+i*x+x^7+x^3-x,i*x^4+x^6-x^4-x^2+1] := by
    apply Matrix.ext; intro j k
    fin_cases j <;> fin_cases k <;> simp [B4]
    · linear_combination (i^3*x^8+i^3*x^6+i^2*x^6-2*i*x^8-4*i*x^6-2*i*x^4-4*x^6-5*x^4) * hi + (i*x^8+2*i*x^6+i*x^4+x^6+2*x^4+x^2) * hp
    · linear_combination (i^3*x^7+i^2*x^5-2*i*x^7-2*i*x^5-4*x^5-3*x^3) * hi + (i*x^7+i*x^5+x^5+2*x^3+x) * hp
    · linear_combination (-i^2*x^7-i^2*x^5-i*x^5+2*x^7+3*x^5+x^3) * hi + (i*x^5+2*i*x^3-x^7-x^5+x) * hp
    · linear_combination (-i^2*x^6-i*x^4+2*x^6+x^4) * hi + (i*x^4+i*x^2-x^6+x^2) * hp
  have e1 : B4 x (i+1) (1) (i) (-i-1) * B4 x (-i) (1) (i+1) (1-i) =
      !![-i*x^8-i*x^6-i*x^4+i*x^2+x^6+1,i*x^3+i*x+x^7+x^5-x;-i*x^7-i*x^5+i*x^3-i*x-x^7-x^3-x,-i*x^6-i*x^4-i*x^2+x^6-x^2+1] := by
    apply Matrix.ext; intro j k
    fin_cases j <;> fin_cases k <;> simp [B4]
    · linear_combination (-i^4*x^8-2*i^3*x^8-2*i^3*x^6+i^2*x^8+i^2*x^6+4*i*x^8+9*i*x^6+5*i*x^4+2*x^6-2*x^2) * hi + (-i*x^8-3*i*x^6-3*i*x^4-2*i*x^2-x^6+x^2) * hp
    · linear_combination (i^3*x^7+2*i^2*x^7+3*i^2*x^5-i*x^7+i*x^5+2*i*x^3-4*x^7-10*x^5-5*x^3) * hi + (-2*i*x^5-3*i*x^3-i*x+x^7+3*x^5+2*x^3+x) * hp
    · linear_combination (i^3*x^7+i^2*x^7+2*i^2*x^5-2*i*x^7-2*i*x^5-2*x^7-6*x^5-4*x^3) * hi + (i*x^7+i*x^5+i*x+x^7+2*x^5+2*x^3+x) * hp
    · linear_combination (-i^2*x^6-i*x^6-3*i*x^4+2*x^6+x^4-2*x^2) * hi + (i*x^6+3*i*x^4+2*i*x^2-x^6+2*x^2) * hp
  rw [e1,e0]
  simp
  linear_combination (x^16+x^14+2*x^12+2*x^10+x^6-x^4+x^2) * hi + (-i*x^14-2*i*x^10-2*i*x^8-i*x^4+x^8-x^6+x^2) * hp

theorem small3 {F : Type} [Field F] (hp : (3:F) = 0) (h2 : (2:F) ≠ 0) (i : F) (hi : i^2 = -1) :
    ∃ w : List F, w.length = 16 ∧ (∀ a ∈ w, a ≠ 0) ∧
      X ^ w.length ∣ lu_transfer w 0 0 - lu_transfer w 1 1 := by
  have hi0 : i ≠ 0 := by intro e; simp [e] at hi
  have e1 : i+1 ≠ 0 := by intro e; apply h2; linear_combination hi - (i-1)*e
  have e2 : 1-i ≠ 0 := by intro e; apply h2; linear_combination hi + (i+1)*e
  have e3 : -i-1 ≠ 0 := by intro e; apply e1; linear_combination -e
  refine ⟨([1,1,i,i+1] ++ [1-i,1,i,-i]) ++
          ([-i,1,i+1,1-i] ++ [i+1,1,i,-i-1]), rfl, ?_, ?_⟩
  · simp [hi0,e1,e2,e3]
  · have hp' : (3:F[X]) = 0 := by simpa only [map_ofNat,map_zero] using congrArg (C : F →+* F[X]) hp
    have hi' : (C i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
    simp only [List.length_append,List.length_cons,List.length_nil, lu_transfer_append,block4,
      map_add,map_sub,map_one,map_neg]
    exact test3 X hp' (C i) hi'

end LUJac

namespace LUJac
open Polynomial
variable {F : Type} [Field F]

theorem small2 (hp : (2:F) = 0) : ∃ w : List F, w.length = 16 ∧
    (∀ a ∈ w, a ≠ 0) ∧ X ^ w.length ∣ lu_transfer w 0 0 - lu_transfer w 1 1 := by
  let : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa)
  refine ⟨List.replicate 16 1, List.length_replicate, ?_, ?_⟩
  · simp
  have h := LUWalk.frob_trace 2 (LUWalk.A F) 4
  have e : (LUWalk.A F).trace = X := by simp [LUWalk.A,Matrix.trace_fin_two]
  rw [e, show (2:ℕ)^4 = 16 by decide, Matrix.trace_fin_two] at h
  rw [List.length_replicate,LUWalk.ones,sub_eq_add_neg,CharTwo.neg_eq]
  rw [h]

theorem all16 (F : Type) [Field F] (hc : Infinite F ∨ 4 ≤ Nat.card F) :
    ∃ w : List F, w.length = 16 ∧ (∀ a ∈ w, a ≠ 0) ∧
      X ^ w.length ∣ lu_transfer w 0 0 - lu_transfer w 1 1 := by
  by_cases h2 : (2:F) = 0
  · exact small2 h2
  by_cases h5 : (5:F) = 0
  · exact small5 h5 h2
  by_cases h7 : (7:F) = 0
  · exact small7 h7 h2
  by_cases h3 : (3:F) = 0
  · by_cases hn : ∃ i : F, i^2 = -1
    · obtain ⟨i,hi⟩ := hn
      exact small3 h3 h2 i hi
    obtain ⟨t,ht⟩ := regular_three hc h3 hn
    exact lu_length_sixteen h2 t ht
  obtain ⟨t,ht⟩ := regular_large h2 h3 h5 h7
  exact lu_length_sixteen h2 t ht
end LUJac

theorem lu_girth_dimensions_27_28 (F : Type) [Field F] (hc : Infinite F ∨ 4 ≤ Nat.card F)
    (k : ℕ) (hk : k = 27 ∨ k = 28) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 32 := by
  obtain ⟨w,hl,hz,hm⟩ := LUJac.all16 F hc
  have h := lu_signed_trace_girth F w hz hm k (by omega) (by omega)
  simpa [hl] using h
