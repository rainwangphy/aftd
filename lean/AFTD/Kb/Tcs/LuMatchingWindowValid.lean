import AFTD.Prelude
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.Tcs.LuCycleDegreeHalf
import AFTD.Kb.Tcs.LuWeightedWord

/-!
# lu_matching_window_valid

Topic: graphs   Node: 62b8af57f8f4

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Fourier cancellation for the coefficients of the trace of a cyclic transfer. Experiment 65011.

If all the first floor(length/2) coefficients after the constant of the matching trace of a list of nonzero weights vanish and its constant coefficient is one, its reverse is valid in the weighted Jacobi recurrence. First show cycle w=1 by lu_cycle_degree_half. For any x of positive degree use K=FractionRing F[X], i the canonical embedding and t=i x ≠0. Map the coefficients of the block by eval₂RingHom (i.comp C) (−1/t^2), calling this map e. Take D=!![t,0;1,1]. Then (LUJac.M x a).map i * D = t • (D * (edge a).map e). Induct on w for the same with LUJac.P x w.reverse, block w and t^w.length. Trace invariance follows by multiplying with the explicit inverse D⁻¹ with rows (1/t,0),(−1/t,1), and i is injective. Apply LUTorus.graph_of_valid later for the graph.
-/

open LUPhase Polynomial in
theorem lu_matching_window_valid {F : Type} [Field F] {w : List F}
    (nonzero : ∀ a ∈ w, a ≠ 0) (vanish : X^(w.length/2+1) ∣ cycle w-1) :
    LUJac.Valid w.reverse := by
  have hcycle : cycle w = 1 := by
    by_contra hne
    have hq : cycle w - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hle := Polynomial.natDegree_le_of_dvd vanish hq
    have hX : (X ^ (w.length / 2 + 1) : F[X]).natDegree = w.length / 2 + 1 := by simp
    have hdeg : (cycle w - 1).natDegree ≤ w.length / 2 := by
      calc
        (cycle w - 1).natDegree ≤ max (cycle w).natDegree (1 : F[X]).natDegree :=
          Polynomial.natDegree_sub_le _ _
        _ ≤ max (w.length / 2) 0 := by
          exact max_le_max (lu_cycle_degree_half w) (by simp)
        _ = w.length / 2 := max_eq_left (Nat.zero_le _)
    omega
  constructor
  · intro a ha
    exact nonzero a (by simpa using ha)
  · intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    let i : F[X] →+* FractionRing F[X] := algebraMap F[X] (FractionRing F[X])
    let t : FractionRing F[X] := i x
    have ht : t ≠ 0 := by
      intro h
      exact hx0 (IsFractionRing.injective F[X] (FractionRing F[X]) (by simpa [i, t] using h))
    let e : F[X] →+* FractionRing F[X] :=
      Polynomial.eval₂RingHom (i.comp Polynomial.C) (-1 / t^2)
    have heX : e X = -1 / t^2 := by simp [e]
    have heC : ∀ a : F, e (C a) = i (C a) := by intro a; simp [e]
    let D : Matrix (Fin 2) (Fin 2) (FractionRing F[X]) := !![t,0;1,1]
    have hix : i x = t := rfl
    have hstep : ∀ a : F,
        (LUJac.M x a).map i * D = t • (D * (edge a).map e) := by
      intro a
      ext r c
      fin_cases r <;> fin_cases c
      all_goals
        simp [D, LUJac.M, LUPhase.edge, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two,
          Matrix.smul_apply, smul_eq_mul, heX, heC a, hix, Matrix.vecMul, dotProduct]
        try field_simp [ht]
        try ring
        try ring_nf
    have hP : ∀ (l : List F) (a : F),
        LUJac.P x (l ++ [a]) = LUJac.M x a * LUJac.P x l := by
      intro l a
      induction l with
      | nil => simp [LUJac.P]
      | cons c l ih =>
        simp only [List.cons_append, LUJac.P.eq_2]
        rw [ih, Matrix.mul_assoc]
    have hmain : ∀ (l : List F),
        (LUJac.P x l.reverse).map i * D
          = t ^ l.length • (D * (block l).map e) := by
      intro l
      induction l with
      | nil => simp [LUJac.P.eq_1, LUPhase.block.eq_def]
      | cons a v ih =>
        rw [List.reverse_cons, hP]
        rw [Matrix.map_mul]
        rw [Matrix.mul_assoc, ih]
        rw [Matrix.mul_smul]
        rw [← Matrix.mul_assoc]
        rw [hstep a]
        rw [Matrix.smul_mul]
        rw [Matrix.mul_assoc]
        have hmap : (edge a).map e * (block v).map e = (edge a * block v).map e := by
          rw [Matrix.map_mul]
        rw [hmap]
        rw [show edge a * block v = block (a :: v) from (LUPhase.block.eq_def (a :: v)).symm]
        simp [smul_smul, pow_succ, List.length_cons]
    let Dinv : Matrix (Fin 2) (Fin 2) (FractionRing F[X]) := !![t⁻¹,0;-t⁻¹,1]
    have hDD : D * Dinv = 1 := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
      all_goals try field_simp [ht]; try ring
    have hDinvD : Dinv * D = 1 := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
      all_goals try field_simp [ht]; try ring
    let A : Matrix (Fin 2) (Fin 2) (FractionRing F[X]) := (LUJac.P x w.reverse).map i
    let B : Matrix (Fin 2) (Fin 2) (FractionRing F[X]) := (block w).map e
    have hA : A = t ^ w.length • (D * B * Dinv) := by
      calc
        A = (A * D) * Dinv := by rw [Matrix.mul_assoc, hDD, Matrix.mul_one]
        _ = (t ^ w.length • (D * B)) * Dinv := by rw [hmain w]
        _ = t ^ w.length • ((D * B) * Dinv) := by rw [Matrix.smul_mul]
    have htraceD : (D * B * Dinv).trace = B.trace := by
      calc
        (D * B * Dinv).trace = (Dinv * (D * B)).trace :=
          Matrix.trace_mul_comm (D * B) Dinv
        _ = ((Dinv * D) * B).trace := by rw [← Matrix.mul_assoc]
        _ = B.trace := by rw [hDinvD, Matrix.one_mul]
    have hBtrace : B.trace = 1 := by
      calc
        B.trace = e ((block w) 0 0) + e ((block w) 1 1) := by
          simp [B, Matrix.trace_fin_two, Matrix.map_apply]
        _ = e ((block w) 0 0 + (block w) 1 1) := by rw [map_add]
        _ = e (cycle w) := by simp [LUPhase.cycle, Matrix.trace_fin_two]
        _ = 1 := by rw [hcycle, map_one]
    have htrA : A.trace = t ^ w.length := by
      rw [hA, Matrix.trace_smul, htraceD, hBtrace]
      simp
    have htrace_i : ((LUJac.P x w.reverse).map i).trace
        = i ((LUJac.P x w.reverse).trace) := by
      simp [Matrix.trace_fin_two, Matrix.map_apply, map_add]
    have htr_i : i ((LUJac.P x w.reverse).trace) = i (x ^ w.length) := by
      calc
        i ((LUJac.P x w.reverse).trace) = A.trace := htrace_i.symm
        _ = t ^ w.length := htrA
        _ = i (x ^ w.length) := by
          simp [t, map_pow]
    have hfinal := IsFractionRing.injective F[X] (FractionRing F[X])
      (by simpa only [i] using htr_i)
    simpa [List.length_reverse] using hfinal
