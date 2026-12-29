import AFTD.Prelude

/-!
# unicyclic_complete_symmetric_generating_function

Topic: information   Node: 34602ed9b8d3

Provenance: helper lemma. scout/2612-35983-the-geometry-of-exact-recovery-in-belief-propagation.md:8095

For any natural number q and any commutative ring R, the product of the polynomial factor ∏ i : Fin q, (1 - X i * X) and the generating function of complete homogeneous symmetric polynomials PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin q) R m) equals 1 in the formal power series ring (MvPolynomial (Fin q) R)⟦X⟧.
-/

open scoped BigOperators
open PowerSeries

private theorem unicyclic_complete_symmetric_generating_function_hsymm_fin_one
    (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial.hsymm (Fin 1) R m = (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ m := by
  classical
  rw [MvPolynomial.hsymm]
  simp only [Fintype.sum_unique]
  have hdef : (default : Sym (Fin 1) m) = Sym.replicate m (0 : Fin 1) :=
    Sym.eq_replicate_of_subsingleton (0 : Fin 1) default
  rw [hdef]
  simp [Sym.coe_replicate]

private theorem unicyclic_complete_symmetric_generating_function_split
    (R : Type*) [CommRing R] (n k : ℕ) :
    MvPolynomial.hsymm (Fin (n + 2)) R (k + 1) =
      MvPolynomial.X (0 : Fin (n + 2)) * MvPolynomial.hsymm (Fin (n + 2)) R k +
        MvPolynomial.rename (Fin.succ : Fin (n + 1) → Fin (n + 2))
          (MvPolynomial.hsymm (Fin (n + 1)) R (k + 1)) := by
  classical
  have h1 : (∑ s : {s : Sym (Fin (n + 2)) (k + 1) // (0 : Fin (n + 2)) ∈ s},
      ((s.1 : Multiset (Fin (n + 2))).map (MvPolynomial.X (R := R))).prod)
      = MvPolynomial.X (0 : Fin (n + 2)) * MvPolynomial.hsymm (Fin (n + 2)) R k := by
    calc
      (∑ s : {s : Sym (Fin (n + 2)) (k + 1) // (0 : Fin (n + 2)) ∈ s},
        ((s.1 : Multiset (Fin (n + 2))).map (MvPolynomial.X (R := R))).prod)
          = ∑ t : Sym (Fin (n + 2)) k,
              MvPolynomial.X (0 : Fin (n + 2)) *
                ((t : Multiset (Fin (n + 2))).map (MvPolynomial.X (R := R))).prod := by
        apply Fintype.sum_equiv (Sym.e1 (n := n + 1) (k := k))
        intro s
        have hs : (0 : Fin (n + 2)) ::ₛ (Sym.e1 (n := n + 1) (k := k) s) = s.1 :=
          Sym.cons_erase s.2
        rw [← hs]
        simp [Sym.coe_cons]
      _ = MvPolynomial.X (0 : Fin (n + 2)) *
            ∑ t : Sym (Fin (n + 2)) k,
              ((t : Multiset (Fin (n + 2))).map (MvPolynomial.X (R := R))).prod := by
        rw [Finset.mul_sum]
      _ = MvPolynomial.X (0 : Fin (n + 2)) * MvPolynomial.hsymm (Fin (n + 2)) R k := rfl
  have h2 : (∑ s : {s : Sym (Fin (n + 2)) (k + 1) // ¬ (0 : Fin (n + 2)) ∈ s},
      ((s.1 : Multiset (Fin (n + 2))).map (MvPolynomial.X (R := R))).prod)
      = MvPolynomial.rename (Fin.succ : Fin (n + 1) → Fin (n + 2))
          (MvPolynomial.hsymm (Fin (n + 1)) R (k + 1)) := by
    rw [MvPolynomial.hsymm]
    rw [map_sum]
    apply Fintype.sum_equiv (Sym.e2 (n := n) (k := k + 1))
    intro s
    let t : Sym (Fin (n + 1)) (k + 1) := Sym.e2 (n := n) (k := k + 1) s
    have hst : Sym.map (Fin.succAbove (0 : Fin (n + 2))) t = s.1 := by
      have hval := congrArg Subtype.val
        (Equiv.symm_apply_apply (Sym.e2 (n := n) (k := k + 1)) s)
      simpa [t, Sym.e2] using hval
    rw [← hst]
    simp only [Sym.coe_map, Fin.succAbove_zero, Multiset.map_map, Function.comp_def]
    rw [map_multiset_prod]
    simp [MvPolynomial.rename_X, t]
  change (∑ s : Sym (Fin (n + 2)) (k + 1),
      ((s : Multiset (Fin (n + 2))).map (MvPolynomial.X (R := R))).prod) = _
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun s : Sym (Fin (n + 2)) (k + 1) => (0 : Fin (n + 2)) ∈ s)
    (fun s => ((s : Multiset (Fin (n + 2))).map (MvPolynomial.X (R := R))).prod)]
  rw [h1, h2]

open scoped BigOperators in
open PowerSeries in
/-- Generating function identity relating the characteristic polynomial factors and complete homogeneous symmetric polynomials in the formal power series ring over an arbitrary commutative ring. -/
theorem unicyclic_complete_symmetric_generating_function (q : ℕ) {R : Type*} [CommRing R] :
    let P : (MvPolynomial (Fin q) R)⟦X⟧ :=
      ∏ i : Fin q, (1 - (PowerSeries.C (R := MvPolynomial (Fin q) R)) (MvPolynomial.X i) * (PowerSeries.X : (MvPolynomial (Fin q) R)⟦X⟧))
    let H : (MvPolynomial (Fin q) R)⟦X⟧ :=
      PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin q) R m)
    P * H = 1 := by
  classical
  dsimp only
  have hbase1 : (∏ i : Fin 1, (1 - PowerSeries.C (R := MvPolynomial (Fin 1) R) (MvPolynomial.X i) *
      (PowerSeries.X : (MvPolynomial (Fin 1) R)⟦X⟧))) *
      PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin 1) R m) = 1 := by
    have hprod : (∏ i : Fin 1, (1 - PowerSeries.C (R := MvPolynomial (Fin 1) R) (MvPolynomial.X i) *
        (PowerSeries.X : (MvPolynomial (Fin 1) R)⟦X⟧)))
        = 1 - PowerSeries.C (R := MvPolynomial (Fin 1) R) (MvPolynomial.X (0 : Fin 1)) *
          (PowerSeries.X : (MvPolynomial (Fin 1) R)⟦X⟧) := by
      rw [Fin.prod_univ_succ]
      simp
    rw [hprod]
    have hH : PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin 1) R m)
        = PowerSeries.mk (fun m => (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ m) := by
      simp only [unicyclic_complete_symmetric_generating_function_hsymm_fin_one]
    rw [hH]
    apply PowerSeries.ext
    intro m
    rcases m with _ | k
    · have h0 : (PowerSeries.coeff 0)
          ((1 - PowerSeries.C (R := MvPolynomial (Fin 1) R) (MvPolynomial.X (0 : Fin 1)) *
            PowerSeries.X : (MvPolynomial (Fin 1) R)⟦X⟧) *
            PowerSeries.mk (fun m => (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ m))
          = (PowerSeries.coeff 0)
            (PowerSeries.mk (fun m => (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ m)) := by
        simp [PowerSeries.coeff_zero_eq_constantCoeff]
      rw [h0, PowerSeries.coeff_mk, pow_zero, PowerSeries.coeff_one]
      simp
    · have hc : (PowerSeries.coeff (k + 1))
          ((1 - PowerSeries.C (R := MvPolynomial (Fin 1) R) (MvPolynomial.X (0 : Fin 1)) *
            PowerSeries.X : (MvPolynomial (Fin 1) R)⟦X⟧) *
            PowerSeries.mk (fun m => (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ m))
          = (PowerSeries.coeff (k + 1))
              (PowerSeries.mk (fun m => (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ m))
            - MvPolynomial.X (0 : Fin 1) * (PowerSeries.coeff k)
              (PowerSeries.mk (fun m => (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ m)) := by
        rw [sub_mul, one_mul, mul_assoc]
        simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      rw [hc, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        if_neg (Nat.succ_ne_zero k), pow_succ]
      ring
  have hstep : ∀ n : ℕ,
      (∏ i : Fin (n + 1), (1 - PowerSeries.C (R := MvPolynomial (Fin (n + 1)) R) (MvPolynomial.X i) *
        (PowerSeries.X : (MvPolynomial (Fin (n + 1)) R)⟦X⟧))) *
      PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin (n + 1)) R m) = 1 →
      (∏ i : Fin (n + 2), (1 - PowerSeries.C (R := MvPolynomial (Fin (n + 2)) R) (MvPolynomial.X i) *
        (PowerSeries.X : (MvPolynomial (Fin (n + 2)) R)⟦X⟧))) *
      PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin (n + 2)) R m) = 1 := by
    intro n ih
    let ρ : MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin (n + 2)) R :=
      (MvPolynomial.rename (Fin.succ : Fin (n + 1) → Fin (n + 2))).toRingHom
    have hA : (1 - PowerSeries.C (R := MvPolynomial (Fin (n + 2)) R) (MvPolynomial.X (0 : Fin (n + 2))) *
        (PowerSeries.X : (MvPolynomial (Fin (n + 2)) R)⟦X⟧)) *
        PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin (n + 2)) R m) =
        PowerSeries.map ρ (PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin (n + 1)) R m)) := by
      apply PowerSeries.ext
      intro m
      rcases m with _ | k
      · have h0 : (PowerSeries.coeff 0)
            ((1 - PowerSeries.C (R := MvPolynomial (Fin (n + 2)) R) (MvPolynomial.X (0 : Fin (n + 2))) *
              PowerSeries.X : (MvPolynomial (Fin (n + 2)) R)⟦X⟧) *
              PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin (n + 2)) R m))
            = (PowerSeries.coeff 0)
              (PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin (n + 2)) R m)) := by
          simp [PowerSeries.coeff_zero_eq_constantCoeff]
        rw [h0, PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mk,
          MvPolynomial.hsymm_zero, MvPolynomial.hsymm_zero, map_one]
      · have hc : (PowerSeries.coeff (k + 1))
            ((1 - PowerSeries.C (R := MvPolynomial (Fin (n + 2)) R) (MvPolynomial.X (0 : Fin (n + 2))) *
              PowerSeries.X : (MvPolynomial (Fin (n + 2)) R)⟦X⟧) *
              PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin (n + 2)) R m))
            = (PowerSeries.coeff (k + 1))
                (PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin (n + 2)) R m)) -
              MvPolynomial.X (0 : Fin (n + 2)) * (PowerSeries.coeff k)
                (PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin (n + 2)) R m)) := by
          rw [sub_mul, one_mul, mul_assoc]
          simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
        rw [hc, PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_mk,
          unicyclic_complete_symmetric_generating_function_split R n k, add_sub_cancel_left,
          PowerSeries.coeff_mk]
        rfl
    have hQ : (∏ i : Fin (n + 1), (1 - PowerSeries.C (R := MvPolynomial (Fin (n + 2)) R) (MvPolynomial.X i.succ) *
        (PowerSeries.X : (MvPolynomial (Fin (n + 2)) R)⟦X⟧)))
        = PowerSeries.map ρ (∏ i : Fin (n + 1), (1 - PowerSeries.C (R := MvPolynomial (Fin (n + 1)) R) (MvPolynomial.X i) *
        (PowerSeries.X : (MvPolynomial (Fin (n + 1)) R)⟦X⟧))) := by
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i hi
      simp [ρ, MvPolynomial.rename_X]
    rw [Fin.prod_univ_succ]
    rw [hQ]
    have hcomm : ((1 - PowerSeries.C (R := MvPolynomial (Fin (n + 2)) R) (MvPolynomial.X (0 : Fin (n + 2))) *
        (PowerSeries.X : (MvPolynomial (Fin (n + 2)) R)⟦X⟧)) *
        (PowerSeries.map ρ (∏ i : Fin (n + 1), (1 - PowerSeries.C (R := MvPolynomial (Fin (n + 1)) R) (MvPolynomial.X i) *
        (PowerSeries.X : (MvPolynomial (Fin (n + 1)) R)⟦X⟧))))) *
        PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin (n + 2)) R m)
        = PowerSeries.map ρ (∏ i : Fin (n + 1), (1 - PowerSeries.C (R := MvPolynomial (Fin (n + 1)) R) (MvPolynomial.X i) *
        (PowerSeries.X : (MvPolynomial (Fin (n + 1)) R)⟦X⟧))) *
        ((1 - PowerSeries.C (R := MvPolynomial (Fin (n + 2)) R) (MvPolynomial.X (0 : Fin (n + 2))) *
        (PowerSeries.X : (MvPolynomial (Fin (n + 2)) R)⟦X⟧)) *
        PowerSeries.mk (fun m => MvPolynomial.hsymm (Fin (n + 2)) R m)) := by
      ring
    rw [hcomm, hA, ← map_mul, ih, map_one]
  rcases q with _ | _ | n
  · rw [Fin.prod_univ_zero, one_mul]
    apply PowerSeries.ext
    intro m
    rcases m with _ | k
    · simp [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    · simp [PowerSeries.coeff_mk, PowerSeries.coeff_one, MvPolynomial.hsymm]
  · exact hbase1
  · induction n with
    | zero => exact hstep 0 hbase1
    | succ n ih => exact hstep (n + 1) ih
