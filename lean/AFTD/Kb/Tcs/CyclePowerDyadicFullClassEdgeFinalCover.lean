import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicScaleVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules

/-!
# cycle_power_dyadic_full_class_edge_final_cover

Topic: combinatorics   Node: 11da0748fb47

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

Write G = 2^j, E = G/2 and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, take a full class at p, G ≥ 2 and E ≤ t < G. Relative to p suppose roots G+t and E+t both miss D+t−1 and E+t contains G+t−1. Then G+t cannot contain G+E+t−1 together with D+t−E−1, with the second requirement dropped at t=E.
-/

theorem cycle_power_dyadic_full_class_edge_final_cover (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G E : ℕ) (hG : G = 2^j) (hE : G = 2*E) (hg : 2 ≤ G)
    (t : ℕ) (ht : E ≤ t) (ht' : t < G)
    (hfull : ∀ a < 2^(j+3), x p a = true) :
    let X := fun r v : ℕ => x (p+(r:ℤ)) (v-r) = true
    ¬ X (G+t) (8*G+t-1) → X (E+t) (G+t-1) → ¬ X (E+t) (8*G+t-1) →
    X (G+t) (G+E+t-1) → (t > E → X (G+t) (8*G+t-E-1)) → False := by
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p+(r:ℤ)) (v-r) = true
  intro X' no sL no' tv th
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have full (v : ℕ) (hv : v < 8*G) : X 0 v := by simpa [X] using hfull v (by omega)
  let v := G+E+t-1
  have ev : v = G+E+t-1 := rfl
  obtain ⟨a,ha,ha',u,w⟩ := cov v (8*G+t-1) (by omega) (by omega) (by omega)
  have big : E+t < a := by
    by_contra! h
    by_cases h' : a = E+t
    · subst a
      exact no' w
    have y := hQ a v (8*G+t-E-1) (by omega) (by omega) (by omega) (by omega) u
    by_cases eq : t=E
    · have := oQ a 0 v (8*G+t-E-1) (by omega) (by omega) (by omega) (by omega)
        (by omega) u y (full _ (by omega)) (full _ (by omega))
      omega
    have := oQ a (G+t) v (8*G+t-E-1) (by omega) (by omega) (by omega) (by omega)
      (by omega) u y tv (th (by omega))
    omega
  have diff : a ≠ G+t := by
    intro eq
    subst a
    exact no w
  have hj : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega] at hG
    norm_num at hG
    omega
  have ek : E=2^(j-1) := by
    have ee : G=2*2^(j-1) := by rw [hG,← pow_succ',Nat.sub_add_cancel hj]
    omega
  have hh : 1 ≤ j-1 := by
    by_contra! h
    rw [show j-1=0 by omega] at ek
    norm_num at ek
    omega
  obtain ⟨_,_,more⟩ := cycle_power_dyadic_scale_vertex_rules (j+3) x htight hexact hcover p (8*G) eD.symm (by omega)
  obtain ⟨_,_,oE⟩ := more (j-1) E hh (by omega) ek
  by_cases h : a < G+t
  · have left := lG a (G+t-1) (8*G+t-1) (by omega) (by omega) (by omega) (by omega) w
    have right := hL a v (E+t+8*G-1) (by omega) (by omega) (by omega) (by omega) u
    have := oE a (E+t) (G+t-1) (E+t+8*G-1) (by omega) (by omega) (by omega)
      (by omega) (by omega) left right sL (last _)
    omega
  · have left := lQ a (2*G+t-1) (8*G+t-1) (by omega) (by omega) (by omega) (by omega) w
    have right := hL a (2*G+t-1) (G+t+8*G-1) (by omega) (by omega) (by omega) (by omega) left
    have := oE a (G+t) v (G+t+8*G-1) (by omega) (by omega) (by omega) (by omega)
      (by omega) u right tv (last _)
    omega
