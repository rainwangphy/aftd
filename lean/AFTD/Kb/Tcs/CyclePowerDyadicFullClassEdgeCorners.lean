import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules

/-!
# cycle_power_dyadic_full_class_edge_corners

Topic: combinatorics   Node: 7abbee21e874

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

Write G = 2^j, E = G/2 and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, let G ≥ 2, 1 ≤ t < G, and let p be full. Suppose the root p+b with 2G ≤ b < 2G+t contains p+4G+t−1 and the root p+G+t contains offset 3G. Then both roots p+G+t and p+E+t contain p+D+t and miss p+D+t−1, and p+E+t contains p+G+t−1.
-/

theorem cycle_power_dyadic_full_class_edge_corners (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G E : ℕ) (hG : G = 2^j) (hE : G = 2*E) (hg : 2 ≤ G)
    (t b : ℕ) (ht : 1 ≤ t) (ht' : t < G) (hb : 2*G ≤ b) (hb' : b < 2*G+t)
    (hfull : ∀ a < 2^(j+3), x p a = true)
    (h4 : x (p+(b:ℤ)) (4*G+t-1-b) = true)
    (hT : x (p+((G+t:ℕ):ℤ)) (3*G) = true) :
    let X := fun r v : ℕ => x (p+(r:ℤ)) (v-r) = true
    X (G+t) (8*G+t) ∧ ¬ X (G+t) (8*G+t-1) ∧
    X (E+t) (G+t-1) ∧ X (E+t) (8*G+t) ∧ ¬ X (E+t) (8*G+t-1) := by
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p+(r:ℤ)) (v-r) = true
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨_,hH,_⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have full (v : ℕ) (hv : v < 8*G) : X 0 v := by simpa [X] using hfull v (by omega)
  have T4 : X (G+t) (4*G+t) := by
    unfold X
    rwa [show 4*G+t-(G+t) = 3*G by omega]
  have T8 := hH (G+t) (4*G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) T4
  have T1 := lG (G+t) (G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) T8
  have no : ¬ X (G+t) (8*G+t-1) := by
    intro H
    have b8 := hH b (4*G+t-1) (8*G+t-1) (by omega) (by omega) (by omega) (by omega) h4
    have b2 := lQ b (2*G+t-1) (8*G+t-1) (by omega) (by omega) (by omega) (by omega) b8
    have T2 := lQ (G+t) (2*G+t-1) (8*G+t-1) (by omega) (by omega) (by omega) (by omega) H
    have := oQ b (G+t) (2*G+t-1) (8*G+t-1) (by omega) (by omega) (by omega) (by omega)
      (by omega) b2 b8 T2 H
    omega
  refine ⟨T8,no,?_⟩
  obtain ⟨a,ha,ha',u,v⟩ := cov (G+t) (8*G+t-1) (by omega) (by omega) (by omega)
  have big : E+t < a := by
    by_contra! h
    by_cases y : a ≤ t
    · have w := hQ a (G+t) (7*G+t) (by omega) (by omega) (by omega) (by omega) u
      have := oQ a 0 (G+t) (7*G+t) (by omega) (by omega) (by omega) (by omega)
        (by omega) u w (full _ (by omega)) (full _ (by omega))
      omega
    have w := hL a (G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) u
    have := oG a (G+t) (G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega)
      (by omega) u w T1 T8
    omega
  have small : a < G+t := by
    by_contra! h
    exact no (by rwa [show G+t = a by omega])
  have u' := lG a (G+t-1) (8*G+t-1) (by omega) (by omega) (by omega) (by omega) v
  obtain ⟨r,hr,hr',z,w⟩ := cov (G+t-1) (8*G+t) (by omega) (by omega) (by omega)
  have mid : r=E+t := by
    rcases lt_trichotomy r (E+t) with h|h|h
    · have w' := hL r (G+t-1) (8*G+t-1) (by omega) (by omega) (by omega) (by omega) z
      have := oG r a (G+t-1) (8*G+t-1) (by omega) (by omega) (by omega) (by omega)
        (by omega) z w' u' v
      omega
    · exact h
    · have z' := lG r (G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) w
      have := oG r (G+t) (G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega)
        (by omega) z' w T1 T8
      omega
  subst r
  refine ⟨z,w,?_⟩
  intro q
  have := oG (E+t) a (G+t-1) (8*G+t-1) (by omega) (by omega) (by omega) (by omega)
    (by omega) z q u' v
  omega
