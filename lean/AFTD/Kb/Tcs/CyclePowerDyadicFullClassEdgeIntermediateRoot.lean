import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassEdgeCorners
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassEdgeFinalCover

/-!
# cycle_power_dyadic_full_class_edge_intermediate_root

Topic: combinatorics   Node: 87d9ab5228dc

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

Write G = 2^j, E = G/2 and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, let G ≥ 2, 1 ≤ t < G, and let p be full. Suppose the root p+b with 2G ≤ b < 2G+t contains p+4G+t−1 and the root p+G+t contains offset 3G. If E ≤ t then, with S=p+E+t, the class at S contains offsets E−1 and D−E, and some S+i with 0 < i < E contains S+E and S+D−1.
-/

theorem cycle_power_dyadic_full_class_edge_intermediate_root (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G E : ℕ) (hG : G = 2^j) (hE : G = 2*E) (hg : 2 ≤ G)
    (t b : ℕ) (ht : E ≤ t) (ht' : t < G) (hb : 2*G ≤ b) (hb' : b < 2*G+t)
    (hfull : ∀ a < 2^(j+3), x p a = true)
    (h4 : x (p+(b:ℤ)) (4*G+t-1-b) = true)
    (hT : x (p+((G+t:ℕ):ℤ)) (3*G) = true) :
    let S := p+((E+t:ℕ):ℤ)
    x S (E-1) = true ∧ x S (2^(j+3)-E) = true ∧
      ∃ i : ℕ, 0 < i ∧ i < E ∧ x (S+(i:ℤ)) (E-i) = true ∧
        x (S+(i:ℤ)) (2^(j+3)-1-i) = true := by
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p+(r:ℤ)) (v-r) = true
  obtain ⟨cov,_,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have full (v : ℕ) (hv : v < 8*G) : X 0 v := by simpa [X] using hfull v (by omega)
  obtain ⟨T8,no,sL,sH,no'⟩ := cycle_power_dyadic_full_class_edge_corners j x htight hexact hcover p
    G E hG hE hg t b (by omega) ht' hb hb' hfull h4 hT
  have T1 := lG (G+t) (G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) T8
  have block := cycle_power_dyadic_full_class_edge_final_cover j x htight hexact hcover p
    G E hG hE hg t ht ht' hfull no sL no'
  have forbid (a : ℕ) (ha : t < a) (u : X a (G+t)) : E+t < a := by
    by_contra! h
    have w := hL a (G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) u
    have := oG a (G+t) (G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega)
      (by omega) u w T1 T8
    omega
  have mid : ∃ a : ℕ, E+t < a ∧ a < G+t ∧ X a (G+t) ∧ X a (E+t+8*G-1) := by
    by_cases eq : t=E
    · obtain ⟨a,ha,ha',u,w⟩ := cov (G+t) (E+t+8*G-1) (by omega) (by omega) (by omega)
      have h := forbid a (by omega) u
      refine ⟨a,h,?_,u,w⟩
      by_contra! h'
      have v := lG a (G+E+t-1) (E+t+8*G-1) (by omega) (by omega) (by omega) (by omega) w
      rw [show a=G+t by omega] at v
      exact block v (fun h => by omega)
    obtain ⟨a,ha,ha',u,w⟩ := cov (G+t) (8*G+t-E-1) (by omega) (by omega) (by omega)
    have gt : t < a := by
      by_contra! h
      have y := hQ a (G+t) (7*G+t) (by omega) (by omega) (by omega) (by omega) u
      have := oQ a 0 (G+t) (7*G+t) (by omega) (by omega) (by omega) (by omega)
        (by omega) u y (full _ (by omega)) (full _ (by omega))
      omega
    have h := forbid a gt u
    have v := lQ a (G+E+t-1) (8*G+t-E-1) (by omega) (by omega) (by omega) (by omega) w
    have h' : a < G+t := by
      by_contra! h'
      rw [show a=G+t by omega] at v w
      exact block v (fun _ => w)
    have y := hL a (G+E+t-1) (E+t+8*G-1) (by omega) (by omega) (by omega) (by omega) v
    exact ⟨a,h,h',u,y⟩
  obtain ⟨a,ha,ha',u,w⟩ := mid
  dsimp only
  refine ⟨?_,?_,a-(E+t),by omega,by omega,?_,?_⟩
  · rw [show E-1=G+t-1-(E+t) by omega]
    exact sL
  · rw [show 2^(j+3)-E=8*G+t-(E+t) by omega]
    exact sH
  · rw [show p+((E+t:ℕ):ℤ)+((a-(E+t):ℕ):ℤ)=p+(a:ℤ) by omega,
      show E-(a-(E+t))=G+t-a by omega]
    exact u
  · rw [show p+((E+t:ℕ):ℤ)+((a-(E+t):ℕ):ℤ)=p+(a:ℤ) by omega,
      show 2^(j+3)-1-(a-(E+t))=E+t+8*G-1-a by omega]
    exact w
