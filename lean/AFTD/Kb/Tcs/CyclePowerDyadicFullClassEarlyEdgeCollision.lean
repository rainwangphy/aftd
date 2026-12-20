import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicEighthVertexRules

/-!
# cycle_power_dyadic_full_class_early_edge_collision

Topic: combinatorics   Node: c5dcdd474894

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

Write G = 2^j, Q = 2G, H = 4G and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, let G ≥ 2 and p be full, with 1 ≤ t and 2t < G. If some p+b with Q ≤ b < Q+t contains both p+H+t−1 and p+D+t, the class at p+G+t cannot contain offset 3G.
-/

theorem cycle_power_dyadic_full_class_early_edge_collision (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G)
    (t b : ℕ) (ht : 1 ≤ t) (ht' : 2*t < G) (hb : 2*G ≤ b) (hb' : b < 2*G+t)
    (hfull : ∀ a < 2^(j+3), x p a = true)
    (h4 : x (p+(b:ℤ)) (4*G+t-1-b) = true)
    (h8 : x (p+(b:ℤ)) (8*G+t-b) = true)
    (hT : x (p+((G+t:ℕ):ℤ)) (3*G) = true) : False := by
  have eQ : (2:ℕ)^(j+1) = 2*G := by rw [hG]; ring
  have eH : (2:ℕ)^(j+2) = 4*G := by rw [hG]; ring
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
  obtain ⟨cov,last,sc⟩ := cycle_power_dyadic_eighth_vertex_rules j x htight hexact hcover p G hG hg
  obtain ⟨lH,hH,oH⟩ := sc (4*G) (by omega)
  obtain ⟨lQ,hQ,oQ⟩ := sc (2*G) (by omega)
  obtain ⟨lG,hL,oG⟩ := sc G (by omega)
  have F (v : ℕ) (hv : v < 8*G) : X 0 v := by simpa [X] using hfull v (by omega)
  have b8 := hH b (4*G+t-1) (8*G+t-1) (by omega) (by omega) (by omega) (by omega) h4
  have T4 : X (G+t) (4*G+t) := by
    change x _ _ = _
    rwa [show 4*G+t-(G+t) = 3*G by omega]
  have T8 := hH (G+t) (4*G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) T4
  have T1 := lG (G+t) (G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) T8
  obtain ⟨v,hv⟩ : ∃ v : ℕ, 2*v = 3*G+2*t := by
    have hj : 1 ≤ j := by
      by_contra! h
      rw [show j=0 by omega] at hG
      norm_num at hG
      omega
    have he : G = 2*2^(j-1) := by rw [hG, ← pow_succ', Nat.sub_add_cancel hj]
    exact ⟨3*2^(j-1)+t,by omega⟩
  have bound (z s : ℕ) (hz : t-1 ≤ z) (hz' : z ≤ t) (hs : s ≤ v) (hs' : z < s)
      (u : X s v) (w : X s (8*G+z)) : v < s+G ∧ s ≤ G+z := by
    constructor
    · by_contra! h
      have y := hQ s v (v+6*G) (by omega) (by omega) (by omega) (by omega) u
      have := oQ s 0 v (v+6*G) (by omega) (by omega) (by omega) (by omega) (by omega)
        u y (F _ (by omega)) (F _ (by omega))
      omega
    · by_contra! h
      have bZ : X b (8*G+z) := by
        rcases (show z = t-1 ∨ z=t by omega) with he | he
        · rw [show 8*G+z=8*G+t-1 by omega]; exact b8
        · rw [he]; exact h8
      have y := lQ s (2*G+z) (8*G+z) (by omega) (by omega) (by omega) (by omega) w
      have f := lQ b (2*G+z) (8*G+z) (by omega) (by omega) (by omega) (by omega) bZ
      have := oQ s b (2*G+z) (8*G+z) (by omega) (by omega) (by omega) (by omega) (by omega)
        y w f bZ
      omega
  obtain ⟨s,hs,hs',u,w⟩ := cov v (8*G+t) (by omega) (by omega) (by omega)
  obtain ⟨a,ha,ha',u',w'⟩ := cov v (8*G+(t-1)) (by omega) (by omega) (by omega)
  obtain ⟨h1,h2⟩ := bound t s (by omega) (by omega) hs (by omega) u w
  obtain ⟨h3,h4'⟩ := bound (t-1) a (by omega) (by omega) ha (by omega) u' w'
  have y := lG s (G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega) w
  have es := oG s (G+t) (G+t) (8*G+t) (by omega) (by omega) (by omega) (by omega)
    (by omega) y w T1 T8
  have f := hL s v (v+7*G) (by omega) (by omega) (by omega) (by omega) u
  have f' := hL a v (v+7*G) (by omega) (by omega) (by omega) (by omega) u'
  have := oG s a v (v+7*G) (by omega) (by omega) (by omega) (by omega) (by omega)
    u f u' f'
  omega
