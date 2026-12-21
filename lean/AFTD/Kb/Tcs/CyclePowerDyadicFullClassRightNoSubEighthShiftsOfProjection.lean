import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassEdgeIntermediateRoot
import AFTD.Kb.Tcs.CyclePowerDyadicCornerCollisionOfProjection
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassRightNoHalfVertex
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassLeastShiftEdge

/-!
# cycle_power_dyadic_full_class_right_no_sub_eighth_shifts_of_projection

Topic: combinatorics   Node: 89541974301d

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

Write G = 2^j, E = G/2 and D = 8G. In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, let p be a full root. Assume for each n ≥ 1 with n+3=j that at exponent n+3 every class of every such model meeting the middle half contains both entire outer quarters or is the island [0,g) ∪ [3g,5g) ∪ [7g,8g), g = 2^n. Then for every 0 ≤ t < G and t < r < 2G, the class rooted at p+r misses the vertex p+4G+t.
-/

theorem cycle_power_dyadic_full_class_right_no_sub_eighth_shifts_of_projection (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (ih : ∀ n : ℕ, 1 ≤ n → n+3=j → ∀ y : ℤ → ℕ → Bool,
      (∀ p, cycle_power_dyadic_class_weight (n+3) (y p) =
        (Finset.range (2^(n+3))).sum (fun a => (y p a).toNat)) →
      (∀ l < n+3, ∀ v : ℤ, (Finset.range (2^l)).sum (fun a =>
        (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+2^(n+3)-2^l)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(n+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(n+3)-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true) →
      ∀ (q : ℤ) (a : ℕ), 2^(n+1) ≤ a → a < 3*2^(n+1) → y q a = true →
        (∀ c < 2^(n+1), y q c = true ∧ y q (c+3*2^(n+1)) = true) ∨
        (∀ b < 2^(n+3), y q b = (decide (b < 2^n) ||
          (decide (3*2^n ≤ b) && decide (b < 5*2^n)) || decide (7*2^n ≤ b))))
    (hfull : ∀ b < 2^(j+3), x p b = true)
    (t : ℕ) (ht : t < 2^j) (r : ℕ) (hr : t < r) (hr' : r < 2^(j+1)) :
    x (p+(r:ℤ)) (2^(j+2)+t-r) = false := by
  have eQ : (2:ℕ)^(j+1) = 2*2^j := by ring
  have eH : (2:ℕ)^(j+2) = 4*2^j := by ring
  induction t using Nat.strong_induction_on generalizing r with
  | h t recu =>
    by_cases he : t = 0
    · rw [he,Nat.add_zero]
      exact cycle_power_dyadic_full_class_right_no_half_vertex j x htight hexact hcover p hfull r (by omega) hr'
    cases h : x (p+(r:ℤ)) (2^(j+2)+t-r)
    · rfl
    exfalso
    rw [eH] at h
    have hmin : ∀ e s : ℕ, e < t → e < s → s < 2*2^j → x (p+(s:ℤ)) (4*2^j+e-s) = false := by
      intro e s he' hes hs
      rw [← eH]
      exact recu e he' (by omega) s hes (by omega)
    obtain ⟨bound,eq,b,hb,hb',h4,_⟩ := cycle_power_dyadic_full_class_least_shift_edge j x htight hexact hcover p
      (2^j) rfl (by omega) t r (by omega) ht hr (by omega) hfull hmin h
    have hj : 1 ≤ j := by
      by_contra! h'
      rw [show j=0 by omega] at ht
      norm_num at ht
      omega
    have pow : (2:ℕ)^j = 2*2^(j-1) := by rw [← pow_succ',Nat.sub_add_cancel hj]
    rw [eq,show 4*2^j+t-(2^j+t)=3*2^j by omega] at h
    obtain ⟨a,c,i,hi,hi',u,v⟩ := cycle_power_dyadic_full_class_edge_intermediate_root j x htight hexact hcover p
      (2^j) (2^(j-1)) rfl pow (by omega) t b (by omega) ht hb hb' hfull h4 h
    exact cycle_power_dyadic_corner_collision_of_projection (j+3) x htight hexact hcover
      (p+((2^(j-1)+t:ℕ):ℤ)) (j-1) (2^(j-1)) (by omega) rfl
      (fun n hn heq => ih n hn (by omega)) a c i hi hi' u v
