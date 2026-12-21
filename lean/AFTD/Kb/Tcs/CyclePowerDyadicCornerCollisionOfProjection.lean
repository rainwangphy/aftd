import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicScaleVertexRules
import AFTD.Kb.Tcs.CyclePowerDyadicCornerCollisionDescends
import AFTD.Kb.Tcs.CyclePowerDyadicCornerCollisionSmall
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjection
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjectionModel
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandBlockNeighbourhoodThreeOfOuterFull

/-!
# cycle_power_dyadic_corner_collision_of_projection

Topic: combinatorics   Node: 0f710a246875

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper toward cycle_power_dyadic_full_class_right_no_inner_offset in the count-free integer model.

In a tight integer Boolean class model with exact dyadic ownership and ordinary pair coverage, let E = 2^k < D = 2^m. Assume for each n ≥ 1 with n+2=k that at exponent n+3 every class of every such model meeting the middle half contains both entire outer quarters or is the island [0,g) ∪ [3g,5g) ∪ [7g,8g), g = 2^n. If the class at p contains offsets E−1 and D−E, no class rooted at p+i with 0 < i < E contains both p+E and p+D−1.
-/

theorem cycle_power_dyadic_corner_collision_of_projection (m : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (k E : ℕ) (hk : k < m) (he : E = 2^k)
    (ih : ∀ n : ℕ, 1 ≤ n → n+2=k → ∀ y : ℤ → ℕ → Bool,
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
    (h0 : x p (E-1) = true) (h1 : x p (2^m-E) = true)
    (i : ℕ) (hi : 0 < i) (hi' : i < E)
    (hu : x (p+(i:ℤ)) (E-i) = true)
    (hv : x (p+(i:ℤ)) (2^m-1-i) = true) : False := by
  by_cases sm : E ≤ 4
  · exact cycle_power_dyadic_corner_collision_small m x htight hexact hcover p k E hk he sm h0 h1 i hi hi' hu hv
  have hk' : 3 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at he <;> omega
  obtain ⟨n,hn⟩ : ∃ n : ℕ, n+2=k := ⟨k-2,by omega⟩
  have dm : 0 < (2:ℕ)^m := by positivity
  have e : E=4*2^n := by rw [he,← hn]; ring
  have en : (2:ℕ)^(n+1)=2*2^n := by ring
  obtain ⟨bound,corner,_,_⟩ := cycle_power_dyadic_corner_collision_descends m x htight hexact hcover p k E hk he h0 i hi hi' hu hv
  let y := fun q : ℤ => cycle_power_dyadic_outer_projection m (n+2) (x q)
  have pr := cycle_power_dyadic_outer_projection_model (m-1) (n+2) (by omega) x
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at pr
  obtain ⟨yt,ye,yc⟩ := pr htight hexact hcover
  have shape := ih n (by omega) hn y yt ye yc
  have same (q : ℤ) (a : ℕ) (ha : a < E) : y q a = x q a := by
    simp only [y,cycle_power_dyadic_outer_projection,if_pos (show a < 2^(n+2) by rw [hn,← he]; exact ha)]
  have corner0 : y p (E-1) = true := by rwa [same p _ (by omega)]
  rcases shape p (E-1) (by omega) (by omega) corner0 with full | island
  · obtain ⟨l,hl,hl',hlow,hup⟩ := rt1f_rank (n+1) (i+1) (by omega) (by omega)
    have s := Nat.pow_le_pow_right (by norm_num : 0 < 2) hl'
    have el : (2:ℕ)^l = 2*2^(l-1) := by rw [← pow_succ',Nat.sub_add_cancel hl]
    obtain ⟨_,last,sc⟩ := cycle_power_dyadic_scale_vertex_rules m x htight hexact hcover p (2^m) rfl (by omega)
    obtain ⟨lo,_,own⟩ := sc l (2^l) hl (by omega) rfl
    have c := (full (2^l-1) (by omega)).1
    rw [same _ _ (by omega)] at c
    have d := lo i (2^l-1) (2^m-1) (by omega) (by omega) (by omega) (by omega) hv
    have := own i 0 (2^l-1) (2^m-1) (by omega) (by omega) (by omega) (by omega)
      (by omega) d hv (by simpa using c) (by simpa using last 0)
    omega
  · have two := (rt1f_two n (by omega) y yt ye yc shape p island).1 (2^n-1) (by omega)
    have bad := two.1
    rw [same _ _ (by omega),show 2^n+(2^n-1)=E/2-1 by omega,
      show (2:ℤ)*2^n=((E/2:ℕ):ℤ) by rw [show E/2=2*2^n by omega]; push_cast; rfl] at bad
    exact Bool.false_ne_true (bad.symm.trans corner)
