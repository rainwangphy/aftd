import AFTD.Prelude
import AFTD.Kb.Tcs.IsAbelianCayleyHost
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# square_grid_zmod_is_abelian_cayley_host

Topic: graphs   Node: 9f2164791632

Provenance: formalization of a published result. Source: arXiv:2611.38607 Proposition 4.4

For all integers r ≥ 3, the cyclic group ZMod (r * (r + 2)) is an abelian Cayley host for the square grid graph SimpleGraph.pathGraph r □ SimpleGraph.pathGraph r.
-/

lemma bound_D_minus_k (r : ℕ) (hr : 3 ≤ r) (di dj k : ℤ)
  (hdi : |di| ≤ (r : ℤ) - 1) (hdj : |dj| ≤ (r : ℤ) - 1)
  (hk : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = r + 1 ∨ k = -(r + 1 : ℤ)) :
  |di + (r + 1) * dj - k| < ((r * (r + 2) : ℕ) : ℤ) := by
  have hr_pos : 0 < (r : ℤ) := by omega
  have hdi' := abs_le.mp hdi
  have hdj' := abs_le.mp hdj
  have : ((r * (r + 2) : ℕ) : ℤ) = (r : ℤ) * (r : ℤ) + 2 * (r : ℤ) := by push_cast; ring
  rw [this]
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
  · rw [abs_lt]
    constructor <;> nlinarith

lemma int_eq_of_mod_eq (N : ℕ) (D k : ℤ) (hN : 0 < N)
  (hbound : |D - k| < (N : ℤ))
  (hmod : (D : ZMod N) = (k : ZMod N)) : D = k := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmod
  obtain ⟨m, hm⟩ := hmod
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · have : k - D ≤ - (N : ℤ) := by
      calc k - D = (N : ℤ) * m := hm
      _ ≤ (N : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      _ = - (N : ℤ) := by ring
    have : -(N : ℤ) < k - D := by
      have := abs_lt.mp (by rwa [abs_sub_comm] at hbound)
      omega
    omega
  · omega
  · have : (N : ℤ) ≤ k - D := by
      calc (N : ℤ) = (N : ℤ) * 1 := by ring
      _ ≤ (N : ℤ) * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      _ = k - D := hm.symm
    have : k - D < (N : ℤ) := by
      have := abs_lt.mp (by rwa [abs_sub_comm] at hbound)
      omega
    omega

lemma D_zero (r : ℕ) (hr : 3 ≤ r) (di dj : ℤ)
  (hdi : |di| ≤ (r : ℤ) - 1) (hdj : |dj| ≤ (r : ℤ) - 1)
  (heq : di + (r + 1) * dj = 0) : di = 0 ∧ dj = 0 := by
  have : 0 < (r : ℤ) := by omega
  have hdi' := abs_le.mp hdi
  have hdj' := abs_le.mp hdj
  have hdj0 : dj = 0 := by
    rcases lt_trichotomy dj 0 with hj_neg | hj_zero | hj_pos
    · exfalso
      have : di ≥ (r : ℤ) + 1 := by
        calc di = - (r + 1) * dj := by linarith
        _ ≥ - (r + 1) * (-1) := by nlinarith
        _ = (r : ℤ) + 1 := by ring
      omega
    · exact hj_zero
    · exfalso
      have : di ≤ - (r : ℤ) - 1 := by
        calc di = - (r + 1) * dj := by linarith
        _ ≤ - (r + 1) * 1 := by nlinarith
        _ = - (r : ℤ) - 1 := by ring
      omega
  refine ⟨by rw [hdj0, mul_zero, add_zero] at heq; exact heq, hdj0⟩

lemma diff_cases (r : ℕ) (hr : 3 ≤ r) (di dj : ℤ)
  (hdi : |di| ≤ (r : ℤ) - 1) (hdj : |dj| ≤ (r : ℤ) - 1) :
  (di + (r + 1) * dj = 1 ∨ di + (r + 1) * dj = -1 ∨
   di + (r + 1) * dj = r + 1 ∨ di + (r + 1) * dj = -(r + 1 : ℤ)) ↔
  ((di = 1 ∨ di = -1) ∧ dj = 0) ∨ (di = 0 ∧ (dj = 1 ∨ dj = -1)) := by
  have : 0 < (r : ℤ) := by omega
  have hdi' := abs_le.mp hdi
  have hdj' := abs_le.mp hdj
  constructor
  · rintro (h | h | h | h)
    · rcases lt_trichotomy dj 0 with hj_neg | rfl | hj_pos
      · exfalso
        have : di ≥ (r : ℤ) + 2 := by
          calc di = 1 - (r + 1) * dj := by linarith
          _ ≥ 1 - (r + 1) * (-1) := by nlinarith
          _ = (r : ℤ) + 2 := by ring
        omega
      · left; refine ⟨Or.inl ?_, rfl⟩; linarith
      · exfalso
        have : di ≤ - (r : ℤ) := by
          calc di = 1 - (r + 1) * dj := by linarith
          _ ≤ 1 - (r + 1) * 1 := by nlinarith
          _ = - (r : ℤ) := by ring
        omega
    · rcases lt_trichotomy dj 0 with hj_neg | rfl | hj_pos
      · exfalso
        have : di ≥ (r : ℤ) := by
          calc di = -1 - (r + 1) * dj := by linarith
          _ ≥ -1 - (r + 1) * (-1) := by nlinarith
          _ = (r : ℤ) := by ring
        omega
      · left; refine ⟨Or.inr ?_, rfl⟩; linarith
      · exfalso
        have : di ≤ - (r : ℤ) - 2 := by
          calc di = -1 - (r + 1) * dj := by linarith
          _ ≤ -1 - (r + 1) * 1 := by nlinarith
          _ = - (r : ℤ) - 2 := by ring
        omega
    · rcases lt_trichotomy dj 1 with hj_lt | rfl | hj_gt
      · exfalso
        have : di ≥ (r : ℤ) + 1 := by
          calc di = (r + 1 : ℤ) - (r + 1) * dj := by linarith
          _ ≥ (r + 1 : ℤ) - (r + 1) * 0 := by nlinarith
          _ = (r : ℤ) + 1 := by ring
        omega
      · right; refine ⟨by linarith, Or.inl rfl⟩
      · exfalso
        have : di ≤ - (r : ℤ) - 1 := by
          calc di = (r + 1 : ℤ) - (r + 1) * dj := by linarith
          _ ≤ (r + 1 : ℤ) - (r + 1) * 2 := by nlinarith
          _ = - (r : ℤ) - 1 := by ring
        omega
    · rcases lt_trichotomy dj (-1) with hj_lt | rfl | hj_gt
      · exfalso
        have : di ≥ (r : ℤ) + 1 := by
          calc di = - (r + 1 : ℤ) - (r + 1) * dj := by linarith
          _ ≥ - (r + 1 : ℤ) - (r + 1) * (-2) := by nlinarith
          _ = (r : ℤ) + 1 := by ring
        omega
      · right; refine ⟨by linarith, Or.inr rfl⟩
      · exfalso
        have : di ≤ - (r : ℤ) - 1 := by
          calc di = - (r + 1 : ℤ) - (r + 1) * dj := by linarith
          _ ≤ - (r + 1 : ℤ) - (r + 1) * 0 := by nlinarith
          _ = - (r : ℤ) - 1 := by ring
        omega
  · rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · left; ring
    · right; left; ring
    · right; right; left; ring
    · right; right; right; ring

lemma adj_iff_di_dj (r : ℕ) (u v : Fin r × Fin r) :
  (SimpleGraph.pathGraph r □ SimpleGraph.pathGraph r).Adj u v ↔
  let di : ℤ := (v.1.val : ℤ) - (u.1.val : ℤ)
  let dj : ℤ := (v.2.val : ℤ) - (u.2.val : ℤ)
  ((di = 1 ∨ di = -1) ∧ dj = 0) ∨ (di = 0 ∧ (dj = 1 ∨ dj = -1)) := by
  dsimp
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      refine ⟨?_, by rw [h2]; ring⟩
      rcases h1 with h | h
      · left; omega
      · right; omega
    · right
      refine ⟨by rw [h2]; ring, ?_⟩
      rcases h1 with h | h
      · left; omega
      · right; omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      refine ⟨?_, Fin.ext (by omega)⟩
      rcases h1 with h | h
      · left; omega
      · right; omega
    · right
      refine ⟨?_, Fin.ext (by omega)⟩
      rcases h2 with h | h
      · left; omega
      · right; omega

lemma S_symm (N : ℕ) (r : ℕ) (x : ZMod N)
  (S : Set (ZMod N))
  (hS : S = {((1 : ℤ) : ZMod N), ((-1 : ℤ) : ZMod N), (((r + 1 : ℤ) : ℤ) : ZMod N), (((-(r + 1 : ℤ)) : ℤ) : ZMod N)}) :
  x ∈ S ↔ -x ∈ S := by
  subst hS
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · right; left; push_cast; ring
    · left; push_cast; ring
    · right; right; right; push_cast; ring
    · right; right; left; push_cast; ring
  · rintro (h | h | h | h)
    · rw [← neg_neg x, h]; right; left; push_cast; ring
    · rw [← neg_neg x, h]; left; push_cast; ring
    · rw [← neg_neg x, h]; right; right; right; push_cast; ring
    · rw [← neg_neg x, h]; right; right; left; push_cast; ring

/-- Proposition 4.4 of arXiv:2611.38607: the cyclic group ZMod (r * (r + 2)) is an abelian Cayley host for the square grid graph P_r □ P_r for all r ≥ 3. -/
theorem square_grid_zmod_is_abelian_cayley_host (r : ℕ) (hr : 3 ≤ r) :
    is_abelian_cayley_host (SimpleGraph.pathGraph r □ SimpleGraph.pathGraph r) (ZMod (r * (r + 2))) := by
  set N := r * (r + 2)
  set S : Set (ZMod N) := {((1 : ℤ) : ZMod N), ((-1 : ℤ) : ZMod N), (((r + 1 : ℤ) : ℤ) : ZMod N), (((-(r + 1 : ℤ)) : ℤ) : ZMod N)}
  use S
  have hN : 0 < N := by dsimp [N]; nlinarith
  set f : Fin r × Fin r → ZMod N := fun p => (p.1.val : ℤ) + (r + 1 : ℤ) * (p.2.val : ℤ)
  have hf_inj : Function.Injective f := by
    intro u v h
    have hu1 := u.1.isLt; have hu2 := u.2.isLt
    have hv1 := v.1.isLt; have hv2 := v.2.isLt
    set di : ℤ := (v.1.val : ℤ) - (u.1.val : ℤ)
    set dj : ℤ := (v.2.val : ℤ) - (u.2.val : ℤ)
    have hdi : |di| ≤ (r : ℤ) - 1 := by rw [abs_le]; constructor <;> omega
    have hdj : |dj| ≤ (r : ℤ) - 1 := by rw [abs_le]; constructor <;> omega
    have hsub : f v - f u = 0 := by rw [h, sub_self]
    have hdiff : f v - f u = ((di + (r + 1) * dj : ℤ) : ZMod N) := by
      dsimp [f, di, dj]; push_cast; ring
    rw [hdiff] at hsub
    have hbound := bound_D_minus_k r hr di dj 0 hdi hdj (Or.inl rfl)
    have hD0 : di + (r + 1) * dj = 0 := by
      have hcast : ((0 : ℤ) : ZMod N) = 0 := by simp
      rw [← hcast] at hsub
      exact int_eq_of_mod_eq N (di + (r + 1) * dj) 0 hN hbound hsub
    have ⟨hdi0, hdj0⟩ := D_zero r hr di dj hdi hdj hD0
    have h1 : u.1 = v.1 := Fin.ext (by dsimp [di] at hdi0; omega)
    have h2 : u.2 = v.2 := Fin.ext (by dsimp [dj] at hdj0; omega)
    exact Prod.ext h1 h2
  have hadj : ∀ {u v : Fin r × Fin r},
      (SimpleGraph.addCayley S).Adj (f u) (f v) ↔ (SimpleGraph.pathGraph r □ SimpleGraph.pathGraph r).Adj u v := by
    intro u v
    have hu1 := u.1.isLt; have hu2 := u.2.isLt
    have hv1 := v.1.isLt; have hv2 := v.2.isLt
    set di : ℤ := (v.1.val : ℤ) - (u.1.val : ℤ)
    set dj : ℤ := (v.2.val : ℤ) - (u.2.val : ℤ)
    have hdi : |di| ≤ (r : ℤ) - 1 := by rw [abs_le]; constructor <;> omega
    have hdj : |dj| ≤ (r : ℤ) - 1 := by rw [abs_le]; constructor <;> omega
    set D := di + (r + 1) * dj
    have hdiff : f v - f u = (D : ZMod N) := by
      dsimp [f, di, dj, D]; push_cast; ring
    rw [SimpleGraph.addCayley_adj]
    have hsymm : -f u + f v ∈ S ∨ -f v + f u ∈ S ↔ (D : ZMod N) ∈ S := by
      have h1 : -f u + f v = f v - f u := by abel
      have h2 : -f v + f u = -(f v - f u) := by abel
      rw [h1, h2, hdiff]
      have : -(D : ZMod N) ∈ S ↔ (D : ZMod N) ∈ S := by
        rw [S_symm N r (-(D : ZMod N)) S rfl, neg_neg]
      simp [this]
    rw [hsymm]
    have hmem : (D : ZMod N) ∈ S ↔ (D = 1 ∨ D = -1 ∨ D = r + 1 ∨ D = -(r + 1 : ℤ)) := by
      dsimp [S]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | h | h | h)
        · left; exact int_eq_of_mod_eq N D 1 hN (bound_D_minus_k r hr di dj 1 hdi hdj (Or.inr (Or.inl rfl))) h
        · right; left; exact int_eq_of_mod_eq N D (-1) hN (bound_D_minus_k r hr di dj (-1) hdi hdj (Or.inr (Or.inr (Or.inl rfl)))) h
        · right; right; left; exact int_eq_of_mod_eq N D (r + 1) hN (bound_D_minus_k r hr di dj (r + 1) hdi hdj (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h
        · right; right; right; exact int_eq_of_mod_eq N D (-(r + 1 : ℤ)) hN (bound_D_minus_k r hr di dj (-(r + 1 : ℤ)) hdi hdj (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) h
      · rintro (h | h | h | h)
        · left; rw [h]
        · right; left; rw [h]
        · right; right; left; rw [h]
        · right; right; right; rw [h]
    rw [hmem, diff_cases r hr di dj hdi hdj, ← adj_iff_di_dj r u v]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨hf_inj.ne (SimpleGraph.ne_of_adj _ h), h⟩
  exact ⟨⟨⟨f, hf_inj⟩, hadj⟩⟩
