import AFTD.Prelude
import AFTD.Kb.NumberTheory.BoundedOscillationIntegerLayerSelection
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# half_reserve_forces_single_integer_layer

Topic: elementary_number_theory   Node: 278053b70971

Provenance: helper lemma. AFTD, OP-197 campaign, supporting arXiv:2610.16562, Conjecture 1

Suppose positive integer n copies of a positive integer capacity vector C equal reserve counts X plus nonnegative block profiles U(j)≤C at positive integer multiplicities E(j). Assume every feasible way to fill one copy uses all reserves and blocks. Write b(j,i)=U(j,i)/C(i), bound its variation in i by osc(j), and assume X(i)≥d C(i) for d≥0 with 2d≥1+osc(j)+sum osc for every j. Then n=1.
-/

theorem half_reserve_forces_single_integer_layer
    {J I : Type*} [Fintype J] [Nonempty I] (n : ℤ) (E : J → ℤ) (C X : I → ℤ) (U : J → I → ℤ)
    (d : ℚ) (osc : J → ℚ) (hn : 0 < n) (hE : ∀ j, 0 < E j)
    (hC : ∀ i, 0 < C i) (hu : ∀ j i, 0 ≤ U j i ∧ U j i ≤ C i) (hd : 0 ≤ d)
    (total : ∀ i, X i + ∑ j, E j * U j i = n * C i)
    (reserve : ∀ i, d * (C i : ℚ) ≤ X i)
    (variation : ∀ j i k, |(U j i : ℚ) / C i - (U j k : ℚ) / C k| ≤ osc j)
    (margin : ∀ j, 1 + osc j + ∑ k, osc k ≤ 2*d)
    (minimal : ∀ (p : J → ℤ) (Y : I → ℤ),
      (∀ j, 0 ≤ p j ∧ p j ≤ E j) → (∀ i, 0 ≤ Y i ∧ Y i ≤ X i) →
      (∀ i, Y i + ∑ j, p j * U j i = C i) → p = E ∧ Y = X) :
    n = 1 := by
  classical
  by_contra! ne
  have hn2 : 2 ≤ n := by omega
  have no (p : J → ℤ) (Y : I → ℤ) (pe : ∀ j, 0 ≤ p j ∧ p j ≤ E j)
      (yx : ∀ i, 0 ≤ Y i ∧ Y i ≤ X i) (layer : ∀ i, Y i + ∑ j, p j * U j i = C i) : False := by
    obtain ⟨rfl,rfl⟩ := minimal p Y pe yx layer
    obtain ⟨i⟩ := ‹Nonempty I›
    have h := layer i
    rw [total] at h
    nlinarith only [h, mul_pos (show 0 < n-1 by omega) (hC i)]
  have miss (j : J) : ∃ k, X k + U j k < C k := by
    by_contra! covers
    apply no (fun k => if k = j then 1 else 0) (fun i => C i - U j i)
    · intro k; split <;> have := hE k <;> omega
    · exact fun i => ⟨sub_nonneg.mpr (hu j i).2, by linarith only [covers i]⟩
    · intro i
      simp [ite_mul]
  have cap (j : J) (i : I) : (U j i : ℚ) / C i + ∑ k, osc k ≤ d := by
    obtain ⟨k,hk⟩ := miss j
    have cp : (0 : ℚ) < C k := by exact_mod_cast hC k
    have HK : (X k : ℚ) + U j k < C k := by exact_mod_cast hk
    have upper : (U j k : ℚ) / C k < 1 - d := (div_lt_iff₀ cp).mpr (by linarith only [HK, reserve k])
    have diff := (abs_le.mp (variation j i k)).2
    linarith only [upper,diff,margin j]
  obtain ⟨p,Y,hp,hy,hs⟩ := bounded_oscillation_integer_layer_selection n E C X U d osc hn2 hE hC
    (fun j i => (hu j i).1) hd total reserve variation cap
  exact no p Y hp hy hs
