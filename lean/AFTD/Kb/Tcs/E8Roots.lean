import AFTD.Prelude

/-!
# e8_roots

Topic: combinatorics   Node: edd35eec02e3

Provenance: formalization of a published result. Source: arXiv:2612.17520, Section 4.4

The root system of the exceptional Lie algebra E8, consisting of the 240 vectors in Euclidean space ℝ⁸ formed by 112 vectors with two non-zero coordinates ±1 and 128 vectors with all coordinates ±1/2 and an even number of minus signs.
-/

/-- The 240 roots of the E₈ root system in Euclidean space ℝ⁸. -/
noncomputable def e8_roots : Finset (EuclideanSpace ℝ (Fin 8)) :=
  open Classical in
  let pairs := (Finset.univ ×ˢ Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun (i, j) => i < j)
  let signs : Finset (ℝ × ℝ) := {((1 : ℝ), (1 : ℝ)), ((1 : ℝ), (-1 : ℝ)), ((-1 : ℝ), (1 : ℝ)), ((-1 : ℝ), (-1 : ℝ))}
  let t1 := (pairs ×ˢ signs).image (fun ((i, j), (s1, s2)) =>
    WithLp.toLp 2 (fun k => if k = i then s1 else if k = j then s2 else 0))
  let all_signs : Finset (Fin 8 → ℝ) :=
    Fintype.piFinset (fun _ : Fin 8 => ({(1 : ℝ) / 2, -(1 : ℝ) / 2} : Finset ℝ))
  let t2 := (all_signs.filter (fun f => ∃ k : ℤ, ∑ i : Fin 8, f i = 2 * (k : ℝ))).image (fun f => WithLp.toLp 2 f)
  t1 ∪ t2
