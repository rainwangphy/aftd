import AFTD.Prelude
import AFTD.Kb.Tcs.LuReflectedHalvesIff
import AFTD.Kb.Tcs.LuPowerReflection
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.Tcs.LuGirthNormOneDivisors
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M

/-!
# lu_girth_of_reflected_halves

Topic: graphs   Node: f70a7365e472

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Reflection of word transfers. Experiments 65069 and 65080.

A pair of length d words with reflected residues suffices to attain the girth lower bound. Apply lu_reflected_halves_iff, then obtain LUJac.Valid by substituting into the trace identity via the polynomial composition homomorphism. Use LUTorus.graph_of_valid.
-/

lemma lu_girth_of_reflected_halves_p_map_compRingHom {F : Type} [Field F] (x : Polynomial F) (l : List F) :
    LUJac.P x l = (LUJac.P Polynomial.X l).map (Polynomial.compRingHom x) := by
  induction l with
  | nil => simp [LUJac.P.eq_1]
  | cons c l ih =>
    simp only [LUJac.P.eq_2, Matrix.map_mul, ih]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LUJac.M]

lemma lu_girth_of_reflected_halves_valid_of_trace {F : Type} [Field F] {l : List F}
    (hnz : ∀ c ∈ l, c ≠ 0) (ht : (LUJac.P Polynomial.X l).trace = Polynomial.X ^ l.length) :
    LUJac.Valid l := by
  refine ⟨hnz, fun x _ => ?_⟩
  have hmap := lu_girth_of_reflected_halves_p_map_compRingHom x l
  rw [hmap]
  have htr : ((LUJac.P Polynomial.X l).map (Polynomial.compRingHom x)).trace =
      (Polynomial.compRingHom x) ((LUJac.P Polynomial.X l).trace) := by
    simp [Matrix.trace_fin_two, Matrix.map_apply]
  rw [htr, ht]
  simp

open Polynomial LUPhase LUEnds LUTight in
theorem lu_girth_of_reflected_halves {F : Type} [Field F] [Fintype F] (h2 : (2:F)≠0)
    {d k : ℕ} (hd : 2≤d) (hk : 2≤k) (len : k+4=2*d ∨ k+5=2*d)
    (pair : ∃ u ∈ words F d, ∃ v ∈ words F d, word d v=flip (point F d) (word d u)) :
    (lazebnik_ustimenko_lambda_graph F k).girth=2*d := by
  obtain ⟨w, hw_mem, hw_tr⟩ := (lu_reflected_halves_iff h2 hd).mpr pair
  have hw_props := ((lu_cyclic_phase_setup d).2.1 w).mp hw_mem
  have hlen : w.reverse.length = d := by simp [hw_props.1]
  have hnz : ∀ c ∈ w.reverse, c ≠ 0 := by
    intro c hc
    exact hw_props.2 c (List.mem_reverse.mp hc)
  have htr' : (LUJac.P X w.reverse).trace = X ^ w.reverse.length := by
    rw [hlen, hw_tr]
  have hvalid : LUJac.Valid w.reverse := lu_girth_of_reflected_halves_valid_of_trace hnz htr'
  have hlen_or : k + 4 = 2 * w.reverse.length ∨ k + 5 = 2 * w.reverse.length := by
    rw [hlen]
    exact len
  have hgirth := LUTorus.graph_of_valid w.reverse hvalid k hk hlen_or
  rw [hlen] at hgirth
  exact hgirth
