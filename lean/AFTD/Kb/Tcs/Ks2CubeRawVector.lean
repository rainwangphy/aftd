import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanAnalysisBoolCube
import AFTD.Kb.Tcs.BooleanAnalysisBoolToSign
import AFTD.Kb.Tcs.BooleanAnalysisChiS
import AFTD.Kb.Tcs.Ks2CoordinateAtomsCorrect
import AFTD.Kb.Tcs.Ks2CubeBasisOrthogonal
import AFTD.Kb.Tcs.Ks2EmbedBasisFacts
import AFTD.Kb.Tcs.Ks2InstanceVector
import AFTD.Kb.Tcs.Ks2PaperGapParameters
import AFTD.Kb.Tcs.Ks2PhaseWireCorrect

/-!
# ks2_cube_raw_vector

Topic: np_completeness   Node: aeacc346b406

Provenance: helper lemma. arXiv:2611.27740, Theorem 3.1 and Lemmas 3.1–3.5. Semantic construction of the real repeated frame. The binary-cube orthogonality step uses the existing BooleanAnalysis.sum_chiS_mul_eq theorem.

The explicit native ternary entry with squared scale 1/((r+2)2^k) and signs given by binary-cube characters decodes to the corresponding normalized orthogonal basis column extended by zero on unused coordinates and multiplied by the square root of 1/(r+2).
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
def ks2_cube_atom {k : ℕ} (t : Finset (Fin k)) (x : BooleanAnalysis.BoolCube k) : Option Bool :=
  some (decide ((∏ i ∈ t, if x i then (-1:ℤ) else 1) < 0))

theorem ks2_cube_atom_cast {k : ℕ} (t : Finset (Fin k)) (x : BooleanAnalysis.BoolCube k) :
    (ks2_ternary_value (ks2_cube_atom t x) : ℝ) = BooleanAnalysis.chiS t x := by
  have h := ks2_cube_character_sq t x
  have hh : BooleanAnalysis.chiS t x = 1 ∨ BooleanAnalysis.chiS t x = -1 := by
    exact (sq_eq_one_iff).mp h
  let z : ℤ := ∏ i ∈ t, if x i then (-1:ℤ) else 1
  have hz : (z:ℝ) = BooleanAnalysis.chiS t x := by
    simp [z,BooleanAnalysis.chiS,BooleanAnalysis.boolToSign,Int.cast_ite]
  rcases hh with h | h
  · have h1 : z=1 := by exact_mod_cast hz.trans h
    change (ks2_ternary_value (some (decide (z<0))) : ℝ) = _
    simp [h1,h,ks2_ternary_value]
  · have h1 : z= -1 := by exact_mod_cast hz.trans h
    change (ks2_ternary_value (some (decide (z<0))) : ℝ) = _
    simp [h1,h,ks2_ternary_value]

def ks2_cube_raw {d k : ℕ} (r : ℕ) (S : Finset (Fin d)) (e : S ≃ BooleanAnalysis.BoolCube k)
    (t : Finset (Fin k)) : ℚ × List (Option Bool) :=
  (1/(((r+2)*2^k:ℕ):ℚ), List.ofFn (fun i : Fin d => if h : i ∈ S then ks2_cube_atom t (e ⟨i,h⟩) else none))

theorem ks2_ternary_ofFn_vector {d : ℕ} (a : ℚ) (x : Fin d → Option Bool) (i : Fin d) :
    ks2_instance_vector d (ks2_ternary_entry (a,List.ofFn x)) i =
      ((Real.sqrt (a:ℝ)*(ks2_ternary_value (x i):ℝ) : ℝ):ℂ) := by
  simp [ks2_instance_vector, ks2_ternary_entry,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_eq_getElem, i.isLt]

theorem ks2_cube_raw_vector {d k : ℕ} (r : ℕ) (S : Finset (Fin d)) (e : S ≃ BooleanAnalysis.BoolCube k)
    (t : Finset (Fin k)) (i : Fin d) :
    ks2_instance_vector d (ks2_ternary_entry (ks2_cube_raw r S e t)) i =
      ((Real.sqrt (ks2_paper_alpha r : ℝ)*ks2_embed_basis S e (ks2_cube_basis k) i t : ℝ):ℂ) := by
  unfold ks2_cube_raw
  rw [ks2_ternary_ofFn_vector]
  push_cast
  by_cases hi : i ∈ S
  · simp only [hi,dif_pos,ks2_cube_atom_cast,ks2_embed_basis,ks2_cube_basis,ks2_paper_alpha]
    push_cast
    rw [show (1:ℝ)/(((r:ℝ)+2)*2^k) = (1/((r:ℝ)+2))/(2^k) by rw [div_div],
      Real.sqrt_div (by positivity)]
    norm_cast
    rw [ks2_cube_atom_cast]
    ring
  · simp [hi,ks2_ternary_value,ks2_embed_basis]
