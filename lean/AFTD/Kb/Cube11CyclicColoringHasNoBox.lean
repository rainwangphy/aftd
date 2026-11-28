import AFTD.Prelude
import AFTD.Kb.Tcs.Cube11MonochromaticBoxCount
import AFTD.Kb.Cube11CyclicBoxfreeColoring
import AFTD.Kb.Cube11CyclicSumsetNoMonochromaticCube
import AFTD.Kb.Cube11CyclicResidueColor
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cube11_cyclic_coloring_has_no_box

Topic: tcs   Node: cf575ad3c066

Provenance: helper lemma. Finite additive certificate for the cyclic construction in experiments 44054, 44056, and 44058, related to OP-1866.

The explicit cyclic eleven-cube coloring contains no monochromatic axis-parallel box.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option linter.constructorNameAsVariable false

private theorem in1294_cube11_cast_inj : Function.Injective (fun i : Fin 11 => (i.val : ZMod 11)) := by
  intro i j h
  apply Fin.ext
  have hh := congrArg ZMod.val h
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hh

theorem cube11_cyclic_coloring_has_no_box : cube11_monochromatic_box_count cube11_cyclic_boxfree_coloring = 0 := by
  classical
  unfold cube11_monochromatic_box_count
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨⟨z₀,y₀,x₀⟩,⟨z₁,y₁,x₁⟩⟩ hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨hz,hy,hx,hx1,hy1,hyx,hz1,hzx,hzy,hzyx⟩
  let Z₀ : ZMod 11 := z₀.val
  let Z₁ : ZMod 11 := z₁.val
  let Y₀ : ZMod 11 := y₀.val
  let Y₁ : ZMod 11 := y₁.val
  let X₀ : ZMod 11 := x₀.val
  let X₁ : ZMod 11 := x₁.val
  let t := Z₀ + Y₀ + X₀
  let a := Z₁ - Z₀
  let b := Y₁ - Y₀
  let c := X₁ - X₀
  have ha : a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    exact (ne_of_lt hz) (in1294_cube11_cast_inj he.symm)
  have hb : b ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    exact (ne_of_lt hy) (in1294_cube11_cast_inj he.symm)
  have hc : c ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    exact (ne_of_lt hx) (in1294_cube11_cast_inj he.symm)
  have eA : t+a = Z₁+Y₀+X₀ := by dsimp [t,a]; abel
  have eB : t+b = Z₀+Y₁+X₀ := by dsimp [t,b]; abel
  have eC : t+c = Z₀+Y₀+X₁ := by dsimp [t,c]; abel
  have eAB : t+a+b = Z₁+Y₁+X₀ := by dsimp [t,a,b]; abel
  have eAC : t+a+c = Z₁+Y₀+X₁ := by dsimp [t,a,c]; abel
  have eBC : t+b+c = Z₀+Y₁+X₁ := by dsimp [t,b,c]; abel
  have eABC : t+a+b+c = Z₁+Y₁+X₁ := by dsimp [t,a,b,c]; abel
  apply cube11_cyclic_sumset_no_monochromatic_cube t a b c ha hb hc
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [cube11_cyclic_boxfree_coloring, eA] using hz1
  · simpa only [cube11_cyclic_boxfree_coloring, eB] using hy1
  · simpa only [cube11_cyclic_boxfree_coloring, eC] using hx1
  · simpa only [cube11_cyclic_boxfree_coloring, eAB] using hzy
  · simpa only [cube11_cyclic_boxfree_coloring, eAC] using hzx
  · simpa only [cube11_cyclic_boxfree_coloring, eBC] using hyx
  · simpa only [cube11_cyclic_boxfree_coloring, eABC] using hzyx
