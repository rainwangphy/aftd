import AFTD.Prelude
import AFTD.Kb.Tcs.QracCliffordGenerator
import AFTD.Kb.Tcs.QracCliffordGeneratorMulSelf
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# qrac_clifford_generator_anticommute

Topic: quantum   Node: 1d7055141621

Provenance: helper lemma. Sanity lemma for qrac_clifford_generator; arXiv:2612.05055 Eq. (14).

For every n and distinct i j : Fin n, qrac_clifford_generator n i * qrac_clifford_generator n j + qrac_clifford_generator n j * qrac_clifford_generator n i = 0.
-/

theorem qrac_clifford_generator_anticommute (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    qrac_clifford_generator n i * qrac_clifford_generator n j + qrac_clifford_generator n j * qrac_clifford_generator n i = 0 := by
  have main : ∀ a b : Fin n, a < b →
      qrac_clifford_generator n a * qrac_clifford_generator n b + qrac_clifford_generator n b * qrac_clifford_generator n a = 0 := by
    intro a b hab
    ext y x
    rw [Matrix.add_apply, QracCanon.mul_apply', QracCanon.mul_apply', Matrix.zero_apply,
      QracCanon.sgn_flip_ge x a b hab.le, QracCanon.sgn_flip_lt x a b hab]
    have hne : a ≠ b := ne_of_lt hab
    have h1 : Function.update (Function.update x b (!(x b))) a (!(Function.update x b (!(x b)) a)) =
        Function.update (Function.update x a (!(x a))) b (!(Function.update x a (!(x a)) b)) := by
      rw [Function.update_of_ne hne, Function.update_of_ne hne.symm, Function.update_comm hne]
    rw [h1]
    split_ifs <;> ring
  rcases lt_or_gt_of_ne hij with h | h
  · exact main i j h
  · rw [add_comm]; exact main j i h
