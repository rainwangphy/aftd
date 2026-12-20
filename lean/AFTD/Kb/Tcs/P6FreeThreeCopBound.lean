import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixMiddleHoleCapture
import AFTD.Kb.Tcs.PkFreeCopBoundIffMiddleHoleStates
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge

/-!
# p6_free_three_cop_bound

Topic: graphs   Node: ac87c4725b3a

Provenance: original. Related work: OP-606, arXiv:2610.36290, Conjecture 1.1 at k = 6. Verified pursuit certificate for a centered robber on an induced six-cycle. Experiment 69279.

Three cops have a winning strategy on every finite connected simple graph with no induced path on six vertices.
-/

theorem p6_free_three_cop_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (hp : IsPkFree G 6) : HasCopWinStrategy G 3 := by
  refine (pk_free_cop_bound_iff_middle_hole_states 6 (by decide)).mpr ?_ V G hc hp
  intro W _ H _ hf f s hs C hC
  have es : s = (1:Fin 6) := Fin.ext hs
  subst s
  let pos : Fin 3 → Fin 6 := ![3,4,5]
  have hpos : ∀ i, 3 ≤ (pos i).val := by decide
  choose a ha using fun i => hC (pos i) (hpos i)
  have hi : Function.Injective a := by
    intro i j e
    have eq : pos i = pos j := f.injective ((ha i).symm.trans ((congrArg C e).trans (ha j)))
    exact (show ∀ i j, pos i = pos j → i=j by decide) i j eq
  let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective a hi.bijective_of_finite
  have arrange : ![f 3,f 4,f 5] = fun i => C (e i) := by
    funext i
    change ![f 3,f 4,f 5] i = C (a i)
    rw [ha]
    fin_cases i <;> rfl
  have w := pk_free_six_middle_hole_capture H hf f
  rw [arrange] at w
  simpa only [Equiv.apply_symm_apply] using Op606Triangle.reindex e.symm w
