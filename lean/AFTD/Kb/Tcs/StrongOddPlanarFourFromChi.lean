import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPlanar
import AFTD.Kb.Tcs.IsStrongOddColoring

/-!
# strong_odd_planar_four_from_chi

Topic: graphs   Node: 1bf996cc115a

Provenance: helper lemma. Submitted by @jowicoff, GH-8. Strong odd colorings of planar graphs with at most 192 colors, v1.0, 2026-12-29, https://joshuawicoff.com/strong-odd-planar/StrongOdd-Planar-192-v1.0.pdf, §1, last inference of Theorem 1 with both the first bound and the four-color theorem as hypotheses.

Suppose the four-color theorem holds on the given finite vertex type. If a simple planar graph G on it has a strong odd coloring using at most 48 times its chromatic number many colors, then it has one using at most 192 colors.
-/

theorem strong_odd_planar_four_from_chi {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pl : simple_graph_is_planar G)
    (four : ∀ H : SimpleGraph V, simple_graph_is_planar H → H.Colorable 4)
    (bound : ∃ f : V → Fin (48*G.chromaticNumber.toNat), is_strong_odd_coloring G f) :
    ∃ f : V → Fin 192, is_strong_odd_coloring G f := by
  obtain ⟨f,proper,hf⟩ := bound
  have le : G.chromaticNumber.toNat ≤ 4 := by
    have h := (four G pl).chromaticNumber_le
    exact ENat.toNat_le_of_le_natCast h
  let e := Fin.castLE (show 48*G.chromaticNumber.toNat ≤ 192 by omega)
  have inj : Function.Injective e := by
    intro x y h
    exact Fin.ext (congrArg (fun z : Fin 192 => z.val) h)
  refine ⟨e ∘ f,fun h eq => proper h (inj eq),?_⟩
  intro v i
  by_cases hit : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hit
    simpa only [Function.comp_apply,inj.eq_iff] using hf v j
  left
  exact Finset.eq_empty_of_forall_notMem fun x h => hit ⟨f x,(Finset.mem_filter.mp h).2⟩
