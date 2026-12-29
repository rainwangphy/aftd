import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ordered_disjoint_orbit_blocks

Topic: graphs   Node: 5ac766915fe9

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Used in the pruned forest construction for prime boundary dimensions.

A deterministic orbit closes after m steps from one of a nonempty finite family of marked starts and is injective up to that return. Suppose it visits every start and no start reaches a different one in fewer than L steps, where 2 ≤ L < m. Then the marked starts admit offsets in increasing order separated by at least two with all L-step blocks fitting before return.
-/

theorem ordered_disjoint_orbit_blocks {V I : Type*} [Fintype I] [Nonempty I]
    (T : V → V) (s : I → V) (L m : ℕ) (hL : 2 ≤ L) (hm : L < m)
    (hd : ∀ i j, i ≠ j → ∀ t < L, T^[t] (s i) ≠ s j)
    (i₀ : I) (hc : T^[m] (s i₀) = s i₀)
    (hi : Set.InjOn (fun n : ℕ => T^[n] (s i₀)) (Set.Iio m))
    (cover : ∀ i, ∃ n < m, T^[n] (s i₀) = s i) :
    ∃ a : ℕ → ℕ, (∀ i < Fintype.card I, a i + L ≤ m) ∧
      (∀ i < Fintype.card I, ∀ j < Fintype.card I, i < j → a i + 2 ≤ a j) ∧
      ∀ i < Fintype.card I, ∃ j, T^[a i] (s i₀) = s j := by
  classical
  choose pos hpos epos using cover
  have inj : Function.Injective pos := by
    intro i j h
    by_contra ne
    apply hd i j ne 0 (by omega)
    change s i = s j
    rw [← epos i, h, epos j]
  have fits (i : I) : pos i + L ≤ m := by
    have lt := hpos i
    by_cases e : i = i₀
    · subst i
      have z : pos i₀ = 0 := hi (Set.mem_Iio.mpr lt)
        (Set.mem_Iio.mpr (show 0 < m by omega)) (epos i₀)
      omega
    by_contra bad
    apply hd i i₀ e (m - pos i) (by omega)
    rw [← epos i, ← Function.iterate_add_apply, Nat.sub_add_cancel lt.le, hc]
  have gap (i j : I) (lt : pos i < pos j) : pos i + 2 ≤ pos j := by
    have ne : i ≠ j := fun e => lt.ne (congrArg pos e)
    by_contra bad
    apply hd i j ne (pos j - pos i) (by omega)
    rw [← epos i, ← Function.iterate_add_apply, Nat.sub_add_cancel lt.le, epos j]
  let D := Finset.univ.image pos
  have card : D.card = Fintype.card I := by
    unfold D
    rw [Finset.card_image_of_injective _ inj,
        Finset.card_univ]
  let a (i : ℕ) := if h : i < Fintype.card I then D.orderEmbOfFin card ⟨i,h⟩ else 0
  have rep (i : ℕ) (h : i < Fintype.card I) : ∃ j, pos j = a i := by
    have mem : a i ∈ D := by
      rw [show a i = D.orderEmbOfFin card ⟨i,h⟩ by simp only [a, dif_pos h]]
      exact D.orderEmbOfFin_mem card _
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp mem
    exact ⟨j,hj⟩
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i h
    obtain ⟨j,e⟩ := rep i h
    rw [← e]
    exact fits j
  · intro i h j k lt
    have inc : a i < a j := by
      simp only [a, dif_pos h, dif_pos k]
      exact (D.orderEmbOfFin card).strictMono (Fin.mk_lt_mk.mpr lt)
    obtain ⟨u,eu⟩ := rep i h
    obtain ⟨v,ev⟩ := rep j k
    rw [← eu, ← ev] at inc ⊢
    exact gap u v inc
  · intro i h
    obtain ⟨j,e⟩ := rep i h
    exact ⟨j, by rw [← e, epos j]⟩
