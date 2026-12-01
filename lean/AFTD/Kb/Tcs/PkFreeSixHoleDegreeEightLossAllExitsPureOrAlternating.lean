import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleLossDegreeEightForcesTwoPureExits
import AFTD.Kb.Tcs.PkFreeSixHoleDegreeEightExitsPureOrHittingASiteWins
import AFTD.Kb.Tcs.PkFreeSixHoleDegreeEightDisjointNonpureExitWins
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_six_hole_degree_eight_loss_all_exits_pure_or_alternating

Topic: graphs   Node: ca315af1ecb2

Provenance: helper lemma. step towards pk_free_six_hole_singleton_deep_robber_degree_at_most_eight

Under a losing configuration at robber degree at most eight, every neighbour of the robber is either a pure antipodal pair or one of the two alternating triples.
-/

/-- Classification: under a losing degree-8 configuration every exit is a pure antipodal pair or an alternating triple (s = 0, no rotation). -/
theorem pk_free_six_hole_degree_eight_loss_all_exits_pure_or_alternating {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) (deg : G.degree r ≤ 8)
    (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r) :
    ∀ z, G.Adj r z → (∃ a : Fin 3, Op606Pure.signature f a z) ∨
      ∃ e : Fin 2, ∀ i : Fin 6, G.Adj z (f i) ↔ i.val % 2 = e.val := by
  classical
  let Pure (z : V) := ∃ a : Fin 3, Op606Pure.signature f a z
  let E := (G.neighborFinset r).filter fun z => ¬Pure z
  let P := (G.neighborFinset r).filter Pure
  choose p q rp rq ne non sp sq using pk_free_six_hole_loss_degree_eight_forces_two_pure_exits G hc hp f r far single deg lose
  let X (i : Fin 3 × Bool) := if i.2 then p i.1 else q i.1
  have sig (i) : Op606Pure.signature f i.1 (X i) := by
    rcases i with ⟨a,b⟩
    cases b <;> first | exact sp a | exact sq a
  have xin (i) : X i ∈ P := by
    apply Finset.mem_filter.mpr
    refine ⟨(G.mem_neighborFinset r _).mpr ?_, i.1, sig i⟩
    rcases i with ⟨a,b⟩
    cases b <;> first | exact rp a | exact rq a
  have inj : Function.Injective X := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have hit := ((sig (a,b)) (Op606Pure.base a)).mpr (Op606Pure.facts.2.1 a).1
    rw [eq] at hit
    have eqac := ((sig (c,d)) (Op606Pure.base a)).mp hit
    change Op606Pure.grp (Op606Pure.base a)=c at eqac
    rw [(Op606Pure.facts.2.1 a).1] at eqac
    subst c
    cases b <;> cases d
    · rfl
    · exact (ne a eq.symm).elim
    · exact (ne a eq).elim
    · rfl
  have count := Finset.card_le_card (show Finset.univ.image X ⊆ P from fun _ hx => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact xin i)
  rw [Finset.card_image_of_injective _ inj] at count
  have six : 6 ≤ P.card := by simpa using count
  have total := Finset.card_filter_add_card_filter_not (s:=G.neighborFinset r) (p:=Pure)
  have cap : E.card ≤ 2 := by
    change P.card + E.card = _ at total
    rw [SimpleGraph.card_neighborFinset_eq_degree] at total
    omega
  have missing (i : Fin 6) : ∃ z∈E, ¬G.Adj z (f i) := by
    by_contra! all
    apply lose
    apply pk_free_six_hole_degree_eight_exits_pure_or_hitting_a_site_wins G hc hp f r far single i
    intro z rz
    by_cases pure : Pure z
    · exact Or.inl pure
    · exact Or.inr (all z (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset r _).mpr rz,pure⟩))
  intro z rz
  by_cases pure : Pure z
  · exact Or.inl pure
  right
  obtain ⟨j,hj⟩ := single z rz
  obtain ⟨w,hw,miss⟩ := missing j
  have zw : z≠w := fun eq => miss (eq ▸ hj)
  have hz : z∈E := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset r _).mpr rz,pure⟩
  have pair : ({z,w} : Finset V) = E := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hw))
    simpa [zw] using cap
  have disj (i : Fin 6) : ¬(G.Adj z (f i) ∧ G.Adj w (f i)) := by
    obtain ⟨x,hx,m⟩ := missing i
    rw [←pair] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> tauto
  exact Op606Harvest.parity G f z w (Op606Harvest.consecutive G hc hp f r far single lose rz pure)
    (Op606Harvest.consecutive G hc hp f r far single lose ((G.mem_neighborFinset r _).mp (Finset.mem_filter.mp hw).1)
      (Finset.mem_filter.mp hw).2) disj
