import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidFullFiberOracleRealization
import AFTD.Kb.Tcs.MatroidConnected
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.F

/-!
# matroid_single_query_connectedness_witness

Topic: algorithms   Node: c676a245d6be

Provenance: helper lemma. https://arxiv.org/abs/2611.23624, Section 3 and the open deterministic decision question OP-1998. The proper-set construction is stated in the source. The whole-ground case compares a circuit with a free matroid.

For every nonempty distinguished subset of a ground type with at least two points, there are connected and disconnected full-ground matroids whose independence answers agree on every other subset. For a proper distinguished set H, a query in the connected witness is independent exactly when it contains at most one point outside H and, if it contains H, it equals H.
-/

open Set

private noncomputable def pointParallel {α : Type*} (H : Set α) : Matroid α :=
  (Matroid.freeOn (Set.univ : Set Unit)).comapOn H (fun _ => ())

private theorem pointParallel_indep {α : Type*} (H I : Set α) :
    (pointParallel H).Indep I ↔ I.Subsingleton ∧ I ⊆ H := by
  simp [pointParallel, Set.Subsingleton, Set.InjOn]

private theorem pointSeries_indep {α : Type*} {H : Set α} (hn : H.Nonempty) (I : Set α) :
    (pointParallel H)✶.Indep I ↔ I ⊆ H ∧ ¬ H ⊆ I := by
  classical
  have hsur : SurjOn (fun _ : α => ()) H (Matroid.freeOn (Set.univ : Set Unit)).E := by
    rintro ⟨⟩ _
    exact ⟨hn.choose, hn.choose_spec, rfl⟩
  rw [Matroid.dual_indep_iff_exists']
  change (I ⊆ H ∧ _) ↔ _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨B, hB, hd⟩ hHI
    obtain ⟨hbase, _, hBH⟩ := (Matroid.comapOn_isBase_iff_of_surjOn hsur).mp hB
    have hu : () ∈ (fun _ : α => ()) '' B := Matroid.freeOn_isBase_iff.mp hbase ▸ mem_univ _
    obtain ⟨x, hx, _⟩ := hu
    exact disjoint_left.mp hd (hHI (hBH hx)) hx
  · intro hn'
    obtain ⟨x, hx, hxi⟩ := Set.not_subset.mp hn'
    exact ⟨{x}, (Matroid.comapOn_isBase_iff_of_surjOn hsur).mpr
      ⟨Matroid.freeOn_isBase_iff.mpr (by ext u; cases u; simp), by simp, by simpa⟩,
      by simpa using hxi⟩

private theorem fixedWholeWitness (α : Type*) [Nontrivial α] :
    ∃ M N : Matroid α, M.E = univ ∧ N.E = univ ∧ matroid_connected M ∧
      ¬ matroid_connected N ∧ ∀ I : Set α, I ≠ univ → (M.Indep I ↔ N.Indep I) := by
  let M := (pointParallel (univ : Set α))✶
  let N := Matroid.freeOn (univ : Set α)
  have hi (I : Set α) : M.Indep I ↔ I ≠ univ := by
    simpa using pointSeries_indep (Set.univ_nonempty (α := α)) I
  have hC : M.IsCircuit univ := by
    apply Matroid.isCircuit_iff_forall_ssubset.mpr
    exact ⟨M.dep_of_not_indep (fun h => (hi _).mp h rfl) (subset_refl _),
      fun I h => (hi _).mpr h.ne⟩
  refine ⟨M, N, rfl, rfl, fun x _ y _ => Or.inr ⟨univ, hC, trivial, trivial⟩, ?_, ?_⟩
  · obtain ⟨x,y,hxy⟩ := exists_pair_ne α
    intro hc
    rcases hc x (by simp [N]) y (by simp [N]) with h | ⟨C, hC', _⟩
    · exact hxy h
    · exact hC'.not_indep (Matroid.freeOn_indep (subset_univ _))
  · intro I hI
    exact iff_of_true ((hi _).mpr hI) (Matroid.freeOn_indep (subset_univ _))

private theorem fixedProperWitness {α : Type*} (H : Set α) (hn : H.Nonempty) (hk : Hᶜ.Nonempty) :
    ∃ M N : Matroid α, M.E = univ ∧ N.E = univ ∧ matroid_connected M ∧
      ¬ matroid_connected N ∧ (∀ I : Set α, I ≠ H → (M.Indep I ↔ N.Indep I)) ∧
      (∀ I : Set α, M.Indep I ↔ (I ∩ Hᶜ).Subsingleton ∧ (H ⊆ I → I ⊆ H)) := by
  classical
  let K := {x : α // x ∉ H}
  have : Nonempty K := ⟨⟨hk.choose, hk.choose_spec⟩⟩
  let hue (x : α) : Option K := if h : x ∈ H then none else some ⟨x,h⟩
  have big (x : α) : hue x = none ↔ x ∈ H := by simp [hue]
  have little (x : α) (b : K) : hue x = some b ↔ x = b.val := by
    by_cases hx : x ∈ H
    · have hne : x ≠ b.val := fun e => b.property (e ▸ hx)
      simp [hue, hx, hne]
    · simp only [hue, dif_neg hx, Option.some.injEq]
      exact Subtype.ext_iff
  have cover (c : Option K) : ∃ x, some (hue x) = some c := by
    cases c with
    | none => exact ⟨hn.choose, congrArg some ((big _).mpr hn.choose_spec)⟩
    | some b => exact ⟨b.val, congrArg some ((little _ _).mpr rfl)⟩
  obtain ⟨M, he, hm, hc⟩ := matroid_full_fiber_oracle_realization (fun x => some (hue x)) cover
  have hmat (I : Set α) :
      M.Indep I ↔ (I ∩ Hᶜ).Subsingleton ∧ (H ⊆ I → I ⊆ H) := by
    rw [hm]
    let F := {c : Option K | ∀ x, some (hue x) = some c → x ∈ I}
    have hb : none ∈ F ↔ H ⊆ I := by simp [F, big, Set.subset_def]
    have hs (b : K) : some b ∈ F ↔ b.val ∈ I := by simp [F, little]
    change F.Subsingleton ↔ _
    constructor
    · intro hf
      constructor
      · intro x hx y hy
        let j : K := ⟨x,hx.2⟩
        let k : K := ⟨y,hy.2⟩
        have e := hf ((hs j).mpr hx.1) ((hs k).mpr hy.1)
        exact congrArg Subtype.val (Option.some.inj e)
      · intro hhi x hx
        by_contra h'
        simpa using hf (hb.mpr hhi) ((hs ⟨x,h'⟩).mpr hx)
    · rintro ⟨hss, hh⟩ a ha b hb'
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j => exact (j.property (hh (hb.mp ha) ((hs j).mp hb'))).elim
      | some i =>
        cases b with
        | none => exact (i.property (hh (hb.mp hb') ((hs i).mp ha))).elim
        | some j => exact congrArg some (Subtype.ext (hss ⟨(hs i).mp ha, i.property⟩
              ⟨(hs j).mp hb', j.property⟩))
  let A := (pointParallel H)✶
  let B := pointParallel Hᶜ
  have hdis : Disjoint A.E B.E := disjoint_compl_right
  let N := A.disjointSum B hdis
  have heN : N.E = univ := by
    change (A.disjointSum B hdis).E = univ
    rw [Matroid.disjointSum_ground_eq]
    exact union_compl_self H
  have hni (I : Set α) : N.Indep I ↔ (I ∩ Hᶜ).Subsingleton ∧ ¬ H ⊆ I := by
    rw [show N.Indep I ↔ _ from Matroid.disjointSum_indep_iff]
    change (A.Indep (I ∩ H) ∧ B.Indep (I ∩ Hᶜ) ∧ I ⊆ H ∪ Hᶜ) ↔ _
    simp [A, B, pointSeries_indep hn, pointParallel_indep, and_comm]
  refine ⟨M, N, he, heN, hc.mpr (by simp), ?_, ?_, hmat⟩
  · intro h
    obtain ⟨x, hx⟩ := hn
    obtain ⟨y, hy⟩ := hk
    rcases h x (heN ▸ trivial) y (heN ▸ trivial) with h' | ⟨C, hC, hxC, hyC⟩
    · subst y; exact hy hx
    obtain ⟨_, hmin⟩ := Matroid.isCircuit_iff.mp hC
    by_cases hHC : H ⊆ C
    · have hdH := N.dep_of_not_indep (fun hI => ((hni H).mp hI).2 (subset_refl _))
          (heN ▸ subset_univ _)
      exact hy ((hmin hdH hHC).symm ▸ hyC)
    · have hbad : ¬ (C ∩ Hᶜ).Subsingleton := fun hs => hC.not_indep ((hni C).mpr ⟨hs,hHC⟩)
      have hdK := N.dep_of_not_indep (D := C ∩ Hᶜ) (fun hI => hbad (by
          simpa [inter_assoc] using ((hni _).mp hI).1)) (heN ▸ subset_univ _)
      have eqC := hmin hdK inter_subset_left
      have hxi : x ∈ C ∩ Hᶜ := eqC.symm ▸ hxC
      exact hxi.2 hx
  · intro I hI
    rw [hmat, hni]
    exact and_congr_right fun _ => ⟨fun h hhi => hI (Subset.antisymm (h hhi) hhi),
      fun h hhi => (h hhi).elim⟩

theorem matroid_single_query_connectedness_witness {α : Type*} [Nontrivial α] (H : Set α)
    (hn : H.Nonempty) :
    ∃ M N : Matroid α, M.E = Set.univ ∧ N.E = Set.univ ∧ matroid_connected M ∧
      ¬ matroid_connected N ∧ (∀ I : Set α, I ≠ H → (M.Indep I ↔ N.Indep I)) ∧
      (H ≠ Set.univ → ∀ I : Set α,
        M.Indep I ↔ (I ∩ Hᶜ).Subsingleton ∧ (H ⊆ I → I ⊆ H)) := by
  classical
  by_cases h : H = univ
  · subst H
    obtain ⟨M,N,he,he',hc,hd,ho⟩ := fixedWholeWitness α
    exact ⟨M,N,he,he',hc,hd,ho,fun hh => (hh rfl).elim⟩
  · obtain ⟨M,N,he,he',hc,hd,ho,hm⟩ := fixedProperWitness H hn (Set.nonempty_compl.mpr h)
    exact ⟨M,N,he,he',hc,hd,ho,fun _ => hm⟩
