import AFTD.Prelude
import AFTD.Kb.Tcs.MixedStarCliqueAvoidable
import AFTD.Kb.Tcs.DeletionGraphHasLocalPattern
import AFTD.Kb.Tcs.HasColoredCliqueRamseyThreshold
import AFTD.Kb.Tcs.StarTupleS
import AFTD.Kb.Tcs.StarTupleH
import AFTD.Kb.Tcs.ColoredClique
import AFTD.Kb.Tcs.ColoredCliqueAppearsIn

/-!
# mixed_star_clique_odd_h_isolate_free_set_of_avoidable

Topic: combinatorics   Node: baebffe8db21

Provenance: original. Related work: Partial answer to OP-3005. arXiv:2612.04750 (Edge Deletion in Multicolor Ramsey Problems for Stars and Complete Graphs), Theorem 2.3 derives the local criterion (an (S+2)-set U with F[U] isolate-free and at least (S+2+h)/2 edges) from avoidance only under |supp(F)| ≤ 2S+2; this gives the isolate-free set for every deletion graph, which is the full criterion when h = 1.

A necessary condition for avoidance with no support bound, for every odd h. Let p : ℕ, t : Fin p → ℕ with t i ≥ 2 for all i, C_B a type, B : Set (ColoredClique C_B) and b : ℕ with has_colored_clique_ramsey_threshold B b. The binders p, t, C_B, B, b are explicit, in this order, and C_B : Type* lives in an arbitrary universe. Assume star_tuple_h t % 2 = 1. Let F be any simple graph on Fin ((star_tuple_S t + 1) * (b - 1) + 1) (no hypothesis on its support). If the complement Fᶜ (that is, K_N - E(F)) satisfies mixed_star_clique_avoidable t B Fᶜ, then deletion_graph_has_local_pattern F (star_tuple_S t + 2) ((star_tuple_S t + 3) / 2) holds (natural-number division): some set U of S+2 vertices has F[U] without isolated vertices and with at least (S+3)/2 edges, where S = star_tuple_S t.
-/

namespace In1636
open Finset

variable {V : Type*} [DecidableEq V]

theorem add_two (F : SimpleGraph V) (W U : Finset V) (hUW : U ⊆ W)
    (hW : ∀ u ∈ W, ∃ w ∈ W, F.Adj u w) (hU : ∀ u ∈ U, ∃ w ∈ U, F.Adj u w)
    (hc : U.card + 2 ≤ W.card) :
    ∃ U' : Finset V, U' ⊆ W ∧ (∀ u ∈ U', ∃ w ∈ U', F.Adj u w) ∧ U'.card = U.card + 2 := by
  classical
  have key : ∀ u w : V, u ∈ W → w ∈ W → u ∉ U → w ∉ U → u ≠ w →
      (∃ x ∈ insert u (insert w U), F.Adj u x) → (∃ x ∈ insert u (insert w U), F.Adj w x) →
      ∃ U' : Finset V, U' ⊆ W ∧ (∀ u ∈ U', ∃ w ∈ U', F.Adj u w) ∧ U'.card = U.card + 2 := by
    intro u w huW hwW huU hwU huw h1 h2
    refine ⟨insert u (insert w U), ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact huW
      rcases mem_insert.mp hx with rfl | hx
      · exact hwW
      · exact hUW hx
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact h1
      rcases mem_insert.mp hx with rfl | hx
      · exact h2
      · obtain ⟨y, hy, hxy⟩ := hU x hx
        exact ⟨y, mem_insert_of_mem (mem_insert_of_mem hy), hxy⟩
    · rw [card_insert_of_notMem, card_insert_of_notMem hwU]
      simp only [mem_insert, not_or]
      exact ⟨huw, huU⟩
  have hO : 1 < (W \ U).card := by
    have := le_card_sdiff U W
    omega
  by_cases hE : ∃ u ∈ W \ U, ∃ w ∈ W \ U, F.Adj u w
  · obtain ⟨u, hu, w, hw, huw⟩ := hE
    rw [mem_sdiff] at hu hw
    exact key u w hu.1 hw.1 hu.2 hw.2 huw.ne
      ⟨w, mem_insert_of_mem (mem_insert_self _ _), huw⟩ ⟨u, mem_insert_self _ _, huw.symm⟩
  · obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.mp hO
    have hin : ∀ x ∈ W \ U, ∃ y ∈ U, F.Adj x y := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hW x (mem_sdiff.mp hx).1
      by_cases hyU : y ∈ U
      · exact ⟨y, hyU, hxy⟩
      · exact absurd ⟨x, hx, y, mem_sdiff.mpr ⟨hy, hyU⟩, hxy⟩ hE
    obtain ⟨y1, hy1, h1⟩ := hin u hu
    obtain ⟨y2, hy2, h2⟩ := hin w hw
    rw [mem_sdiff] at hu hw
    exact key u w hu.1 hw.1 hu.2 hw.2 huw
      ⟨y1, mem_insert_of_mem (mem_insert_of_mem hy1), h1⟩
      ⟨y2, mem_insert_of_mem (mem_insert_of_mem hy2), h2⟩

theorem exists_isofree_card (F : SimpleGraph V) (W T : Finset V) (hTW : T ⊆ W)
    (hW : ∀ u ∈ W, ∃ w ∈ W, F.Adj u w) (hT : ∀ u ∈ T, ∃ w ∈ T, F.Adj u w) :
    ∀ j : ℕ, T.card + 2 * j ≤ W.card →
      ∃ U : Finset V, U ⊆ W ∧ (∀ u ∈ U, ∃ w ∈ U, F.Adj u w) ∧ U.card = T.card + 2 * j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨T, hTW, hT, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨U, hUW, hU, hUc⟩ := ih (by omega)
    obtain ⟨U', hU'W, hU', hU'c⟩ := add_two F W U hUW hW hU (by omega)
    exact ⟨U', hU'W, hU', by omega⟩

theorem indep_exists (S : ℕ) (hS : Odd S) (F H : SimpleGraph V)
    (hH : ∀ (v : V) (T : Finset V), (∀ w ∈ T, H.Adj v w) → T.card ≤ S)
    (hno : ¬ ∃ U : Finset V, U.card = S + 2 ∧ ∀ u ∈ U, ∃ w ∈ U, F.Adj u w) :
    ∀ (k : ℕ) (W : Finset V), (S + 1) * k + 1 ≤ W.card →
      ∃ I : Finset V, I ⊆ W ∧ I.card = k + 1 ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y ∧ ¬ H.Adj x y := by
  classical
  obtain ⟨m, rfl⟩ := hS
  intro k
  induction k with
  | zero =>
    intro W hW
    obtain ⟨v, hv⟩ : W.Nonempty := card_pos.mp (by omega)
    refine ⟨{v}, by simpa using hv, by simp, ?_⟩
    intro x hx y hy
    rw [mem_singleton] at hx hy
    subst hx; subst hy
    exact ⟨F.irrefl, H.irrefl⟩
  | succ k ih =>
    intro W hW
    have hmul : (2 * m + 1 + 1) * (k + 1) = (2 * m + 1 + 1) * k + (2 * m + 2) := by ring
    have fin : ∀ v ∈ W,
        (W.filter (fun w => F.Adj v w ∨ H.Adj v w)).card + 1 + ((2 * m + 1 + 1) * k + 1) ≤ W.card →
        ∃ I : Finset V, I ⊆ W ∧ I.card = k + 1 + 1 ∧
          ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y ∧ ¬ H.Adj x y := by
      intro v hv hc
      set Nv := W.filter (fun w => F.Adj v w ∨ H.Adj v w) with hNv
      have h1 : (insert v Nv).card ≤ Nv.card + 1 := card_insert_le _ _
      have h2 := le_card_sdiff (insert v Nv) W
      obtain ⟨I, hIW, hIc, hind⟩ := ih (W \ insert v Nv) (by omega)
      have hvI : v ∉ I := fun h => by
        have := mem_sdiff.mp (hIW h)
        exact this.2 (mem_insert_self _ _)
      have hnv : ∀ y ∈ I, ¬ F.Adj v y ∧ ¬ H.Adj v y := by
        intro y hy
        have := mem_sdiff.mp (hIW hy)
        have hyN : y ∉ Nv := fun h => this.2 (mem_insert_of_mem h)
        rw [hNv, mem_filter] at hyN
        exact not_or.mp (fun h => hyN ⟨this.1, h⟩)
      refine ⟨insert v I, ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hv
        · exact (mem_sdiff.mp (hIW hx)).1
      · rw [card_insert_of_notMem hvI, hIc]
      · intro x hx y hy
        rcases mem_insert.mp hx with hxv | hx' <;> rcases mem_insert.mp hy with hyv | hy'
        · rw [hxv, hyv]; exact ⟨F.irrefl, H.irrefl⟩
        · rw [hxv]; exact hnv y hy'
        · rw [hyv]; exact ⟨fun h => (hnv x hx').1 h.symm, fun h => (hnv x hx').2 h.symm⟩
        · exact hind x hx' y hy'
    by_cases hA : ∃ v ∈ W, (W.filter (fun w => F.Adj v w ∨ H.Adj v w)).card ≤ 2 * m + 1
    · obtain ⟨v, hv, hc⟩ := hA
      exact fin v hv (by omega)
    · push Not at hA
      have hF : ∀ v ∈ W, ∃ w ∈ W, F.Adj v w := by
        intro v hv
        by_contra hcon
        push Not at hcon
        have := hH v (W.filter (fun w => F.Adj v w ∨ H.Adj v w)) (by
          intro w hw
          rw [mem_filter] at hw
          exact hw.2.resolve_left (hcon w hw.1))
        have := hA v hv
        omega
      have huniq : ∀ v ∈ W, ∀ w1 ∈ W, ∀ w2 ∈ W, F.Adj v w1 → F.Adj v w2 → w1 = w2 := by
        intro v hv w1 hw1 w2 hw2 h1 h2
        by_contra hne
        have hT : ∀ u ∈ ({w1, v, w2} : Finset V), ∃ w ∈ ({w1, v, w2} : Finset V), F.Adj u w := by
          intro u hu
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact ⟨v, by simp, h1.symm⟩
          · exact ⟨w1, by simp, h1⟩
          · exact ⟨v, by simp, h2.symm⟩
        have hTc : ({w1, v, w2} : Finset V).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simpa using h2.ne
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨h1.ne', hne⟩
        have hTW : ({w1, v, w2} : Finset V) ⊆ W := by
          intro u hu
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        obtain ⟨U, -, hU, hUc⟩ := exists_isofree_card F W _ hTW hF hT m (by omega)
        exact hno ⟨U, by omega, hU⟩
      have heven : Even W.card := by
        rw [← ZMod.natCast_eq_zero_iff_even]
        have hs : ∑ x ∈ W, (1 : ZMod 2) = 0 := by
          refine Finset.sum_involution (fun a ha => Classical.choose (hF a ha)) ?_ ?_ ?_ ?_
          · intro a ha; decide
          · intro a ha _
            exact (Classical.choose_spec (hF a ha)).2.ne'
          · intro a ha
            exact (Classical.choose_spec (hF a ha)).1
          · intro a ha
            have hb := Classical.choose_spec (hF a ha)
            have hc := Classical.choose_spec (hF _ hb.1)
            exact huniq _ hb.1 _ hc.1 _ ha hc.2 hb.2.symm
        simpa using hs
      obtain ⟨r, hr⟩ := heven
      obtain ⟨v, hv⟩ : W.Nonempty := card_pos.mp (by omega)
      have hNle : (W.filter (fun w => F.Adj v w ∨ H.Adj v w)).card ≤ 1 + (2 * m + 1) := by
        have hsub : W.filter (fun w => F.Adj v w ∨ H.Adj v w) ⊆
            W.filter (fun w => F.Adj v w) ∪ W.filter (fun w => H.Adj v w) := by
          intro w hw
          rw [mem_filter] at hw
          rw [mem_union, mem_filter, mem_filter]
          exact hw.2.imp (fun h => ⟨hw.1, h⟩) (fun h => ⟨hw.1, h⟩)
        have h1 : (W.filter (fun w => F.Adj v w)).card ≤ 1 := by
          rw [card_le_one]
          intro a ha b hb
          rw [mem_filter] at ha hb
          exact huniq v hv a ha.1 b hb.1 ha.2 hb.2
        have h2 : (W.filter (fun w => H.Adj v w)).card ≤ 2 * m + 1 :=
          hH v _ (fun w hw => (mem_filter.mp hw).2)
        calc _ ≤ _ := card_le_card hsub
          _ ≤ _ := card_union_le _ _
          _ ≤ _ := by omega
      have hpar : (2 * m + 1 + 1) * k = 2 * ((m + 1) * k) := by ring
      exact fin v hv (by omega)

end In1636

theorem mixed_star_clique_odd_h_isolate_free_set_of_avoidable
    (p : ℕ) (t : Fin p → ℕ) (C_B : Type*) (B : Set (ColoredClique C_B)) (b : ℕ)
    (ht : ∀ i, 2 ≤ t i) (hh : star_tuple_h t % 2 = 1)
    (hB : has_colored_clique_ramsey_threshold B b)
    (F : SimpleGraph (Fin ((star_tuple_S t + 1) * (b - 1) + 1)))
    (hav : mixed_star_clique_avoidable t B Fᶜ) :
    deletion_graph_has_local_pattern F (star_tuple_S t + 2)
      ((star_tuple_S t + 3) / 2) := by
  classical
  obtain ⟨hb2, hall, -⟩ := hB
  obtain ⟨χ, hdeg, hpat⟩ := hav
  have hSodd : Odd (star_tuple_S t) := by
    unfold star_tuple_S
    rw [Finset.odd_sum_iff_odd_card_odd]
    have hfe : (Finset.univ.filter (fun i : Fin p => Odd (t i - 1))) =
        Finset.univ.filter (fun i : Fin p => (t i - 1) % 2 = 1) := by
      ext i; simp [Nat.odd_iff]
    rw [hfe]
    unfold star_tuple_h at hh
    exact Nat.odd_iff.mpr hh
  generalize hS : star_tuple_S t = S at *
  let H : SimpleGraph (Fin ((S + 1) * (b - 1) + 1)) :=
    { Adj := fun v w => ∃ h : Fᶜ.Adj v w, ∃ i : Fin p, χ ⟨s(v, w), h⟩ = Sum.inl i
      symm := ⟨fun v w hvw => by
        obtain ⟨h, i, hi⟩ := hvw
        refine ⟨h.symm, i, ?_⟩
        have he : (⟨s(w, v), h.symm⟩ : (Fᶜ).edgeSet) = ⟨s(v, w), h⟩ := Subtype.ext Sym2.eq_swap
        rw [he]; exact hi⟩
      loopless := ⟨fun v hv => by
        obtain ⟨h, -⟩ := hv
        exact h.ne rfl⟩ }
  have hH : ∀ (v : Fin ((S + 1) * (b - 1) + 1)) (T : Finset (Fin ((S + 1) * (b - 1) + 1))),
      (∀ w ∈ T, H.Adj v w) → T.card ≤ S := by
    intro v T hT
    have hsub : T ⊆ (Finset.univ : Finset (Fin p)).biUnion
        (fun i => T.filter (fun w => ∃ h : Fᶜ.Adj v w, χ ⟨s(v, w), h⟩ = Sum.inl i)) := by
      intro w hw
      obtain ⟨h, i, hi⟩ := hT w hw
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hw, h, hi⟩⟩
    have hi : ∀ i : Fin p,
        (T.filter (fun w => ∃ h : Fᶜ.Adj v w, χ ⟨s(v, w), h⟩ = Sum.inl i)).card ≤ t i - 1 := by
      intro i
      have hle : (((T.filter (fun w => ∃ h : Fᶜ.Adj v w, χ ⟨s(v, w), h⟩ = Sum.inl i)).card : ℕ) : ℕ∞)
          ≤ ((t i - 1 : ℕ) : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard]
        refine (Set.encard_le_encard ?_).trans (hdeg i v)
        intro w hw
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      exact_mod_cast hle
    calc T.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin p, (T.filter (fun w => ∃ h : Fᶜ.Adj v w, χ ⟨s(v, w), h⟩ = Sum.inl i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i : Fin p, (t i - 1) := Finset.sum_le_sum (fun i _ => hi i)
      _ = S := by rw [← hS]; rfl
  by_contra hgoal
  have hno : ¬ ∃ U : Finset (Fin ((S + 1) * (b - 1) + 1)),
      U.card = S + 2 ∧ ∀ u ∈ U, ∃ w ∈ U, F.Adj u w := by
    rintro ⟨U, hUc, hU⟩
    apply hgoal
    refine ⟨U, hUc, hU, ?_⟩
    let gg : Fin ((S + 1) * (b - 1) + 1) → Sym2 (Fin ((S + 1) * (b - 1) + 1)) :=
      fun u => if h : u ∈ U then s(u, Classical.choose (hU u h)) else s(u, u)
    have hfib : ∀ e ∈ U.image gg, (U.filter (fun u => gg u = e)).card ≤ 2 := by
      intro e _
      induction e using Sym2.ind with
      | _ x y =>
        refine (Finset.card_le_card ?_).trans (Finset.card_le_two (a := x) (b := y))
        intro u hu
        rw [Finset.mem_filter] at hu
        have hmem : u ∈ gg u := by
          simp only [gg, dif_pos hu.1]
          exact Sym2.mem_mk_left _ _
        rw [hu.2, Sym2.mem_iff] at hmem
        simpa using hmem
    have hcard := Finset.card_le_mul_card_image U 2 hfib
    have hsubE : ((U.image gg : Finset _) : Set (Sym2 (Fin ((S + 1) * (b - 1) + 1)))) ⊆
        {e | e ∈ F.edgeSet ∧ ∀ v ∈ e, v ∈ U} := by
      intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      have hsp := Classical.choose_spec (hU u hu)
      simp only [gg, dif_pos hu]
      refine ⟨hsp.2, ?_⟩
      intro v hv
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact hu
      · exact hsp.1
    refine le_trans ?_ (Set.encard_le_encard hsubE)
    rw [Set.encard_coe_eq_coe_finsetCard]
    have : (S + 3) / 2 ≤ (U.image gg).card := by omega
    exact_mod_cast this
  obtain ⟨I, -, hIc, hind⟩ := In1636.indep_exists S hSodd F H hH hno (b - 1) Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin])
  have hIb : I.card = b := by omega
  let φ := I.orderEmbOfFin hIb
  have hφ : ∀ i, φ i ∈ I := fun i => Finset.orderEmbOfFin_mem I hIb i
  have hadj : ∀ i j : Fin b, i ≠ j → Fᶜ.Adj (φ i) (φ j) := by
    intro i j hij
    rw [SimpleGraph.compl_adj]
    exact ⟨fun h => hij (φ.injective h), (hind _ (hφ i) _ (hφ j)).1⟩
  have hlab : ∀ (i j : Fin b) (hG : Fᶜ.Adj (φ i) (φ j)),
      ∃ c : C_B, χ ⟨s(φ i, φ j), hG⟩ = Sum.inr c := by
    intro i j hG
    cases hc : χ ⟨s(φ i, φ j), hG⟩ with
    | inl i' => exact absurd ⟨hG, i', hc⟩ (hind _ (hφ i) _ (hφ j)).2
    | inr c => exact ⟨c, rfl⟩
  have h01 : (⟨0, by omega⟩ : Fin b) ≠ ⟨1, by omega⟩ := by
    intro h; simp [Fin.ext_iff] at h
  obtain ⟨c0, -⟩ := hlab _ _ (hadj _ _ h01)
  let ℓ : Sym2 (Fin ((S + 1) * (b - 1) + 1)) → C_B := fun e =>
    if h : e ∈ (Fᶜ).edgeSet then Sum.elim (fun _ => c0) id (χ ⟨e, h⟩) else c0
  obtain ⟨pat, hpatB, f, hf⟩ := hall (fun e => ℓ (Sym2.map φ e.1))
  apply hpat pat hpatB
  refine ⟨f.trans φ.toEmbedding, ?_⟩
  intro x y hxy
  have hG : Fᶜ.Adj (φ (f x)) (φ (f y)) := hadj _ _ (f.injective.ne hxy)
  refine ⟨hG, ?_⟩
  obtain ⟨hG', hval⟩ := hf x y hxy
  obtain ⟨c, hc⟩ := hlab (f x) (f y) hG
  have hval' : ℓ (Sym2.map φ s(f x, f y)) = pat.coloring ⟨s(x, y), hxy⟩ := hval
  rw [Sym2.map_mk] at hval'
  simp only [ℓ] at hval'
  rw [dif_pos (show s(φ (f x), φ (f y)) ∈ (Fᶜ).edgeSet from hG), hc] at hval'
  show χ ⟨s(φ (f x), φ (f y)), hG⟩ = _
  rw [hc, ← hval']
  rfl
