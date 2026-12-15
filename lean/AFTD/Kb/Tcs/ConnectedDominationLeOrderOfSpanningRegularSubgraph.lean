import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsKFoldCover
import AFTD.Kb.Tcs.GraphConnectedDominationNum
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.GraphIsConnectedDominatingSet
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# connected_domination_le_order_of_spanning_regular_subgraph

Topic: graphs   Node: 7ebfcb749930

Provenance: formalization of a published result. Source: scout/2612-18670-vanishing-domination-ratios-in-graph-covers.md:364

Let F be a finite connected d-regular simple graph on n vertices containing a connected spanning s-regular subgraph H. Then there exists a connected (d + 1 - s)-fold cover G → F such that the connected domination number of G satisfies γ_c(G) ≤ n.
-/

noncomputable def connected_domination_le_order_of_spanning_regular_subgraph_removeEquiv
    (m : ℕ) (a b : Fin m) :
    {x : Fin m // x ≠ a} ≃ {y : Fin m // y ≠ b} := by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_subtype_compl (fun x : Fin m => x = a),
      Fintype.card_subtype_compl (fun y : Fin m => y = b)]
  simp

noncomputable def connected_domination_le_order_of_spanning_regular_subgraph_swapOptionEquiv
    (m : ℕ) (a b : Fin m) : Option (Fin m) ≃ Option (Fin m) := by
  classical
  let e := connected_domination_le_order_of_spanning_regular_subgraph_removeEquiv m a b
  exact
    { toFun := fun x =>
        match x with
        | none => some b
        | some x => if hx : x = a then none else some (e ⟨x, hx⟩).1
      invFun := fun y =>
        match y with
        | none => some a
        | some y => if hy : y = b then none else some (e.symm ⟨y, hy⟩).1
      left_inv := by
        intro x
        cases x with
        | none => simp
        | some x =>
            dsimp only
            by_cases hx : x = a
            · simp [hx]
            · have hne : (e ⟨x, hx⟩).1 ≠ b := (e ⟨x, hx⟩).2
              simp [hx, hne]
      right_inv := by
        intro y
        cases y with
        | none => simp
        | some y =>
            dsimp only
            by_cases hy : y = b
            · simp [hy]
            · have hne : (e.symm ⟨y, hy⟩).1 ≠ a := (e.symm ⟨y, hy⟩).2
              simp [hy, hne] }

lemma connected_domination_le_order_of_spanning_regular_subgraph_swapOptionEquiv_none
    (m : ℕ) (a b : Fin m) :
    connected_domination_le_order_of_spanning_regular_subgraph_swapOptionEquiv m a b none
      = some b := by
  simp [connected_domination_le_order_of_spanning_regular_subgraph_swapOptionEquiv]

lemma connected_domination_le_order_of_spanning_regular_subgraph_swapOptionEquiv_self
    (m : ℕ) (a b : Fin m) :
    connected_domination_le_order_of_spanning_regular_subgraph_swapOptionEquiv m a b (some a)
      = none := by
  simp [connected_domination_le_order_of_spanning_regular_subgraph_swapOptionEquiv]

open Classical in
/-- Connected domination number upper bound for covering graphs from spanning regular subgraphs (Theorem 4.1 of arXiv:2612.18670). -/
theorem connected_domination_le_order_of_spanning_regular_subgraph
    {V : Type*} [Fintype V] (F : SimpleGraph V) (n d s : ℕ)
    (hn : Fintype.card V = n) (hF_conn : F.Connected) (hF_reg : F.IsRegularOfDegree d)
    (H : SimpleGraph V) (hH_sub : H ≤ F) (hH_reg : H.IsRegularOfDegree s) (hH_conn : H.Connected) :
    ∃ (V' : Type*) (_ : Fintype V') (G : SimpleGraph V') (π : V' → V),
      G.Connected ∧ graph_is_k_fold_cover G F π (d + 1 - s) ∧
      graph_connected_domination_num G ≤ (n : ℕ∞) := by
  classical
  have hcardE : ∀ v : V, Fintype.card {w : V // F.Adj v w ∧ ¬ H.Adj v w} = d - s := by
    intro v
    let S : Finset V := F.neighborFinset v \ H.neighborFinset v
    have hcard : Fintype.card {w : V // F.Adj v w ∧ ¬ H.Adj v w} = S.card := by
      let e : {w : V // F.Adj v w ∧ ¬ H.Adj v w} ≃ ↥S :=
      { toFun := fun x => ⟨x.1, by
          simp only [S, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
          exact x.2⟩
        invFun := fun x => ⟨x.1, by
          have hx := x.2
          simp only [S, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hx
          exact hx⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; rfl }
      rw [Fintype.card_congr e, Fintype.card_coe]
    have hHsub : H.neighborFinset v ⊆ F.neighborFinset v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hH_sub hw
    have hcardF : (F.neighborFinset v).card = d := hF_reg v
    have hcardH : (H.neighborFinset v).card = s := hH_reg v
    rw [hcard]
    simp only [S, Finset.card_sdiff]
    have hinter : H.neighborFinset v ∩ F.neighborFinset v = H.neighborFinset v :=
      Finset.inter_eq_left.mpr hHsub
    rw [hinter, hcardF, hcardH]
  have hVne : Nonempty V := hH_conn.nonempty
  obtain ⟨v0⟩ := hVne
  have hs_le_d : s ≤ d := by
    have hHsub : H.neighborFinset v0 ⊆ F.neighborFinset v0 := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hH_sub hw
    have hle : (H.neighborFinset v0).card ≤ (F.neighborFinset v0).card := Finset.card_le_card hHsub
    simpa [hH_reg v0, hF_reg v0] using hle
  let m : ℕ := d - s
  have hm : m + 1 = d + 1 - s := by omega
  let E : V → Type _ := fun v => {w : V // F.Adj v w ∧ ¬ H.Adj v w}
  have hcardEm : ∀ v : V, Fintype.card (E v) = m := fun v => hcardE v
  let p : ∀ v : V, E v ≃ Fin m := fun v => Fintype.equivFinOfCardEq (hcardEm v)
  let e : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr hn)
  let fwd : (i j : Fin n) → i < j → Option (Fin m) ≃ Option (Fin m) :=
    fun i j _ =>
      if hF : F.Adj (e.symm i) (e.symm j) then
        if hH : H.Adj (e.symm i) (e.symm j) then Equiv.refl _
        else connected_domination_le_order_of_spanning_regular_subgraph_swapOptionEquiv m
              (p (e.symm i) ⟨e.symm j, hF, hH⟩)
              (p (e.symm j) ⟨e.symm i, hF.symm, fun hvu => hH hvu.symm⟩)
      else Equiv.refl _
  have fwd_H : ∀ (i j : Fin n) (hlt : i < j),
      H.Adj (e.symm i) (e.symm j) → fwd i j hlt none = none := by
    intro i j hlt hH
    have hF : F.Adj (e.symm i) (e.symm j) := hH_sub hH
    dsimp only [fwd]
    rw [dif_pos hF, dif_pos hH]
    rfl
  have fwd_some : ∀ (i j : Fin n) (hlt : i < j) (hF : F.Adj (e.symm i) (e.symm j))
      (hH : ¬ H.Adj (e.symm i) (e.symm j)),
      fwd i j hlt (some (p (e.symm i) ⟨e.symm j, hF, hH⟩)) = none := by
    intro i j hlt hF hH
    dsimp only [fwd]
    rw [dif_pos hF, dif_neg hH]
    exact connected_domination_le_order_of_spanning_regular_subgraph_swapOptionEquiv_self m _ _
  have fwd_none : ∀ (i j : Fin n) (hlt : i < j) (hF : F.Adj (e.symm i) (e.symm j))
      (hH : ¬ H.Adj (e.symm i) (e.symm j)),
      fwd i j hlt none = some (p (e.symm j) ⟨e.symm i, hF.symm, fun hvu => hH hvu.symm⟩) := by
    intro i j hlt hF hH
    dsimp only [fwd]
    rw [dif_pos hF, dif_neg hH]
    exact connected_domination_le_order_of_spanning_regular_subgraph_swapOptionEquiv_none m _ _
  let W := Fin n × Option (Fin m)
  let adjW : W → W → Prop := fun x y =>
    (∃ h : x.1 < y.1, ∃ hF : F.Adj (e.symm x.1) (e.symm y.1), fwd x.1 y.1 h x.2 = y.2) ∨
    (∃ h : y.1 < x.1, ∃ hF : F.Adj (e.symm y.1) (e.symm x.1), fwd y.1 x.1 h y.2 = x.2)
  let GW : SimpleGraph W :=
    { Adj := adjW
      symm := ⟨by
        intro x y h
        rcases h with ⟨hlt, hF, heq⟩ | ⟨hlt, hF, heq⟩
        · exact Or.inr ⟨hlt, hF, heq⟩
        · exact Or.inl ⟨hlt, hF, heq⟩⟩
      loopless := ⟨by
        intro x h
        rcases h with ⟨hlt, -⟩ | ⟨hlt, -⟩
        · exact lt_irrefl _ hlt
        · exact lt_irrefl _ hlt⟩ }
  let V' := ULift W
  let G : SimpleGraph V' := GW.comap ULift.down
  let π : V' → V := fun z => e.symm z.down.1
  let D : Set V' := {z | z.down.2 = none}
  let f : V → V' := fun v => ULift.up (e v, none)
  have det : ∀ (i j : Fin n) (a b b' : Option (Fin m)),
      adjW (i, a) (j, b) → adjW (i, a) (j, b') → b = b' := by
    intro i j a b b' h1 h2
    dsimp only [adjW] at h1 h2
    rcases h1 with ⟨hlt, hF, heq⟩ | ⟨hlt, hF, heq⟩
    · rcases h2 with ⟨hlt2, _, heq2⟩ | ⟨hlt2, _, _⟩
      · exact heq.symm.trans heq2
      · exact absurd hlt2 (lt_asymm hlt)
    · rcases h2 with ⟨hlt2, _, _⟩ | ⟨hlt2, _, heq2⟩
      · exact absurd hlt (lt_asymm hlt2)
      · exact (fwd j i hlt).injective (heq.trans heq2.symm)
  let homH : H →g G :=
    { toFun := f
      map_rel' := by
        intro u v huv
        change adjW (e u, none) (e v, none)
        have hF : F.Adj u v := hH_sub huv
        have hne : e u ≠ e v := by
          intro h
          have h2 : u = v := e.injective h
          rw [h2] at hF
          exact SimpleGraph.irrefl F hF
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · refine Or.inl ⟨hlt, ?_, ?_⟩
          · simpa using hF
          · exact fwd_H (e u) (e v) hlt (by simpa using huv)
        · refine Or.inr ⟨hlt, ?_, ?_⟩
          · simpa using hF.symm
          · exact fwd_H (e v) (e u) hlt (by simpa using huv.symm) }
  have homH_apply : ∀ v : V, homH v = f v := by
    intro v
    dsimp only [homH]
    rfl
  have sec_eq : ∀ v : V, π (f v) = v := fun v => by
    change e.symm (e v) = v
    exact e.symm_apply_apply v
  have d_of_D : ∀ z : V', z.down.2 = none → z = f (π z) := by
    intro z hz
    rcases z with ⟨⟨i, a⟩⟩
    have ha : a = none := hz
    subst ha
    show ULift.up (i, none) = ULift.up (e (e.symm i), none)
    rw [e.apply_symm_apply]
  have key_exists : ∀ (i j : Fin n) (a : Option (Fin m)),
      F.Adj (e.symm i) (e.symm j) → ∃ b, adjW (i, a) (j, b) := by
    intro i j a hF
    have hne : i ≠ j := by
      intro h
      rw [h] at hF
      exact SimpleGraph.irrefl F hF
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨fwd i j hlt a, Or.inl ⟨hlt, hF, rfl⟩⟩
    · refine ⟨(fwd j i hlt).symm a, Or.inr ⟨hlt, hF.symm, ?_⟩⟩
      exact Equiv.apply_symm_apply (fwd j i hlt) a
  have stepA : ∀ z : V', z.down.2 = none ∨ ∃ d : V', d.down.2 = none ∧ G.Adj z d := by
    intro z
    rcases z with ⟨⟨i, a⟩⟩
    cases a with
    | none => exact Or.inl rfl
    | some xv =>
        right
        let w : E (e.symm i) := (p (e.symm i)).symm xv
        have hpw : p (e.symm i) w = xv := Equiv.apply_symm_apply (p (e.symm i)) xv
        have hFadj : F.Adj (e.symm i) w.1 := w.2.1
        have hHadj : ¬ H.Adj (e.symm i) w.1 := w.2.2
        have hne : i ≠ e w.1 := by
          intro h
          have hw : w.1 = e.symm i := by
            have := congrArg e.symm h
            simpa using this.symm
          rw [hw] at hFadj
          exact SimpleGraph.irrefl F hFadj
        rcases lt_or_gt_of_ne hne with hij | hij
        · have hF' : F.Adj (e.symm i) (e.symm (e w.1)) := by simpa using hFadj
          have hH' : ¬ H.Adj (e.symm i) (e.symm (e w.1)) := by simpa using hHadj
          refine ⟨ULift.up (e w.1, none), rfl, Or.inl ⟨hij, by simpa using hFadj, ?_⟩⟩
          have hval : xv = p (e.symm i) ⟨e.symm (e w.1), hF', hH'⟩ := by
            rw [show (⟨e.symm (e w.1), hF', hH'⟩ : E (e.symm i)) = w from
              Subtype.ext (by simp)]
            exact hpw.symm
          rw [hval]
          exact fwd_some i (e w.1) hij hF' hH'
        · have hF' : F.Adj (e.symm (e w.1)) (e.symm i) := by simpa using hFadj.symm
          have hH' : ¬ H.Adj (e.symm (e w.1)) (e.symm i) := by
            intro hh
            exact hHadj (by simpa using hh.symm)
          refine ⟨ULift.up (e w.1, none), rfl, Or.inr ⟨hij, by simpa using hFadj.symm, ?_⟩⟩
          have hval : xv = p (e.symm i) ⟨e.symm (e w.1), hF'.symm, fun hvu => hH' hvu.symm⟩ := by
            rw [show (⟨e.symm (e w.1), hF'.symm, fun hvu => hH' hvu.symm⟩ : E (e.symm i)) = w from
              Subtype.ext (by simp)]
            exact hpw.symm
          rw [hval]
          exact fwd_none (e w.1) i hij hF' hH'
  have hreach : ∀ z : V', G.Reachable (f v0) z := by
    intro z
    rcases stepA z with hz | ⟨d, hd, hadj⟩
    · have hzeq : z = f (π z) := d_of_D z hz
      rw [hzeq]
      have h1 := (hH_conn.preconnected v0 (π z)).map homH
      simpa [homH_apply] using h1
    · have hdeq : d = f (π d) := d_of_D d hd
      have h1 : G.Reachable (f v0) (f (π d)) := by
        have h := (hH_conn.preconnected v0 (π d)).map homH
        simpa [homH_apply] using h
      have h2 : G.Reachable (f (π d)) z := by
        rw [← hdeq]
        exact hadj.symm.reachable
      exact h1.trans h2
  have hGconn : G.Connected := by
    haveI : Nonempty V' := ⟨f v0⟩
    refine SimpleGraph.Connected.mk ?_
    intro z w
    exact (hreach z).symm.trans (hreach w)
  have hreachD : ∀ (u v : V), (G.induce D).Reachable (⟨f u, rfl⟩ : ↥D) (⟨f v, rfl⟩ : ↥D) := by
    intro u v
    let hHD : H →g G.induce D :=
      { toFun := fun x => ⟨f x, rfl⟩
        map_rel' := by
          intro a b hab
          rw [SimpleGraph.induce_adj]
          simpa [homH_apply] using homH.map_adj hab }
    have h := (hH_conn.preconnected u v).map hHD
    exact h
  have hdom : graph_is_connected_dominating_set G D := by
    constructor
    · intro z hz
      rcases stepA z with h | ⟨d, hd, hadj⟩
      · exact absurd h hz
      · exact ⟨d, hd, hadj⟩
    · haveI : Nonempty ↥D := ⟨⟨f v0, rfl⟩⟩
      refine SimpleGraph.Connected.mk ?_
      intro x y
      have hx : x.1 = f (π x.1) := d_of_D x.1 x.2
      have hy : y.1 = f (π y.1) := d_of_D y.1 y.2
      have e1 : (⟨f (π x.1), rfl⟩ : ↥D) = x := Subtype.ext hx.symm
      have e2 : (⟨f (π y.1), rfl⟩ : ↥D) = y := Subtype.ext hy.symm
      rw [← e1, ← e2]
      exact hreachD (π x.1) (π y.1)
  have hDencard : D.encard = (n : ℕ∞) := by
    have heq : ↥D ≃ V :=
      { toFun := fun z => π z.1
        invFun := fun v => ⟨f v, rfl⟩
        left_inv := by
          intro z
          apply Subtype.ext
          exact (d_of_D z.1 z.2).symm
        right_inv := fun v => sec_eq v }
    have hcard : Fintype.card ↥D = n := by
      rw [Fintype.card_congr heq, hn]
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, hcard]
  have hdomnum : graph_connected_domination_num G ≤ (n : ℕ∞) := by
    rw [graph_connected_domination_num]
    refine le_trans (iInf_le (fun X => ⨅ (_ : graph_is_connected_dominating_set G X), X.encard) D) ?_
    refine le_trans (iInf_le (fun _ : graph_is_connected_dominating_set G D => D.encard) hdom) ?_
    rw [hDencard]
  have hnbr : ∀ z : V', Set.BijOn π (G.neighborSet z) (F.neighborSet (π z)) := by
    intro z
    rcases z with ⟨⟨i, a⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rw [SimpleGraph.mem_neighborSet] at hw ⊢
      rcases w with ⟨⟨j, b⟩⟩
      rcases hw with ⟨hlt, hF, -⟩ | ⟨hlt, hF, -⟩
      · exact hF
      · exact hF.symm
    · intro w hw w' hw' hpeq
      rw [SimpleGraph.mem_neighborSet] at hw hw'
      rcases w with ⟨⟨j, b⟩⟩
      rcases w' with ⟨⟨j', b'⟩⟩
      have hj : j = j' := by
        have h := congrArg e hpeq
        simpa [π] using h
      subst hj
      have hbb := det i j a b b' hw hw'
      subst hbb
      rfl
    · intro y hy
      rw [SimpleGraph.mem_neighborSet] at hy
      have hy' : F.Adj (e.symm i) (e.symm (e y)) := by simpa [π] using hy
      obtain ⟨b, hb⟩ := key_exists i (e y) a hy'
      refine ⟨ULift.up (e y, b), ?_, ?_⟩
      · rw [SimpleGraph.mem_neighborSet]
        exact hb
      · change e.symm (e y) = y
        exact e.symm_apply_apply y
  have hfiber : ∀ y : V, (π ⁻¹' {y}).encard = (d + 1 - s : ℕ) := by
    intro y
    have e1 : ↥(π ⁻¹' {y}) ≃ Option (Fin m) :=
      { toFun := fun z => z.1.down.2
        invFun := fun a => ⟨ULift.up (e y, a), by
          simp [π]⟩
        left_inv := by
          intro z
          apply Subtype.ext
          rcases z with ⟨⟨⟨i, a⟩⟩, hz⟩
          have hzi : e.symm i = y := hz
          have hi : i = e y := by
            have := congrArg e hzi
            simpa using this
          simp only
          rw [hi]
        right_inv := fun a => rfl }
    have hcard : Fintype.card ↥(π ⁻¹' {y}) = m + 1 := by
      rw [Fintype.card_congr e1, Fintype.card_option, Fintype.card_fin]
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, hcard, hm]
  refine ⟨V', inferInstance, G, π, hGconn, ?_, hdomnum⟩
  refine ⟨?_, hnbr, hfiber⟩
  intro v
  exact ⟨f v, sec_eq v⟩
