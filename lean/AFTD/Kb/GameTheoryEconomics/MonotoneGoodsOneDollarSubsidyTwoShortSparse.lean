import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MonotoneGoodsOneDollarSubsidyTwoShortCut
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsEnvyFreeWithSubsidy
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.Tcs.F

/-!
# monotone_goods_one_dollar_subsidy_two_short_sparse

Topic: fair_division   Node: 69c57baae383

Provenance: original. Related work: OP-4525, IN-2862. Sparse exceptions in the two-short regime, inspired by the deletion problem and the transfer rule. Finite checks in experiment 82155.

For n at least four and 2n−2 indivisible goods, distinguish an arbitrary agent z whose valuations are unrestricted. The other agents have nonnegative monotone valuations starting at zero with marginal increases at most one. In each of those rows all two-good bundles differ in value by at most one. Suppose there is a common good x₀ such that in each of those rows at most one two-good bundle has value strictly greater than the value of x₀ plus one. Then there exists a complete allocation with envy-eliminating nonnegative subsidies at most one per agent.
-/

set_option maxHeartbeats 2000000
namespace SubsidySplit

open Finset

variable {m : ℕ}

def closed (E : Finset (Finset (Fin m))) (U : Finset (Fin m)) : Prop :=
  ∀ e ∈ E, ∀ a ∈ e, a ∈ U → e ⊆ U

theorem closed_union {E : Finset (Finset (Fin m))} {U W : Finset (Fin m)}
    (hu : closed E U) (hw : closed E W) : closed E (U ∪ W) := by
  intro e he a ha h b hb
  rcases mem_union.mp h with h | h
  · exact mem_union_left _ (hu e he a ha h hb)
  · exact mem_union_right _ (hw e he a ha h hb)

theorem closed_sdiff {E : Finset (Finset (Fin m))} {U W : Finset (Fin m)}
    (hu : closed E U) (hw : closed E W) : closed E (U \ W) := by
  intro e he a ha h b hb
  obtain ⟨hau, haw⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨hu e he a ha hau hb, fun hbw => haw (hw e he b hb hbw ha)⟩

theorem min_closed {E : Finset (Finset (Fin m))} {W : Finset (Fin m)}
    (hw : W.Nonempty) (hc : closed E W) :
    ∃ C ⊆ W, C.Nonempty ∧ closed E C ∧
      (∀ S ⊆ C, S.Nonempty → closed E S → S = C) := by
  classical
  let L := W.powerset.filter fun X => X.Nonempty ∧ closed E X
  have hL : W ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (fun _ h => h), hw, hc⟩
  obtain ⟨C, hC, hmin⟩ := L.exists_min_image Finset.card ⟨W, hL⟩
  obtain ⟨hCW, hne, hcl⟩ := mem_filter.mp hC
  have hsub := mem_powerset.mp hCW
  refine ⟨C, hsub, hne, hcl, ?_⟩
  intro S hS hn hs
  exact eq_of_subset_of_card_le hS (hmin S (mem_filter.mpr
    ⟨mem_powerset.mpr (hS.trans hsub), hn, hs⟩))

-- Grow the component one vertex at a time, recording a fresh edge at each step.
theorem span_edges {E : Finset (Finset (Fin m))}
    (htwo : ∀ e ∈ E, e.card = 2) {C : Finset (Fin m)}
    (hne : C.Nonempty) (hc : closed E C)
    (hmin : ∀ S ⊆ C, S.Nonempty → closed E S → S = C) :
    ∃ F ⊆ E, F.card + 1 = C.card ∧ ∀ e ∈ F, e ⊆ C := by
  have grow (k : ℕ) (hk : k < C.card) :
      ∃ S ⊆ C, S.card = k + 1 ∧ ∃ F ⊆ E, F.card = k ∧ ∀ e ∈ F, e ⊆ S := by
    induction k with
    | zero =>
      obtain ⟨x, hx⟩ := hne
      exact ⟨{x}, singleton_subset_iff.mpr hx, by simp, ∅, empty_subset _, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hSC, hS, F, hFE, hF, hin⟩ := ih (by omega)
      have cross : ∃ e ∈ E, ∃ a ∈ e, a ∈ S ∧ ¬ e ⊆ S := by
        by_contra h
        have hcl : closed E S := by
          intro e he a ha has
          by_contra hbad
          exact h ⟨e, he, a, ha, has, hbad⟩
        have heq := hmin S hSC (card_pos.mp (by omega)) hcl
        rw [heq] at hS
        omega
      obtain ⟨e, he, a, ha, has, hbad⟩ := cross
      obtain ⟨b, hb, hbs⟩ := Finset.not_subset.mp hbad
      have hbc := hc e he a ha (hSC has) hb
      have hef : e ∉ F := fun h => hbad (hin e h)
      have hab : a ≠ b := fun h => hbs (h ▸ has)
      have pair : ({a, b} : Finset (Fin m)) = e := by
        exact eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
          ((htwo e he).trans (card_pair hab).symm).le
      refine ⟨insert b S, insert_subset hbc hSC, ?_, insert e F, insert_subset he hFE, ?_, ?_⟩
      · rw [card_insert_of_notMem hbs, hS]
      · rw [card_insert_of_notMem hef, hF]
      · intro f hf
        rcases mem_insert.mp hf with hfe | hf
        · rw [hfe, ← pair]
          exact insert_subset (mem_insert_of_mem has)
            (singleton_subset_iff.mpr (mem_insert_self _ _))
        · exact (hin f hf).trans (subset_insert b S)
  have hpos := hne.card_pos
  obtain ⟨S, hSC, _, F, hFE, hF, hin⟩ := grow (C.card - 1) (by omega)
  exact ⟨F, hFE, by omega, fun e he => (hin e he).trans hSC⟩

-- Edges entirely in W cannot cover an incident vertex outside W.
theorem count_outside {E J : Finset (Finset (Fin m))}
    (htwo : ∀ e ∈ E, e.card = 2) (hJ : J ⊆ E)
    {W : Finset (Fin m)} (hW : W ⊆ E.biUnion id) (hin : ∀ e ∈ J, e ⊆ W) :
    (E.biUnion id).card + 2 * J.card ≤ W.card + 2 * E.card := by
  have sub : (E.biUnion id) \ W ⊆ (E \ J).biUnion id := by
    intro x hx
    obtain ⟨hxB, hxW⟩ := mem_sdiff.mp hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hxB
    exact mem_biUnion.mpr ⟨e, mem_sdiff.mpr ⟨he, fun h => hxW (hin e h hxe)⟩, hxe⟩
  have bound : ((E.biUnion id) \ W).card ≤ 2 * (E \ J).card := by
    calc
      _ ≤ ((E \ J).biUnion id).card := card_le_card sub
      _ ≤ ∑ e ∈ E \ J, e.card := card_biUnion_le
      _ = ∑ _e ∈ E \ J, 2 := sum_congr rfl fun e he => htwo e (mem_sdiff.mp he).1
      _ = 2 * (E \ J).card := by simp [mul_comm]
  have h1 := card_sdiff_add_card_eq_card hW
  have h2 := card_sdiff_add_card_eq_card hJ
  omega

-- Two disjoint components together use at least their combined size minus two edges.
theorem two_closed {E : Finset (Finset (Fin m))}
    (htwo : ∀ e ∈ E, e.card = 2) {C D : Finset (Fin m)}
    (hC : C ⊆ E.biUnion id) (hD : D ⊆ E.biUnion id) (hdis : Disjoint C D)
    (hnc : C.Nonempty) (hcc : closed E C)
    (hmc : ∀ S ⊆ C, S.Nonempty → closed E S → S = C)
    (hnd : D.Nonempty) (hcd : closed E D)
    (hmd : ∀ S ⊆ D, S.Nonempty → closed E S → S = D) :
    (E.biUnion id).card + C.card + D.card ≤ 2 * E.card + 4 := by
  obtain ⟨F, hF, hf, hfc⟩ := span_edges htwo hnc hcc hmc
  obtain ⟨G, hG, hg, hgd⟩ := span_edges htwo hnd hcd hmd
  have hfg : Disjoint F G := by
    refine disjoint_left.mpr ?_
    intro e heF heG
    have hp : 0 < e.card := by rw [htwo e (hF heF)]; decide
    obtain ⟨x, hx⟩ := card_pos.mp hp
    exact disjoint_left.mp hdis (hfc e heF hx) (hgd e heG hx)
  have hin : ∀ e ∈ F ∪ G, e ⊆ C ∪ D := by
    intro e he x hx
    rcases mem_union.mp he with h | h
    · exact mem_union_left _ (hfc e h hx)
    · exact mem_union_right _ (hgd e h hx)
  have h := count_outside htwo (union_subset hF hG) (union_subset hC hD) hin
  rw [card_union_of_disjoint hfg, card_union_of_disjoint hdis] at h
  omega

set_option maxHeartbeats 1000000 in
theorem «split» {r : ℕ} (hr : 3 ≤ r) (V : Finset (Fin m)) (E : Finset (Finset (Fin m)))
    (hv : V.card + 1 = 2*r) (he : E.card ≤ r)
    (hs : ∀ e ∈ E, e ⊆ V ∧ e.card = 2) :
    (∃ H ⊆ V, H.card = r-1 ∧ closed E H) ∨
    (∃ Q ⊆ V, Q.card = r+1 ∧ (∀ e ∈ E, e ⊆ Q) ∧
      (∀ S ⊆ Q, S.Nonempty → closed E S → S = Q)) := by
  classical
  by_cases h : ∃ H ⊆ V, H.card = r-1 ∧ closed E H
  · exact Or.inl h
  right
  have htwo : ∀ e ∈ E, e.card = 2 := fun e he => (hs e he).2
  have hV : closed E V := fun e he _ _ _ => (hs e he).1
  have no_r (W : Finset (Fin m)) (hw : W ⊆ V) (hc : closed E W) : W.card ≠ r := by
    intro heq
    have hh := card_sdiff_add_card_eq_card hw
    exact h ⟨V \ W, sdiff_subset, by omega, closed_sdiff hV hc⟩
  let B := E.biUnion id
  let Z := V \ B
  have hBV : B ⊆ V := biUnion_subset.mpr fun e he => (hs e he).1
  have hB : closed E B := fun e he _ _ _ _ hx => mem_biUnion.mpr ⟨e, he, hx⟩
  have hZ : Z.card + B.card = V.card := card_sdiff_add_card_eq_card hBV
  -- Choose as many incident vertices as possible without exceeding r-1.
  let L := B.powerset.filter fun U => U.card ≤ r-1 ∧ closed E U
  have h0 : (∅ : Finset (Fin m)) ∈ L := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp,fun _ _ _ _ h => (notMem_empty _ h).elim⟩
  obtain ⟨U, hU, hmax⟩ := L.exists_max_image Finset.card ⟨∅, h0⟩
  obtain ⟨hUB', hu, huc⟩ := mem_filter.mp hU
  have hUB := mem_powerset.mp hUB'
  -- Even adding all isolated vertices cannot bring U up to r-1.
  have pad : U.card + Z.card ≤ r-2 := by
    by_contra hpad
    obtain ⟨Y, hY, hy⟩ := exists_subset_card_eq (show r-1-U.card ≤ Z.card by omega)
    have hyc : closed E Y := by
      intro e he a ha hay
      exact False.elim ((mem_sdiff.mp (hY hay)).2 (mem_biUnion.mpr ⟨e, he, ha⟩))
    have hd : Disjoint U Y := disjoint_left.mpr fun _ hu hy =>
      (mem_sdiff.mp (hY hy)).2 (hUB hu)
    refine h ⟨U ∪ Y, union_subset (hUB.trans hBV) (hY.trans sdiff_subset), ?_,
      closed_union huc hyc⟩
    rw [card_union_of_disjoint hd]
    omega
  let Q := B \ U
  have hQB : Q ⊆ B := sdiff_subset
  have hQ : closed E Q := closed_sdiff hB huc
  have hq : Q.card + U.card = B.card := card_sdiff_add_card_eq_card hUB
  have big : r+1 ≤ Q.card := by omega
  have large (S : Finset (Fin m)) (hS : S ⊆ Q) (hn : S.Nonempty) (hc : closed E S) :
      Z.card + 3 ≤ S.card := by
    have hd : Disjoint U S := disjoint_left.mpr fun _ hu hs =>
      (mem_sdiff.mp (hS hs)).2 hu
    have hadd := card_union_of_disjoint hd
    have hsub := union_subset hUB (hS.trans hQB)
    have hcl := closed_union huc hc
    have hnr := no_r _ (hsub.trans hBV) hcl
    have hpos := hn.card_pos
    have hgt : ¬ (U ∪ S).card ≤ r-1 := by
      intro hle
      have := hmax (U ∪ S) (mem_filter.mpr ⟨mem_powerset.mpr hsub, hle, hcl⟩)
      omega
    omega
  -- If Q split, one component on each side would require too many edges.
  have minimal : ∀ S ⊆ Q, S.Nonempty → closed E S → S = Q := by
    intro S hS hn hc
    by_contra hne
    have hrest : (Q \ S).Nonempty :=
      sdiff_nonempty.mpr (fun hqs => hne (Finset.Subset.antisymm hS hqs))
    obtain ⟨C, hC, hnC, hcC, hmC⟩ := min_closed hn hc
    obtain ⟨D, hD, hnD, hcD, hmD⟩ := min_closed hrest (closed_sdiff hQ hc)
    have hCQ := hC.trans hS
    have hDQ : D ⊆ Q := hD.trans sdiff_subset
    have hdis : Disjoint C D := disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp (hD hy)).2 (hC hx)
    have hlargeC := large C hCQ hnC hcC
    have hlargeD := large D hDQ hnD hcD
    have bound : B.card + C.card + D.card ≤ 2 * E.card + 4 :=
      two_closed htwo (hCQ.trans hQB) (hDQ.trans hQB) hdis hnC hcC hmC hnD hcD hmD
    omega
  obtain ⟨F, hF, hf, hin⟩ := span_edges htwo (C := Q) (card_pos.mp (by omega)) hQ minimal
  have hle := card_le_card hF
  have heq := eq_of_subset_of_card_le hF (by omega)
  rw [heq] at hin
  exact ⟨Q, hQB.trans hBV, by omega, hin, minimal⟩

end SubsidySplit
namespace SubsidySplit
open Finset
variable {m : ℕ}

theorem bridge_exit {Q : Finset (Fin m)} {E : Finset (Finset (Fin m))}
    (hs : ∀ e ∈ E, e ⊆ Q ∧ e.card = 2)
    (hc : ∀ S ⊆ Q, S.Nonempty → closed E S → S = Q)
    {S : Finset (Fin m)} (sub : S ⊆ Q) (hn : S.Nonempty) (hne : S ≠ Q) :
    ∃ a ∈ S, ∃ b ∈ Q, b ∉ S ∧ ({a,b} : Finset (Fin m)) ∈ E := by
  by_contra h
  apply hne
  apply hc S sub hn
  intro e he a ha has b hb
  by_contra hbs
  apply h
  refine ⟨a, has, b, (hs e he).1 hb, hbs, ?_⟩
  have hab : a ≠ b := fun t => hbs (t ▸ has)
  have eq : ({a,b} : Finset (Fin m)) = e := by
    apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    exact le_of_eq ((hs e he).2.trans (card_pair_eq_two_iff.mpr hab).symm)
  rw [eq]
  exact he

theorem bridge_grow {Q : Finset (Fin m)} {E : Finset (Finset (Fin m))}
    (hs : ∀ e ∈ E, e ⊆ Q ∧ e.card = 2)
    (hc : ∀ S ⊆ Q, S.Nonempty → closed E S → S = Q)
    (n k : ℕ) :
    ∀ (L R : Finset (Fin m)) (A : Finset (Finset (Fin m))),
      Disjoint L R → L ∪ R ⊆ Q → L.Nonempty → A ⊆ E →
      (∀ e ∈ A, e ⊆ L ∨ e ⊆ R) → (L ∪ R).card ≤ A.card + n →
      Q.card ≤ (L ∪ R).card + k →
      ∃ M N : Finset (Fin m), L ⊆ M ∧ R ⊆ N ∧ Disjoint M N ∧ M ∪ N = Q ∧
        ∃ B : Finset (Finset (Fin m)), B ⊆ E ∧ (∀ e ∈ B, e ⊆ M ∨ e ⊆ N) ∧
          Q.card ≤ B.card + n := by
  induction k with
  | zero =>
    intro L R A hd sub _ ha inside count bound
    have eq : L ∪ R = Q := eq_of_subset_of_card_le sub (by omega)
    exact ⟨L, R, Subset.rfl, Subset.rfl, hd, eq, A, ha, inside, by omega⟩
  | succ k ih =>
    intro L R A hd sub hn ha inside count bound
    by_cases eq : L ∪ R = Q
    · exact ⟨L, R, Subset.rfl, Subset.rfl, hd, eq, A, ha, inside, by rwa [eq] at count⟩
    obtain ⟨a, has, b, hb, hbs, he⟩ :=
      bridge_exit hs hc sub (hn.mono subset_union_left) eq
    have hbl : b ∉ L := fun h => hbs (mem_union_left _ h)
    have hbr : b ∉ R := fun h => hbs (mem_union_right _ h)
    have fresh : ({a,b} : Finset (Fin m)) ∉ A := by
      intro h
      have bb : b ∈ ({a,b} : Finset (Fin m)) := by simp
      exact (inside _ h).elim (fun t => hbl (t bb)) (fun t => hbr (t bb))
    obtain ⟨P, Z, hl, hr, hd', hu, hi⟩ :
        ∃ P Z : Finset (Fin m), L ⊆ P ∧ R ⊆ Z ∧ Disjoint P Z ∧
          P ∪ Z = insert b (L ∪ R) ∧
          (({a,b} : Finset (Fin m)) ⊆ P ∨ ({a,b} : Finset (Fin m)) ⊆ Z) := by
      rcases mem_union.mp has with h | h
      · refine ⟨insert b L, R, subset_insert _ _, Subset.rfl,
          disjoint_insert_left.mpr ⟨hbr, hd⟩, insert_union _ _ _, Or.inl ?_⟩
        exact insert_subset (mem_insert_of_mem h) (singleton_subset_iff.mpr (mem_insert_self _ _))
      · refine ⟨L, insert b R, Subset.rfl, subset_insert _ _,
          disjoint_insert_right.mpr ⟨hbl, hd⟩, union_insert _ _ _, Or.inr ?_⟩
        exact insert_subset (mem_insert_of_mem h) (singleton_subset_iff.mpr (mem_insert_self _ _))
    have sub' : P ∪ Z ⊆ Q := by rw [hu]; exact insert_subset hb sub
    have inside' : ∀ e ∈ insert ({a,b} : Finset (Fin m)) A, e ⊆ P ∨ e ⊆ Z := by
      intro e h
      rcases mem_insert.mp h with rfl | h
      · exact hi
      · exact (inside e h).imp (fun t => t.trans hl) (fun t => t.trans hr)
    have newsize : (P ∪ Z).card = (L ∪ R).card + 1 := by
      rw [hu, card_insert_of_notMem hbs]
    obtain ⟨M, N, hp, hz, rest⟩ :=
      ih P Z (insert ({a,b} : Finset (Fin m)) A) hd' sub' (hn.mono hl)
        (insert_subset he ha) inside' (by rw [card_insert_of_notMem fresh]; omega) (by omega)
    exact ⟨M, N, hl.trans hp, hr.trans hz, rest⟩

theorem bridge_common {Q : Finset (Fin m)} {E : Finset (Finset (Fin m))}
    (hq : 4 ≤ Q.card) (hen : E.Nonempty)
    (hs : ∀ e ∈ E, e ⊆ Q ∧ e.card = 2)
    (hc : ∀ S ⊆ Q, S.Nonempty → closed E S → S = Q)
    (h : ¬ ∃ e ∈ E, ∃ f ∈ E, Disjoint e f) :
    ∃ z ∈ Q, ∀ e ∈ E, z ∈ e := by
  have force (u v : Fin m) (uv : ({u,v} : Finset (Fin m)) ∈ E)
      (F : Finset (Fin m)) (hF : F ∈ E) (hv : v ∉ F) : u ∈ F := by
    obtain ⟨w, hw, hwF⟩ := Finset.not_disjoint_iff.mp
      (show ¬ Disjoint ({u,v} : Finset (Fin m)) F from fun t => h ⟨_, uv, F, hF, t⟩)
    rcases mem_insert.mp hw with rfl | hm
    · exact hwF
    · exact (hv ((mem_singleton.mp hm) ▸ hwF)).elim
  obtain ⟨e, he⟩ := hen
  obtain ⟨sub, size⟩ := hs e he
  have hn : e.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, b, hb, hbe, ab⟩ := bridge_exit hs hc sub hn
    (fun eq => by rw [eq] at size; omega)
  have hne : insert b e ≠ Q := by
    intro eq
    have hsize : (insert b e).card = 3 := by rw [card_insert_of_notMem hbe, size]
    rw [eq] at hsize
    omega
  obtain ⟨c, _, d, _, hd, cd⟩ :=
    bridge_exit hs hc (insert_subset hb sub) (insert_nonempty _ _) hne
  have hde : d ∉ e := fun t => hd (mem_insert_of_mem t)
  have hdb : d ≠ b := fun t => hd (mem_insert.mpr (Or.inl t))
  have hdab : d ∉ ({a,b} : Finset (Fin m)) := by
    intro t
    rcases mem_insert.mp t with t | t
    · exact hde (t.symm ▸ ha)
    · exact hdb (mem_singleton.mp t)
  have hce := force c d cd e he hde
  have hcab := force c d cd _ ab hdab
  have ca : c = a := (mem_insert.mp hcab).resolve_right
    (fun t => hbe ((mem_singleton.mp t) ▸ hce))
  subst c
  refine ⟨a, sub ha, ?_⟩
  intro f hf
  by_contra haf
  have hbf := force b a (by rw [pair_comm]; exact ab) f hf haf
  have hdf := force d a (by rw [pair_comm]; exact cd) f hf haf
  have eq : ({d,b} : Finset (Fin m)) = f := by
    apply eq_of_subset_of_card_le (insert_subset hdf (singleton_subset_iff.mpr hbf))
    exact le_of_eq ((hs f hf).2.trans (card_pair_eq_two_iff.mpr hdb).symm)
  exact hde (force d b (by rw [eq]; exact hf) e he hbe)

theorem crossing {r : ℕ} (hr : 3 ≤ r) (Q : Finset (Fin m))
    (E : Finset (Finset (Fin m))) (hq : Q.card = r+1) (he : E.card ≤ r)
    (hs : ∀ e ∈ E, e ⊆ Q ∧ e.card = 2)
    (hc : ∀ S ⊆ Q, S.Nonempty → closed E S → S = Q) :
    E.card = r ∧ ((∃ z ∈ Q, ∀ e ∈ E, z ∈ e) ∨
      (∃ L R : Finset (Fin m), Disjoint L R ∧ L ∪ R = Q ∧ 2 ≤ L.card ∧ 2 ≤ R.card ∧
        ∃ u ∈ L, ∃ v ∈ R, ∀ e ∈ E, e ⊆ L ∨ e ⊆ R ∨ e = {u,v})) := by
  have total : E.card = r := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
    obtain ⟨_, _, _, _, _, _, A, ha, _, count⟩ :=
      bridge_grow hs hc 1 Q.card {x} ∅ ∅ (by simp)
        (by simpa using hx) (singleton_nonempty _) (empty_subset _)
        (by simp) (by simp) (by omega)
    have hle := card_le_card ha
    omega
  refine ⟨total, ?_⟩
  by_cases h : ∃ e ∈ E, ∃ f ∈ E, Disjoint e f
  · right
    obtain ⟨e, he', f, hf, hd⟩ := h
    obtain ⟨sube, ce⟩ := hs e he'
    obtain ⟨subf, cf⟩ := hs f hf
    have en : e.Nonempty := card_pos.mp (by omega)
    have ne : e ≠ f := by
      obtain ⟨x, hx⟩ := en
      intro eq
      exact disjoint_left.mp hd hx (eq ▸ hx)
    have inside : ∀ g ∈ ({e,f} : Finset (Finset (Fin m))), g ⊆ e ∨ g ⊆ f := by
      intro g hg
      rcases mem_insert.mp hg with rfl | hgf
      · exact Or.inl Subset.rfl
      · rw [mem_singleton.mp hgf]
        exact Or.inr Subset.rfl
    obtain ⟨L, R, hel, hfr, hd', hu, A, ha, hin, count⟩ :=
      bridge_grow hs hc 2 Q.card e f {e,f} hd (union_subset sube subf) en
        (insert_subset he' (singleton_subset_iff.mpr hf)) inside
        (by rw [card_union_of_disjoint hd, ce, cf, card_pair_eq_two_iff.mpr ne])
        (by omega)
    have cl : 2 ≤ L.card := ce ▸ card_le_card hel
    have cr : 2 ≤ R.card := cf ▸ card_le_card hfr
    have subl : L ⊆ Q := by rw [← hu]; exact subset_union_left
    have proper : L ≠ Q := by
      have eq := card_union_of_disjoint hd'
      rw [hu] at eq
      intro hL
      rw [hL] at eq
      omega
    obtain ⟨u, huL, v, hvQ, hvL, edge⟩ := bridge_exit hs hc subl (en.mono hel) proper
    have hvLR : v ∈ L ∪ R := by rwa [hu]
    have hvR : v ∈ R := (mem_union.mp hvLR).resolve_left hvL
    refine ⟨L, R, hd', hu, cl, cr, u, huL, v, hvR, ?_⟩
    have outside : ({u,v} : Finset (Fin m)) ∈ E \ A := by
      refine mem_sdiff.mpr ⟨edge, ?_⟩
      intro hA
      rcases hin _ hA with hl | hr'
      · exact hvL (hl (by simp))
      · exact disjoint_left.mp hd' huL (hr' (by simp))
    have one : (E \ A).card ≤ 1 := by
      rw [card_sdiff_of_subset ha]
      omega
    intro g hg
    by_cases hA : g ∈ A
    · exact (hin g hA).imp_right Or.inl
    · exact Or.inr (Or.inr (card_le_one_iff.mp one (mem_sdiff.mpr ⟨hg, hA⟩) outside))
  · exact Or.inl (bridge_common (by omega) (card_pos.mp (by omega)) hs hc h)

end SubsidySplit
namespace SubsidyInit

open Finset
variable {m n : ℕ}

lemma assemble (hn : 4 ≤ n) (x : Fin m) (C : Fin m → Fin 3) (M : Fin m → Prop)
    (V P : Finset (Fin m)) (y : Fin m)
    (hV : V = univ.erase x) (hv : V.card + 1 = 2*(n-1)) (hy : y ∈ V)
    (hP : P ⊆ V) (hyp : y ∉ P) (hsize : P.card = n-2)
    (matchable : ∀ Q : Finset (Fin m),
      (∀ t, t ∈ Q ↔ t ∈ V ∧ t ≠ y ∧ t ∉ P) → P.card = Q.card →
      ∃ e : ↥P ≃ ↥Q, ∀ p : ↥P, SubsidyCut.fits C M y p.val (e p).val) :
    ∃ (σ : Fin m → Fin n) (k a : Fin n) (z : Fin m), k ≠ a ∧
      bundle_of σ k = {x} ∧ bundle_of σ a = {z} ∧
      ∀ j, j ≠ k → j ≠ a → ∃ u w, bundle_of σ j = {u,w} ∧
        SubsidyCut.fits C M z u w := by
  classical
  have hx : x ∉ V := by simp [hV]
  have hxy : x ≠ y := by rintro rfl; exact hx hy
  have hxp : x ∉ P := fun h => hx (hP h)
  let Q := V.erase y \ P
  have hQ (t : Fin m) : t ∈ Q ↔ t ∈ V ∧ t ≠ y ∧ t ∉ P := by
    simp only [Q, mem_sdiff, mem_erase]
    tauto
  have hp' : P ⊆ V.erase y := by
    intro t ht
    refine mem_erase.mpr ⟨?_, hP ht⟩
    rintro rfl
    exact hyp ht
  have sizeQ : P.card = Q.card := by
    unfold Q
    rw [card_sdiff_of_subset hp', card_erase_of_mem hy]
    omega
  obtain ⟨e, good⟩ := matchable Q hQ sizeQ
  -- The labels represent x, y, and the first member of each matched pair.
  let D := insert x (insert y P)
  have comp (t : Fin m) : t ∈ Q ↔ t ∉ D := by
    rw [hQ, hV]
    simp only [D, mem_insert, mem_erase, mem_univ, and_true]
    tauto
  have sizeD : D.card = n := by
    unfold D
    rw [card_insert_of_notMem (by simp [hxy, hxp]), card_insert_of_notMem hyp]
    omega
  let lab : ↥D ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, sizeD])
  let dx : ↥D := ⟨x, mem_insert_self _ _⟩
  let dy : ↥D := ⟨y, mem_insert_of_mem (mem_insert_self _ _)⟩
  let emb : ↥P → ↥D := fun p =>
    ⟨p.val, mem_insert_of_mem (mem_insert_of_mem p.property)⟩
  have einj : Function.Injective emb := by
    intro p r h
    exact Subtype.ext (congrArg (fun d : ↥D => d.val) h)
  let rep (t : Fin m) : ↥D :=
    if h : t ∈ D then ⟨t,h⟩ else emb (e.symm ⟨t,(comp t).mpr h⟩)
  let σ : Fin m → Fin n := fun t => lab (rep t)
  have fiber (t : Fin m) (d : ↥D) : t ∈ bundle_of σ (lab d) ↔ rep t = d := by
    simp only [bundle_of, mem_filter, mem_univ, true_and, σ, lab.injective.eq_iff]
  have inD (t : Fin m) (ht : t ∈ D) : (rep t).val = t := by
    simp [rep, ht]
  have inQ (q : ↥Q) : rep q.val = emb (e.symm q) := by
    have hq := (comp q.val).mp q.property
    simp [rep, hq]
  have single (d : ↥D) (hd : d.val ∉ P) : bundle_of σ (lab d) = {d.val} := by
    ext t
    rw [fiber, mem_singleton]
    constructor
    · intro ht
      by_cases h : t ∈ D
      · exact (inD t h).symm.trans (congrArg (fun r : ↥D => r.val) ht)
      · let q : ↥Q := ⟨t,(comp t).mpr h⟩
        have eq : emb (e.symm q) = d := (inQ q).symm.trans ht
        exfalso
        apply hd
        rw [← eq]
        exact (e.symm q).property
    · rintro rfl
      exact Subtype.ext (inD d.val d.property)
  have pair (p : ↥P) : bundle_of σ (lab (emb p)) = {p.val,(e p).val} := by
    ext t
    rw [fiber, mem_insert, mem_singleton]
    by_cases ht : t ∈ D
    · have ne : t ≠ (e p).val := by
        intro eq
        exact (comp _).mp (e p).property (eq ▸ ht)
      rw [or_iff_left ne, Subtype.ext_iff, inD t ht]
    · have ne : t ≠ p.val := by
        intro eq
        apply ht
        rw [eq]
        exact (emb p).property
      rw [or_iff_right ne]
      let q : ↥Q := ⟨t,(comp t).mpr ht⟩
      change rep q.val = emb p ↔ q.val = (e p).val
      rw [inQ, einj.eq_iff, e.symm_apply_eq, Subtype.ext_iff]
  have diff : lab dx ≠ lab dy := by
    intro eq
    exact hxy (congrArg (fun d : ↥D => d.val) (lab.injective eq))
  refine ⟨σ, lab dx, lab dy, y, diff, single dx hxp, single dy hyp, ?_⟩
  intro j jk ja
  let d := lab.symm j
  have hj : lab d = j := lab.apply_symm_apply j
  have dp : d.val ∈ P := by
    have hd : d.val ∈ insert x (insert y P) := d.property
    rw [mem_insert, mem_insert] at hd
    rcases hd with ex | ey | hp
    · exact False.elim (jk (hj.symm.trans (congrArg lab (show d = dx from Subtype.ext ex))))
    · exact False.elim (ja (hj.symm.trans (congrArg lab (show d = dy from Subtype.ext ey))))
    · exact hp
  let p : ↥P := ⟨d.val,dp⟩
  have label : lab (emb p) = j :=
    (congrArg lab (show emb p = d from Subtype.ext rfl)).trans hj
  refine ⟨p.val, (e p).val, ?_, good p⟩
  rw [← label]
  exact pair p

lemma build (hn : 4 ≤ n) (x : Fin m) (C : Fin m → Fin 3) (M : Fin m → Prop)
    (V H : Finset (Fin m)) (hV : V = univ.erase x)
    (hv : V.card + 1 = 2*(n-1)) (hH : H ⊆ V)
    (hC : ∀ g ∈ V, C g = 0 ↔ g ∈ H)
    (caseH : H.card = n-2 ∨ (H.card = n-3 ∧ ∃ y ∈ V, ∃ u ∈ V, ∃ w ∈ V,
      y ≠ u ∧ C y = C u ∧ C y ≠ 0 ∧ C w ≠ 0 ∧ C y ≠ C w ∧ ¬ M w)) :
    ∃ (σ : Fin m → Fin n) (k a : Fin n) (y : Fin m), k ≠ a ∧
      bundle_of σ k = {x} ∧ bundle_of σ a = {y} ∧
      ∀ j, j ≠ k → j ≠ a → ∃ u w, bundle_of σ j = {u,w} ∧
        SubsidyCut.fits C M y u w := by
  classical
  have plain (y p q : Fin m) (hp : p ∈ H) (hq : q ∈ V) (hnq : q ∉ H) :
      SubsidyCut.fits C M y p q := by
    have cp := (hC p (hH hp)).mpr hp
    have cq : C q ≠ 0 := fun eq => hnq ((hC q hq).mp eq)
    exact ⟨⟨fun eq => cq (eq.symm.trans cp), fun h => False.elim (h cp)⟩,
      fun _ h => False.elim (h cp)⟩
  rcases caseH with size | ⟨size, y, hy, u, hu, w, hw, yu, cyu, cy, cw, cyw, mw⟩
  · obtain ⟨y, hy, out⟩ := exists_mem_notMem_of_card_lt_card
      (show H.card < V.card by omega)
    refine assemble hn x C M V H y hV hv hy hH out size ?_
    intro Q hQ he
    let e : ↥H ≃ ↥Q := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, he])
    refine ⟨e, ?_⟩
    intro p
    obtain ⟨hq, _, hnq⟩ := (hQ _).mp (e p).property
    exact plain y _ _ p.property hq hnq
  · have ny : y ∉ H := fun h => cy ((hC y hy).mpr h)
    have nu : u ∉ H := fun h => cy (cyu.trans ((hC u hu).mpr h))
    have nw : w ∉ H := fun h => cw ((hC w hw).mpr h)
    have wy : w ≠ y := fun e => cyw (congrArg C e.symm)
    have wu : w ≠ u := fun e => cyw (cyu.trans (congrArg C e.symm))
    let P := insert u H
    have hP : P ⊆ V := insert_subset hu hH
    have out : y ∉ P := by simp [P, yu, ny]
    have sizeP : P.card = n-2 := by
      unfold P
      rw [card_insert_of_notMem nu]
      omega
    refine assemble hn x C M V P y hV hv hy hP out sizeP ?_
    intro Q hQ he
    let u' : ↥P := ⟨u,mem_insert_self _ _⟩
    let w' : ↥Q := ⟨w,(hQ w).mpr ⟨hw,wy,by simp [P, wu, nw]⟩⟩
    let f : ↥P ≃ ↥Q := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, he])
    -- Prescribe the single pair outside H by swapping two images of the bijection.
    let e := f.trans (Equiv.swap (f u') w')
    have eu : e u' = w' := Equiv.swap_apply_left _ _
    refine ⟨e, ?_⟩
    intro p
    by_cases h : p.val = u
    · rw [show p = u' from Subtype.ext h, eu]
      change SubsidyCut.fits C M y u w
      exact ⟨⟨fun eq => cyw (cyu.trans eq), fun _ _ _ => mw⟩,
        fun _ _ _ => ⟨fun _ => cyu.symm, fun hmw => False.elim (mw hmw)⟩⟩
    · have hp : p.val ∈ H := (mem_insert.mp p.property).resolve_left h
      obtain ⟨hq, _, hnq⟩ := (hQ _).mp (e p).property
      exact plain y _ _ hp hq (fun h' => hnq (mem_insert_of_mem h'))

end SubsidyInit
namespace SubsidySparse
open Finset
variable {m n : ℕ}
lemma exceptionGraph
    (hn : 4 ≤ n) (v : Fin n → Finset (Fin m) → ℝ) (z : Fin n)
    (hv : ∀ i, i ≠ z → is_monotone_valuation (v i) ∧ v i ∅ = 0 ∧
      ∀ (S : Finset (Fin m)) e, v i (insert e S) - v i S ≤ 1)
    (x₀ : Fin m)
    (sparse : ∀ i, i ≠ z → ∀ A B : Finset (Fin m), A.card = 2 → B.card = 2 →
      v i {x₀} + 1 < v i A → v i {x₀} + 1 < v i B → A = B) :
    ∃ (x : Fin m) (E : Finset (Finset (Fin m))),
      (∀ e ∈ E, e ⊆ univ.erase x ∧ e.card = 2) ∧ E.card ≤ n-1 ∧
      (E.card = n-1 → ∀ t, ¬ ∀ e ∈ E, t ∈ e) ∧
      ∀ A : Finset (Fin m), A.card = 2 → A ∉ E → ∀ i, i ≠ z → v i A ≤ v i {x} + 1 := by
  classical
  let I := (univ : Finset (Fin n)).erase z
  have Ic : I.card = n-1 := by simp [I]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < I.card by omega)
  let S := univ.filter fun y => ∀ i, i ≠ z → v i {x₀} ≤ v i {y}
  obtain ⟨x,hx,hxmax⟩ := exists_max_image S (fun y => v j {y})
    ⟨x₀,mem_filter.mpr ⟨mem_univ _,fun _ _ => le_rfl⟩⟩
  have dom := (mem_filter.mp hx).2
  have someRow (t : Fin m) : ∃ i ∈ I, v i {t} ≤ v i {x} := by
    by_contra! h
    have ht : t ∈ S := mem_filter.mpr ⟨mem_univ _,fun i hi =>
      (dom i hi).trans (h i (mem_erase.mpr ⟨hi,mem_univ _⟩)).le⟩
    exact (h j hj).not_ge (hxmax t ht)
  let E := univ.filter fun e : Finset (Fin m) => e.card = 2 ∧ ∃ i ∈ I, v i {x} + 1 < v i e
  have witness (e) (he : e ∈ E) : ∃ i, i ∈ I ∧ v i {x} + 1 < v i e :=
    (mem_filter.mp he).2.2
  have : Nonempty (Fin n) := ⟨z⟩
  choose! owner inside win using witness
  have card (e) (he : e ∈ E) : e.card = 2 := (mem_filter.mp he).2.1
  have high (e) (he : e ∈ E) (t) (ht : t ∈ e) :
      v (owner e) {x} < v (owner e) {t} := by
    let i := owner e
    have hi : i ≠ z := (mem_erase.mp (inside e he)).1
    have bound : v i e ≤ v i {t} + 1 := by
      obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (card e he)
      rw [eq] at ht ⊢
      rw [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · rw [pair_comm]
        linarith only [(hv i hi).2.2 {t} b]
      · linarith only [(hv i hi).2.2 {t} a]
    exact lt_of_add_lt_add_right ((win e he).trans_le bound)
  have inj : Set.InjOn owner (↑E : Set (Finset (Fin m))) := by
    intro e he f hf eq
    have hi := (mem_erase.mp (inside e he)).1
    have k := add_le_add_left (dom _ hi) (1 : ℝ)
    have k' : v (owner e) {x₀} + 1 ≤ v (owner e) {x} + 1 := by linarith only [k]
    exact sparse _ hi _ _ (card e he) (card f hf) (k'.trans_lt (win e he))
      (k'.trans_lt (by rw [eq]; exact win f hf))
  refine ⟨x,E,?_,?_,?_,?_⟩
  · intro e he
    exact ⟨fun t ht => mem_erase.mpr ⟨fun eq => by
      subst t
      exact (high e he x ht).false, mem_univ _⟩,card e he⟩
  · rw [← Ic]
    exact card_le_card_of_injOn owner (fun e he => inside e he) inj
  · intro count t all
    obtain ⟨i,hi,low⟩ := someRow t
    have bound : E.card ≤ (I.erase i).card := by
      apply card_le_card_of_injOn owner _ inj
      intro e he
      refine mem_erase.mpr ⟨?_,inside e he⟩
      intro eq
      have gt := high e he t (all e he)
      rw [eq] at gt
      exact gt.not_ge low
    exact (card_erase_lt_of_mem hi).not_ge (by omega)
  · intro A hA hE i hi
    exact le_of_not_gt fun h => hE (mem_filter.mpr
      ⟨mem_univ _,hA,i,mem_erase.mpr ⟨hi,mem_univ _⟩,h⟩)
end SubsidySparse

theorem monotone_goods_one_dollar_subsidy_two_short_sparse {m n : ℕ}
    (hn : 4 ≤ n) (hm : m + 2 = 2 * n) (v : Fin n → Finset (Fin m) → ℝ) (z : Fin n)
    (hv : ∀ i, i ≠ z → is_monotone_valuation (v i) ∧ v i ∅ = 0 ∧
      ∀ (S : Finset (Fin m)) e, v i (insert e S) - v i S ≤ 1)
    (spread : ∀ i, i ≠ z → ∀ A B : Finset (Fin m), A.card = 2 → B.card = 2 →
      v i A ≤ v i B + 1)
    (x₀ : Fin m)
    (sparse : ∀ i, i ≠ z → ∀ A B : Finset (Fin m), A.card = 2 → B.card = 2 →
      v i {x₀} + 1 < v i A → v i {x₀} + 1 < v i B → A = B) :
    ∃ (τ : Fin m → Fin n) (p : Fin n → ℝ),
      is_envy_free_with_subsidy v τ p ∧ ∀ i, p i ≤ 1 := by
  classical
  obtain ⟨x,E,sub,edges,nonstar,values⟩ := SubsidySparse.exceptionGraph hn v z hv x₀ sparse
  let V := Finset.univ.erase x
  have hV : V.card + 1 = 2*(n-1) := by
    simp only [V,Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ,Fintype.card_fin]
    omega
  have finish (H : Finset (Fin m)) (C : Fin m → Fin 3) (M : Fin m → Prop)
      (uniq : ∀ r s, M r → M s → C r = C s → r = s)
      (hH : H ⊆ V)
      (hC : ∀ g ∈ V, C g = 0 ↔ g ∈ H)
      (sizes : H.card = n-2 ∨ (H.card = n-3 ∧ ∃ y ∈ V, ∃ u ∈ V, ∃ w ∈ V,
        y ≠ u ∧ C y = C u ∧ C y ≠ 0 ∧ C w ≠ 0 ∧ C y ≠ C w ∧ ¬ M w))
      (avoid : ∀ a b, ({a,b} : Finset (Fin m)) ∈ E → ¬ SubsidyCut.ok C M a b) :
      ∃ (τ : Fin m → Fin n) (p : Fin n → ℝ),
        is_envy_free_with_subsidy v τ p ∧ ∀ i, p i ≤ 1 := by
    have lower : H ⊆ Finset.univ.filter (fun t => t ≠ x ∧ C t = 0) := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_erase.mp (hH ht)).1,
        (hC t (hH ht)).mpr ht⟩
    have nle : n ≤ (Finset.univ.filter fun t => t ≠ x ∧ C t = 0).card + 3 := by
      have := Finset.card_le_card lower
      rcases sizes with e|⟨e,_⟩ <;> omega
    apply monotone_goods_one_dollar_subsidy_two_short_cut v z hv x C M uniq nle
    · intro i hi a b _ _ ok
      have ne : a ≠ b := fun h => ok.1 (congrArg C h)
      have hc : ({a,b} : Finset (Fin m)).card = 2 := by simp [ne]
      refine ⟨values _ hc (fun h => avoid _ _ h ok) i hi,?_⟩
      intro u w _ _ other
      have nu : u ≠ w := fun h => other.1 (congrArg C h)
      exact spread _ hi _ _ hc (by simp [nu])
    · exact SubsidyInit.build hn x C M V H rfl hV hH hC sizes
  rcases SubsidySplit.split (r := n-1) (by omega) V E hV edges sub with
    ⟨H,hH,hsize,closed⟩|⟨Q,hQ,qsize,within,conn⟩
  · let C := fun t => if t ∈ H then (0 : Fin 3) else 1
    refine finish H C (fun _ => False) (by simp) hH (by simp [C]) (Or.inl (by omega)) ?_
    intro a b he ok
    have ab : a ∈ H ↔ b ∈ H :=
      ⟨fun h => closed _ he a (by simp) h (by simp),fun h => closed _ he b (by simp) h (by simp)⟩
    exact ok.1 (by simp [C,ab])
  obtain ⟨hsize,shape⟩ := SubsidySplit.crossing (r := n-1) (by omega) Q E qsize edges
    (fun e he => ⟨within e he,(sub e he).2⟩) conn
  rcases shape with ⟨t,_,ht⟩|⟨L,R,dis,join,hL,hR,u,hu,w,hw,cover⟩
  · exact (nonstar hsize t ht).elim
  let H := V \ Q
  let C := fun g => if g ∈ L then (1 : Fin 3) else if g ∈ R then 2 else 0
  let M := fun g => g = u ∨ g = w
  have left (t) (ht : t ∈ L) : C t = 1 := by simp [C,ht]
  have right (t) (ht : t ∈ R) : C t = 2 := by
    have nl : t ∉ L := fun h => Finset.disjoint_left.mp dis h ht
    simp [C,ht,nl]
  have vl (t) (ht : t ∈ L) : t ∈ V :=
    hQ (by rw [← join]; exact Finset.mem_union_left _ ht)
  have vr (t) (ht : t ∈ R) : t ∈ V :=
    hQ (by rw [← join]; exact Finset.mem_union_right _ ht)
  have uniq : ∀ r s, M r → M s → C r = C s → r = s := by
    intro r s hr hs
    rcases hr with h|h <;> subst r <;> rcases hs with h|h <;> subst s <;>
      simp [left _ hu,right _ hw]
  refine finish H C M uniq Finset.sdiff_subset ?_ (Or.inr ⟨?_,?_⟩) ?_
  · intro g hg
    simp only [H,Finset.mem_sdiff,hg,true_and,← join,Finset.mem_union]
    by_cases l : g ∈ L <;> by_cases r : g ∈ R <;> simp [C,l,r]
  · have hh : H.card = V.card - Q.card := Finset.card_sdiff_of_subset hQ
    omega
  · obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp hL
    obtain ⟨c,hc,cw⟩ := Finset.exists_mem_ne hR w
    have cu : c ≠ u := fun h => Finset.disjoint_left.mp dis (by rw [h]; exact hu : c ∈ L) hc
    exact ⟨a,vl _ ha,b,vl _ hb,c,vr _ hc,ne,by simp [left _ ha,left _ hb],
      by simp [left _ ha],by simp [right _ hc],by simp [left _ ha,right _ hc],by simp [M,cu,cw]⟩
  · intro a b he ok
    rcases cover _ he with l|r|eq
    · exact ok.1 ((left a (l (by simp))).trans (left b (l (by simp))).symm)
    · exact ok.1 ((right a (r (by simp))).trans (right b (r (by simp))).symm)
    · have mem (t : Fin m) (ht : t ∈ ({a,b} : Finset (Fin m))) : C t ≠ 0 ∧ M t := by
        rw [eq,Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with h|h <;> subst t
        · exact ⟨by simp [left _ hu],Or.inl rfl⟩
        · exact ⟨by simp [right _ hw],Or.inr rfl⟩
      have A := mem a (by simp)
      have B := mem b (by simp)
      exact ok.2 A.1 B.1 A.2 B.2
