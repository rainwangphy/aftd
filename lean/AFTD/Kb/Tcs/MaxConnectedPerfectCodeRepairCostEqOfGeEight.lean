import AFTD.Prelude
import AFTD.Kb.Tcs.MaxConnectedPerfectCodeRepairCost
import AFTD.Kb.Tcs.MaxConnectedPerfectCodeRepairCostGe
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCostLeMax
import AFTD.Kb.Tcs.PerfectCodeMaxEdgeRepairCost
import AFTD.Kb.Tcs.IsPerfectCode
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCost
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCostLe
import AFTD.Kb.Tcs.PerfectCodeEdgeRepairCostExistsOfNeTop
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F

/-!
# max_connected_perfect_code_repair_cost_eq_of_ge_eight

Topic: graphs   Node: d2ba003c596b

Provenance: original. Related work: Candidate answer to Problem 55 of arXiv:2611.41121 (Maximum Edge Repair Costs of Perfect Codes in Graphs) (determine M(n) for n ≥ 8), which poses no value: the paper proves ⌈(2n−1)/3⌉ ≤ M(n) ≤ n−1 and computes M(n) for n ≤ 7. The value stated here is the paper's lower bound, conjectured tight on the evidence of the census for n ≤ 10; the characterization of the extremal pairs asked for in Problem 55 is not part of this statement.

For every natural number n ≥ 8, max_connected_perfect_code_repair_cost n = (2n+1)/3 (natural-number division, equal to ⌈(2n−1)/3⌉): the largest finite maximum edge repair cost M(n) of a perfect code in a connected graph of order n equals the lower bound given by paths and cycles.
-/

open Classical in
lemma in1481_switch {V : Type*} [Fintype V] (G H : SimpleGraph V)
    (hHG : ∀ a b, H.Adj a b → G.Adj a b) (C D : Set V)
    (dD : V → V)
    (hc2 : ∀ a a' z, a ∈ C → a' ∈ C → (a = z ∨ G.Adj a z) → (a' = z ∨ G.Adj a' z) → a = a')
    (hd1 : ∀ z, dD z ∈ D ∧ (dD z = z ∨ H.Adj (dD z) z))
    (hd2 : ∀ z y, y ∈ D ∧ (y = z ∨ H.Adj y z) → y = dD z)
    (hmin : ∀ D', is_perfect_code H D' → (symmDiff C D).ncard ≤ (symmDiff C D').ncard)
    (S : Finset V) (hS : ∀ a ∈ S, a ∈ C ∧ a ∉ D) (hne : S.Nonempty) :
    ∃ z, z ∉ C ∧ z ∉ D ∧ ¬ ((∃ a ∈ S, H.Adj a z) ↔ (∃ a ∈ S, dD a = dD z)) := by
  by_contra hno
  push Not at hno
  have hAd : ∀ a, a ∈ C → a ∉ D → H.Adj (dD a) a ∧ dD a ∉ C := by
    intro a haC haD
    have h1 : H.Adj (dD a) a := by
      rcases (hd1 a).2 with h | h
      · exact (haD (h ▸ (hd1 a).1)).elim
      · exact h
    refine ⟨h1, fun h => ?_⟩
    have := hc2 (dD a) a a h haC (Or.inr (hHG _ _ h1)) (Or.inl rfl)
    exact haD (this ▸ (hd1 a).1)
  have hU2 : ∀ a a', a ∈ C → a ∉ D → a' ∈ C → a' ∉ D → dD a = dD a' → a = a' := by
    intro a a' haC haD haC' haD' h
    refine hc2 a a' (dD a) haC haC' (Or.inr (hHG _ _ (hAd a haC haD).1.symm)) (Or.inr ?_)
    rw [h]; exact hHG _ _ (hAd a' haC' haD').1.symm
  let D' : Set V := {x | (x ∈ D ∧ ∀ a ∈ S, dD a ≠ x) ∨ x ∈ S}
  have hD' : is_perfect_code H D' := by
    intro z
    by_cases hzD : z ∈ D
    · by_cases hz' : ∃ a ∈ S, dD a = z
      · obtain ⟨a, ha, rfl⟩ := hz'
        obtain ⟨haC, haD⟩ := hS a ha
        refine ⟨a, ⟨Or.inr ha, Or.inr (hAd a haC haD).1.symm⟩, ?_⟩
        rintro c ⟨hc | hc, hcz⟩
        · have : c = dD a := by
            rcases hcz with h | h
            · exact h
            · have e1 := hd2 (dD a) c ⟨hc.1, Or.inr h⟩
              have e2 := hd2 (dD a) (dD a) ⟨hzD, Or.inl rfl⟩
              exact e1.trans e2.symm
          exact (hc.2 a ha this.symm).elim
        · obtain ⟨hcC, hcD⟩ := hS c hc
          rcases hcz with h | h
          · exact ((hAd a haC haD).2 (h ▸ hcC)).elim
          · exact hc2 c a (dD a) hcC haC (Or.inr (hHG _ _ h)) (Or.inr (hHG _ _ (hAd a haC haD).1.symm))
      · refine ⟨z, ⟨Or.inl ⟨hzD, fun a ha h => hz' ⟨a, ha, h⟩⟩, Or.inl rfl⟩, ?_⟩
        rintro c ⟨hc | hc, hcz⟩
        · have e1 := hd2 z c ⟨hc.1, hcz⟩
          have e2 := hd2 z z ⟨hzD, Or.inl rfl⟩
          exact e1.trans e2.symm
        · obtain ⟨hcC, hcD⟩ := hS c hc
          rcases hcz with h | h
          · exact (hcD (h ▸ hzD)).elim
          · have := hd2 c z ⟨hzD, Or.inr h.symm⟩
            exact (hz' ⟨c, hc, this.symm⟩).elim
    · by_cases hzC : z ∈ C
      · by_cases hzS : z ∈ S
        · refine ⟨z, ⟨Or.inr hzS, Or.inl rfl⟩, ?_⟩
          rintro c ⟨hc | hc, hcz⟩
          · have := hd2 z c ⟨hc.1, hcz⟩
            exact (hc.2 z hzS this.symm).elim
          · exact hc2 c z z (hS c hc).1 hzC (hcz.imp id (hHG _ _)) (Or.inl rfl)
        · refine ⟨dD z, ⟨Or.inl ⟨(hd1 z).1, fun a ha h => ?_⟩, Or.inr (hAd z hzC hzD).1⟩, ?_⟩
          · have := hU2 a z (hS a ha).1 (hS a ha).2 hzC hzD h
            exact hzS (this ▸ ha)
          · rintro c ⟨hc | hc, hcz⟩
            · exact hd2 z c ⟨hc.1, hcz⟩
            · have := hc2 c z z (hS c hc).1 hzC (hcz.imp id (hHG _ _)) (Or.inl rfl)
              exact (hzS (this ▸ hc)).elim
      · have hiff := hno z hzC hzD
        have hdz : H.Adj (dD z) z := by
          rcases (hd1 z).2 with h | h
          · exact (hzD (h ▸ (hd1 z).1)).elim
          · exact h
        by_cases hP : ∃ a ∈ S, H.Adj a z
        · obtain ⟨a, ha, haz⟩ := hP
          obtain ⟨a', ha', hq⟩ := hiff.mp ⟨a, ha, haz⟩
          refine ⟨a, ⟨Or.inr ha, Or.inr haz⟩, ?_⟩
          rintro c ⟨hc | hc, hcz⟩
          · have := hd2 z c ⟨hc.1, hcz⟩
            exact (hc.2 a' ha' (hq.trans this.symm)).elim
          · rcases hcz with h | h
            · exact (hzC (h ▸ (hS c hc).1)).elim
            · exact hc2 c a z (hS c hc).1 (hS a ha).1 (Or.inr (hHG _ _ h)) (Or.inr (hHG _ _ haz))
        · refine ⟨dD z, ⟨Or.inl ⟨(hd1 z).1, fun a ha h => hP (hiff.mpr ⟨a, ha, h⟩)⟩, Or.inr hdz⟩, ?_⟩
          rintro c ⟨hc | hc, hcz⟩
          · exact hd2 z c ⟨hc.1, hcz⟩
          · rcases hcz with h | h
            · exact (hzC (h ▸ (hS c hc).1)).elim
            · exact (hP ⟨c, hc, h⟩).elim
  have hss : symmDiff C D' ⊂ symmDiff C D := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Set.mem_symmDiff] at hx ⊢
      rcases hx with ⟨hxC, hxD'⟩ | ⟨hxD', hxC⟩
      · refine Or.inl ⟨hxC, fun hxD => hxD' (Or.inl ⟨hxD, fun a ha h => ?_⟩)⟩
        exact (hAd a (hS a ha).1 (hS a ha).2).2 (h ▸ hxC)
      · rcases hxD' with h | h
        · exact Or.inr ⟨h.1, hxC⟩
        · exact (hxC (hS x h).1).elim
    · intro hsub
      obtain ⟨a, ha⟩ := hne
      have h1 : a ∈ symmDiff C D := by
        rw [Set.mem_symmDiff]; exact Or.inl (hS a ha)
      have h2 := hsub h1
      rw [Set.mem_symmDiff] at h2
      rcases h2 with ⟨_, h⟩ | ⟨_, h⟩
      · exact h (Or.inr ha)
      · exact h (hS a ha).1
  have := Set.ncard_lt_ncard hss (Set.toFinite _)
  have := hmin D' hD'
  omega

open Classical in
lemma in1481_core {V : Type*} [Fintype V] (G H : SimpleGraph V) (e : Sym2 V)
    (hHG : ∀ a b, H.Adj a b → G.Adj a b) (hGH : ∀ a b, G.Adj a b → s(a, b) ≠ e → H.Adj a b)
    (C D : Set V) (hC : is_perfect_code G C) (hD : is_perfect_code H D)
    (hmin : ∀ D', is_perfect_code H D' → (symmDiff C D).ncard ≤ (symmDiff C D').ncard) :
    3 * (symmDiff C D).ncard ≤ 2 * Fintype.card V + 1 := by
  have hC' : ∀ z, ∃ c, (c ∈ C ∧ (c = z ∨ G.Adj c z)) ∧ ∀ y, (y ∈ C ∧ (y = z ∨ G.Adj y z)) → y = c := hC
  have hD' : ∀ z, ∃ c, (c ∈ D ∧ (c = z ∨ H.Adj c z)) ∧ ∀ y, (y ∈ D ∧ (y = z ∨ H.Adj y z)) → y = c := hD
  choose dC hc1 hc2' using hC'
  choose dD hd1 hd2 using hD'
  have hc2 : ∀ a a' z, a ∈ C → a' ∈ C → (a = z ∨ G.Adj a z) → (a' = z ∨ G.Adj a' z) → a = a' :=
    fun a a' z ha ha' h h' => (hc2' z a ⟨ha, h⟩).trans (hc2' z a' ⟨ha', h'⟩).symm
  have hdu : ∀ a a' z, a ∈ D → a' ∈ D → (a = z ∨ H.Adj a z) → (a' = z ∨ H.Adj a' z) → a = a' :=
    fun a a' z ha ha' h h' => (hd2 z a ⟨ha, h⟩).trans (hd2 z a' ⟨ha', h'⟩).symm
  have hAd : ∀ a, a ∈ C → a ∉ D → H.Adj (dD a) a ∧ dD a ∉ C := by
    intro a haC haD
    have h1 : H.Adj (dD a) a := by
      rcases (hd1 a).2 with h | h
      · exact (haD (h ▸ (hd1 a).1)).elim
      · exact h
    refine ⟨h1, fun h => ?_⟩
    have := hc2 (dD a) a a h haC (Or.inr (hHG _ _ h1)) (Or.inl rfl)
    exact haD (this ▸ (hd1 a).1)
  have hU2 : ∀ a a', a ∈ C → a ∉ D → a' ∈ C → a' ∉ D → dD a = dD a' → a = a' := by
    intro a a' haC haD haC' haD' h
    refine hc2 a a' (dD a) haC haC' (Or.inr (hHG _ _ (hAd a haC haD).1.symm)) (Or.inr ?_)
    rw [h]; exact hHG _ _ (hAd a' haC' haD').1.symm
  let Af : Finset V := Finset.univ.filter (fun a => a ∈ C ∧ a ∉ D)
  let Bf : Finset V := Finset.univ.filter (fun a => a ∈ D ∧ a ∉ C)
  let Zf : Finset V := Finset.univ.filter (fun a => a ∉ C ∧ a ∉ D)
  have hAf : ∀ a, a ∈ Af ↔ (a ∈ C ∧ a ∉ D) := fun a => by simp [Af]
  have hBf : ∀ a, a ∈ Bf ↔ (a ∈ D ∧ a ∉ C) := fun a => by simp [Bf]
  have hZf : ∀ a, a ∈ Zf ↔ (a ∉ C ∧ a ∉ D) := fun a => by simp [Zf]
  -- the cost and the order
  have hcost : (symmDiff C D).ncard = Af.card + Bf.card := by
    have hdisj : Disjoint Af Bf := by
      rw [Finset.disjoint_left]; intro a ha hb
      exact ((hAf a).mp ha).2 ((hBf a).mp hb).1
    rw [← Finset.card_union_of_disjoint hdisj, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Set.mem_symmDiff, Finset.coe_union, Set.mem_union, Finset.mem_coe, hAf, hBf]
  have hn : Af.card + Bf.card + Zf.card ≤ Fintype.card V := by
    have hdisj : Disjoint Af Bf := by
      rw [Finset.disjoint_left]; intro a ha hb
      exact ((hAf a).mp ha).2 ((hBf a).mp hb).1
    have hdisj2 : Disjoint (Af ∪ Bf) Zf := by
      rw [Finset.disjoint_left]; intro a ha hz
      rw [Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ((hZf a).mp hz).1 ((hAf a).mp ha).1
      · exact ((hZf a).mp hz).2 ((hBf a).mp ha).1
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_union_of_disjoint hdisj2]
    exact Finset.card_le_univ _
  -- |B| ≤ |A| + 1
  have hB : Bf.card ≤ Af.card + 1 := by
    have h1 : (Bf.filter (fun b => s(dC b, b) = e)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro b hb b' hb'
      rw [Finset.mem_filter] at hb hb'
      have h := hb.2.trans hb'.2.symm
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (((hBf b).mp hb.1).2 (h ▸ (hc1 b').1)).elim
    have h2 : (Bf.filter (fun b => ¬ s(dC b, b) = e)).card ≤ Af.card := by
      have hmem : ∀ b ∈ Bf.filter (fun b => ¬ s(dC b, b) = e), H.Adj (dC b) b ∧ dC b ∈ Af := by
        intro b hb
        rw [Finset.mem_filter] at hb
        obtain ⟨hbD, hbC⟩ := (hBf b).mp hb.1
        have hG : G.Adj (dC b) b := by
          rcases (hc1 b).2 with h | h
          · exact (hbC (h ▸ (hc1 b).1)).elim
          · exact h
        have hH := hGH _ _ hG hb.2
        refine ⟨hH, (hAf _).mpr ⟨(hc1 b).1, fun h => ?_⟩⟩
        have := hdu (dC b) b b h hbD (Or.inr hH) (Or.inl rfl)
        exact hbC (this ▸ (hc1 b).1)
      refine Finset.card_le_card_of_injOn dC (fun b hb => (hmem b hb).2) ?_
      intro b hb b' hb'
      intro h
      have hb1 := hmem b hb
      have hb1' := hmem b' hb'
      rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
      refine hdu b b' (dC b) ((hBf b).mp hb.1).1 ((hBf b').mp hb'.1).1 (Or.inr hb1.1.symm) (Or.inr ?_)
      rw [h]; exact hb1'.1.symm
    have h3 := Finset.card_filter_add_card_filter_not (s := Bf) (fun b => s(dC b, b) = e)
    omega
  -- |A| ≤ |Z|
  have hZ : Af.card ≤ Zf.card := by
    have key : ∀ k, k ≤ Af.card → ∃ R F : Finset V, R ⊆ Af ∧ F ⊆ Zf ∧ R.card = k ∧ F.card = k ∧
        ∀ z ∈ F, ∀ a ∈ Af, a ∉ R → ¬ H.Adj a z ∧ dD a ≠ dD z := by
      intro k
      induction k with
      | zero => intro _; exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨R, F, hR, hF, hRk, hFk, hinv⟩ := ih (by omega)
        have hSA : ∀ a ∈ Af \ R, a ∈ C ∧ a ∉ D := fun a ha => (hAf a).mp (Finset.mem_sdiff.mp ha).1
        have hSne : (Af \ R).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
          omega
        obtain ⟨z, hzC, hzD, hz⟩ := in1481_switch G H hHG C D dD hc2 hd1 hd2 hmin (Af \ R) hSA hSne
        have hzF : z ∉ F := by
          intro hzF
          apply hz
          constructor
          · rintro ⟨a, ha, h⟩
            rw [Finset.mem_sdiff] at ha
            exact ((hinv z hzF a ha.1 ha.2).1 h).elim
          · rintro ⟨a, ha, h⟩
            rw [Finset.mem_sdiff] at ha
            exact ((hinv z hzF a ha.1 ha.2).2 h).elim
        obtain ⟨a0, ha0, hcase⟩ : ∃ a0 ∈ Af \ R, (H.Adj a0 z ∧ ¬ ∃ a ∈ Af \ R, dD a = dD z) ∨
            (dD a0 = dD z ∧ ¬ ∃ a ∈ Af \ R, H.Adj a z) := by
          by_cases hP : ∃ a ∈ Af \ R, H.Adj a z
          · obtain ⟨a, ha, h⟩ := hP
            exact ⟨a, ha, Or.inl ⟨h, fun hQ => hz ⟨fun _ => hQ, fun _ => ⟨a, ha, h⟩⟩⟩⟩
          · by_cases hQ : ∃ a ∈ Af \ R, dD a = dD z
            · obtain ⟨a, ha, h⟩ := hQ
              exact ⟨a, ha, Or.inr ⟨h, hP⟩⟩
            · exact (hz ⟨fun h => (hP h).elim, fun h => (hQ h).elim⟩).elim
        rw [Finset.mem_sdiff] at ha0
        refine ⟨insert a0 R, insert z F, ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.insert_subset ha0.1 hR
        · exact Finset.insert_subset ((hZf z).mpr ⟨hzC, hzD⟩) hF
        · rw [Finset.card_insert_of_notMem ha0.2, hRk]
        · rw [Finset.card_insert_of_notMem hzF, hFk]
        · intro z' hz' a ha haR
          rw [Finset.mem_insert, not_or] at haR
          rw [Finset.mem_insert] at hz'
          rcases hz' with rfl | hz'
          · have haS : a ∈ Af \ R := Finset.mem_sdiff.mpr ⟨ha, haR.2⟩
            have haCD := (hAf a).mp ha
            have ha0CD := (hAf a0).mp ha0.1
            rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · refine ⟨fun h => haR.1 ?_, fun h => h2 ⟨a, haS, h⟩⟩
              exact hc2 a a0 z' haCD.1 ha0CD.1 (Or.inr (hHG _ _ h)) (Or.inr (hHG _ _ h1))
            · refine ⟨fun h => h2 ⟨a, haS, h⟩, fun h => haR.1 ?_⟩
              exact hU2 a a0 haCD.1 haCD.2 ha0CD.1 ha0CD.2 (h.trans h1.symm)
          · exact hinv z' hz' a ha haR.2
    obtain ⟨R, F, -, hF, -, hFk, -⟩ := key Af.card le_rfl
    rw [← hFk]; exact Finset.card_le_card hF
  omega

lemma in1481_edge {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Set V) (e : Sym2 V)
    (hC : is_perfect_code G C) (hfin : perfect_code_edge_repair_cost G C e ≠ ⊤) :
    perfect_code_edge_repair_cost G C e ≤ (((2 * Fintype.card V + 1) / 3 : ℕ) : ℕ∞) := by
  obtain ⟨D, hD, hr⟩ := perfect_code_edge_repair_cost_exists_of_ne_top G C e hfin
  have hmin : ∀ D', is_perfect_code (G.deleteEdges {e}) D' →
      (symmDiff C D).ncard ≤ (symmDiff C D').ncard := by
    intro D' hD'
    have h := perfect_code_edge_repair_cost_le G C D' e hD'
    rw [hr, ← (Set.toFinite (symmDiff C D)).cast_ncard_eq, ← (Set.toFinite (symmDiff C D')).cast_ncard_eq] at h
    exact_mod_cast h
  have h := in1481_core G (G.deleteEdges {e}) e
    (fun a b h => (SimpleGraph.deleteEdges_adj.mp h).1)
    (fun a b h hne => SimpleGraph.deleteEdges_adj.mpr ⟨h, hne⟩) C D hC hD hmin
  rw [hr, ← (Set.toFinite (symmDiff C D)).cast_ncard_eq]
  have : (symmDiff C D).ncard ≤ (2 * Fintype.card V + 1) / 3 := by omega
  exact_mod_cast this

lemma in1481_le (n : ℕ) : max_connected_perfect_code_repair_cost n ≤ (2 * n + 1) / 3 := by
  unfold max_connected_perfect_code_repair_cost
  by_cases hne : {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (C : Set (Fin n)), G.Connected ∧ is_perfect_code G C ∧
    perfect_code_max_edge_repair_cost G C = (k : ℕ∞)}.Nonempty
  · refine csSup_le hne ?_
    rintro k ⟨G, C, -, hC, hk⟩
    have h : perfect_code_max_edge_repair_cost G C ≤ (((2 * n + 1) / 3 : ℕ) : ℕ∞) := by
      unfold perfect_code_max_edge_repair_cost
      refine iSup₂_le ?_
      intro e he
      have hfin : perfect_code_edge_repair_cost G C e ≠ ⊤ := by
        intro htop
        have := perfect_code_edge_repair_cost_le_max G C e he
        rw [htop, hk] at this
        exact ENat.natCast_ne_top k (top_le_iff.mp this)
      have := in1481_edge G C e hC hfin
      rwa [Fintype.card_fin] at this
    rw [hk] at h
    exact_mod_cast h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem max_connected_perfect_code_repair_cost_eq_of_ge_eight (n : ℕ) (hn : 8 ≤ n) :
    max_connected_perfect_code_repair_cost n = (2 * n + 1) / 3 := le_antisymm (in1481_le n) (max_connected_perfect_code_repair_cost_ge n (by omega))
