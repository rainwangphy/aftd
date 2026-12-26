import AFTD.Prelude
import AFTD.Kb.Tcs.Op1058SunEdistLeTwo
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.Tcs.SimpleGraphPowerOne
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.Op1058Sun
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered

/-!
# op1058_sun_binary_wcp

Topic: graphs   Node: 5b77e45d3e1b

Provenance: formalization of a published result. Source: arXiv:2611.03956 Theorem 2.10, its three-sun product assertion.

The Cartesian product of the three-sun and the two-vertex complete graph has well-covered powers.
-/

private lemma op1058_binary_maximal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Finset V} (hs : Maximal (fun u : Finset V => G.IsIndepSet (↑u)) s)
    (x : V) : x ∈ s ↔ ∀ y, G.Adj x y → y ∉ s := by
  constructor
  · exact fun hx _ hxy hy => hs.1 hx hy hxy.ne hxy
  · intro hx
    have hi : G.IsIndepSet (↑(insert x s) : Set V) := by
      intro a ha b hb hab hadj
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hab rfl
      · exact hx _ hadj hb
      · exact hx _ hadj.symm ha
      · exact hs.1 ha hb hab hadj
    exact hs.2 hi (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)

set_option maxHeartbeats 2000000 in
private lemma op1058_binary_first (s : Finset ((Fin 3 × Bool) × Fin 2))
    (hs : Maximal (fun u : Finset ((Fin 3 × Bool) × Fin 2) =>
      (op1058_sun □ (⊤ : SimpleGraph (Fin 2))).IsIndepSet (↑u)) s) :
    s.card = 4 := by
  have h := op1058_binary_maximal hs
  clear hs
  have h3 (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
    constructor
    · exact fun hp => ⟨hp 0, hp 1, hp 2⟩
    · rintro ⟨ha, hb, hc⟩ i
      fin_cases i <;> assumption
  simp +decide [Prod.forall, h3, Fin.forall_fin_two, op1058_sun] at h
  rw [Finset.card_eq_sum_ite (Finset.subset_univ s)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Fin.sum_univ_two]
  clear h3
  grind (splits := 16)

private lemma op1058_binary_later (d : ℕ) (hd : 2 ≤ d)
    (s : Finset ((Fin 3 × Bool) × Fin 2))
    (hs : Maximal (fun u : Finset ((Fin 3 × Bool) × Fin 2) =>
      (simple_graph_power (op1058_sun □ (⊤ : SimpleGraph (Fin 2))) d).IsIndepSet (↑u)) s) :
    s.card = if d = 2 then 2 else 1 := by
  have hpos : 0 < s.card := by
    rw [Finset.card_pos]
    by_contra hempty
    exact hempty ⟨default, (op1058_binary_maximal hs default).mpr
      (fun y _ hy => hempty ⟨y, hy⟩)⟩
  split
  · rename_i he
    subst d
    apply le_antisymm
    · have hinj : Set.InjOn Prod.snd (↑s : Set ((Fin 3 × Bool) × Fin 2)) := by
        intro a ha b hb heq
        by_contra hne
        apply hs.1 ha hb hne
        refine ⟨hne, ?_⟩
        rw [SimpleGraph.edist_boxProd, heq, SimpleGraph.edist_self, add_zero]
        exact op1058_sun_edist_le_two _ _
      have hle := Finset.card_le_card_of_injOn (s := s) (t := Finset.univ)
        Prod.snd (fun _ _ => Finset.mem_univ _) hinj
      simpa using hle
    · by_contra! hlt
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      obtain ⟨t, ht⟩ := (show ∀ i : Fin 2, ∃ j, j ≠ i by decide) a.2
      let b : (Fin 3 × Bool) × Fin 2 := ((a.1.1, !a.1.2), t)
      have hne : b ≠ a := fun he => ht (congrArg Prod.snd he)
      have hcard : s.card ≤ 1 := by omega
      have hba : ¬(simple_graph_power (op1058_sun □ (⊤ : SimpleGraph (Fin 2))) 2).Adj b a := by
        intro hadj
        have hdist := hadj.2
        have htag : b.2 ≠ a.2 := ht
        rw [SimpleGraph.edist_boxProd, SimpleGraph.edist_top_of_ne htag,
          ENat.add_one_le_natCast_iff, Nat.cast_ofNat, ENat.lt_two_iff,
          SimpleGraph.edist_le_one_iff_adj_or_eq] at hdist
        rcases hdist with h | h
        · exact h.1 rfl
        · exact (show ∀ i : Bool, (!i) ≠ i by decide) a.1.2 (congrArg Prod.snd h)
      have hb : b ∈ s := (op1058_binary_maximal hs b).mpr (by
        intro y hadj hy
        have hya := Finset.card_le_one_iff.mp hcard hy ha
        exact hba (hya ▸ hadj))
      exact hne (Finset.card_le_one_iff.mp hcard hb ha)
  · rename_i he
    apply le_antisymm _ hpos
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    by_contra hne
    apply hs.1 ha hb hne
    refine ⟨hne, ?_⟩
    rw [SimpleGraph.edist_boxProd]
    have htop : (⊤ : SimpleGraph (Fin 2)).edist a.2 b.2 ≤ 1 := by
      rw [SimpleGraph.edist_top]
      split <;> simp
    exact le_trans (add_le_add (op1058_sun_edist_le_two _ _) htop)
      (by exact_mod_cast (show 2 + 1 ≤ d by omega))

theorem op1058_sun_binary_wcp :
    simple_graph_has_well_covered_powers (op1058_sun □ (⊤ : SimpleGraph (Fin 2))) := by
  intro d hd
  by_cases he : d = 1
  · subst d
    rw [simple_graph_power_one]
    exact fun s t hs ht => (op1058_binary_first s hs).trans (op1058_binary_first t ht).symm
  · have hd' : 2 ≤ d := by omega
    exact fun s t hs ht => (op1058_binary_later d hd' s hs).trans
      (op1058_binary_later d hd' t ht).symm
