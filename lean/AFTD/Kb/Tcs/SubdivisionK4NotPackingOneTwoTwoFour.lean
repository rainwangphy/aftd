import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPackingColorable
import AFTD.Kb.Tcs.SubdivisionK4
import AFTD.Kb.Tcs.SimpleGraphIsPackingColoring

/-!
# subdivision_k4_not_packing_one_two_two_four

Topic: graphs   Node: 379ce8c5fcc6

Provenance: helper lemma. arXiv:2612.28970 Proposition 5.2(ii)

The subdivision S(K₄) of K₄ has no packing (1,2,2,4)-coloring.
-/

open Sym2 in
def subdivision_k4_not_packing_one_two_two_four_edge_finset : Finset (Sym2 (Fin 10)) :=
  {s(0, 4), s(4, 1), s(0, 5), s(5, 2), s(0, 6), s(6, 3), s(1, 7), s(7, 2), s(1, 8), s(8, 3), s(2, 9), s(9, 3)}

lemma subdivision_k4_not_packing_one_two_two_four_adj_iff_finset (u v : Fin 10) :
    subdivision_k4.Adj u v ↔
      (Sym2.mk u v ∈ subdivision_k4_not_packing_one_two_two_four_edge_finset ∧ u ≠ v) := by
  simp [subdivision_k4, subdivision_k4_not_packing_one_two_two_four_edge_finset,
    SimpleGraph.fromEdgeSet_adj]

instance subdivision_k4_not_packing_one_two_two_four_decidable_adj :
    DecidableRel subdivision_k4.Adj := fun u v =>
  decidable_of_iff (Sym2.mk u v ∈ subdivision_k4_not_packing_one_two_two_four_edge_finset ∧ u ≠ v)
    (subdivision_k4_not_packing_one_two_two_four_adj_iff_finset u v).symm

def subdivision_k4_not_packing_one_two_two_four_adj_bool (u v : Fin 10) : Bool :=
  match u.val, v.val with
  | 0, 4 | 4, 0 | 4, 1 | 1, 4 | 0, 5 | 5, 0 | 5, 2 | 2, 5 | 0, 6 | 6, 0 | 6, 3 | 3, 6
  | 1, 7 | 7, 1 | 7, 2 | 2, 7 | 1, 8 | 8, 1 | 8, 3 | 3, 8 | 2, 9 | 9, 2 | 9, 3 | 3, 9 => true
  | _, _ => false

lemma subdivision_k4_not_packing_one_two_two_four_adj_bridge (u v : Fin 10) :
    subdivision_k4.Adj u v ↔ subdivision_k4_not_packing_one_two_two_four_adj_bool u v = true := by
  revert u v
  decide

lemma subdivision_k4_not_packing_one_two_two_four_edist_le_two_of_common_neighbor
    {u v x : Fin 10} (h1 : subdivision_k4.Adj u x) (h2 : subdivision_k4.Adj v x) :
    subdivision_k4.edist u v ≤ 2 := by
  have hle := SimpleGraph.edist_le
    (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2.symm SimpleGraph.Walk.nil))
  simpa using hle

lemma subdivision_k4_not_packing_one_two_two_four_branch_common_neighbor :
    ∀ b₁ b₂ : Fin 10, b₁.val < 4 → b₂.val < 4 → b₁ ≠ b₂ →
      ∃ x : Fin 10, subdivision_k4.Adj b₁ x ∧ subdivision_k4.Adj b₂ x := by
  simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]
  decide

lemma subdivision_k4_not_packing_one_two_two_four_branch_edist_le_two
    {b₁ b₂ : Fin 10} (h1 : b₁.val < 4) (h2 : b₂.val < 4) :
    subdivision_k4.edist b₁ b₂ ≤ 2 := by
  by_cases h : b₁ = b₂
  · subst h; simp
  · obtain ⟨x, hx1, hx2⟩ :=
      subdivision_k4_not_packing_one_two_two_four_branch_common_neighbor b₁ b₂ h1 h2 h
    exact subdivision_k4_not_packing_one_two_two_four_edist_le_two_of_common_neighbor hx1 hx2

lemma subdivision_k4_not_packing_one_two_two_four_vertex_hub :
    ∀ u : Fin 10, ∃ b : Fin 10, b.val < 4 ∧ (u = b ∨ subdivision_k4.Adj u b) := by
  simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]
  decide

lemma subdivision_k4_not_packing_one_two_two_four_edist_le_four (u v : Fin 10) :
    subdivision_k4.edist u v ≤ 4 := by
  obtain ⟨b₁, hb₁, hu⟩ := subdivision_k4_not_packing_one_two_two_four_vertex_hub u
  obtain ⟨b₂, hb₂, hv⟩ := subdivision_k4_not_packing_one_two_two_four_vertex_hub v
  have e1 : subdivision_k4.edist u b₁ ≤ 1 := by
    rcases hu with rfl | hadj
    · simp
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
  have e2 : subdivision_k4.edist b₂ v ≤ 1 := by
    rcases hv with rfl | hadj
    · simp
    · rw [SimpleGraph.edist_comm, SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
  have e3 : subdivision_k4.edist b₁ b₂ ≤ 2 :=
    subdivision_k4_not_packing_one_two_two_four_branch_edist_le_two hb₁ hb₂
  have t1 : subdivision_k4.edist u v ≤ subdivision_k4.edist u b₁ + subdivision_k4.edist b₁ v :=
    SimpleGraph.edist_triangle
  have t2 : subdivision_k4.edist b₁ v ≤ subdivision_k4.edist b₁ b₂ + subdivision_k4.edist b₂ v :=
    SimpleGraph.edist_triangle
  calc subdivision_k4.edist u v
      ≤ subdivision_k4.edist u b₁ + subdivision_k4.edist b₁ v := t1
    _ ≤ subdivision_k4.edist u b₁ + (subdivision_k4.edist b₁ b₂ + subdivision_k4.edist b₂ v) := by
        gcongr
    _ ≤ 1 + (2 + 1) := by gcongr
    _ = 4 := by norm_num

lemma subdivision_k4_not_packing_one_two_two_four_three_two_indep :
    ∀ a b c : Fin 10, a ≠ b → b ≠ c → a ≠ c →
      subdivision_k4.Adj a b ∨ subdivision_k4.Adj b c ∨ subdivision_k4.Adj a c ∨
        (∃ x : Fin 10, (subdivision_k4.Adj a x ∧ subdivision_k4.Adj b x) ∨
                       (subdivision_k4.Adj b x ∧ subdivision_k4.Adj c x) ∨
                       (subdivision_k4.Adj a x ∧ subdivision_k4.Adj c x)) := by
  simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]
  decide

lemma subdivision_k4_not_packing_one_two_two_four_card_le_two (S : Finset (Fin 10))
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 < subdivision_k4.edist u v) : S.card ≤ 2 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  have hab2 := hS a ha b hb hab
  have hbc2 := hS b hb c hc hbc
  have hac2 := hS a ha c hc hac
  have key : ∀ {u v : Fin 10}, 2 < subdivision_k4.edist u v →
      ¬ subdivision_k4.Adj u v ∧
        ∀ x : Fin 10, ¬ (subdivision_k4.Adj u x ∧ subdivision_k4.Adj v x) := by
    intro u v huv
    refine ⟨fun hadj => ?_, fun x hx => ?_⟩
    · have h1 : subdivision_k4.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
      rw [h1] at huv
      exact absurd huv (by norm_num : ¬ (2 : ℕ∞) < 1)
    · exact absurd
        (subdivision_k4_not_packing_one_two_two_four_edist_le_two_of_common_neighbor hx.1 hx.2)
        (not_le.mpr huv)
  rcases subdivision_k4_not_packing_one_two_two_four_three_two_indep a b c hab hbc hac with
    h1 | h1 | h1 | ⟨x, hx⟩
  · exact (key hab2).1 h1
  · exact (key hbc2).1 h1
  · exact (key hac2).1 h1
  · rcases hx with hx | hx | hx
    · exact (key hab2).2 x hx
    · exact (key hbc2).2 x hx
    · exact (key hac2).2 x hx

lemma subdivision_k4_not_packing_one_two_two_four_card_le_one (S : Finset (Fin 10))
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 4 < subdivision_k4.edist u v) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  by_contra hne
  have h := hS u hu v hv hne
  exact absurd h (not_lt.mpr (subdivision_k4_not_packing_one_two_two_four_edist_le_four u v))

lemma subdivision_k4_not_packing_one_two_two_four_small_color {j : Fin 4}
    (h : (![1, 2, 2, 4] j) < 2) : j = 0 := by
  fin_cases j <;> simp_all

lemma subdivision_k4_not_packing_one_two_two_four_branch_color_zero (c : Fin 10 → Fin 4)
    (hc : ∀ ⦃u v : Fin 10⦄, c u = c v → u ≠ v →
      ((![1, 2, 2, 4] (c u) : ℕ) : ℕ∞) < subdivision_k4.edist u v) :
    ∃ b : Fin 10, b.val < 4 ∧ c b = 0 := by
  by_contra hcon
  have hcon' : ∀ b : Fin 10, b.val < 4 → c b ≠ 0 := by
    intro b hb hcb
    exact hcon ⟨b, hb, hcb⟩
  have hmaps : Set.MapsTo c ↑(Finset.univ.filter (fun v : Fin 10 => v.val < 4))
      ↑(Finset.univ.erase (0 : Fin 4)) := by
    intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ]
    exact ⟨hcon' v hv, trivial⟩
  have hinj : Set.InjOn c ↑(Finset.univ.filter (fun v : Fin 10 => v.val < 4)) := by
    intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    by_contra hne
    have h1 := hc huv hne
    have h2 := subdivision_k4_not_packing_one_two_two_four_branch_edist_le_two hu hv
    have h3 : ((![1, 2, 2, 4] (c u) : ℕ) : ℕ∞) < ((2 : ℕ) : ℕ∞) := lt_of_lt_of_le h1 h2
    have h4 : (![1, 2, 2, 4] (c u)) < 2 := by exact_mod_cast h3
    exact hcon' u hu (subdivision_k4_not_packing_one_two_two_four_small_color h4)
  have hle := Finset.card_le_card_of_injOn c hmaps hinj
  have hB : (Finset.univ.filter (fun v : Fin 10 => v.val < 4)).card = 4 := by decide
  have hT : (Finset.univ.erase (0 : Fin 4)).card = 3 := by decide
  omega

lemma subdivision_k4_not_packing_one_two_two_four_cover_zero :
    ∀ x : Fin 10, x ≠ 0 → ¬ subdivision_k4.Adj 0 x →
      x = 1 ∨ x = 7 ∨ x = 2 ∨ x = 9 ∨ x = 3 ∨ x = 8 := by
  simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide

lemma subdivision_k4_not_packing_one_two_two_four_cover_one :
    ∀ x : Fin 10, x ≠ 1 → ¬ subdivision_k4.Adj 1 x →
      x = 0 ∨ x = 5 ∨ x = 2 ∨ x = 9 ∨ x = 3 ∨ x = 6 := by
  simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide

lemma subdivision_k4_not_packing_one_two_two_four_cover_two :
    ∀ x : Fin 10, x ≠ 2 → ¬ subdivision_k4.Adj 2 x →
      x = 0 ∨ x = 4 ∨ x = 1 ∨ x = 8 ∨ x = 3 ∨ x = 6 := by
  simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide

lemma subdivision_k4_not_packing_one_two_two_four_cover_three :
    ∀ x : Fin 10, x ≠ 3 → ¬ subdivision_k4.Adj 3 x →
      x = 0 ∨ x = 4 ∨ x = 1 ∨ x = 7 ∨ x = 2 ∨ x = 5 := by
  simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide

lemma subdivision_k4_not_packing_one_two_two_four_card_le_one_of_adj_pair
    {A : Finset (Fin 10)} {p q : Fin 10} (hpq : subdivision_k4.Adj p q)
    (hind : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ subdivision_k4.Adj u v) :
    (A ∩ {p, q}).card ≤ 1 := by
  by_cases hp : p ∈ A
  · have hsub : A ∩ {p, q} ⊆ {p} := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_singleton]
      rcases hx.2 with hxp | hxq
      · exact hxp
      · have hqA : q ∈ A := by rw [← hxq]; exact hx.1
        exact (hind p hp q hqA hpq.ne hpq).elim
    calc (A ∩ {p, q}).card ≤ ({p} : Finset (Fin 10)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton p
  · have hsub : A ∩ {p, q} ⊆ {q} := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_singleton]
      rcases hx.2 with hxp | hxq
      · have hpA : p ∈ A := by rw [← hxp]; exact hx.1
        exact (hp hpA).elim
      · exact hxq
    calc (A ∩ {p, q}).card ≤ ({q} : Finset (Fin 10)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton q

lemma subdivision_k4_not_packing_one_two_two_four_card_le_four (A : Finset (Fin 10)) (b : Fin 10)
    (hbA : b ∈ A) (hb : b.val < 4)
    (hind : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ subdivision_k4.Adj u v) :
    A.card ≤ 4 := by
  have hbound : ∀ (p1 q1 p2 q2 p3 q3 : Fin 10),
      subdivision_k4.Adj p1 q1 → subdivision_k4.Adj p2 q2 → subdivision_k4.Adj p3 q3 →
      (∀ x ∈ A, x = b ∨ x = p1 ∨ x = q1 ∨ x = p2 ∨ x = q2 ∨ x = p3 ∨ x = q3) →
      A.card ≤ 4 := by
    intro p1 q1 p2 q2 p3 q3 h1 h2 h3 hcov
    have hsub : A ⊆
        ({b} : Finset (Fin 10)) ∪ (A ∩ {p1, q1}) ∪ (A ∩ {p2, q2}) ∪ (A ∩ {p3, q3}) := by
      intro x hx
      rcases hcov x hx with h | h | h | h | h | h | h <;> (subst h; simp_all)
    have hb1 := subdivision_k4_not_packing_one_two_two_four_card_le_one_of_adj_pair (A := A) h1 hind
    have hb2 := subdivision_k4_not_packing_one_two_two_four_card_le_one_of_adj_pair (A := A) h2 hind
    have hb3 := subdivision_k4_not_packing_one_two_two_four_card_le_one_of_adj_pair (A := A) h3 hind
    have s0 := Finset.card_le_card hsub
    have s1 := Finset.card_union_le
      (({b} : Finset (Fin 10)) ∪ (A ∩ {p1, q1}) ∪ (A ∩ {p2, q2})) (A ∩ {p3, q3})
    have s2 := Finset.card_union_le (({b} : Finset (Fin 10)) ∪ (A ∩ {p1, q1})) (A ∩ {p2, q2})
    have s3 := Finset.card_union_le ({b} : Finset (Fin 10)) (A ∩ {p1, q1})
    have hb4 : ({b} : Finset (Fin 10)).card = 1 := Finset.card_singleton b
    omega
  have hb0 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by
    fin_cases b <;> simp_all
  rcases hb0 with rfl | rfl | rfl | rfl
  · refine hbound 1 7 2 9 3 8
      (by simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide)
      (by simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide)
      (by simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide) ?_
    intro x hx
    by_cases hxb : x = 0
    · left; exact hxb
    · right
      exact subdivision_k4_not_packing_one_two_two_four_cover_zero x hxb (hind 0 hbA x hx (Ne.symm hxb))
  · refine hbound 0 5 2 9 3 6
      (by simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide)
      (by simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide)
      (by simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide) ?_
    intro x hx
    by_cases hxb : x = 1
    · left; exact hxb
    · right
      exact subdivision_k4_not_packing_one_two_two_four_cover_one x hxb (hind 1 hbA x hx (Ne.symm hxb))
  · refine hbound 0 4 1 8 3 6
      (by simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide)
      (by simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide)
      (by simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide) ?_
    intro x hx
    by_cases hxb : x = 2
    · left; exact hxb
    · right
      exact subdivision_k4_not_packing_one_two_two_four_cover_two x hxb (hind 2 hbA x hx (Ne.symm hxb))
  · refine hbound 0 4 1 7 2 5
      (by simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide)
      (by simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide)
      (by simp only [subdivision_k4_not_packing_one_two_two_four_adj_bridge]; decide) ?_
    intro x hx
    by_cases hxb : x = 3
    · left; exact hxb
    · right
      exact subdivision_k4_not_packing_one_two_two_four_cover_three x hxb (hind 3 hbA x hx (Ne.symm hxb))

/-- The subdivision S(K₄) has no packing (1,2,2,4)-coloring. -/
theorem subdivision_k4_not_packing_one_two_two_four :
    ¬ simple_graph_is_packing_colorable subdivision_k4 ![1, 2, 2, 4] := by
  rintro ⟨c, hc⟩
  simp only [simple_graph_is_packing_coloring] at hc
  obtain ⟨b, hb, hcb⟩ := subdivision_k4_not_packing_one_two_two_four_branch_color_zero c hc
  let C : Fin 4 → Finset (Fin 10) := fun j => Finset.univ.filter (fun v => c v = j)
  have hC : ∀ (j : Fin 4) (v : Fin 10), v ∈ C j ↔ c v = j := by
    intro j v; simp [C]
  have h0 : (C 0).card ≤ 4 := by
    refine subdivision_k4_not_packing_one_two_two_four_card_le_four (C 0) b ((hC 0 b).mpr hcb) hb ?_
    intro u hu v hv hne
    have hcu : c u = 0 := (hC 0 u).mp hu
    have hcv : c v = 0 := (hC 0 v).mp hv
    have h := hc (hcu.trans hcv.symm) hne
    rw [hcu] at h
    intro hadj
    have h1 : subdivision_k4.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
    rw [h1] at h
    exact absurd h (by norm_num : ¬ ((1 : ℕ) : ℕ∞) < 1)
  have h1 : (C 1).card ≤ 2 := by
    refine subdivision_k4_not_packing_one_two_two_four_card_le_two (C 1) ?_
    intro u hu v hv hne
    have hcu : c u = 1 := (hC 1 u).mp hu
    have hcv : c v = 1 := (hC 1 v).mp hv
    have h := hc (hcu.trans hcv.symm) hne
    rw [hcu] at h
    exact h
  have h2 : (C 2).card ≤ 2 := by
    refine subdivision_k4_not_packing_one_two_two_four_card_le_two (C 2) ?_
    intro u hu v hv hne
    have hcu : c u = 2 := (hC 2 u).mp hu
    have hcv : c v = 2 := (hC 2 v).mp hv
    have h := hc (hcu.trans hcv.symm) hne
    rw [hcu] at h
    exact h
  have h3 : (C 3).card ≤ 1 := by
    refine subdivision_k4_not_packing_one_two_two_four_card_le_one (C 3) ?_
    intro u hu v hv hne
    have hcu : c u = 3 := (hC 3 u).mp hu
    have hcv : c v = 3 := (hC 3 v).mp hv
    have h := hc (hcu.trans hcv.symm) hne
    rw [hcu] at h
    exact h
  have hsum : ∑ j : Fin 4, (C j).card = 10 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := c)
      (s := (Finset.univ : Finset (Fin 10))) (t := (Finset.univ : Finset (Fin 4)))
      (by intro x _; simp)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    simpa [C] using h.symm
  have hsum' : ∑ j : Fin 4, (C j).card ≤ 4 + 2 + 2 + 1 := by
    rw [Fin.sum_univ_four]
    omega
  omega
