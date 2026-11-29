import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphTrianglePackingNumber
import AFTD.Kb.Tcs.SimpleGraphTriangleCoverNumber
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# simple_graph_pair_stable_nu_le_five_excludes_eight_saturated_seed

Topic: graphs   Node: c25fa08cdaf1

Provenance: helper lemma. Two-private-vertex five-packing branch of the triangle-packing campaign; compare https://arxiv.org/abs/2001.00257, Section 3.

A two-edge-stable graph with triangle-packing number at most five cannot contain the specified twenty-edge graph on eight vertices as a subgraph.
-/

namespace In1192
def E8 : Finset (Fin 8 × Fin 8) := {(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,6),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,7),(5,6),(6,7)}

def cert2 (a b : Fin 8) : Finset (Finset (Fin 8)) :=
  if (a = 0 ∧ b = 5) ∨ (a = 5 ∧ b = 0) then {{0, 1, 2}, {0, 3, 5}, {1, 3, 6}, {2, 4, 5}, {2, 6, 7}, {3, 4, 7}} else
  if (a = 0 ∧ b = 6) ∨ (a = 6 ∧ b = 0) then {{0, 1, 6}, {0, 2, 3}, {2, 4, 5}, {2, 6, 7}, {3, 4, 7}, {3, 5, 6}} else
  if (a = 0 ∧ b = 7) ∨ (a = 7 ∧ b = 0) then {{0, 1, 2}, {0, 3, 7}, {1, 3, 6}, {2, 4, 7}, {2, 5, 6}, {3, 4, 5}} else
  if (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) then {{0, 1, 4}, {0, 2, 3}, {1, 2, 6}, {2, 4, 5}, {3, 4, 7}, {3, 5, 6}} else
  if (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) then {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 7}, {2, 5, 6}, {3, 6, 7}} else
  if (a = 1 ∧ b = 7) ∨ (a = 7 ∧ b = 1) then {{0, 1, 2}, {0, 3, 4}, {1, 3, 7}, {2, 4, 5}, {2, 6, 7}, {3, 5, 6}} else
  if (a = 4 ∧ b = 6) ∨ (a = 6 ∧ b = 4) then {{0, 1, 2}, {0, 3, 4}, {1, 3, 6}, {2, 3, 5}, {2, 4, 7}, {4, 5, 6}} else
  if (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 5) then {{0, 1, 2}, {0, 3, 4}, {1, 3, 6}, {2, 3, 5}, {2, 4, 7}, {5, 6, 7}} else
  ∅

def cert3 (a b : Fin 8) : Finset (Finset (Fin 8)) :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then {{0, 2, 3}, {1, 2, 6}, {2, 4, 5}, {3, 4, 7}, {3, 5, 6}} else
  if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then {{0, 1, 3}, {1, 2, 6}, {2, 3, 5}, {2, 4, 7}, {3, 6, 7}} else
  if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then {{0, 1, 2}, {1, 3, 6}, {2, 3, 5}, {2, 6, 7}, {3, 4, 7}} else
  if (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) then {{0, 1, 2}, {1, 3, 6}, {2, 3, 5}, {2, 6, 7}, {3, 4, 7}} else
  if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then {{0, 1, 3}, {0, 2, 4}, {2, 3, 5}, {2, 6, 7}, {3, 4, 7}} else
  if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then {{0, 1, 2}, {0, 3, 4}, {2, 3, 5}, {2, 4, 7}, {3, 6, 7}} else
  if (a = 1 ∧ b = 6) ∨ (a = 6 ∧ b = 1) then {{0, 1, 2}, {0, 3, 4}, {2, 3, 5}, {2, 4, 7}, {3, 6, 7}} else
  if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then {{0, 1, 2}, {0, 3, 4}, {1, 3, 6}, {2, 4, 5}, {2, 6, 7}} else
  if (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) then {{0, 1, 2}, {0, 3, 4}, {1, 3, 6}, {2, 3, 5}, {2, 6, 7}} else
  if (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) then {{0, 1, 3}, {0, 2, 4}, {1, 2, 6}, {2, 3, 7}, {3, 4, 5}} else
  if (a = 2 ∧ b = 6) ∨ (a = 6 ∧ b = 2) then {{0, 1, 2}, {0, 3, 4}, {1, 3, 6}, {2, 3, 5}, {2, 4, 7}} else
  if (a = 2 ∧ b = 7) ∨ (a = 7 ∧ b = 2) then {{0, 1, 3}, {0, 2, 4}, {1, 2, 6}, {2, 3, 5}, {3, 4, 7}} else
  if (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) then {{0, 1, 3}, {0, 2, 4}, {1, 2, 6}, {2, 3, 5}, {3, 6, 7}} else
  if (a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3) then {{0, 1, 2}, {0, 3, 4}, {1, 3, 6}, {2, 3, 7}, {2, 4, 5}} else
  if (a = 3 ∧ b = 6) ∨ (a = 6 ∧ b = 3) then {{0, 1, 3}, {0, 2, 4}, {1, 2, 6}, {2, 3, 5}, {3, 4, 7}} else
  if (a = 3 ∧ b = 7) ∨ (a = 7 ∧ b = 3) then {{0, 1, 2}, {0, 3, 4}, {1, 3, 6}, {2, 3, 5}, {2, 4, 7}} else
  if (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) then {{0, 1, 2}, {0, 3, 4}, {1, 3, 6}, {2, 3, 5}, {2, 4, 7}} else
  if (a = 4 ∧ b = 7) ∨ (a = 7 ∧ b = 4) then {{0, 1, 2}, {0, 3, 4}, {1, 3, 6}, {2, 3, 5}, {2, 6, 7}} else
  if (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 5) then {{0, 1, 2}, {0, 3, 4}, {1, 3, 6}, {2, 3, 5}, {2, 4, 7}} else
  if (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) then {{0, 1, 2}, {0, 3, 4}, {1, 3, 6}, {2, 3, 5}, {2, 4, 7}} else
  ∅

def P5 : Finset (Finset (Fin 8)) := {{0, 1, 2}, {0, 3, 4}, {1, 3, 6}, {2, 3, 5}, {2, 4, 7}}

def sd (i j : Fin 8) : Bool := decide ((i, j) ∈ E8 ∨ (j, i) ∈ E8)

def cov (t : Finset (Fin 8)) : Fin 4 :=
  if ({2, 4} : Finset (Fin 8)) ⊆ t then 0 else if ({2, 6} : Finset (Fin 8)) ⊆ t then 1
  else if ({3, 4} : Finset (Fin 8)) ⊆ t then 2 else 3

def covE : Fin 4 → Finset (Fin 8) := ![{2, 4}, {2, 6}, {3, 4}, {3, 6}]

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem cov_spec : ∀ t : Finset (Fin 8), t.card = 3 → (∀ i ∈ t, ∀ j ∈ t, i ≠ j → sd i j = true) →
    ¬ ((0 : Fin 8) ∈ t ∧ (1 : Fin 8) ∈ t) → ¬ ((2 : Fin 8) ∈ t ∧ (3 : Fin 8) ∈ t) →
    covE (cov t) ⊆ t := by decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem cert2_spec : ∀ a b : Fin 8, a ≠ b → sd a b = false → (cert2 a b).card = 6 ∧
    (∀ t ∈ cert2 a b, t.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
      (sd i j = true ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a))) ∧
    (∀ s ∈ cert2 a b, ∀ t ∈ cert2 a b, s ≠ t → (s ∩ t).card ≤ 1) := by decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem cert3_spec : ∀ a b : Fin 8, a ≠ b → sd a b = true → (cert3 a b).card = 5 ∧
    (∀ t ∈ cert3 a b, t.card = 3 ∧ (∀ i ∈ t, ∀ j ∈ t, i ≠ j → sd i j = true) ∧ ¬ (a ∈ t ∧ b ∈ t)) ∧
    (∀ s ∈ cert3 a b, ∀ t ∈ cert3 a b, s ≠ t → (s ∩ t).card ≤ 1) := by decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem P5_spec : P5.card = 5 ∧ (∀ t ∈ P5, t.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → sd i j = true) ∧
    (∀ s ∈ P5, ∀ t ∈ P5, s ≠ t → (s ∩ t).card ≤ 1) := by decide +kernel

section
variable {n : ℕ} (G : SimpleGraph (Fin n))

def Pk (T : Finset (Finset (Fin n))) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧ (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1)

theorem nu_bdd : BddAbove {k | ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
    (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ T.card = k} :=
  ⟨Fintype.card (Finset (Fin n)), by rintro k ⟨T, -, -, rfl⟩; exact Finset.card_le_univ T⟩

theorem le_nu (T : Finset (Finset (Fin n))) (h : Pk G T) :
    T.card ≤ simple_graph_triangle_packing_number G :=
  le_csSup (nu_bdd G) ⟨T, h.1, h.2, rfl⟩

theorem exists_max : ∃ T : Finset (Finset (Fin n)), Pk G T ∧
    T.card = simple_graph_triangle_packing_number G := by
  obtain ⟨T, h1, h2, h3⟩ := Nat.sSup_mem (s := {k | ∃ T : Finset (Finset (Fin n)),
    (∀ t ∈ T, G.IsNClique 3 t) ∧
    (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ T.card = k})
    ⟨0, ∅, by simp, by simp, rfl⟩ (nu_bdd G)
  exact ⟨T, ⟨h1, h2⟩, h3⟩

/-- Images of a Fin 8 packing. -/
theorem img_pk (f : Fin 8 → Fin n) (hinj : Function.Injective f) (A8 : Fin 8 → Fin 8 → Prop)
    (hA : ∀ i j, A8 i j → G.Adj (f i) (f j)) (L : Finset (Finset (Fin 8)))
    (h1 : ∀ t ∈ L, t.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → A8 i j)
    (h2 : ∀ s ∈ L, ∀ t ∈ L, s ≠ t → (s ∩ t).card ≤ 1) :
    Pk G (L.image (Finset.image f)) ∧ (L.image (Finset.image f)).card = L.card := by
  have hI : Function.Injective (Finset.image f) := Finset.image_injective hinj
  refine ⟨⟨?_, ?_⟩, Finset.card_image_of_injective _ hI⟩
  · intro t' ht'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
    refine ⟨?_, by rw [Finset.card_image_of_injective _ hinj, (h1 t ht).1]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    exact hA i j ((h1 t ht).2 i hi j hj (fun h => hxy (h ▸ rfl)))
  · intro s' hs' t' ht' hst
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs')
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht')
    rw [← Finset.image_inter _ _ hinj, Finset.card_image_of_injective _ hinj]
    exact h2 s hs t ht (fun h => hst (h ▸ rfl))
end

theorem main1192 (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin 8 → Fin n)
    (hinj : Function.Injective f)
    (hcontains : ∀ i j : Fin 8, (i,j) ∈ E8 → G.Adj (f i) (f j))
    (hbound : simple_graph_triangle_packing_number G ≤ 5)
    (hstable : ∀ e g : Sym2 (Fin n), e ∈ G.edgeSet → g ∈ G.edgeSet → e ≠ g →
      simple_graph_triangle_packing_number (G.deleteEdges {e,g}) =
        simple_graph_triangle_packing_number G) : False := by
  classical
  have hsd : ∀ i j, sd i j = true → G.Adj (f i) (f j) := by
    intro i j h
    simp only [sd, decide_eq_true_eq] at h
    rcases h with h | h
    · exact hcontains i j h
    · exact (hcontains j i h).symm
  -- (ii) edges of G inside the seed are seed edges
  have inside : ∀ a b : Fin 8, a ≠ b → G.Adj (f a) (f b) → sd a b = true := by
    intro a b hab hG
    by_contra hs
    obtain ⟨c1, c2, c3⟩ := cert2_spec a b hab (by simpa using hs)
    obtain ⟨hp, hc⟩ := img_pk G f hinj (fun i j => sd i j = true ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a))
      (by
        rintro i j (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hsd i j h
        · exact hG
        · exact hG.symm) _ c2 c3
    have := le_nu G _ hp
    omega
  obtain ⟨p1, p2, p3⟩ := P5_spec
  obtain ⟨hP5, hP5c⟩ := img_pk G f hinj (fun i j => sd i j = true) hsd P5 p2 p3
  have hnu5 : 5 ≤ simple_graph_triangle_packing_number G := by
    have := le_nu G _ hP5; omega
  -- a maximum packing of G minus the two edges
  have e1 : s(f 0, f 1) ∈ G.edgeSet := hcontains 0 1 (by decide)
  have e2 : s(f 2, f 3) ∈ G.edgeSet := hcontains 2 3 (by decide)
  have e12 : s(f 0, f 1) ≠ s(f 2, f 3) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd (hinj h1) (by decide)
    · exact absurd (hinj h1) (by decide)
  have hst := hstable _ _ e1 e2 e12
  set G' := G.deleteEdges {s(f 0, f 1), s(f 2, f 3)}
  obtain ⟨P, ⟨hPc, hPp⟩, hPcard⟩ := exists_max G'
  have hPG : ∀ D ∈ P, G.IsNClique 3 D := fun D hD =>
    (hPc D hD).mono (SimpleGraph.deleteEdges_le _)
  -- every triangle of P lies in the range of f
  have hrange : ∀ D ∈ P, ∀ x ∈ D, ∃ i, f i = x := by
    intro D hD w hw
    by_contra hwr
    simp only [not_exists] at hwr
    have hDc := hPG D hD
    set A := D.filter (fun x => ∃ i, f i = x)
    have hwA : ∀ t : Finset (Fin 8), D ∩ t.image f ⊆ A := by
      intro t x hx
      rw [Finset.mem_inter, Finset.mem_image] at hx
      obtain ⟨hxD, i, -, rfl⟩ := hx
      exact Finset.mem_filter.mpr ⟨hxD, i, rfl⟩
    have hDni : ∀ L : Finset (Finset (Fin 8)), D ∉ L.image (Finset.image f) := by
      intro L hL
      obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hL
      rw [← ht] at hw
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hw
      exact hwr i hi
    by_cases hA : A.card ≤ 1
    · -- D meets every seed triangle in at most one vertex
      have hT : Pk G (insert D (P5.image (Finset.image f))) := by
        refine ⟨?_, ?_⟩
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact hDc
          · exact hP5.1 t ht
        · rw [Finset.coe_insert]
          refine hP5.2.insert ?_
          intro t ht _
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
          exact ⟨(Finset.card_le_card (hwA s)).trans hA,
            by rw [Finset.inter_comm]; exact (Finset.card_le_card (hwA s)).trans hA⟩
      have := le_nu G _ hT
      rw [Finset.card_insert_of_notMem (hDni _), hP5c, p1] at this
      omega
    · rw [not_le] at hA
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hA
      obtain ⟨hxD, u, rfl⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyD, v, rfl⟩ := Finset.mem_filter.mp hy
      have huv : u ≠ v := fun h => hxy (h ▸ rfl)
      have hsuv := inside u v huv (hDc.1 hxD hyD hxy)
      obtain ⟨c1, c2, c3⟩ := cert3_spec u v huv hsuv
      obtain ⟨hp, hc⟩ := img_pk G f hinj (fun i j => sd i j = true) hsd _
        (fun t ht => ⟨(c2 t ht).1, (c2 t ht).2.1⟩) c3
      -- D = {w, f u, f v}
      have hDeq : D = {w, f u, f v} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · rw [hDc.2, Finset.card_insert_of_notMem, Finset.card_pair hxy]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hwr u h.symm, fun h => hwr v h.symm⟩
      have hT : Pk G (insert D ((cert3 u v).image (Finset.image f))) := by
        refine ⟨?_, ?_⟩
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact hDc
          · exact hp.1 t ht
        · rw [Finset.coe_insert]
          refine hp.2.insert ?_
          intro t ht _
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
          have key : (D ∩ s.image f).card ≤ 1 := by
            have hsub : D ∩ s.image f ⊆ (({u, v} : Finset (Fin 8)) ∩ s).image f := by
              intro z hz
              rw [Finset.mem_inter, Finset.mem_image] at hz
              obtain ⟨hzD, i, his, rfl⟩ := hz
              rw [hDeq] at hzD
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzD
              refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
              rcases hzD with h | h | h
              · exact absurd h (hwr i)
              · have := hinj h; subst this; exact Finset.mem_inter.mpr ⟨by simp, his⟩
              · have := hinj h; subst this; exact Finset.mem_inter.mpr ⟨by simp, his⟩
            refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
            have hnot := (c2 s hs).2.2
            by_contra hc2
            rw [not_le] at hc2
            have : ({u, v} : Finset (Fin 8)) ∩ s = {u, v} := by
              apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              rw [Finset.card_pair huv]; omega
            have hsub2 : ({u, v} : Finset (Fin 8)) ⊆ s := by
              rw [← this]; exact Finset.inter_subset_right
            exact hnot ⟨hsub2 (by simp), hsub2 (by simp)⟩
          exact ⟨key, by rw [Finset.inter_comm]; exact key⟩
      have := le_nu G _ hT
      rw [Finset.card_insert_of_notMem (hDni _), hc, c1] at this
      omega
  -- pull P back to the seed
  let φ : Finset (Fin n) → Finset (Fin 8) := fun D => Finset.univ.filter (fun i => f i ∈ D)
  have hφ : ∀ D ∈ P, (φ D).image f = D := by
    intro D hD
    ext x
    simp only [φ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; obtain ⟨i, rfl⟩ := hrange D hD x hx; exact ⟨i, hx, rfl⟩
  have hφc : ∀ D ∈ P, (φ D).card = 3 := by
    intro D hD
    have := congrArg Finset.card (hφ D hD)
    rw [Finset.card_image_of_injective _ hinj, (hPc D hD).2] at this
    exact this
  have hφsd : ∀ D ∈ P, ∀ i ∈ φ D, ∀ j ∈ φ D, i ≠ j → sd i j := by
    intro D hD i hi j hj hij
    simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact inside i j hij ((hPG D hD).1 hi hj (fun h => hij (hinj h)))
  have hdel : ∀ D ∈ P, ∀ a b : Fin 8, a ∈ φ D → b ∈ φ D → a ≠ b →
      s(f a, f b) ≠ s(f 0, f 1) ∧ s(f a, f b) ≠ s(f 2, f 3) := by
    intro D hD a b ha hb hab
    simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have := (hPc D hD).1 ha hb (fun h => hab (hinj h))
    rw [SimpleGraph.deleteEdges_adj] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
    exact this.2
  have h01 : ∀ D ∈ P, ¬ ((0 : Fin 8) ∈ φ D ∧ (1 : Fin 8) ∈ φ D) := by
    rintro D hD ⟨h0, h1⟩
    exact (hdel D hD 0 1 h0 h1 (by decide)).1 rfl
  have h23 : ∀ D ∈ P, ¬ ((2 : Fin 8) ∈ φ D ∧ (3 : Fin 8) ∈ φ D) := by
    rintro D hD ⟨h2, h3⟩
    exact (hdel D hD 2 3 h2 h3 (by decide)).2 rfl
  have hinjP : Set.InjOn (fun D => cov (φ D)) P := by
    intro D hD E hE hDE
    by_contra hne
    have hp := hPp hD hE hne
    have s1 := cov_spec (φ D) (hφc D hD) (hφsd D hD) (h01 D hD) (h23 D hD)
    have s2 := cov_spec (φ E) (hφc E hE) (hφsd E hE) (h01 E hE) (h23 E hE)
    simp only at hDE
    rw [hDE] at s1
    have hsub : covE (cov (φ E)) ⊆ φ D ∩ φ E := Finset.subset_inter s1 s2
    have hcard2 : (covE (cov (φ E))).card = 2 := by
      generalize cov (φ E) = k; fin_cases k <;> decide
    have hle : (φ D ∩ φ E).card ≤ (D ∩ E).card := by
      have : (φ D ∩ φ E).image f ⊆ D ∩ E := by
        rw [Finset.image_inter _ _ hinj, hφ D hD, hφ E hE]
      rw [← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card this
    have := Finset.card_le_card hsub
    omega
  have hle4 : P.card ≤ 4 := by
    have := Finset.card_le_card_of_injOn (fun D => cov (φ D)) (fun D _ => Finset.mem_univ _) hinjP
    simpa using this
  omega
end In1192

theorem simple_graph_pair_stable_nu_le_five_excludes_eight_saturated_seed (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin 8 → Fin n) (hinj : Function.Injective f) (hcontains : ∀ i j : Fin 8, (i,j) ∈ ({(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,6),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,7),(5,6),(6,7)} : Finset (Fin 8 × Fin 8)) → G.Adj (f i) (f j)) (hbound : simple_graph_triangle_packing_number G ≤ 5) (hstable : ∀ e g : Sym2 (Fin n), e ∈ G.edgeSet → g ∈ G.edgeSet → e ≠ g → simple_graph_triangle_packing_number (G.deleteEdges {e,g}) = simple_graph_triangle_packing_number G) : False := by
  exact In1192.main1192 n G f hinj hcontains hbound hstable
