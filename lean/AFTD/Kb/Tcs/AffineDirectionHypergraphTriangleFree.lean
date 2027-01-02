import AFTD.Prelude
import AFTD.Kb.Tcs.IsAffineCap
import AFTD.Kb.Tcs.AffineDirectionEdge
import AFTD.Kb.Tcs.CollinearOfZeroSumThreePoints
import AFTD.Kb.Tcs.DirectionSumZeroOfTriangleIntersections
import AFTD.Kb.Tcs.AffineDirectionEdgesSameDirectionDisjoint
import AFTD.Kb.Tcs.IsLooseTriangle

/-!
# affine_direction_hypergraph_triangle_free

Topic: combinatorics   Node: 720c986b00a0

Provenance: formalization of a published result. Source: arXiv:2612.50041 Lemma 2.3 -- Linear hypergraphs without triangles and wickets via finite geometry

Let F be a finite field, d a natural number, A a finite subset of F of cardinality at least 3, and S a subset of Fin d → F that is a cap. For any base vectors x₁, x₂, x₃ and any direction vectors s₁, s₂, s₃ in S, the three edges affine_direction_edge A x₁ s₁, affine_direction_edge A x₂ s₂, and affine_direction_edge A x₃ s₃ do not form a loose triangle.
-/

lemma affine_direction_hypergraph_triangle_free_snd
    {F V : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (A : Finset F) (x s : V) (p : F × V) (hp : p ∈ affine_direction_edge A x s) :
    p.2 = x + p.1 • s := by
  unfold affine_direction_edge at hp
  rw [Finset.mem_image] at hp
  rcases hp with ⟨a, ha, rfl⟩
  rfl

lemma affine_direction_hypergraph_triangle_free_inj_fst
    {F V : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (A : Finset F) (x s : V) (p₁ p₂ : F × V)
    (h₁ : p₁ ∈ affine_direction_edge A x s) (h₂ : p₂ ∈ affine_direction_edge A x s)
    (heq : p₁.1 = p₂.1) : p₁ = p₂ := by
  unfold affine_direction_edge at h₁ h₂
  rw [Finset.mem_image] at h₁ h₂
  rcases h₁ with ⟨a₁, ha₁, rfl⟩
  rcases h₂ with ⟨a₂, ha₂, rfl⟩
  dsimp at heq
  subst heq
  rfl

lemma affine_direction_hypergraph_triangle_free_ne_dir
    {F V : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V] [DecidableEq V]
    (A : Finset F) (x₁ x₂ s₁ s₂ : V)
    (hne : affine_direction_edge A x₁ s₁ ≠ affine_direction_edge A x₂ s₂)
    (hcard : (affine_direction_edge A x₁ s₁ ∩ affine_direction_edge A x₂ s₂).card = 1) :
    s₁ ≠ s₂ := by
  intro heq
  subst heq
  have h := affine_direction_edges_same_direction_disjoint A x₁ x₂ s₁
  rcases h with rfl | hdisj
  · exact hne rfl
  · rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
    rw [hdisj] at hcard
    simp at hcard

/-- Triangle-freeness of affine direction hypergraphs constructed from caps. -/
theorem affine_direction_hypergraph_triangle_free
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (A : Finset F) (hA : 3 ≤ A.card)
    (S : Set (Fin d → F)) (hS : is_affine_cap F S)
    (x₁ x₂ x₃ s₁ s₂ s₃ : Fin d → F)
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hs₃ : s₃ ∈ S) :
    ¬ is_loose_triangle (affine_direction_edge A x₁ s₁) (affine_direction_edge A x₂ s₂) (affine_direction_edge A x₃ s₃) := by
  have _ := hA
  intro hlt
  rcases hlt with ⟨h12_ne, h23_ne, h13_ne, hc12, hc23, hc31, hdisj⟩
  set e₁ := affine_direction_edge A x₁ s₁
  set e₂ := affine_direction_edge A x₂ s₂
  set e₃ := affine_direction_edge A x₃ s₃
  obtain ⟨p12, hp12⟩ := Finset.card_eq_one.mp hc12
  have hp12_mem : p12 ∈ e₁ ∩ e₂ := by rw [hp12]; exact Finset.mem_singleton_self p12
  rw [Finset.mem_inter] at hp12_mem
  obtain ⟨p23, hp23⟩ := Finset.card_eq_one.mp hc23
  have hp23_mem : p23 ∈ e₂ ∩ e₃ := by rw [hp23]; exact Finset.mem_singleton_self p23
  rw [Finset.mem_inter] at hp23_mem
  obtain ⟨p31, hp31⟩ := Finset.card_eq_one.mp hc31
  have hp31_mem : p31 ∈ e₃ ∩ e₁ := by rw [hp31]; exact Finset.mem_singleton_self p31
  rw [Finset.mem_inter] at hp31_mem
  have hs12 : s₁ ≠ s₂ := affine_direction_hypergraph_triangle_free_ne_dir A x₁ x₂ s₁ s₂ h12_ne hc12
  have hs23 : s₂ ≠ s₃ := affine_direction_hypergraph_triangle_free_ne_dir A x₂ x₃ s₂ s₃ h23_ne hc23
  have hs13 : s₁ ≠ s₃ := by
    intro heq
    subst heq
    have h := affine_direction_edges_same_direction_disjoint A x₁ x₃ s₁
    rcases h with rfl | hd
    · exact h13_ne rfl
    · rw [Finset.disjoint_iff_inter_eq_empty] at hd
      have hd' : e₃ ∩ e₁ = ∅ := by
        change e₁ ∩ e₃ = ∅ at hd
        rwa [Finset.inter_comm]
      rw [hd'] at hc31
      simp at hc31
  set c := p12.1
  set a := p23.1
  set b := p31.1
  have h_not_disj : ∀ p ∈ e₁ ∩ e₂, p ∉ e₃ := Finset.disjoint_left.mp hdisj
  have hca : c ≠ a := by
    intro h
    have hp_eq : p12 = p23 := affine_direction_hypergraph_triangle_free_inj_fst A x₂ s₂ p12 p23 hp12_mem.2 hp23_mem.1 h
    have hp12_in_e3 : p12 ∈ e₃ := hp_eq.symm ▸ hp23_mem.2
    have hp12_in_inter : p12 ∈ e₁ ∩ e₂ := Finset.mem_inter.mpr hp12_mem
    exact h_not_disj p12 hp12_in_inter hp12_in_e3
  have hab : a ≠ b := by
    intro h
    have hp_eq : p23 = p31 := affine_direction_hypergraph_triangle_free_inj_fst A x₃ s₃ p23 p31 hp23_mem.2 hp31_mem.1 h
    have hp23_in_e1 : p23 ∈ e₁ := hp_eq.symm ▸ hp31_mem.2
    have hp23_in_inter : p23 ∈ e₁ ∩ e₂ := Finset.mem_inter.mpr ⟨hp23_in_e1, hp23_mem.1⟩
    exact h_not_disj p23 hp23_in_inter hp23_mem.2
  have hbc : b ≠ c := by
    intro h
    have hp_eq : p31 = p12 := affine_direction_hypergraph_triangle_free_inj_fst A x₁ s₁ p31 p12 hp31_mem.2 hp12_mem.1 h
    have hp12_in_e3 : p12 ∈ e₃ := hp_eq ▸ hp31_mem.1
    have hp12_in_inter : p12 ∈ e₁ ∩ e₂ := Finset.mem_inter.mpr hp12_mem
    exact h_not_disj p12 hp12_in_inter hp12_in_e3
  have h1 : x₁ + c • s₁ = x₂ + c • s₂ := by
    have h12_1 := affine_direction_hypergraph_triangle_free_snd A x₁ s₁ p12 hp12_mem.1
    have h12_2 := affine_direction_hypergraph_triangle_free_snd A x₂ s₂ p12 hp12_mem.2
    exact h12_1.symm.trans h12_2
  have h2 : x₂ + a • s₂ = x₃ + a • s₃ := by
    have h23_1 := affine_direction_hypergraph_triangle_free_snd A x₂ s₂ p23 hp23_mem.1
    have h23_2 := affine_direction_hypergraph_triangle_free_snd A x₃ s₃ p23 hp23_mem.2
    exact h23_1.symm.trans h23_2
  have h3 : x₃ + b • s₃ = x₁ + b • s₁ := by
    have h31_1 := affine_direction_hypergraph_triangle_free_snd A x₃ s₃ p31 hp31_mem.1
    have h31_2 := affine_direction_hypergraph_triangle_free_snd A x₁ s₁ p31 hp31_mem.2
    exact h31_1.symm.trans h31_2
  have hsum := direction_sum_zero_of_triangle_intersections h1 h2 h3
  have hcol : Collinear F ({s₁, s₂, s₃} : Set (Fin d → F)) :=
    collinear_of_zero_sum_three_points a b c hab hbc hca s₁ s₂ s₃ hsum
  have hnotcol : ¬ Collinear F ({s₁, s₂, s₃} : Set (Fin d → F)) :=
    hS hs₁ hs₂ hs₃ hs12 hs23 hs13
  exact hnotcol hcol
