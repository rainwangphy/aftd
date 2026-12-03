import AFTD.Prelude
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.CubeOddCechIncidenceChainBound
import AFTD.Kb.Tcs.FiniteGeneratorIncidenceChainCollapse
import AFTD.Kb.Tcs.HammingBall
import AFTD.Kb.Tcs.F

/-!
# cube_odd_cech_collapsible_two_pow_sub_two

Topic: combinatorics   Node: 020212b9aa3d

Provenance: original. Related work: Related work: arXiv:2212.05871 (Čech complexes of hypercube graphs), Question 7.4, odd clause: for n ≥ k+2, is the collapsibility number of N(I_n, 2k+1) equal to 3·2^k − 1? The paper proves the value 5 at k = 1 (Theorem 5.9, n ≥ 4); k = 0 gives 2. New here (conjectured): an upper bound 2^(k+2) − 2 on the collapsibility number, uniform in n. For n = k+2 it is the dimension bound (every facet has 2^(k+2) − 2 vertices); for larger n it is open.

Let k and n be natural numbers with k + 2 ≤ n. Then the Čech face family cube_cech_faces n (2k+1) of the binary n-cube at scale 2k+1 is (2^(k+2) − 2)-collapsible: it reduces to the empty family by finitely many elementary d-collapses with d = 2^(k+2) − 2. Here cube_cech_faces n (2k+1) is the finite family of all sets F of binary words Fin n → Fin 2 contained in the union of two closed Hamming balls of radius k whose centers are equal or adjacent (Hamming distance at most 1), the empty set included; finite_face_elementary_collapse d is one elementary d-collapse (remove all members containing a member σ of cardinality at most d whose cofaces have a greatest member), and d-collapsible means that the family is related to the empty family ∅ by the reflexive-transitive closure of that relation. 
-/

namespace OddReduction

private def generators (n k : ℕ) : Finset (Finset (Fin n → Fin 2)) :=
  ((Finset.univ : Finset ((Fin n → Fin 2) × (Fin n → Fin 2))).filter
    (fun p => hammingDist p.1 p.2 ≤ 1)).image
      (fun p => hamming_ball k p.1 ∪ hamming_ball k p.2)

private lemma mem_generators (n k : ℕ) (G : Finset (Fin n → Fin 2)) :
    G ∈ generators n k ↔ ∃ u v : Fin n → Fin 2,
      hammingDist u v ≤ 1 ∧ G = hamming_ball k u ∪ hamming_ball k v := by
  classical
  simp only [generators, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨u,v⟩, huv, rfl⟩
    exact ⟨u,v,huv,rfl⟩
  · rintro ⟨u,v,huv,rfl⟩
    exact ⟨⟨u,v⟩,huv,rfl⟩

private lemma cech_eq_generated (n k : ℕ) :
    cube_cech_faces n (2*k+1) =
      ((Finset.univ : Finset (Fin n → Fin 2)).powerset.filter
        (fun F => ∃ G ∈ generators n k, F ⊆ G)) := by
  classical
  ext F
  have he : (2*k+1) % 2 = 1 := by omega
  have hf : (2*k+1) / 2 = k := by omega
  simp only [cube_cech_faces, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and, he, hf, mem_generators]
  constructor
  · rintro ⟨u,v,huv,hF⟩
    exact ⟨_,⟨u,v,huv,rfl⟩,hF⟩
  · rintro ⟨G,⟨u,v,huv,rfl⟩,hF⟩
    exact ⟨u,v,huv,hF⟩

private lemma ball_iff (n k : ℕ) (u x : Fin n → Fin 2) :
    x ∈ hamming_ball k u ↔ hammingDist u x ≤ k := by
  simp [hamming_ball]

theorem collapse_of_chain_bounds (n k : ℕ) (hn : k+2 ≤ n)
    (hchain : ∀ (t : ℕ) (x : Fin t → Fin n → Fin 2) (u v : Fin (t+1) → Fin n → Fin 2),
      (∀ j, hammingDist (u j) (v j) ≤ 1) →
      (∀ i, k < hammingDist (u i.castSucc) (x i) ∧ k < hammingDist (v i.castSucc) (x i)) →
      (∀ i j, i.val < j.val → hammingDist (u j) (x i) ≤ k ∨ hammingDist (v j) (x i) ≤ k) →
      t ≤ 2^(k+2)-2)
    (htransfer : ∀ (C : Finset (Finset (Fin n → Fin 2))) (d : ℕ),
      (∀ (t : ℕ) (x : Fin t → Fin n → Fin 2) (g : Fin (t+1) → Finset (Fin n → Fin 2)),
        (∀ j, g j ∈ C) → (∀ i, x i ∉ g i.castSucc) →
        (∀ i j, i.val < j.val → x i ∈ g j) → t ≤ d) →
      Relation.ReflTransGen (finite_face_elementary_collapse d)
        ((Finset.univ : Finset (Fin n → Fin 2)).powerset.filter (fun F => ∃ G ∈ C, F ⊆ G)) ∅) :
    Relation.ReflTransGen (finite_face_elementary_collapse (2^(k+2)-2))
      (cube_cech_faces n (2*k+1)) ∅ := by
  classical
  rw [cech_eq_generated]
  apply htransfer (generators n k) (2^(k+2)-2)
  intro t x g hg hdiag hcross
  have hh : ∀ j, ∃ u v : Fin n → Fin 2, hammingDist u v ≤ 1 ∧
      g j = hamming_ball k u ∪ hamming_ball k v := by
    intro j
    exact (mem_generators n k (g j)).mp (hg j)
  choose u v huv hEq using hh
  apply hchain t x u v huv
  · intro i
    have h := hdiag i
    rw [hEq i.castSucc, Finset.mem_union, not_or] at h
    constructor
    · have h' := h.1
      rw [ball_iff] at h'
      omega
    · have h' := h.2
      rw [ball_iff] at h'
      omega
  · intro i j hij
    have h := hcross i j hij
    rw [hEq j, Finset.mem_union, ball_iff, ball_iff] at h
    exact h

end OddReduction

theorem cube_odd_cech_collapsible_two_pow_sub_two (k n : ℕ) (hn : k + 2 ≤ n) :
    Relation.ReflTransGen (finite_face_elementary_collapse (2 ^ (k + 2) - 2)) (cube_cech_faces n (2 * k + 1)) ∅ := by
  apply OddReduction.collapse_of_chain_bounds n k hn
  · intro t x u v hedge hfar hcross
    exact cube_odd_cech_incidence_chain_bound n k t hn x u v hedge hfar hcross
  · intro C d h
    exact finite_generator_incidence_chain_collapse C d h
