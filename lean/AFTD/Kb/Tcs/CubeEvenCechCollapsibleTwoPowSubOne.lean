import AFTD.Prelude
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.FiniteGeneratorIncidenceChainCollapse
import AFTD.Kb.Tcs.HammingSkewGeneralBound
import AFTD.Kb.Tcs.CubeOddCechCollapseLowerBound
import AFTD.Kb.Tcs.HammingBall
import AFTD.Kb.Tcs.G

/-!
# cube_even_cech_collapsible_two_pow_sub_one

Topic: combinatorics   Node: f72524310dde

Provenance: helper lemma. step towards cube_even_cech_collapsibility

For natural numbers n and k with k < n, the Čech face family cube_cech_faces n (2*k) of the binary n-cube at scale 2k collapses to the empty family by finitely many elementary (2^(k+1)-1)-collapses.
-/

namespace EvenCech
open Finset OddCechLower

lemma dist_bool {n : ℕ} (p q : Fin n → Fin 2) :
    hammingDist (fun i => finTwoEquiv (p i)) (fun i => finTwoEquiv (q i)) = hammingDist p q := by
  unfold hammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact finTwoEquiv.injective.ne_iff

lemma ball_iff (n k : ℕ) (u x : Fin n → Fin 2) :
    x ∈ hamming_ball k u ↔ hammingDist u x ≤ k := by
  simp [hamming_ball]

lemma mem_cech (n k : ℕ) (F : Finset (Fin n → Fin 2)) :
    F ∈ cube_cech_faces n (2*k) ↔ ∃ c : Fin n → Fin 2, F ⊆ hamming_ball k c := by
  classical
  have he : (2*k) % 2 = 0 := by omega
  have hf : (2*k) / 2 = k := by omega
  simp only [cube_cech_faces, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and, he, hf, Nat.le_zero, hammingDist_eq_zero]
  constructor
  · rintro ⟨u,v,huv,hF⟩
    subst v
    exact ⟨u, by simpa using hF⟩
  · rintro ⟨u,hF⟩
    exact ⟨u,u,rfl,by simpa using hF⟩

lemma chain_bound (n k t : ℕ) (hn : k < n)
    (x : Fin t → Fin n → Fin 2) (c : Fin (t+1) → Fin n → Fin 2)
    (hfar : ∀ i, k < hammingDist (c i.castSucc) (x i))
    (hcross : ∀ i j, i.val < j.val → hammingDist (c j) (x i) ≤ k) :
    t ≤ 2^(k+1)-1 := by
  classical
  let z := opp (c (Fin.last t))
  let X : Fin (t+1) → Fin n → Fin 2 := Fin.snoc x z
  have hdiag : ∀ i, k+1 ≤ hammingDist (X i) (c i) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [X, Fin.snoc_last]
      have hh := opp_dist (c (Fin.last t)) (c (Fin.last t))
      simp only [hammingDist_self, add_zero] at hh
      dsimp [z]
      omega
    | cast i =>
      simp only [X, Fin.snoc_castSucc]
      rw [hammingDist_comm]
      have hh := hfar i
      omega
  have hskew : ∀ i j : Fin (t+1), i < j → hammingDist (X i) (c j) ≤ k := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      have hj := j.isLt
      change t < j.val at hij
      omega
    | cast i =>
      simp only [X, Fin.snoc_castSucc]
      rw [hammingDist_comm]
      apply hcross i j
      change i.val < j.val at hij
      exact hij
  have hh := hamming_skew_general_bound (n := n) (r := k) hn
    (fun i j => finTwoEquiv (X i j)) (fun i j => finTwoEquiv (c i j))
    (fun i => by simpa only [dist_bool] using hdiag i)
    (fun i j hij => by simpa only [dist_bool] using hskew i j hij)
  have hp : 0 < 2^(k+1) := by positivity
  omega

lemma upper (n k : ℕ) (hn : k < n) :
    Relation.ReflTransGen (finite_face_elementary_collapse (2^(k+1)-1))
      (cube_cech_faces n (2*k)) ∅ := by
  classical
  let C : Finset (Finset (Fin n → Fin 2)) := (Finset.univ : Finset (Fin n → Fin 2)).image (hamming_ball k)
  have heq : cube_cech_faces n (2*k) =
      ((Finset.univ : Finset (Fin n → Fin 2)).powerset.filter (fun F => ∃ G ∈ C, F ⊆ G)) := by
    ext F
    simp only [mem_cech, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨u,hF⟩
      exact ⟨hamming_ball k u,Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩,hF⟩
    · rintro ⟨G,hG,hF⟩
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hG
      exact ⟨u,hF⟩
  rw [heq]
  apply finite_generator_incidence_chain_collapse C (2^(k+1)-1)
  intro t x g hg hdiag hcross
  have hex : ∀ j, ∃ c : Fin n → Fin 2, g j = hamming_ball k c := by
    intro j
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp (hg j)
    exact ⟨c,hc.symm⟩
  choose c hc using hex
  apply chain_bound n k t hn x c
  · intro i
    have h := hdiag i
    rw [hc i.castSucc, ball_iff] at h
    omega
  · intro i j hij
    have h := hcross i j hij
    rwa [hc j, ball_iff] at h

end EvenCech

/-- The Čech face family cube_cech_faces n (2*k) of the binary n-cube at scale 2k collapses to the empty family by finitely many elementary (2^(k+1)-1)-collapses. -/
theorem cube_even_cech_collapsible_two_pow_sub_one (n k : ℕ) (hn : k < n) :
    Relation.ReflTransGen (finite_face_elementary_collapse (2 ^ (k + 1) - 1)) (cube_cech_faces n (2 * k)) ∅ := by
  exact EvenCech.upper n k hn
