import AFTD.Prelude
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.FiniteFaceCollapseRestrictToVertices
import AFTD.Kb.Tcs.CubeOddCechCollapseLowerBound
import AFTD.Kb.Tcs.HammingBall
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M

/-!
# cube_even_cech_collapse_lower_bound

Topic: combinatorics   Node: b4ac8dba4407

Provenance: helper lemma. step towards cube_even_cech_collapsibility

For natural numbers n, k, d with k < n, if the binary cube Čech face family cube_cech_faces n (2*k) collapses to the empty family by elementary d-collapses, then 2^(k+1)-1 ≤ d.
-/

namespace EvenCechLower
open Finset OddCechLower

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

lemma lower (n k d : ℕ) (hn : k < n)
    (hc : Relation.ReflTransGen (finite_face_elementary_collapse d) (cube_cech_faces n (2*k)) ∅) :
    2^(k+1)-1 ≤ d := by
  classical
  have hmn : k+1 ≤ n := by omega
  let M : Finset (Fin n → Fin 2) := (Finset.univ : Finset (Fin (k+1) → Fin 2)).image (emb hmn)
  have hMcard : M.card = 2^(k+1) := by
    rw [Finset.card_image_of_injective _ (emb_injective hmn)]
    simp
  have hdown : ∀ σ ∈ cube_cech_faces n (2*k), ∀ τ, τ ⊆ σ → τ ∈ cube_cech_faces n (2*k) := by
    intro σ hσ τ hτ
    obtain ⟨u,hu⟩ := (mem_cech n k σ).mp hσ
    exact (mem_cech n k τ).mpr ⟨u,hτ.trans hu⟩
  have hM : M ∉ cube_cech_faces n (2*k) := by
    intro hface
    obtain ⟨u,hu⟩ := (mem_cech n k M).mp hface
    let p := opp (proj hmn u)
    have hp : emb hmn p ∈ M := Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
    have hd := proj_dist_le hmn u p
    have ho := opp_dist (proj hmn u) (proj hmn u)
    simp only [hammingDist_self, add_zero] at ho
    have hh := (ball_iff n k u (emb hmn p)).mp (hu hp)
    dsimp [p] at hd hh
    rw [hammingDist_comm] at ho
    omega
  have hmin : ∀ x ∈ M, M.erase x ∈ cube_cech_faces n (2*k) := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    apply (mem_cech n k _).mpr
    refine ⟨emb hmn (opp a), ?_⟩
    intro y hy
    obtain ⟨hyx,hyM⟩ := Finset.mem_erase.mp hy
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hyM
    have hne : b ≠ a := fun e => hyx (by rw [e])
    have hd0 : hammingDist a b ≠ 0 := fun h => hne (hammingDist_eq_zero.mp h).symm
    have ho := opp_dist a b
    have he := emb_dist_le hmn (opp a) b
    apply (ball_iff n k _ _).mpr
    omega
  have hh := minimal_nonface_bound d _ hdown M hM hmin hc
  rw [hMcard] at hh
  omega

end EvenCechLower

/-- If the Čech face family cube_cech_faces n (2*k) collapses to the empty family by elementary d-collapses, then 2^(k+1)-1 ≤ d. -/
theorem cube_even_cech_collapse_lower_bound (n k d : ℕ) (hn : k < n)
    (hc : Relation.ReflTransGen (finite_face_elementary_collapse d) (cube_cech_faces n (2 * k)) ∅) :
    2 ^ (k + 1) - 1 ≤ d := by
  exact EvenCechLower.lower n k d hn hc
