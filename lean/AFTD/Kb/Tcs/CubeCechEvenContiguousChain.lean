import AFTD.Prelude
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.CubeCechOddEdgeParityResetBounds
import AFTD.Kb.Tcs.HammingBall

/-!
# cube_cech_even_contiguous_chain

Topic: combinatorics   Node: 7ddbcbcd7e5f

Provenance: helper lemma. step towards cube_cech_successive_inclusion_nullhomotopic

At even scale 2k, the standard coordinate projections form an (m+1)-step chain of vertex maps from the identity to a constant vertex, contiguous into scale 2k+1.
-/

open scoped BigOperators
open Finset

namespace CechEvenChainScratch
open CechParityScratch
variable {n : ℕ}
abbrev W := Fin n → Fin 2

def project (j : ℕ) (x : W (n := n)) : W (n := n) := fun i => if i.val < j then 0 else x i

def stage (t : ℕ) (x : W (n := n)) : W (n := n) :=
  if h : t / 2 < n then
    if t % 2 = 0 then project (t / 2) x
    else half ⟨t / 2, h⟩ (project (t / 2) x)
  else project (t / 2) x

lemma prefix_nonexpansive (j : ℕ) (x y : W (n := n)) :
    hammingDist (project j x) (project j y) ≤ hammingDist x y := by
  classical
  unfold hammingDist
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_cases h : i.val < j
  · simp [project, h] at hi
  · simpa [project, h] using hi

lemma prefix_zero (x : W (n := n)) : project 0 x = x := by
  funext i
  simp [project]

lemma prefix_full (x : W (n := n)) : project n x = fun _ => 0 := by
  funext i
  simp [project, i.isLt]

lemma prefix_succ (j : ℕ) (h : j < n) (x : W (n := n)) :
    project (j+1) x = reset ⟨j,h⟩ (project j x) := by
  funext i
  by_cases hi : i.val = j
  · have eq : i = (⟨j,h⟩ : Fin n) := Fin.ext hi
    subst i
    simp [project, reset]
  · have ne : i ≠ (⟨j,h⟩ : Fin n) := by intro e; exact hi (congrArg Fin.val e)
    have iff : i.val < j+1 ↔ i.val < j := by omega
    simp [project, reset, ne, iff]


lemma even_generator (k : ℕ) (S : Finset (W (n := n)))
    (hS : S ∈ cube_cech_faces n (2*k)) :
    ∃ u : W (n := n), ∀ x ∈ S, hammingDist u x ≤ k := by
  classical
  have hmod : (2*k)%2=0 := by omega
  have hdiv : (2*k)/2=k := by omega
  simp only [cube_cech_faces, mem_filter, mem_powerset, Finset.subset_univ, true_and] at hS
  obtain ⟨u,v,huv,h⟩ := hS
  rw [hmod] at huv
  rw [hdiv] at h
  have heq : u=v := hammingDist_eq_zero.mp (by omega)
  subst v
  refine ⟨u,?_⟩
  intro x hx
  have hx' := h hx
  simpa [hamming_ball] using hx'

lemma odd_face (k : ℕ) (S : Finset (W (n := n))) (u v : W (n := n))
    (huv : hammingDist u v ≤ 1)
    (h : ∀ x ∈ S, hammingDist u x ≤ k ∨ hammingDist v x ≤ k) :
    S ∈ cube_cech_faces n (2*k+1) := by
  classical
  have hmod : (2*k+1)%2=1 := by omega
  have hdiv : (2*k+1)/2=k := by omega
  simp only [cube_cech_faces, mem_filter, mem_powerset, Finset.subset_univ, true_and]
  refine ⟨u,v,?_,?_⟩
  · simpa [hmod] using huv
  · rw [hdiv]
    intro x hx
    have hx' := h x hx
    simpa [hamming_ball] using hx'

theorem even_chain (n k : ℕ) :
    ∃ (m : ℕ) (f : Fin (m + 1) → (Fin n → Fin 2) → (Fin n → Fin 2)) (v₀ : Fin n → Fin 2),
      f 0 = id ∧ f (Fin.last m) = Function.const _ v₀ ∧
      ∀ (j : Fin m) (σ : Finset (Fin n → Fin 2)),
        σ ∈ cube_cech_faces n (2 * k) →
        σ.image (f j.castSucc) ∪ σ.image (f j.succ) ∈ cube_cech_faces n (2 * k + 1) := by
  classical
  let f : Fin (n+1) → (Fin n → Fin 2) → (Fin n → Fin 2) := fun t => project t.val
  let z : Fin n → Fin 2 := fun _ => 0
  refine ⟨n,f,z,?_,?_,?_⟩
  · funext x
    change project 0 x = x
    exact prefix_zero x
  · funext x
    change project n x = z
    exact prefix_full x
  · intro j σ hσ
    obtain ⟨u, hu⟩ := even_generator k σ hσ
    apply odd_face k _ (project j.val u) (reset j (project j.val u))
    · exact reset_distance j (project j.val u)
    · intro y hy
      rcases mem_union.mp hy with hy | hy
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        change hammingDist (project j.val u) (project j.val x) ≤ k ∨ _
        left
        exact (prefix_nonexpansive j.val u x).trans (hu x hx)
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        right
        change hammingDist (reset j (project j.val u)) (project (j.val+1) x) ≤ k
        rw [prefix_succ j.val j.isLt]
        exact (reset_lipschitz j (project j.val u) (project j.val x)).trans
          ((prefix_nonexpansive j.val u x).trans (hu x hx))
end CechEvenChainScratch

/-- At even scale 2k, the standard coordinate projections form an (m+1)-step chain of vertex maps from identity to a constant vertex, contiguous into scale 2k+1. -/
theorem cube_cech_even_contiguous_chain (n k : ℕ) (hn : 1 ≤ n) :
    ∃ (m : ℕ) (f : Fin (m + 1) → (Fin n → Fin 2) → (Fin n → Fin 2)) (v₀ : Fin n → Fin 2),
      f 0 = id ∧
      f (Fin.last m) = Function.const _ v₀ ∧
      ∀ (j : Fin m) (σ : Finset (Fin n → Fin 2)),
        σ ∈ cube_cech_faces n (2 * k) →
        σ.image (f j.castSucc) ∪ σ.image (f j.succ) ∈ cube_cech_faces n (2 * k + 1) := by
  exact CechEvenChainScratch.even_chain n k
