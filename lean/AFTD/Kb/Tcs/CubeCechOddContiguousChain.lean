import AFTD.Prelude
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.CubeOddCechEdgeTubeParityBall
import AFTD.Kb.Tcs.CubeCechOddEdgeParityResetBounds
import AFTD.Kb.Tcs.HammingBall

/-!
# cube_cech_odd_contiguous_chain

Topic: combinatorics   Node: a25a9890f5c1

Provenance: helper lemma. step towards cube_cech_successive_inclusion_nullhomotopic

At odd scale 2k+1, the parity-staged coordinate resets form an (m+1)-step chain of vertex maps from the identity to a constant vertex, contiguous into scale 2k+2.
-/

open scoped BigOperators
open Finset

namespace CechOddChainScratch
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

lemma stage_even (t : ℕ) (x : W (n := n)) (he : t % 2 = 0) :
    stage t x = project (t/2) x := by
  simp [stage, he]

lemma stage_odd (t : ℕ) (x : W (n := n)) (ho : t % 2 = 1) (ht : t/2<n) :
    stage t x = half ⟨t/2,ht⟩ (project (t/2) x) := by
  have hn : t % 2 ≠ 0 := by omega
  simp [stage, ht, hn]

lemma even_face (k : ℕ) (S : Finset (W (n := n))) (a : W (n := n))
    (h : ∀ x ∈ S, hammingDist a x ≤ k+1) : S ∈ cube_cech_faces n (2*k+2) := by
  classical
  have hmod : (2*k+2)%2=0 := by omega
  have hdiv : (2*k+2)/2=k+1 := by omega
  simp only [cube_cech_faces, mem_filter, mem_powerset, mem_univ, Finset.subset_univ, true_and]
  refine ⟨a, a, ?_, ?_⟩
  · simp
  · rw [hdiv]
    intro x hx
    have hx' := h x hx
    simp [hamming_ball, hx']

lemma odd_generator (k : ℕ) (S : Finset (W (n := n)))
    (hS : S ∈ cube_cech_faces n (2*k+1)) :
    ∃ u v : W (n := n), hammingDist u v ≤ 1 ∧
      ∀ x ∈ S, hammingDist u x ≤ k ∨ hammingDist v x ≤ k := by
  classical
  have hmod : (2*k+1)%2=1 := by omega
  have hdiv : (2*k+1)/2=k := by omega
  simp only [cube_cech_faces, mem_filter, mem_powerset, mem_univ, Finset.subset_univ, true_and] at hS
  obtain ⟨u,v,huv,h⟩ := hS
  rw [hmod] at huv
  rw [hdiv] at h
  refine ⟨u,v,huv,?_⟩
  intro x hx
  have hx' := h hx
  simpa [hamming_ball] using hx'

theorem odd_chain (n k : ℕ) :
    ∃ (m : ℕ) (f : Fin (m + 1) → (Fin n → Fin 2) → (Fin n → Fin 2)) (v₀ : Fin n → Fin 2),
      f 0 = id ∧ f (Fin.last m) = Function.const _ v₀ ∧
      ∀ (j : Fin m) (σ : Finset (Fin n → Fin 2)),
        σ ∈ cube_cech_faces n (2 * k + 1) →
        σ.image (f j.castSucc) ∪ σ.image (f j.succ) ∈ cube_cech_faces n (2 * k + 2) := by
  classical
  let f : Fin (2*n+1) → (Fin n → Fin 2) → (Fin n → Fin 2) := fun t => stage t.val
  let z : Fin n → Fin 2 := fun _ => 0
  refine ⟨2*n, f, z, ?_, ?_, ?_⟩
  · funext x
    change stage 0 x = x
    rw [stage_even 0 x (by decide), prefix_zero]
  · funext x
    change stage (2*n) x = z
    rw [stage_even (2*n) x (by omega)]
    have he : (2*n)/2=n := by omega
    rw [he, prefix_full]
  · intro j σ hσ
    obtain ⟨u,v,huv,hσtube⟩ := odd_generator k σ hσ
    have hq : j.val/2<n := by have h := j.isLt; omega
    let q := j.val/2
    let i : Fin n := ⟨q, hq⟩
    have hadj : hammingDist (project q u) (project q v) ≤ 1 :=
      (prefix_nonexpansive q u v).trans huv
    have hproject (x : W (n := n)) (hx : x∈σ) :
        hammingDist (project q u) (project q x) ≤ k ∨ hammingDist (project q v) (project q x) ≤ k := by
      rcases hσtube x hx with h | h
      · exact Or.inl ((prefix_nonexpansive q u x).trans h)
      · exact Or.inr ((prefix_nonexpansive q v x).trans h)
    by_cases he : j.val%2=0
    · have hsdiv : (j.val+1)/2=q := by dsimp [q]; omega
      have hsmod : (j.val+1)%2=1 := by omega
      obtain ⟨a,ha⟩ := first_half k i (project q u) (project q v) hadj
      apply even_face k _ a
      intro y hy
      rcases mem_union.mp hy with hy | hy
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        change hammingDist a (stage j.val x) ≤ k+1
        rw [stage_even _ _ he]
        exact (ha (project q x) (hproject x hx)).1
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        change hammingDist a (stage (j.val+1) x) ≤ k+1
        rw [stage_odd _ _ hsmod (by rw [hsdiv]; exact hq)]
        simpa only [hsdiv] using (ha (project q x) (hproject x hx)).2
    · have ho : j.val%2=1 := by omega
      have hsdiv : (j.val+1)/2=q+1 := by dsimp [q]; omega
      have hsmod : (j.val+1)%2=0 := by omega
      obtain ⟨a,ha⟩ := second_half k i (project q u) (project q v) hadj
      apply even_face k _ a
      intro y hy
      rcases mem_union.mp hy with hy | hy
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        change hammingDist a (stage j.val x) ≤ k+1
        rw [stage_odd _ _ ho hq]
        exact (ha (project q x) (hproject x hx)).1
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        change hammingDist a (stage (j.val+1) x) ≤ k+1
        rw [stage_even _ _ hsmod, hsdiv, prefix_succ q hq]
        exact (ha (project q x) (hproject x hx)).2
end CechOddChainScratch

/-- At odd scale 2k+1, the parity-staged coordinate resets form an (m+1)-step chain of vertex maps from identity to a constant vertex, contiguous into scale 2k+2. -/
theorem cube_cech_odd_contiguous_chain (n k : ℕ) (hn : 1 ≤ n) :
    ∃ (m : ℕ) (f : Fin (m + 1) → (Fin n → Fin 2) → (Fin n → Fin 2)) (v₀ : Fin n → Fin 2),
      f 0 = id ∧
      f (Fin.last m) = Function.const _ v₀ ∧
      ∀ (j : Fin m) (σ : Finset (Fin n → Fin 2)),
        σ ∈ cube_cech_faces n (2 * k + 1) →
        σ.image (f j.castSucc) ∪ σ.image (f j.succ) ∈ cube_cech_faces n (2 * k + 2) := by
  exact CechOddChainScratch.odd_chain n k
