import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsRejectedPairsExtend
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.Tcs.G

/-!
# epmms_candidate_redivide

Topic: fair_division   Node: eb8197cc72bd

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

In a partition into individually acceptable bundles, a divider can keep specified rejected pairs and all bundles below a threshold, replacing the rest by bundles acceptable to her. Every retained bundle other than the rejected pairs must be at most the threshold in value.
-/

set_option maxHeartbeats 2000000
open Finset E3130
namespace E3130
variable {m n : ℕ}
noncomputable def voters (u : Fin n → Fin m → ℝ) (b : Goods m) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => takes u i b
lemma voter {u : Fin n → Fin m → ℝ} {b : Goods m} {i : Fin n} :
    i ∈ voters u b ↔ takes u i b := by
  classical
  simp [voters]
def candidate (u : Fin n → Fin m → ℝ) (P : Finset (Goods m)) :=
  (∃ x : Fin n → Goods m, part x ∧ univ.image x = P) ∧
  ∀ b ∈ P, (voters u b).Nonempty
noncomputable def choices (u : Fin n → Fin m → ℝ) : Finset (Finset (Goods m)) := by
  classical
  exact univ.filter (candidate u)
lemma chosen {u : Fin n → Fin m → ℝ} {P : Finset (Goods m)} :
    P ∈ choices u ↔ candidate u P := by
  classical
  simp [choices]
def regular (m : ℕ) := univ.filter fun b : Goods m => b.card ≤ 2
lemma reg {b : Goods m} : b ∈ regular m ↔ b.card ≤ 2 := by simp [regular]
lemma partition_init (hn : 1 ≤ n) (m : ℕ) : ∃ x : Fin n → Goods m, part x := by
  let i : Fin n := ⟨0,hn⟩
  refine ⟨fun j => if j = i then univ else ∅,?_,?_⟩
  · intro a b e
    by_cases ai : a=i
    · subst a; simp [e.symm]
    simp [ai]
  · apply eq_univ_of_forall
    exact fun g => mem_biUnion.mpr ⟨i,mem_univ _,by simp⟩

lemma start (u : Fin n → Fin m → ℝ) (hu : ∀ i j, 0 ≤ u i j) (hn : 1 ≤ n) :
    (choices u).Nonempty := by
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨x,hx⟩ := partition_init hn m
  obtain ⟨y,hy,_,_,cert⟩ := epmms_minimum_squares_divider _ (hu i) x hx ∅ 0 (by
    intro j _
    exact sum_nonneg fun _ _ => hu i _)
  refine ⟨univ.image y,chosen.mpr ⟨⟨y,hy,rfl⟩,?_⟩⟩
  intro b hb
  obtain ⟨a,_,rfl⟩ := mem_image.mp hb
  exact ⟨i,voter.mpr ⟨y,hy,a,rfl,fun j => cert _ (by simp) _ (by simp)⟩⟩
end E3130

theorem epmms_candidate_redivide {m n : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i j, 0 ≤ u i j) (P : Finset (Goods m)) (hp : P ∈ choices u)
    (S : Finset (Goods m)) (sr : S ⊆ regular m) (i : Fin n) (ni : i ∉ nb (voters u) S)
    (L : Finset (Goods m)) (lp : L ⊆ P) (sl : S ⊆ L) (t : ℝ)
    (lo : ∀ b ∈ L, b ∉ S → worth (u i) b ≤ t)
    (hi : ∀ b ∈ P, b ∉ L → t ≤ worth (u i) b) :
    ∃ Q ∈ choices u, L ⊆ Q ∧ ∀ b ∈ Q, b ∉ L → i ∈ voters u b := by
  classical
  obtain ⟨⟨x,hx,rfl⟩,a⟩ := chosen.mp hp
  let F := univ.filter fun j => x j ∈ L
  have eq (j) : j ∈ F ↔ x j ∈ L := by simp [F]
  obtain ⟨y,hy,fy,ty,sat⟩ := epmms_minimum_squares_divider _ (hu i) x hx F t
    (fun j jf => hi _ (mem_image_of_mem x (mem_univ j)) (mt (eq j).mpr jf))
  have keep : L ⊆ univ.image y := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (lp hb)
    exact mem_image.mpr ⟨j,hj,fy _ ((eq j).mpr hb)⟩
  have new (b) (hb : b ∈ univ.image y) (bn : b ∉ L) : i ∈ voters u b := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    have kf : k ∉ F := by
      intro h
      exact bn (by rw [fy _ h];exact (eq k).mp h)
    apply voter.mpr
    apply epmms_rejected_pairs_extend u i (hu i) y hy k
    intro j bad
    have jf : j ∈ F := by by_contra jn; exact bad (sat _ kf _ jn)
    have jl : y j ∈ L := by rw [fy j jf];exact (eq j).mp jf
    have js : y j ∈ S := by
      by_contra ns
      have ne : k ≠ j := by rintro rfl; contradiction
      exact bad (epmms_ok_of_value _ _ _ ((lo _ jl ns).trans (ty _ kf)) (hy.1 _ _ ne))
    exact ⟨reg.mp (sr js),fun h => ni (incl js (voter.mpr h))⟩
  refine ⟨_,chosen.mpr ⟨⟨y,hy,rfl⟩,?_⟩,keep,new⟩
  intro b hb
  by_cases bl : b ∈ L
  · exact a _ (lp bl)
  exact ⟨i,new _ hb bl⟩
