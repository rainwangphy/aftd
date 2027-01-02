import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_private_gap_maximal

Topic: combinatorics   Node: cd4f8948fac3

Provenance: helper lemma. IN-3974, OP-4544. Experiment 102301, see state/campaigns/ulam_three_anticode/trace-weights.md and private.md. Tests the applicability of the private matching as a sampler over all triples.

It is false that every inclusion-maximal triple-sharing family has two words agreeing in order on three labels and such that for each other label the numbers of those three before it differ by exactly two between the words. This necessary condition for a pair from the private matching fails on five labels.
-/

namespace UGapPair
open Finset UBound

private def idx : Fin 7 → Fin 5 → Fin 5 :=
  ![![0,1,2,3,4],![0,4,1,3,2],![0,2,3,4,1],![4,0,1,3,2],
    ![2,4,0,1,3],![2,3,0,4,1],![2,3,4,1,0]]

private lemma bij (i : Fin 7) : Function.Bijective (idx i) := by
  have u : ∀ i, ∀ a b, idx i a = idx i b → a=b := by decide +kernel
  exact Finite.injective_iff_bijective.mp fun a b => u i a b

private noncomputable def row (i : Fin 7) : Word 5 := (Equiv.ofBijective (idx i) (bij i)).symm

private def test (f g : Fin 5 → Fin 5) (x y : Fin 5) : Prop :=
  ∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → (f a < f b ↔ g a < g b)

private instance dect (f g x y) : Decidable (test f g x y) := by unfold test; infer_instance

private lemma read_test (a b : Word 5) (x y : Fin 5) :
    Same a b (univ \ {x,y}) ↔ test a.symm b.symm x y := by
  simp only [Same,pos,mem_sdiff, mem_univ, mem_insert,mem_singleton,true_and,not_or,
    test, Fin.lt_def]
  grind

private lemma agree (a b : Word 5) : 3 ≤ ulam_lcs 5 a b ↔
    ∃ x y, x ≠ y ∧ test a.symm b.symm x y := by
  constructor
  · intro h
    obtain ⟨U,_,e,s⟩ := deletion a b univ
    rw [dist_univ] at e
    have l : U.card ≤ 2 := by omega
    obtain ⟨V,t,_,k⟩ := Finset.exists_subsuperset_card_eq (subset_univ U) l
      (by simp)
    obtain ⟨x,y,xy,rfl⟩ := Finset.card_eq_two.mp k
    exact ⟨x,y,xy,(read_test _ _ _ _).mp (s.mono (sdiff_subset_sdiff (Subset.rfl) t))⟩
  · rintro ⟨x,y,xy,t⟩
    have v := dist_le ((read_test a b x y).mpr t)
    rw [dist_univ,card_pair xy] at v
    omega

private noncomputable def fam : Fam 5 := univ.image row
private lemma anti : Anti fam 2 := by
  have t : ∀ i j, ∃ x y, x ≠ y ∧ test (idx i) (idx j) x y := by decide +kernel
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  exact (agree _ _).mpr (t i j)

private def extendsRow (p : Fin 5 → Fin 5) : Prop :=
  (∀ i, ∃ x y, x ≠ y ∧ test p (idx i) x y) → ∃ i, ∀ u, p u = idx i u
private instance dece (p) : Decidable (extendsRow p) := by unfold extendsRow; infer_instance

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 4000 in
private lemma table (a : Fin 5) : ∀ b c d e : Fin 5, a ≠ b → a ≠ c → a ≠ d → a ≠ e →
    b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
    extendsRow ![a,b,c,d,e] := by
  fin_cases a <;> decide +kernel

private lemma maximal (H : Fam 5) (s : fam ⊆ H) (ok : Anti H 2) : H ⊆ fam := by
  intro w hw
  have t (a b : Fin 5) (h : a ≠ b) : w.symm a ≠ w.symm b := fun e => h (w.symm.injective e)
  have eq : extendsRow w.symm := by
    have g := table (w.symm 0) (w.symm 1) (w.symm 2) (w.symm 3) (w.symm 4)
      (t _ _ (by decide)) (t _ _ (by decide)) (t _ _ (by decide)) (t _ _ (by decide))
      (t _ _ (by decide)) (t _ _ (by decide)) (t _ _ (by decide)) (t _ _ (by decide))
      (t _ _ (by decide)) (t _ _ (by decide))
    have r : ![w.symm 0,w.symm 1,w.symm 2,w.symm 3,w.symm 4] = (w.symm : Fin 5 → Fin 5) := by
      funext i
      fin_cases i <;> rfl
    rwa [r] at g
  obtain ⟨i,hi⟩ := eq fun i => (agree w (row i)).mp
    (ok w hw _ (s (mem_image_of_mem row (mem_univ i))))
  refine mem_image.mpr ⟨i,mem_univ _,?_⟩
  have e : w.symm = (row i).symm := Equiv.ext hi
  exact (congrArg Equiv.symm e).symm

def gap {n : ℕ} (w : Word n) (S : Pool n) (i : Fin n) :=
  (S.filter fun j => pos w j < pos w i).card

private def g (i : Fin 7) (x y : Fin 5) :=
  ((univ \ ({x,y} : Pool 5)).filter fun j => idx i j < idx i x).card

private lemma noPair : ∀ (i j : Fin 7) (x y : Fin 5), x ≠ y → test (idx i) (idx j) x y →
    Nat.dist (g i x y) (g j x y) = 2 → Nat.dist (g i y x) (g j y x) ≠ 2 := by
  decide +kernel

private lemma g_eq (i : Fin 7) (x y : Fin 5) : gap (row i) (univ \ {x,y}) x = g i x y := by
  unfold gap g
  congr 1
end UGapPair

open Finset UBound UGapPair

theorem not_ulam_private_gap_maximal :
    ¬ (∀ n : ℕ, 3 ≤ n → ∀ F : Fam n, Anti F (n-3) →
      (∀ H : Fam n, F ⊆ H → Anti H (n-3) → H ⊆ F) →
      ∃ a ∈ F, ∃ b ∈ F, ∃ S : Pool n, S.card = 3 ∧ Same a b S ∧
        ∀ i ∉ S, Nat.dist (gap a S i) (gap b S i) = 2) := by
  intro h
  obtain ⟨a,ha,b,hb,S,c,s,k⟩ := h 5 (by decide) fam anti maximal
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  have e : (univ \ S).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,c]
  obtain ⟨x,y,xy,t⟩ := card_eq_two.mp e
  have r : S = univ \ {x,y} := by rw [← t]; ext; simp
  rw [r] at s k
  have kx := k x (by simp)
  have ky := k y (by simp)
  rw [g_eq,g_eq] at kx
  rw [pair_comm x y,g_eq,g_eq] at ky
  exact noPair i j x y xy ((read_test _ _ _ _).mp s) kx ky
