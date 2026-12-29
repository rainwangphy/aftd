import AFTD.Prelude

/-!
# balanced_large_core_spare_obstruction

Topic: fair_division   Node: ae2fcaf89685

Provenance: helper lemma. IN-3290, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7 and Appendix B. See the campaign note proposals.md and experiment 89771. Obstacle to extending balanced_triangle_proposals by keeping every proposal on unused points eligible. Experiments 89877, 89878 and 89884.

Take k ≥ 3, n ≥ 3k−3 and m = (k+1)n with 2k−1 marked points. Give all observers the same scores on k-sets, two on all marked, one on all unmarked, zero otherwise. Consider n disjoint k-sets. At each set suppose fewer than k−1 unused points extend it so that every k-subset of the extension strictly beats some fixed observer’s own set. Then every assigned set avoids all marks and there is a set of k+1 unused points all of whose k-subsets strictly beat every assigned set.
-/

open Finset
set_option maxHeartbeats 1600000
namespace Marks3290
variable {n m : ℕ}

noncomputable def score (M Y : Finset (Fin m)) : ℝ := by
  classical
  exact if Y ⊆ M then 2 else if Disjoint Y M then 1 else 0

def unused (C : Fin n → Finset (Fin m)) := (univ.biUnion C)ᶜ

noncomputable def bad (k : ℕ) (M : Finset (Fin m)) (C : Fin n → Finset (Fin m)) (j : Fin n) := by
  classical
  exact (unused C).filter fun x => ∃ i, ∀ Y ⊆ insert x (C j), Y.card = k →
    score M (C i) < score M Y

variable {C : Fin n → Finset (Fin m)} {M : Finset (Fin m)} {k : ℕ}
lemma plain (S : Finset (Fin m)) (pos : 0 < S.card) (h : Disjoint S M) :
    score M S = 1 := by
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have off : ¬S ⊆ M := fun s => disjoint_left.mp h hx (s hx)
  simp [score,off,h]

lemma outside (C : Fin n → Finset (Fin m)) (x : Fin m) :
    x ∈ unused C ↔ ∀ i, x ∉ C i := by simp [unused]

lemma pure (hk : 3 ≤ k) (hn : 3*k-3 ≤ n) (hm : m = (k+1)*n)
    (count : M.card = 2*k-1)
    (cards : ∀ i, (C i).card = k) (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (few : ∀ j, (bad k M C j).card < k-1) : ∀ i, Disjoint (C i) M := by
  classical
  have num : (unused C).card = n := by
    unfold unused
    rw [card_compl,card_biUnion (fun i _ j _ ne => sep i j ne),Fintype.card_fin]
    simp only [cards,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [hm,add_mul,one_mul,mul_comm k n]; omega
  have pos (i) : 0 < (C i).card := by rw [cards]; omega
  obtain ⟨j,hj⟩ : ∃ j, Disjoint (C j) M := by
    by_contra! h
    have hits (i) : ∃ x, x ∈ C i ∧ x ∈ M := by
      by_contra! no
      exact h i (disjoint_left.mpr no)
    choose f hf using hits
    have inj : Function.Injective f := by
      intro i j eq
      by_contra ne
      exact disjoint_left.mp (sep i j ne) (hf i).1 (eq.symm ▸ (hf j).1)
    have sub : univ.image f ⊆ M := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (hf i).2
    have le := card_le_card sub
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at le
    omega
  have vac (i) : Disjoint (C i) M ∨ C i ⊆ M := by
    by_cases h : Disjoint (C i) M
    · exact .inl h
    right; by_contra mixed
    obtain ⟨x,hx,xm⟩ : ∃ x, x ∈ C i ∧ x ∈ M := by
      by_contra! no
      exact h (disjoint_left.mpr no)
    have xu : x ∉ unused C := fun e => (outside C x).mp e i hx
    have a : (M \ unused C).Nonempty := ⟨x,mem_sdiff.mpr ⟨xm,xu⟩⟩
    have sub : unused C \ M ⊆ bad k M C j := by
      intro y hy
      obtain ⟨yu,ym⟩ := mem_sdiff.mp hy
      have dis : Disjoint (insert y (C j)) M := disjoint_insert_left.mpr ⟨ym,hj⟩
      apply mem_filter.mpr
      refine ⟨yu,i,fun Y ys sz => ?_⟩
      rw [plain Y (by omega) (dis.mono_left ys)]
      simp [score,mixed,h]
    have b := (card_le_card sub).trans_lt (few j)
    have c := card_sdiff_add_card (unused C) M
    have d := card_sdiff_add_card M (unused C)
    rw [union_comm] at d
    have := card_pos.mpr a
    omega
  intro i
  rcases vac i with off | full
  · exact off
  exfalso
  have sub : M \ C i ⊆ bad k M C i := by
    intro x hx
    obtain ⟨xm,xi⟩ := mem_sdiff.mp hx
    have xu : x ∈ unused C := by
      apply (outside C x).mpr
      intro l xl
      have il : i ≠ l := fun e => xi (e.symm ▸ xl)
      have fl := (vac l).resolve_left (fun h => disjoint_left.mp h xl xm)
      have le := card_le_card (union_subset full fl)
      rw [card_union_of_disjoint (sep i l il),cards,cards] at le
      omega
    apply mem_filter.mpr
    refine ⟨xu,j,fun Y ys sz => ?_⟩
    have ym := ys.trans (insert_subset xm full)
    rw [plain _ (pos j) hj]
    simp [score,ym]
  have le := (card_le_card sub).trans_lt (few i)
  rw [card_sdiff_of_subset full,count,cards] at le
  omega
end Marks3290

open Marks3290

theorem balanced_large_core_spare_obstruction {n m k : ℕ}
    (hk : 3 ≤ k) (hn : 3*k-3 ≤ n) (hm : m = (k+1)*n)
    (M : Finset (Fin m)) (count : M.card = 2*k-1)
    (C : Fin n → Finset (Fin m)) (cards : ∀ i, (C i).card = k)
    (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (few : ∀ j, (Marks3290.bad k M C j).card < k-1) :
    (∀ i, Disjoint (C i) M) ∧
    ∃ R ⊆ unused C, R.card = k+1 ∧ ∀ i, ∀ Y ⊆ R, Y.card = k →
      score M (C i) < score M Y := by
  have off := Marks3290.pure hk hn hm count cards sep few
  obtain ⟨R,sr,sz⟩ := exists_subset_card_eq (show k+1 ≤ M.card by omega)
  refine ⟨off,R,?_,sz,fun i Y ys _ => ?_⟩
  · intro x hx
    exact (outside C x).mpr (fun i hi => disjoint_left.mp (off i) hi (sr hx))
  · rw [plain _ (by rw [cards]; omega) (off i)]
    simp [score,ys.trans sr]
