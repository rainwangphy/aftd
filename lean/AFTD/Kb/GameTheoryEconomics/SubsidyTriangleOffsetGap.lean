import AFTD.Prelude

/-!
# subsidy_triangle_offset_gap

Topic: fair_division   Node: 8a4b09c7e773

Provenance: original. Related work: OP-4525, IN-3117. Experiments 85024 and 85033. Violation of descent for the sum of retained scores corrected by arbitrary offsets on matched pairs and the free set.

For natural number columns a,b,c,d indexed by Fin 4, let W(a,b,c,d,s) mean that a(i)+b(j)+c(k)+d(l) is at most s for all pairwise distinct i,j,k,l in Fin 4 and equals s for some such indices. Let X be the column constantly 1. There exist four families Y,B,U,V of columns, each indexed by Fin 3, such that Y(i),U(i),V(i) are bounded above componentwise by 3, and B(i) is componentwise at most Y(j) for every i different from j. For each i, writing U,V,B,Y for the corresponding columns at i, we have W(U,V,B,X,8), W(U,V,B,Y,7), W(U,V,X,Y,7), W(U,B,X,Y,8) and W(V,B,X,Y,8). For every distinct i,j we have W(U(i),V(i),B(j),X,7) and W(U(i),V(i),B(j),Y(j),9). Also for every real function h on Fin 3 there exists an i such that 8+7+h(i) < 7+9+h(j) for every j different from i.
-/

set_option maxRecDepth 5000
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 1500000

theorem subsidy_triangle_offset_gap :
    let W := fun (a b c d : Fin 4 → ℕ) (s : ℕ) =>
      (∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        a i + b j + c k + d l ≤ s) ∧
      ∃ i j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        a i + b j + c k + d l = s
    let X := fun _ : Fin 4 => (1 : ℕ)
    ∃ Y B U V : Fin 3 → Fin 4 → ℕ,
      (∀ i r, Y i r ≤ 3 ∧ U i r ≤ 3 ∧ V i r ≤ 3) ∧
      (∀ i j, i ≠ j → ∀ r, B i r ≤ Y j r) ∧
      (∀ i, W (U i) (V i) (B i) X 8 ∧ W (U i) (V i) (B i) (Y i) 7 ∧
        W (U i) (V i) X (Y i) 7 ∧ W (U i) (B i) X (Y i) 8 ∧
        W (V i) (B i) X (Y i) 8) ∧
      (∀ i j, i ≠ j → W (U i) (V i) (B j) X 7 ∧ W (U i) (V i) (B j) (Y j) 9) ∧
      ∀ h : Fin 3 → ℝ, ∃ i, ∀ j, i ≠ j → 8 + 7 + h i < 7 + 9 + h j := by
  refine ⟨![![0,3,3,0],![3,0,3,0],![3,3,0,0]],
    ![![1,0,0,0],![0,1,0,0],![0,0,1,0]],
    ![![0,3,0,0],![0,0,3,0],![3,0,0,0]],
    ![![0,0,3,0],![3,0,0,0],![0,3,0,0]], ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
    exact ⟨i, fun j _ => by linarith [hi j (Finset.mem_univ j)]⟩
