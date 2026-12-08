import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056TightPenultimateSquareCriterion
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs

/-!
# op1056_penultimate_systematic_square_obstruction

Topic: combinatorics   Node: 0ddd47153ab2

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Choose d distinct radius-one information words around the all-zero fibre and spell their two check coordinates identically to block that fibre.

Fix a nonnegative integer n and n+2 natural alphabet sizes, with the first n sizes at least two. Let B be the sum of their sizes minus one each. Suppose the penultimate size d is at most B and at most the final size q. If there is a map encoding every information word into these n+2 coordinates whose first n coordinates are the word itself, and encodings of distinct words always have Hamming distance greater than two, the graph square is not well-covered.
-/

open WCPSquare WCPSquareRows

theorem op1056_penultimate_systematic_square_obstruction (n : ℕ) (a : Fin (n+2) → ℕ)
    (lo : ∀ i, 2 ≤ info a i) (fail : check₁ a ≤ ∑ i,(info a i-1)) (last : check₁ a ≤ check₂ a)
    (F : Word (info a) → Word a) (decode : ∀ x,pre (F x)=x)
    (far : ∀ x y,x≠y → 2 < hammingDist (F x) (F y)) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  classical
  let b := info a
  let v (i : Fin (check₁ a)) : S b := (Fintype.equivFin (S b)).symm (i.castLE (by rw [s_card]; exact fail))
  have iv : Function.Injective v := by
    intro i j h
    have e := (Fintype.equivFin (S b)).symm.injective h
    exact Fin.ext (congrArg (fun t : Fin (Fintype.card (S b)) => t.val) e)
  let X (i : Fin (check₁ a)) := one b lo (v i)
  have ix : Function.Injective X := (one_inj b lo).comp iv
  let G (i : Fin (check₁ a)) := join a (X i) i (i.castLE last)
  let E := Finset.univ.image G
  apply op1056_blocked_square_information_fibre n a F decode far (root b lo) E
  · intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    have ij : i≠j := fun e => ne (congrArg G e)
    have last_ne : i.castLE last≠j.castLE last := fun h => ij (Fin.ext (congrArg (fun u : Fin (check₂ a) => u.val) h))
    have h := hammingDist_pos.mpr (ix.ne ij)
    change 2 < hammingDist (join a _ _ _) (join a _ _ _)
    rw [dist_join,if_neg ij,if_neg last_ne]; omega
  · intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    change pre (join a _ _ _)≠_; rw [pre_join]; intro e
    have h := one_dist b lo (v i)
    change hammingDist _ (X i)=1 at h; rw [e,hammingDist_self] at h; omega
  · intro y hy
    let i := y (Fin.last n).castSucc
    refine ⟨G i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    rw [WCPSquare.dist,hy,show pre (G i)=X i from pre_join ..,show hammingDist (root b lo) (X i)=1 from one_dist ..]
    have h : y (Fin.last n).castSucc=G i (Fin.last n).castSucc := by simp [G,join,i]
    rw [if_pos h]; split_ifs <;> omega
