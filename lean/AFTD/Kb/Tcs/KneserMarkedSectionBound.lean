import AFTD.Prelude
import AFTD.Kb.Tcs.KneserMarkedShadowBound
import AFTD.Kb.Tcs.KneserOverlapSectionCharge
import AFTD.Kb.Tcs.KneserOverlapShadowWeights

/-!
# kneser_marked_section_bound

Topic: combinatorics   Node: bb3ea6e46a25

Provenance: original. Related work: OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. One marked color against arbitrary cross-intersecting tail sections. Experiments 94703 and 94723.

Let U be a finite set of natural numbers of size m with distinguished w in U, and let k,r,s,t be natural numbers with r and s positive, s≤m, and m+r=2k+s. Let D consist of subsets A of U with |A|≤t or with w absent and |A|+t<m. For A in D let F(A) be a family of subsets P of Fin r satisfying |A|+|P|=k. Require F(A) and F(B) to be cross-intersecting for all A,B in D with |A∪B|+s≥m. Write v(j)=binomial(r−1,k−j) for j≤k and zero otherwise, and z(j)=binomial(r−1,k−j−1) for j<k and zero otherwise. The sum of |F(A)| over D is at most the sum of z(|A|) over D plus, for some natural a≤min(t+1,m−s−t), the sum for natural j<a of v(j) times the difference between binomial(m,j) and a second term. That second term is binomial(m−1,m−s−j) if m−s−j+t<m, and zero otherwise. The inequality is in the rationals. Subtractions in indices and bounds truncate at zero.
-/

open Finset in
theorem kneser_marked_section_bound (U : Finset ℕ) {k r s w t : ℕ} (hr : 0 < r)
    (size : U.card+r = 2*k+s) (hw : w ∈ U) (hs : 0 < s) (sm : s ≤ U.card)
    (F : Finset ℕ → Finset (Finset (Fin r))) :
    let D := U.powerset.filter fun A => A.card ≤ t ∨ (w ∉ A ∧ A.card+t < U.card)
    let m := U.card
    let v (j) := if j ≤ k then (r-1).choose (k-j) else 0
    let z (j) := if j < k then (r-1).choose (k-j-1) else 0
    (∀ A ∈ D, ∀ T ∈ F A, A.card+T.card = k) →
    (∀ A ∈ D, ∀ B ∈ D, m ≤ (A ∪ B).card+s →
      ∀ P ∈ F A, ∀ Q ∈ F B, ¬ Disjoint P Q) →
    ∃ a ≤ min (t+1) (m-s-t),
      ((∑ A ∈ D, (F A).card : ℕ) : ℚ) ≤ ((∑ A ∈ D, z A.card : ℕ) : ℚ) +
        ∑ j ∈ range a, (v j : ℚ) * ((m.choose j : ℚ) -
          (if m-s-j+t < m then ((m-1).choose (m-s-j) : ℚ) else 0)) := by
  intro D m v z hf hc
  have down (A) (h : A ∈ D) (B) (b : B ⊆ A) : B ∈ D := by
    obtain ⟨u,q⟩ := mem_filter.mp h
    have le := card_le_card b
    refine mem_filter.mpr ⟨mem_powerset.mpr (b.trans (mem_powerset.mp u)),?_⟩
    rcases q with e | ⟨n,e⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨fun p => n (b p),by omega⟩
  obtain ⟨X,x,Y,_,lo,full,cap,pay,bd⟩ :=
    kneser_overlap_section_charge U hr size D down F hf hc
  have sub (A) (h : A ∈ X) : A ⊆ U := mem_powerset.mp (mem_filter.mp (x h)).1
  have rej (A) (h : A ∈ X) : A.card ≤ t ∨ (w ∉ A ∧ A.card+t < U.card) :=
    (mem_filter.mp (x h)).2
  obtain ⟨a,ha,cut⟩ := kneser_marked_shadow_bound U hw hs X Y (fun j => (v j : ℚ))
    (fun _ => Nat.cast_nonneg _) sub rej lo full
    (fun A p B u d e q => pay A p B (mem_filter.mpr ⟨mem_powerset.mpr u,q⟩) d e)
  have eq := kneser_overlap_shadow_weights (M := m-s) (k := k) hr
    (by unfold m; omega) X Y
    (fun A p => by have := full A p A p; rw [union_idempotent] at this; unfold m; omega)
    (fun B q => by have := cap B q; unfold m; omega)
  have val := eq.trans_le cut
  have cast : ((∑ A ∈ D, (F A).card : ℕ) : ℚ) + ((∑ B ∈ Y, z B.card : ℕ) : ℚ) ≤
      ((∑ A ∈ D, z A.card : ℕ) : ℚ) + ((∑ A ∈ X, v A.card : ℕ) : ℚ) := by
    exact_mod_cast bd
  refine ⟨a,ha,?_⟩
  exact le_trans (b := ((∑ A ∈ D, z A.card : ℕ) : ℚ) +
      (((∑ A ∈ X, v A.card : ℕ) : ℚ) - ((∑ B ∈ Y, z B.card : ℕ) : ℚ)))
    (by linarith only [cast]) (add_le_add le_rfl val)
