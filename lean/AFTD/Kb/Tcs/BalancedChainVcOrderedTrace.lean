import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainHomogeneous
import AFTD.Kb.Tcs.BalancedChainVcRuns
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_vc_ordered_trace

Topic: combinatorics   Node: df33d2272448

Provenance: helper lemma. OP-4444, bounded VC dimension route toward balanced_chain_quadratic. See the campaign blueprint and the interval construction in Theorem 12 of https://doi.org/10.4230/LIPIcs.CCC.2026.22.

From a sufficiently large universe with a set family of VC dimension at most r, choose b distinct ordered labels on which every member has at most r+1 runs.
-/

theorem balanced_chain_vc_ordered_trace (r b : ℕ) :
    ∃ M : ℕ, ∀ n ≥ M, ∀ F : Finset (Finset (Fin n)), F.vcDim ≤ r →
    ∃ f : ℕ → Fin n, Set.InjOn f ↑(Finset.range b) ∧ ∀ S ∈ F,
      ∃ W : Finset (ℕ × ℕ), W.card ≤ r+1 ∧
        ∀ i, i ∈ (Finset.range b).filter (fun j => f j ∈ S) ↔ ∃ p ∈ W, p.1 ≤ i ∧ i < p.2 := by
  classical
  obtain ⟨N,hN⟩ := balanced_chain_homogeneous (r+1) b (Fin (r+1) → Bool)
  refine ⟨N+1,?_⟩
  intro n hn F hr
  have missing (g : Fin (r+1) → Fin n) :
      ∃ w : Fin (r+1) → Bool, StrictMono g →
        ∀ S ∈ F, ¬ ∀ i, (g i ∈ S ↔ w i = true) := by
    by_contra! full
    let A := Finset.univ.image g
    have mono := (full (fun _ => true)).1
    have card : A.card = r+1 := by
      simp only [A,Finset.card_image_of_injective _ mono.injective,
        Finset.card_univ,Fintype.card_fin]
    have sh : F.Shatters A := by
      intro T sub
      obtain ⟨_,S,hs,h⟩ := full (fun i => decide (g i ∈ T))
      refine ⟨S,hs,?_⟩
      ext a
      constructor
      · intro ha
        obtain ⟨m,s⟩ := Finset.mem_inter.mp ha
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
        exact of_decide_eq_true ((h i).mp s)
      · intro ha
        have m := sub ha
        refine Finset.mem_inter.mpr ⟨m,?_⟩
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
        exact (h i).mpr (decide_eq_true ha)
    have := sh.card_le_vcDim.trans hr
    omega
  choose c hc using missing
  obtain ⟨V,_,vb,w,flat⟩ := hN (Finset.univ : Finset (Fin n)) (by simp; omega) c
  let f := fun i : ℕ => if hi : i < b then V.orderEmbOfCardLe vb ⟨i,hi⟩ else (⟨0,by omega⟩ : Fin n)
  have mono : StrictMonoOn f ↑(Finset.range b) := by
    intro i hi j hj lt
    have vi := Finset.mem_range.mp hi
    have vj := Finset.mem_range.mp hj
    simp only [f,dif_pos vi,dif_pos vj]
    exact (V.orderEmbOfCardLe vb).strictMono (show (⟨i,vi⟩ : Fin b) < ⟨j,vj⟩ from lt)
  refine ⟨f,mono.injOn,?_⟩
  intro S hs
  apply balanced_chain_vc_runs _ (Finset.filter_subset _ _) w
  rintro ⟨g,hg,ok⟩
  have gb (i) : g i ∈ Finset.range b := Finset.mem_range.mpr (ok i).1
  have sm : StrictMono (f ∘ g) := fun i j e => mono (gb i) (gb j) (hg e)
  have mem (i) : (f ∘ g) i ∈ V := by
    simp only [Function.comp_apply,f,dif_pos (ok i).1]
    exact V.orderEmbOfCardLe_mem vb _
  apply hc (f ∘ g) sm S hs
  rw [flat _ sm mem]
  intro i
  simpa only [Finset.mem_filter,gb i,true_and,Function.comp_apply] using (ok i).2
