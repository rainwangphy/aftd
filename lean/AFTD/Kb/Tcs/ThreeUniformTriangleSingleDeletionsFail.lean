import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber

/-!
# three_uniform_triangle_single_deletions_fail

Topic: combinatorics   Node: 2dc1093e122d

Provenance: helper lemma. Explicit counterexample to single-list deficit induction toward arXiv:2612.00371, Conjecture 8.2.

For three explicit three-element lists on six colors, the transversal number is two and the weight is 19/27. Removing any one of the three lists gives a two-list family with transversal number one and weight 7/9, strictly larger; hence every single deletion preserves deficit one but violates weight monotonicity.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
private def triFam0 : Finset (Finset (Fin 6)) := {{0,1,4},{3,4,5},{0,2,5}}
private def triFam1 : Finset (Finset (Fin 6)) := {{3,4,5},{0,2,5}}
private def triFam2 : Finset (Finset (Fin 6)) := {{0,1,4},{0,2,5}}
private def triFam3 : Finset (Finset (Fin 6)) := {{0,1,4},{3,4,5}}
private def triHits (F : Finset (Finset (Fin 6))) (T : Finset (Fin 6)) : Prop :=
  ∀ E ∈ F, (T ∩ E).Nonempty
private instance (F : Finset (Finset (Fin 6))) (T : Finset (Fin 6)) : Decidable (triHits F T) :=
  inferInstanceAs (Decidable (∀ E ∈ F, (T ∩ E).Nonempty))
private def triMin (F : Finset (Finset (Fin 6))) : Finset (Finset (Fin 6)) :=
  Finset.univ.filter (fun T => triHits F T ∧ ∀ U ⊂ T, ¬triHits F U)
private theorem tri_weight_eq (F : Finset (Finset (Fin 6))) :
    uniform_minimal_transversal_weight 3 F = ∑ T ∈ triMin F, (1/(3:ℝ))^T.card := by
  unfold uniform_minimal_transversal_weight
  congr 1
private theorem tri_min0 : triMin triFam0 = {{0,3},{0,4},{0,5},{1,5},{2,4},{4,5},{1,2,3}} := by decide
private theorem tri_lower0 : ∀ T : Finset (Fin 6), triHits triFam0 T → 2 ≤ T.card := by decide
private theorem tri_tau0 : finset_transversal_number triFam0 = 2 := by
  unfold finset_transversal_number
  let S : Set ℕ := {k | ∃ T : Finset (Fin 6), triHits triFam0 T ∧ T.card=k}
  change sInf S = 2
  have hmem : 2 ∈ S := ⟨{0,3}, by decide, by decide⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hh := Nat.sInf_mem ⟨2,hmem⟩
  obtain ⟨T,hits,hcard⟩ := hh
  rw [←hcard]
  exact tri_lower0 T hits
private theorem tri_weight0 : uniform_minimal_transversal_weight 3 triFam0 = (19:ℝ)/27 := by
  rw [tri_weight_eq,tri_min0]
  have h0 : ({0,3}:Finset (Fin 6)) ∉ ({{0,4},{0,5},{1,5},{2,4},{4,5},{1,2,3}} : Finset (Finset (Fin 6))) := by decide
  have h1 : ({0,4}:Finset (Fin 6)) ∉ ({{0,5},{1,5},{2,4},{4,5},{1,2,3}} : Finset (Finset (Fin 6))) := by decide
  have h2 : ({0,5}:Finset (Fin 6)) ∉ ({{1,5},{2,4},{4,5},{1,2,3}} : Finset (Finset (Fin 6))) := by decide
  have h3 : ({1,5}:Finset (Fin 6)) ∉ ({{2,4},{4,5},{1,2,3}} : Finset (Finset (Fin 6))) := by decide
  have h4 : ({2,4}:Finset (Fin 6)) ∉ ({{4,5},{1,2,3}} : Finset (Finset (Fin 6))) := by decide
  have h5 : ({4,5}:Finset (Fin 6)) ∉ ({{1,2,3}} : Finset (Finset (Fin 6))) := by decide
  rw [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_insert h3,Finset.sum_insert h4,Finset.sum_insert h5,Finset.sum_singleton]
  have c0 : ({0,3}:Finset (Fin 6)).card = 2 := by decide
  have c1 : ({0,4}:Finset (Fin 6)).card = 2 := by decide
  have c2 : ({0,5}:Finset (Fin 6)).card = 2 := by decide
  have c3 : ({1,5}:Finset (Fin 6)).card = 2 := by decide
  have c4 : ({2,4}:Finset (Fin 6)).card = 2 := by decide
  have c5 : ({4,5}:Finset (Fin 6)).card = 2 := by decide
  have c6 : ({1,2,3}:Finset (Fin 6)).card = 3 := by decide
  rw [c0,c1,c2,c3,c4,c5,c6]
  norm_num
private theorem tri_min1 : triMin triFam1 = {{5},{0,3},{0,4},{2,3},{2,4}} := by decide
private theorem tri_lower1 : ∀ T : Finset (Fin 6), triHits triFam1 T → 1 ≤ T.card := by decide
private theorem tri_tau1 : finset_transversal_number triFam1 = 1 := by
  unfold finset_transversal_number
  let S : Set ℕ := {k | ∃ T : Finset (Fin 6), triHits triFam1 T ∧ T.card=k}
  change sInf S = 1
  have hmem : 1 ∈ S := ⟨{5}, by decide, by decide⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hh := Nat.sInf_mem ⟨1,hmem⟩
  obtain ⟨T,hits,hcard⟩ := hh
  rw [←hcard]
  exact tri_lower1 T hits
private theorem tri_weight1 : uniform_minimal_transversal_weight 3 triFam1 = (7:ℝ)/9 := by
  rw [tri_weight_eq,tri_min1]
  have h0 : ({5}:Finset (Fin 6)) ∉ ({{0,3},{0,4},{2,3},{2,4}} : Finset (Finset (Fin 6))) := by decide
  have h1 : ({0,3}:Finset (Fin 6)) ∉ ({{0,4},{2,3},{2,4}} : Finset (Finset (Fin 6))) := by decide
  have h2 : ({0,4}:Finset (Fin 6)) ∉ ({{2,3},{2,4}} : Finset (Finset (Fin 6))) := by decide
  have h3 : ({2,3}:Finset (Fin 6)) ∉ ({{2,4}} : Finset (Finset (Fin 6))) := by decide
  rw [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_insert h3,Finset.sum_singleton]
  have c0 : ({5}:Finset (Fin 6)).card = 1 := by decide
  have c1 : ({0,3}:Finset (Fin 6)).card = 2 := by decide
  have c2 : ({0,4}:Finset (Fin 6)).card = 2 := by decide
  have c3 : ({2,3}:Finset (Fin 6)).card = 2 := by decide
  have c4 : ({2,4}:Finset (Fin 6)).card = 2 := by decide
  rw [c0,c1,c2,c3,c4]
  norm_num
private theorem tri_min2 : triMin triFam2 = {{0},{1,2},{1,5},{2,4},{4,5}} := by decide
private theorem tri_lower2 : ∀ T : Finset (Fin 6), triHits triFam2 T → 1 ≤ T.card := by decide
private theorem tri_tau2 : finset_transversal_number triFam2 = 1 := by
  unfold finset_transversal_number
  let S : Set ℕ := {k | ∃ T : Finset (Fin 6), triHits triFam2 T ∧ T.card=k}
  change sInf S = 1
  have hmem : 1 ∈ S := ⟨{0}, by decide, by decide⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hh := Nat.sInf_mem ⟨1,hmem⟩
  obtain ⟨T,hits,hcard⟩ := hh
  rw [←hcard]
  exact tri_lower2 T hits
private theorem tri_weight2 : uniform_minimal_transversal_weight 3 triFam2 = (7:ℝ)/9 := by
  rw [tri_weight_eq,tri_min2]
  have h0 : ({0}:Finset (Fin 6)) ∉ ({{1,2},{1,5},{2,4},{4,5}} : Finset (Finset (Fin 6))) := by decide
  have h1 : ({1,2}:Finset (Fin 6)) ∉ ({{1,5},{2,4},{4,5}} : Finset (Finset (Fin 6))) := by decide
  have h2 : ({1,5}:Finset (Fin 6)) ∉ ({{2,4},{4,5}} : Finset (Finset (Fin 6))) := by decide
  have h3 : ({2,4}:Finset (Fin 6)) ∉ ({{4,5}} : Finset (Finset (Fin 6))) := by decide
  rw [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_insert h3,Finset.sum_singleton]
  have c0 : ({0}:Finset (Fin 6)).card = 1 := by decide
  have c1 : ({1,2}:Finset (Fin 6)).card = 2 := by decide
  have c2 : ({1,5}:Finset (Fin 6)).card = 2 := by decide
  have c3 : ({2,4}:Finset (Fin 6)).card = 2 := by decide
  have c4 : ({4,5}:Finset (Fin 6)).card = 2 := by decide
  rw [c0,c1,c2,c3,c4]
  norm_num
private theorem tri_min3 : triMin triFam3 = {{4},{0,3},{0,5},{1,3},{1,5}} := by decide
private theorem tri_lower3 : ∀ T : Finset (Fin 6), triHits triFam3 T → 1 ≤ T.card := by decide
private theorem tri_tau3 : finset_transversal_number triFam3 = 1 := by
  unfold finset_transversal_number
  let S : Set ℕ := {k | ∃ T : Finset (Fin 6), triHits triFam3 T ∧ T.card=k}
  change sInf S = 1
  have hmem : 1 ∈ S := ⟨{4}, by decide, by decide⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hh := Nat.sInf_mem ⟨1,hmem⟩
  obtain ⟨T,hits,hcard⟩ := hh
  rw [←hcard]
  exact tri_lower3 T hits
private theorem tri_weight3 : uniform_minimal_transversal_weight 3 triFam3 = (7:ℝ)/9 := by
  rw [tri_weight_eq,tri_min3]
  have h0 : ({4}:Finset (Fin 6)) ∉ ({{0,3},{0,5},{1,3},{1,5}} : Finset (Finset (Fin 6))) := by decide
  have h1 : ({0,3}:Finset (Fin 6)) ∉ ({{0,5},{1,3},{1,5}} : Finset (Finset (Fin 6))) := by decide
  have h2 : ({0,5}:Finset (Fin 6)) ∉ ({{1,3},{1,5}} : Finset (Finset (Fin 6))) := by decide
  have h3 : ({1,3}:Finset (Fin 6)) ∉ ({{1,5}} : Finset (Finset (Fin 6))) := by decide
  rw [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_insert h3,Finset.sum_singleton]
  have c0 : ({4}:Finset (Fin 6)).card = 1 := by decide
  have c1 : ({0,3}:Finset (Fin 6)).card = 2 := by decide
  have c2 : ({0,5}:Finset (Fin 6)).card = 2 := by decide
  have c3 : ({1,3}:Finset (Fin 6)).card = 2 := by decide
  have c4 : ({1,5}:Finset (Fin 6)).card = 2 := by decide
  rw [c0,c1,c2,c3,c4]
  norm_num
private theorem tri_checked :
    (∀ E ∈ triFam0, E.card=3) ∧ triFam0.card=3 ∧
    finset_transversal_number triFam0=2 ∧ uniform_minimal_transversal_weight 3 triFam0=(19:ℝ)/27 ∧
    ∀ E ∈ triFam0, finset_transversal_number (triFam0.erase E)=1 ∧
      uniform_minimal_transversal_weight 3 (triFam0.erase E)=(7:ℝ)/9 := by
  refine ⟨by decide,by decide,tri_tau0,tri_weight0,?_⟩
  intro E hE
  have hm : E={0,1,4} ∨ E={3,4,5} ∨ E={0,2,5} := by
    simpa [triFam0,Finset.mem_insert,Finset.mem_singleton] using hE
  rcases hm with rfl | rfl | rfl
  · have he : triFam0.erase {0,1,4} = triFam1 := by decide
    rw [he]; exact ⟨tri_tau1,tri_weight1⟩
  · have he : triFam0.erase {3,4,5} = triFam2 := by decide
    rw [he]; exact ⟨tri_tau2,tri_weight2⟩
  · have he : triFam0.erase {0,2,5} = triFam3 := by decide
    rw [he]; exact ⟨tri_tau3,tri_weight3⟩

theorem three_uniform_triangle_single_deletions_fail :
    let F : Finset (Finset (Fin 6)) := {{0,1,4},{3,4,5},{0,2,5}}
    (∀ E ∈ F, E.card=3) ∧ F.card=3 ∧
    finset_transversal_number F=2 ∧ uniform_minimal_transversal_weight 3 F=(19:ℝ)/27 ∧
    ∀ E ∈ F, (F.erase E).card=2 ∧ finset_transversal_number (F.erase E)=1 ∧
      uniform_minimal_transversal_weight 3 (F.erase E)=(7:ℝ)/9 ∧
      uniform_minimal_transversal_weight 3 F < uniform_minimal_transversal_weight 3 (F.erase E) := by
  change (∀ E ∈ triFam0, E.card=3) ∧ triFam0.card=3 ∧
    finset_transversal_number triFam0=2 ∧ uniform_minimal_transversal_weight 3 triFam0=(19:ℝ)/27 ∧
    ∀ E ∈ triFam0, (triFam0.erase E).card=2 ∧ finset_transversal_number (triFam0.erase E)=1 ∧
      uniform_minimal_transversal_weight 3 (triFam0.erase E)=(7:ℝ)/9 ∧
      uniform_minimal_transversal_weight 3 triFam0 < uniform_minimal_transversal_weight 3 (triFam0.erase E)
  obtain ⟨hu,hcard,ht,hw,hd⟩ := tri_checked
  refine ⟨hu,hcard,ht,hw,?_⟩
  intro E hE
  obtain ⟨hte,hwe⟩ := hd E hE
  refine ⟨?_,hte,hwe,?_⟩
  · simp [Finset.card_erase_of_mem hE,hcard]
  · rw [hw,hwe]; norm_num
