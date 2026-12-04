import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.GameTheoryEconomics.Deficit

/-!
# uniform_transversal_weight_jump_counterexample

Topic: combinatorics   Node: abbdcf62d254

Provenance: helper lemma. Finite counterexample to a stronger induction step toward arXiv:2612.00371, Conjecture 8.2.

There are explicit two-uniform families A contained in B, where B adds one list, the transversal number rises from 2 to 3, the number of lists rises from 4 to 5, and the minimal-transversal weight falls from 5/8 to 9/16. Thus equal deficit does not force weight monotonicity.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private def jumpA : Finset (Finset (Fin 6)) := {{1,3},{0,2},{0,5},{2,3}}
private def jumpB : Finset (Finset (Fin 6)) := insert {1,4} jumpA
private def jumpHits (F : Finset (Finset (Fin 6))) (T : Finset (Fin 6)) : Prop :=
  ∀ E ∈ F, (T ∩ E).Nonempty
private instance (F : Finset (Finset (Fin 6))) (T : Finset (Fin 6)) : Decidable (jumpHits F T) :=
  inferInstanceAs (Decidable (∀ E ∈ F, (T ∩ E).Nonempty))
private def jumpMinima (F : Finset (Finset (Fin 6))) : Finset (Finset (Fin 6)) :=
  Finset.univ.filter (fun T => jumpHits F T ∧ ∀ U ⊂ T, ¬ jumpHits F U)

private theorem jump_minima_A : jumpMinima jumpA = {{0,3},{0,1,2},{1,2,5},{2,3,5}} := by
  decide
private theorem jump_minima_B : jumpMinima jumpB = {{0,1,2},{0,1,3},{0,3,4},{1,2,5},{2,3,4,5}} := by
  decide

private theorem jump_lower_A : ∀ T : Finset (Fin 6), jumpHits jumpA T → 2≤T.card := by decide
private theorem jump_lower_B : ∀ T : Finset (Fin 6), jumpHits jumpB T → 3≤T.card := by decide

private theorem jump_tau_A : finset_transversal_number jumpA=2 := by
  unfold finset_transversal_number
  let S : Set ℕ := {k | ∃ T : Finset (Fin 6), jumpHits jumpA T ∧ T.card=k}
  change sInf S = 2
  have hmem : 2∈S := ⟨{0,3},by decide,by decide⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hh := Nat.sInf_mem ⟨2,hmem⟩
  obtain ⟨T,hits,hcard⟩ := hh
  rw [←hcard]
  exact jump_lower_A T hits

private theorem jump_tau_B : finset_transversal_number jumpB=3 := by
  unfold finset_transversal_number
  let S : Set ℕ := {k | ∃ T : Finset (Fin 6), jumpHits jumpB T ∧ T.card=k}
  change sInf S = 3
  have hmem : 3∈S := ⟨{0,1,2},by decide,by decide⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hh := Nat.sInf_mem ⟨3,hmem⟩
  obtain ⟨T,hits,hcard⟩ := hh
  rw [←hcard]
  exact jump_lower_B T hits

private theorem jump_weight_eq (F : Finset (Finset (Fin 6))) :
    uniform_minimal_transversal_weight 2 F = ∑ T ∈ jumpMinima F, (1/(2:ℝ))^T.card := by
  unfold uniform_minimal_transversal_weight
  congr 1

/-- Adding a uniform list can lower transversal weight even if it raises the
transversal number, keeping the indexed deficit unchanged. -/
private theorem jump_checked :
    (∀ E ∈ jumpA, E.card=2) ∧ (∀ E ∈ jumpB, E.card=2) ∧
    jumpA.card=4 ∧ jumpB.card=5 ∧
    finset_transversal_number jumpA=2 ∧ finset_transversal_number jumpB=3 ∧
    uniform_minimal_transversal_weight 2 jumpA=(5:ℝ)/8 ∧
    uniform_minimal_transversal_weight 2 jumpB=(9:ℝ)/16 := by
  refine ⟨by decide,by decide,by decide,by decide,jump_tau_A,jump_tau_B,?_,?_⟩
  · rw [jump_weight_eq,jump_minima_A]
    have h0 : ({0,3}:Finset (Fin 6)) ∉ ({{0,1,2},{1,2,5},{2,3,5}} : Finset (Finset (Fin 6))) := by decide
    have h1 : ({0,1,2}:Finset (Fin 6)) ∉ ({{1,2,5},{2,3,5}} : Finset (Finset (Fin 6))) := by decide
    have h2 : ({1,2,5}:Finset (Fin 6)) ∉ ({{2,3,5}} : Finset (Finset (Fin 6))) := by decide
    rw [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_singleton]
    have c0 : ({0,3}:Finset (Fin 6)).card=2 := by decide
    have c1 : ({0,1,2}:Finset (Fin 6)).card=3 := by decide
    have c2 : ({1,2,5}:Finset (Fin 6)).card=3 := by decide
    have c3 : ({2,3,5}:Finset (Fin 6)).card=3 := by decide
    rw [c0,c1,c2,c3]
    norm_num
  · rw [jump_weight_eq,jump_minima_B]
    have h0 : ({0,1,2}:Finset (Fin 6)) ∉ ({{0,1,3},{0,3,4},{1,2,5},{2,3,4,5}} : Finset (Finset (Fin 6))) := by decide
    have h1 : ({0,1,3}:Finset (Fin 6)) ∉ ({{0,3,4},{1,2,5},{2,3,4,5}} : Finset (Finset (Fin 6))) := by decide
    have h2 : ({0,3,4}:Finset (Fin 6)) ∉ ({{1,2,5},{2,3,4,5}} : Finset (Finset (Fin 6))) := by decide
    have h3 : ({1,2,5}:Finset (Fin 6)) ∉ ({{2,3,4,5}} : Finset (Finset (Fin 6))) := by decide
    rw [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_insert h3,Finset.sum_singleton]
    have c0 : ({0,1,2}:Finset (Fin 6)).card=3 := by decide
    have c1 : ({0,1,3}:Finset (Fin 6)).card=3 := by decide
    have c2 : ({0,3,4}:Finset (Fin 6)).card=3 := by decide
    have c3 : ({1,2,5}:Finset (Fin 6)).card=3 := by decide
    have c4 : ({2,3,4,5}:Finset (Fin 6)).card=4 := by decide
    rw [c0,c1,c2,c3,c4]
    norm_num

theorem uniform_transversal_weight_jump_counterexample :
    let A : Finset (Finset (Fin 6)) := {{1,3},{0,2},{0,5},{2,3}}
    let B : Finset (Finset (Fin 6)) := insert {1,4} A
    (∀ E ∈ A, E.card=2) ∧ (∀ E ∈ B, E.card=2) ∧
    A.card=4 ∧ B.card=5 ∧
    finset_transversal_number A=2 ∧ finset_transversal_number B=3 ∧
    uniform_minimal_transversal_weight 2 A=(5:ℝ)/8 ∧
    uniform_minimal_transversal_weight 2 B=(9:ℝ)/16 := by
  exact jump_checked
