import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanAnalysisBoolCube
import AFTD.Kb.Tcs.Ks2BlockRawSignedSum
import AFTD.Kb.Tcs.Ks2HypergraphRawGap
import AFTD.Kb.Tcs.Ks2InstanceOuter
import AFTD.Kb.Tcs.Ks2InstanceVector
import AFTD.Kb.Tcs.Ks2PaddingDimensionBound
import AFTD.Kb.Tcs.Ks2PaperGapParameters
import AFTD.Kb.Tcs.Ks2PhaseWireCorrect
import AFTD.Kb.Tcs.Ks2RotationUniformLoss

/-!
# ks2_graph_untagged_promise

Topic: np_completeness   Node: 412e41adfbac

Provenance: helper lemma. arXiv:2611.27740, Theorem 3.1 and Lemmas 3.1–3.5. Semantic construction of the real repeated frame. The binary-cube orthogonality step uses the existing BooleanAnalysis.sum_chiS_mul_eq theorem.

For an arbitrary finite linear r-uniform hypergraph with even r at least four, construct its frame from padded vertex stars, binary-cube sign columns and repeated coordinate indicators. In the native scaled-rational representation it is tight and has common squared norm 1/(r+2). If some two-coloring has edge sign sums in zero, two or minus two then it admits exact cancellation. If every three-coloring has a monochromatic edge then each signing has spectral norm at least beta_r.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
def ks2_aux_count {V E : Type*} [DecidableEq V] [Fintype E] [Fintype V]
    (r : ℕ) (edge : E → Finset V) (a : ks2_padded_coord edge ≃ Fin (Fintype.card (ks2_padded_coord edge)))
    (i : Fin (Fintype.card (ks2_padded_coord edge))) : ℕ :=
  if (a.symm i).isLeft then 2 else r+1

def ks2_padded_support {V E : Type*} [DecidableEq V] [Fintype E] (edge : E → Finset V) (v : V) :
    Finset (ks2_padded_coord edge) :=
  (ks2_edge_star edge v).disjSum (univ.map (Function.Embedding.sigmaMk v))

def ks2_coded_support {V E : Type*} [DecidableEq V] [Fintype E] [Fintype V]
    (edge : E → Finset V) (a : ks2_padded_coord edge ≃ Fin (Fintype.card (ks2_padded_coord edge)))
    (v : V) : Finset (Fin (Fintype.card (ks2_padded_coord edge))) :=
  (ks2_padded_support edge v).map a.toEmbedding

def ks2_fin_two_bool : Fin 2 ≃ Bool where
  toFun i := decide (i = 1)
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

theorem ks2_padded_card {V E : Type*} [DecidableEq V] [Fintype E] (edge : E → Finset V) (v : V) :
    (ks2_padded_support edge v).card = 2^(ks2_pad_exp edge v) := by
  unfold ks2_padded_support
  rw [Finset.card_disjSum,card_map,card_univ,Fintype.card_fin,ks2_pad_amount]
  have hh := Nat.le_pow_clog (by decide : 1 < 2) (ks2_edge_star edge v).card
  dsimp [ks2_pad_exp]; omega

def ks2_coded_cube {V E : Type*} [DecidableEq V] [Fintype E] [Fintype V]
    (edge : E → Finset V) (a : ks2_padded_coord edge ≃ Fin (Fintype.card (ks2_padded_coord edge)))
    (v : V) : ks2_coded_support edge a v ≃ BooleanAnalysis.BoolCube (ks2_pad_exp edge v) :=
  ((ks2_coded_support edge a v).orderIsoOfFin
    (by simp [ks2_coded_support,ks2_padded_card])).toEquiv.symm.trans
      (finFunctionFinEquiv.symm.trans (Equiv.piCongrRight (fun _ => ks2_fin_two_bool)))

def ks2_graph_raw {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (r : ℕ) (edge : E → Finset V) (a : ks2_padded_coord edge ≃ Fin (Fintype.card (ks2_padded_coord edge))) :
    ks2_block_index (ks2_pad_exp edge) (ks2_aux_count r edge a) → ℚ × List (Option Bool) :=
  ks2_block_raw r (ks2_pad_exp edge) (ks2_aux_count r edge a) (ks2_coded_support edge a) (ks2_coded_cube edge a)

def ks2_padded_fiber {V E : Type*} [DecidableEq V] [Fintype E] (edge : E → Finset V) :
    ks2_padded_coord edge → Finset V := Sum.elim edge (fun x => {x.1})

theorem ks2_padded_incidence {V E : Type*} [DecidableEq V] [Fintype E] (edge : E → Finset V)
    (v : V) (x : ks2_padded_coord edge) :
    x ∈ ks2_padded_support edge v ↔ v ∈ ks2_padded_fiber edge x := by
  rcases x with h | ⟨u,i⟩
  · simp [ks2_padded_support,ks2_edge_star,ks2_padded_fiber]
  · simp only [ks2_padded_support,inr_mem_disjSum,mem_map,mem_univ,true_and,
      ks2_padded_fiber,Sum.elim_inr,mem_singleton,Function.Embedding.sigmaMk_apply]
    constructor
    · rintro ⟨z,hz⟩
      exact congrArg Sigma.fst hz
    · rintro rfl; exact ⟨i,rfl⟩

theorem ks2_graph_untagged_promise {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (r : ℕ) (hr : 4 ≤ r) (heven : Even r) (edge : E → Finset V)
    (a : ks2_padded_coord edge ≃ Fin (Fintype.card (ks2_padded_coord edge))) (hc : ∀ h, (edge h).card = r)
    (hlin : ∀ h, ∀ v ∈ edge h, ∀ u ∈ edge h, v ≠ u → ∀ h', h' ≠ h → v ∉ edge h' ∨ u ∉ edge h') :
    let d := Fintype.card (ks2_padded_coord edge)
    let raw := ks2_graph_raw r edge a
    let out := fun x => ks2_ternary_entry (raw x)
    (∀ x, ∑ i, ‖ks2_instance_vector d (out x) i‖^2 = (ks2_paper_alpha r : ℝ)) ∧
    (∑ x, ks2_instance_outer d (out x)) = 1 ∧
    ((∃ f : V → Bool, ∀ h, (∑ v ∈ edge h, ks2_sign (f v)) = 0 ∨
      (∑ v ∈ edge h,ks2_sign (f v)) = 2 ∨ (∑ v ∈ edge h,ks2_sign (f v)) = -2) →
      ∃ f : ks2_block_index (ks2_pad_exp edge) (ks2_aux_count r edge a) → Bool, (∑ x, ((ks2_sign (f x) : ℝ):ℂ) • ks2_instance_outer d (out x)) = 0) ∧
    ((∀ f : V → Fin 3, ∃ h a, ∀ v ∈ edge h, f v = a) →
      ∀ f : ks2_block_index (ks2_pad_exp edge) (ks2_aux_count r edge a) → Bool, ks2_paper_beta r ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)
        (∑ x, ((ks2_sign (f x) : ℝ):ℂ) • ks2_instance_outer d (out x))‖) := by
  classical
  let j := fun h : E => a (.inl h)
  let fiber := fun i => ks2_padded_fiber edge (a.symm i)
  let shared := fun i => (a.symm i).isLeft
  have hi (i v) : i ∈ ks2_coded_support edge a v ↔ v ∈ fiber i := by
    change i ∈ (ks2_padded_support edge v).map a.toEmbedding ↔ _
    rw [Finset.mem_map_equiv]
    exact ks2_padded_incidence edge v _
  have he (h) : fiber (j h) = edge h := by simp [fiber,j,ks2_padded_fiber]
  refine ks2_hypergraph_raw_gap r hr heven edge j hc (ks2_coded_support edge a) (ks2_pad_exp edge)
    (ks2_coded_cube edge a) fiber shared hi (fun h => by simp [shared,j]) ?_ ?_ he ?_
  · intro i H
    cases hh : a.symm i with
    | inl h => exact ⟨h,by simpa [j] using congrArg a hh.symm⟩
    | inr p => simp [shared,hh] at H
  · intro i H
    cases hh : a.symm i with
    | inl h => simp [shared,hh] at H
    | inr p => exact ⟨p.1,by simp [fiber,hh,ks2_padded_fiber]⟩
  · intro h i hn v hv u hu hne
    simp only [hi]
    rcases hh : a.symm i with h' | p
    · have hne' : h' ≠ h := by
        rintro rfl
        apply hn
        simpa [j] using congrArg a hh
      simpa [fiber,hh,ks2_padded_fiber] using hlin h v hv u hu hne h' hne'
    · simp only [fiber,hh,ks2_padded_fiber,Sum.elim_inr,mem_singleton]
      by_cases H : v=p.1
      · exact Or.inr (fun H' => hne (H.trans H'.symm))
      · exact Or.inl H
