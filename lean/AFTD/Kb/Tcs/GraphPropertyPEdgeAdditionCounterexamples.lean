import AFTD.Prelude
import AFTD.Kb.Tcs.GraphHasPropertyP
import AFTD.Kb.Tcs.GraphPropertyPEdgeAdditionTwinObstruction
import AFTD.Kb.Tcs.C

/-!
# graph_property_p_edge_addition_counterexamples

Topic: graphs   Node: abf4be830545

Provenance: original. Related work: OP-3804, arXiv:2612.24884 Conjecture 2. The starting graphs are the q = 2 family of arXiv:2608.09869 Theorem 4.1, with the two right blocks reordered. An explicit rescaled realization and the two-hub obstruction give connected counterexamples in all even orders at least ten.

For every natural number p at least three, there exists a connected simple graph G on the vertex type (Fin p ⊕ Fin 2) ⊕ (Fin p ⊕ Fin 2) with property (P) and a pair of distinct nonadjacent vertices u and v such that the graph obtained by adjoining the single edge {u,v} to G does not have property (P).
-/

namespace HubPairWitness
open Matrix
abbrev Side (p : ℕ) := Fin p ⊕ Fin 2
abbrev Vertex (p : ℕ) := Side p ⊕ Side p

def J (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun _ _ => 1

lemma ones (n m l : ℕ) : J n m * J m l = (m : ℝ) • J n l := by
  ext i j
  simp [Matrix.mul_apply, J]

noncomputable def A (p : ℕ) : Matrix (Vertex p) (Vertex p) ℝ :=
  let t := (p : ℝ) - 2
  let W : Matrix (Side p) (Side p) ℝ :=
    fromBlocks 0 (t • J p 2) (t • J 2 p) (t • 1)
  fromBlocks (fromBlocks (t • 1) 0 0 1) W W
    (fromBlocks (((p:ℝ)*t^2) • 1) 0 0 (((p:ℝ)*t) • 1))

noncomputable def B (p : ℕ) : Matrix (Vertex p) (Vertex p) ℝ :=
  let t := (p : ℝ) - 2
  let r := (p : ℝ) * t
  let X : Matrix (Side p) (Side p) ℝ :=
    fromBlocks ((-2*t) • J p p) (r • J p 2) (r • J 2 p) ((-r*t) • 1)
  fromBlocks
    (fromBlocks ((2*r) • (1-J p p)) ((r*t) • J p 2)
      ((r*t) • J 2 p) (r^2 • (1-J 2 2)))
    X X
    (fromBlocks ((2:ℝ) • (1-J p p)) (t • J p 2) (t • J 2 p) (r • (1-J 2 2)))

set_option maxHeartbeats 1800000 in
lemma mul (p : ℕ) :
    A p * B p = (2*(p:ℝ)*((p:ℝ)-2)^2) • (1 : Matrix (Vertex p) (Vertex p) ℝ) := by
  simp only [A,B,fromBlocks_multiply,fromBlocks_add,Matrix.zero_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,ones]
  ext i j
  rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
    simp [J,Matrix.one_apply] <;> (try split_ifs) <;> ring

lemma sym (p : ℕ) : (A p).transpose = A p := by
  ext i j
  rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
    simp [A,J,Matrix.one_apply,eq_comm]

lemma hollow (p : ℕ) (hp : 3 ≤ p) : IsUnit (A p) ∧ ∀ i, (A p)⁻¹ i i = 0 := by
  let c := 2*(p:ℝ)*((p:ℝ)-2)^2
  have h : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  have hc : c ≠ 0 := by unfold c; positivity
  have hmul : A p * (c⁻¹ • B p) = 1 := by
    rw [Matrix.mul_smul,mul]
    change c⁻¹ • c • (1 : Matrix (Vertex p) (Vertex p) ℝ) = 1
    rw [inv_smul_smul₀ hc]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hmul),?_⟩
  rw [Matrix.inv_eq_right_inv hmul]
  rintro ((i|i)|(i|i)) <;> simp [B,J]
end HubPairWitness

set_option maxHeartbeats 1000000 in

theorem graph_property_p_edge_addition_counterexamples (p : ℕ) (hp : 3 ≤ p) :
    ∃ G : SimpleGraph ((Fin p ⊕ Fin 2) ⊕ (Fin p ⊕ Fin 2)),
      G.Connected ∧ graph_has_property_p G ∧
      ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧
        ¬ graph_has_property_p (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := by
  let M := HubPairWitness.A p
  let G := SimpleGraph.fromRel (fun i j => M i j ≠ 0)
  have hs : M.transpose = M := HubPairWitness.sym p
  have supp (i j : HubPairWitness.Vertex p) (h : i ≠ j) : M i j ≠ 0 ↔ G.Adj i j := by
    have eq : M j i = M i j := congrArg (fun N : Matrix _ _ ℝ => N i j) hs
    simp [G,SimpleGraph.fromRel_adj,h,eq]
  obtain ⟨unit,diag⟩ := HubPairWitness.hollow p hp
  have hp' : (p:ℝ)-2 ≠ 0 := by
    have l : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
    linarith
  let x : Fin p → HubPairWitness.Vertex p := fun i => .inl (.inl i)
  let y : Fin 2 → HubPairWitness.Vertex p := fun i => .inl (.inr i)
  let z : Fin p → HubPairWitness.Vertex p := fun i => .inr (.inl i)
  let w : Fin 2 → HubPairWitness.Vertex p := fun i => .inr (.inr i)
  have xw (i j) : G.Adj (x i) (w j) := by
    apply (supp _ _ (by simp [x,w])).mp
    simp [M,HubPairWitness.A,HubPairWitness.J,x,w,hp']
  have yz (i j) : G.Adj (y i) (z j) := by
    apply (supp _ _ (by simp [y,z])).mp
    simp [M,HubPairWitness.A,HubPairWitness.J,y,z,hp']
  have yw (i) : G.Adj (y i) (w i) := by
    apply (supp _ _ (by simp [y,w])).mp
    simp [M,HubPairWitness.A,y,w,hp']
  have conn : G.Connected := by
    let k : Fin p := ⟨0,by omega⟩
    apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
    refine ⟨x k,?_⟩
    rintro ((i|i)|(i|i))
    · exact (xw k 0).reachable.trans (xw i 0).reachable.symm
    · exact (xw k i).reachable.trans (yw i).reachable.symm
    · exact ((xw k 0).reachable.trans (yw 0).reachable.symm).trans (yz 0 i).reachable
    · exact (xw k i).reachable
  have ne : w 0 ≠ w 1 := by simp [w]
  have miss : ¬ G.Adj (w 0) (w 1) := by
    rw [← supp _ _ ne]
    simp [M,w,HubPairWitness.A]
  refine ⟨G,conn,⟨M,hs,supp,unit,diag⟩,w 0,w 1,ne,miss,?_⟩
  let c : HubPairWitness.Vertex p → ℝ := Sum.elim (fun _ => -1) (fun _ => 1)
  have total : ∑ i, c i = 0 := by simp [c,Fintype.sum_sum_type]
  have bip (i j) (h : G.Adj i j) : c i + c j = 0 := by
    have nz := (supp i j h.ne).mpr h
    have d := h.ne
    rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
      simp [c] <;> simp at d <;> simp [M,HubPairWitness.A,d] at nz
  apply graph_property_p_edge_addition_twin_obstruction G c total bip _ _ ne rfl rfl
    (Finset.univ.image x)
  · have inj : Function.Injective x := by intro i j; simp [x]
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    omega
  · intro i hi
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    simp [x,w]
  · intro i hi j adj
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    have nz := (supp _ _ adj.ne).mpr adj
    have d := adj.ne
    rcases j with (j|j)|(j|j)
    · simp [x] at d
      simp [M,x,HubPairWitness.A,d] at nz
    · simp [M,x,HubPairWitness.A] at nz
    · simp [M,x,HubPairWitness.A] at nz
    · fin_cases j <;> simp [w]
