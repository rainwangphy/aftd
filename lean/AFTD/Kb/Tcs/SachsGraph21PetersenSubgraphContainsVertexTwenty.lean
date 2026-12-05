import AFTD.Prelude
import AFTD.Kb.Tcs.SachsGraph21
import AFTD.Kb.Tcs.PetersenGraph
import AFTD.Kb.Physics.PetersenHardCoreVarPerVertexEqPoly
import AFTD.Kb.Tcs.Vertices

/-!
# sachs_graph_21_petersen_subgraph_contains_vertex_twenty

Topic: combinatorics   Node: 867da9b6e129

Provenance: helper lemma. arXiv:2612.06228 Section 2, Case 1

In any isomorphic copy of the Petersen graph inside the Sachs graph of order 21, the vertex 20 must lie in the image of the embedding.
-/

namespace sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux

instance sachsAdjDec : DecidableRel sachs_graph_21.Adj := fun u v => by
  unfold sachs_graph_21; infer_instance

/-- The allowed (symmetric) class pairs: XX, XY, YZ, ZW, WW where
0 = {3,7,11,15,19}, 1 = {0,4,8,12,16}, 2 = {2,6,10,14,18}, 3 = {1,5,9,13,17}. -/
def allowedF (a b : Fin 4) : Bool :=
  (a == 0 && b == 0) || (a == 0 && b == 1) || (a == 1 && b == 0) || (a == 1 && b == 2) ||
  (a == 2 && b == 1) || (a == 2 && b == 3) || (a == 3 && b == 2) || (a == 3 && b == 3)

def allowedN (a b : Nat) : Bool :=
  if h : a < 4 then (if h2 : b < 4 then allowedF ⟨a,h⟩ ⟨b,h2⟩ else false) else false

/-- Congruence class of a vertex `u < 20` of the Sachs graph, recoded `u % 4 ↦ (1,3,2,0)`. -/
def cls (r : Nat) : Nat :=
  match r % 4 with
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | _ => 0

lemma cls_lt (r : Nat) : cls r < 4 := by unfold cls; split <;> omega

lemma allowedF_symm : ∀ x y : Fin 4, allowedF x y = allowedF y x := by decide

lemma allowedN_symm (a b : Nat) : allowedN a b = allowedN b a := by
  unfold allowedN
  by_cases ha : a < 4 <;> by_cases hb : b < 4 <;> simp [ha, hb, allowedF_symm]

/-- Adjacency between two vertices `< 20` of the Sachs graph forces the class pair to be allowed. -/
lemma sachs_adj_class : ∀ (a b : Fin 21), sachs_graph_21.Adj a b → a.val < 20 → b.val < 20 →
    allowedN (cls a.val) (cls b.val) = true := by decide

lemma class_card_lt : ∀ m : Fin 4, ((Finset.range 20).filter (fun u => cls u = (m : Nat))).card = 5 :=
  by decide

/-- Every congruence class meets `{0,…,19}` in at most five vertices. -/
lemma class_card (m : Nat) : ((Finset.range 20).filter (fun u => cls u = m)).card ≤ 5 := by
  rcases Nat.lt_or_ge m 4 with hm | hm
  · rw [class_card_lt ⟨m, hm⟩]
  · have hempty : (Finset.range 20).filter (fun u => cls u = m) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro u _
      have h := cls_lt u
      omega
    rw [hempty]; simp

/-- The 10 two-element subsets of `Fin 5`, i.e. the vertices of the Petersen graph. -/
def pairOf : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def adjB (i j : Fin 10) : Bool :=
  let a := pairOf i; let b := pairOf j
  (i != j) && (a.1 != b.1) && (a.1 != b.2) && (a.2 != b.1) && (a.2 != b.2)

def adjBN (u v : Nat) : Bool :=
  if h : u < 10 then (if h2 : v < 10 then adjB ⟨u,h⟩ ⟨v,h2⟩ else false) else false

lemma adjBN_eq (i j : Nat) (hi : i < 10) (hj : j < 10) : adjBN i j = adjB ⟨i,hi⟩ ⟨j,hj⟩ := by
  simp only [adjBN]
  rw [dif_pos hi, dif_pos hj]

def pv (k : Fin 10) : {s : Finset (Fin 5) // s.card = 2} :=
  ⟨{(pairOf k).1, (pairOf k).2}, by
    have h : (pairOf k).1 ≠ (pairOf k).2 := by fin_cases k <;> decide
    simpa [Finset.card_pair h]⟩

lemma pv_injective : Function.Injective pv := by decide

/-- Adjacency of the Petersen graph in the `pairOf` numbering. -/
lemma pv_adj_iff (i j : Fin 10) : petersen_graph.Adj (pv i) (pv j) ↔ adjB i j = true := by
  fin_cases i <;> fin_cases j <;> decide

/-- Number of `k < n` with `g k = m`. -/
def cntFrom (g : Nat → Nat) (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cntFrom g m n + (if decide (g n = m) then 1 else 0)

lemma cntFrom_congr (c g : Nat → Nat) (m : Nat) :
    ∀ {v : Nat}, (∀ i, i < v → g i = c i) → cntFrom g m v = cntFrom c m v := by
  intro v
  induction v with
  | zero => intro _; rfl
  | succ v ih =>
    intro h
    rw [cntFrom, cntFrom, ih (fun i hi => h i (by omega)), h v (by omega)]

lemma cntFrom_mono (c : Nat → Nat) (m : Nat) :
    ∀ {n N : Nat}, n ≤ N → cntFrom c m n ≤ cntFrom c m N := by
  intro n N h
  induction N with
  | zero =>
    have : n = 0 := by omega
    subst this; exact le_rfl
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · subst heq; exact le_rfl
    · have hN : n ≤ N := by omega
      have h1 := ih hN
      rw [cntFrom]
      omega

lemma cntFrom_eq (g : Nat → Nat) (m : Nat) (n : Nat) :
    cntFrom g m n = ((List.range n).filter (fun k => decide (g k = m))).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cntFrom, ih, List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_singleton]
    by_cases h : decide (g n = m) <;> simp [h]

/-- One admissible step of the search: colouring vertex `v` by class `k`. -/
def stepOK (g : Nat → Nat) (v k : Nat) : Bool :=
  (decide (cntFrom g k v < 5)) && ((List.range v).all (fun u => !(adjBN u v) || allowedN k (g u)))

/-- Depth-first search for a class map of the Petersen graph into four classes. -/
def dfs : Nat → Nat → (Nat → Nat) → Bool
  | 0, _, _ => true
  | n+1, v, g => (List.range 4).any (fun k => stepOK g v k && dfs n (v+1) (Function.update g v k))

lemma dfs_complete (c : Nat → Nat) (hc4 : ∀ i, c i < 4)
    (hEdges : ∀ i j, i < 10 → j < 10 → adjBN i j = true → allowedN (c i) (c j) = true)
    (hFib : ∀ m, cntFrom c m 10 ≤ 5) :
    ∀ (n v : Nat) (g : Nat → Nat), v + n = 10 → (∀ i, i < v → g i = c i) → dfs n v g = true := by
  intro n
  induction n with
  | zero => intro v g _ _; rfl
  | succ n ih =>
    intro v g hv hgc
    have hv10 : v < 10 := by omega
    have hcv : c v < 4 := hc4 v
    have hstep : stepOK g v (c v) = true := by
      unfold stepOK
      rw [Bool.and_eq_true]
      constructor
      · rw [decide_eq_true_eq, cntFrom_congr c g (c v) hgc]
        have h2 : cntFrom c (c v) (v + 1) ≤ cntFrom c (c v) 10 := cntFrom_mono c (c v) (by omega)
        have h3 : cntFrom c (c v) 10 ≤ 5 := hFib (c v)
        have h4 : cntFrom c (c v) (v + 1) = cntFrom c (c v) v + 1 := by
          rw [cntFrom]; simp
        omega
      · rw [List.all_eq_true]
        intro u hu
        rw [List.mem_range] at hu
        rw [hgc u hu]
        by_cases hadj : adjBN u v = true
        · have he := hEdges u v (by omega) hv10 hadj
          rw [allowedN_symm] at he
          rw [hadj, he]
          rfl
        · have h : adjBN u v = false := by simpa using hadj
          rw [h]
          rfl
    have hany : (List.range 4).any (fun k => stepOK g v k && dfs n (v + 1) (Function.update g v k)) = true := by
      rw [List.any_eq_true]
      refine ⟨c v, ?_, ?_⟩
      · rw [List.mem_range]; exact hcv
      · rw [hstep, Bool.true_and]
        exact ih (v + 1) (Function.update g v (c v)) (by omega) (by
          intro i hi
          by_cases hiv : i = v
          · subst hiv; rw [Function.update_self]
          · rw [Function.update_of_ne hiv]; exact hgc i (by omega))
    show dfs (n+1) v g = true
    rw [dfs]
    exact hany

/-- No class map of the Petersen graph into four classes with fibers of size at most five exists. -/
lemma dfs_refutes (c : Nat → Nat) (hc4 : ∀ i, c i < 4)
    (hEdges : ∀ i j, i < 10 → j < 10 → adjBN i j = true → allowedN (c i) (c j) = true)
    (hFib : ∀ m, cntFrom c m 10 ≤ 5) : False := by
  have h := dfs_complete c hc4 hEdges hFib 10 0 (fun _ => 0) (by omega) (by intro i hi; omega)
  have hf : dfs 10 0 (fun _ => 0) = false := by decide
  rw [h] at hf
  exact Bool.noConfusion hf

end sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux

/-- Case 1 of the proof of Theorem 1.1 in arXiv:2612.06228: any subgraph copy of the Petersen graph in the 21-vertex Sachs graph must contain vertex 20. -/
theorem sachs_graph_21_petersen_subgraph_contains_vertex_twenty (f : SimpleGraph.Copy petersen_graph sachs_graph_21) : (20 : Fin 21) ∈ Set.range f.toHom := by
  by_contra h20
  have hne : ∀ x, f.toHom x ≠ (⟨20, by omega⟩ : Fin 21) := by
    intro x hx; exact h20 ⟨x, hx⟩
  have hlt : ∀ (k : Nat) (h : k < 10),
      (f.toHom (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨k,h⟩)).val < 20 := by
    intro k hk
    have h1 : (f.toHom (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨k,hk⟩)).val < 21 :=
      (f.toHom (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨k,hk⟩)).isLt
    have h2 : (f.toHom (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨k,hk⟩)).val ≠ 20 := by
      intro hh; exact hne _ (Fin.val_injective hh)
    omega
  let c : Nat → Nat := fun k => if h : k < 10 then
    sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.cls
      ((f.toHom (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨k,h⟩)).val) else 0
  have hcdef : ∀ k, c k = if h : k < 10 then
      sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.cls
        ((f.toHom (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨k,h⟩)).val) else 0 :=
    fun k => rfl
  refine sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.dfs_refutes c ?_ ?_ ?_
  · intro i
    rw [hcdef i]
    by_cases h : i < 10
    · rw [dif_pos h]
      exact sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.cls_lt _
    · rw [dif_neg h]; omega
  · intro i j hi hj hadj
    have hci : c i = sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.cls
        ((f.toHom (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨i,hi⟩)).val) := by
      rw [hcdef i, dif_pos hi]
    have hcj : c j = sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.cls
        ((f.toHom (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨j,hj⟩)).val) := by
      rw [hcdef j, dif_pos hj]
    rw [hci, hcj]
    have hadjB : sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.adjB ⟨i,hi⟩ ⟨j,hj⟩ = true := by
      rw [← sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.adjBN_eq i j hi hj]
      exact hadj
    have hp : petersen_graph.Adj
        (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨i,hi⟩)
        (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨j,hj⟩) :=
      (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv_adj_iff _ _).mpr hadjB
    have hs := SimpleGraph.Hom.map_adj f.toHom hp
    exact sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.sachs_adj_class _ _ hs
      (hlt i hi) (hlt j hj)
  · intro m
    rw [sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.cntFrom_eq]
    set L : List Nat := (List.range 10).filter (fun k => decide (c k = m)) with hL
    have hnodup : L.Nodup := by rw [hL]; exact List.nodup_range.filter _
    let g : Nat → Nat := fun k => if h : k < 10 then
      (f.toHom (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨k,h⟩)).val else 0
    have hg : ∀ (k : Nat) (h : k < 10), g k =
        (f.toHom (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨k,h⟩)).val := by
      intro k hk; simp only [g, dif_pos hk]
    have hmaps : Set.MapsTo g ↑L.toFinset
        ↑((Finset.range 20).filter (fun u => sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.cls u = m)) := by
      intro k hk
      rw [Finset.mem_coe, List.mem_toFinset, hL, List.mem_filter] at hk
      obtain ⟨hk10, hkm⟩ := hk
      rw [List.mem_range] at hk10
      have hck : c k = sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.cls
          ((f.toHom (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨k,hk10⟩)).val) := by
        rw [hcdef k, dif_pos hk10]
      rw [hg k hk10]
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨hlt k hk10, ?_⟩
      rw [← hck]
      exact of_decide_eq_true hkm
    have hinj : Set.InjOn g ↑L.toFinset := by
      intro k1 hk1 k2 hk2 heq
      rw [Finset.mem_coe, List.mem_toFinset, hL, List.mem_filter] at hk1 hk2
      obtain ⟨hk1', -⟩ := hk1
      obtain ⟨hk2', -⟩ := hk2
      rw [List.mem_range] at hk1' hk2'
      rw [hg k1 hk1', hg k2 hk2'] at heq
      have heq' : f.toHom (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨k1, hk1'⟩)
          = f.toHom (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv ⟨k2, hk2'⟩) :=
        Fin.val_injective heq
      have h2 := f.injective' heq'
      have h3 : (⟨k1, hk1'⟩ : Fin 10) = ⟨k2, hk2'⟩ :=
        sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.pv_injective h2
      exact congrArg Fin.val h3
    have hle := Finset.card_le_card_of_injOn g hmaps hinj
    rw [← List.toFinset_card_of_nodup hnodup]
    exact le_trans hle (sachs_graph_21_petersen_subgraph_contains_vertex_twenty_aux.class_card m)
