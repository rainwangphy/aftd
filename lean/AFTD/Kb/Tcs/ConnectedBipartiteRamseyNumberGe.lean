import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber
import AFTD.Kb.Tcs.SimpleGraphRamseyProperty
import AFTD.Kb.Tcs.SimpleGraphRamseyPropertyMono
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# connected_bipartite_ramsey_number_ge

Topic: combinatorics   Node: 39f59129b3bc

Provenance: formalization of a published result. Source: arXiv:2611.19632 Lemma 1

Let V be a finite type with decidable equality. Let G be a connected simple graph on V, and let X and Y be disjoint finsets of V such that X ∪ Y = Finset.univ and every edge of G has one endpoint in X and one endpoint in Y. If Y.card ≤ X.card, then the 2-color Ramsey number of G satisfies simple_graph_ramsey_number G G ≥ max (2 * X.card - 1) (Fintype.card V + Y.card - 1).
-/

open SimpleGraph Classical
private theorem ds1321_connected_bipartite_ramsey_number_ge_clique_copy {V U : Type*} [Fintype U] (F : SimpleGraph U)
    (G : SimpleGraph V) (K : Finset V) (size : Fintype.card U ≤ K.card) (cl : G.IsClique (K : Set V)) :
    F.IsContained G := by
  classical
  obtain ⟨f⟩ : Nonempty (U ↪ ↥K) := Function.Embedding.nonempty_of_card_le (by simpa using size)
  let e := f.trans (Function.Embedding.subtype _)
  refine ⟨⟨⟨e,?_⟩,e.injective⟩⟩
  intro i j h; exact cl (f i).property (f j).property (fun he => h.ne (e.injective he))

private def ds1321_connected_bipartite_ramsey_number_ge_clique_in {V : Type*} (G : SimpleGraph V) (a : ℕ) (S : Finset V) : Prop :=
  ∃ K ⊆ S, a ≤ K.card ∧ G.IsClique (K : Set V)

private theorem ds1321_connected_bipartite_ramsey_number_ge_clique_enlarge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a : ℕ)
    {R S : Finset V} (x : V) (xs : x∈S) (sub : R⊆S.erase x) (ed : ∀ v∈R, G.Adj x v) :
    ds1321_connected_bipartite_ramsey_number_ge_clique_in G a R → ds1321_connected_bipartite_ramsey_number_ge_clique_in G (a+1) S := by
  rintro ⟨K,hK,hc,cl⟩
  have xK : x∉K := fun h => (Finset.mem_erase.mp (sub (hK h))).1 rfl
  refine ⟨insert x K,Finset.insert_subset xs (hK.trans (sub.trans (Finset.erase_subset ..))),?_,?_⟩
  · rw [Finset.card_insert_of_notMem xK]; omega
  · rw [Finset.coe_insert]; exact cl.insert fun v hv _ => ed v (hK hv)

private theorem ds1321_connected_bipartite_ramsey_number_ge_finite_ramsey {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (a b : ℕ) : ∀ S : Finset V, 2^(a+b) ≤ S.card →
    ds1321_connected_bipartite_ramsey_number_ge_clique_in G a S ∨ ds1321_connected_bipartite_ramsey_number_ge_clique_in Gᶜ b S := by
  classical
  have mono (K : SimpleGraph V) (j : ℕ) {R S : Finset V} (sub : R⊆S) :
      ds1321_connected_bipartite_ramsey_number_ge_clique_in K j R → ds1321_connected_bipartite_ramsey_number_ge_clique_in K j S := fun ⟨X,hX,sz,cl⟩ => ⟨X,hX.trans sub,sz,cl⟩
  induction a generalizing b with
  | zero => exact fun S _ => Or.inl ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  | succ a ia =>
    induction b with
    | zero => exact fun S _ => Or.inr ⟨∅,Finset.empty_subset _,by simp,by simp⟩
    | succ b ib =>
      intro S hS
      let c := 2^(a+b+1)
      have size : 2*c ≤ S.card := by
        dsimp [c]; have eq : a+1+(b+1)=(a+b+1)+1 := by omega
        rw [eq,pow_succ,Nat.mul_comm] at hS; exact hS
      have pos : 0 < c := by dsimp [c]; positivity
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      let D := S.erase x
      let R := D.filter (G.Adj x)
      let B := D.filter (fun v => ¬G.Adj x v)
      have parts : R.card+B.card=S.card-1 := by
        rw [show R.card+B.card=D.card from Finset.card_filter_add_card_filter_not (s:=D) (p:=G.Adj x),Finset.card_erase_of_mem hx]
      by_cases red : c ≤ R.card
      · rcases ia (b+1) R (by simpa [c,Nat.add_assoc] using red) with h|h
        · exact Or.inl (ds1321_connected_bipartite_ramsey_number_ge_clique_enlarge G a x hx (Finset.filter_subset ..)
            (fun _ hv => (Finset.mem_filter.mp hv).2) h)
        · exact Or.inr (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
      · have blue : 2^(a+1+b) ≤ B.card := by
          rw [show a+1+b=a+b+1 by omega]; change c ≤ B.card; omega
        rcases ib B blue with h|h
        · exact Or.inl (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
        · exact Or.inr (ds1321_connected_bipartite_ramsey_number_ge_clique_enlarge Gᶜ b x hx (Finset.filter_subset ..) (by
            intro v hv; obtain ⟨vd,neg⟩ := Finset.mem_filter.mp hv
            exact ⟨(Finset.mem_erase.mp vd).1.symm,neg⟩) h)

private theorem ds1321_connected_bipartite_ramsey_number_ge_at_ramsey {U : Type*} [Fintype U] (F : SimpleGraph U) :
    simple_graph_ramsey_property F F (simple_graph_ramsey_number F F) := by
  let a := Fintype.card U
  let N := 2^(a+a)
  have existsN : {N : ℕ | 0 < N ∧ simple_graph_ramsey_property F F N}.Nonempty := by
    refine ⟨N,by dsimp [N]; positivity,?_⟩
    intro G
    rcases ds1321_connected_bipartite_ramsey_number_ge_finite_ramsey G a a Finset.univ (by simp [N]) with ⟨K,_,sz,cl⟩|⟨K,_,sz,cl⟩
    · exact Or.inl (ds1321_connected_bipartite_ramsey_number_ge_clique_copy F G K sz cl)
    · exact Or.inr (ds1321_connected_bipartite_ramsey_number_ge_clique_copy F Gᶜ K sz cl)
  exact (Nat.sInf_mem existsN).2

private theorem ds1321_connected_bipartite_ramsey_number_ge_const_walk {V : Type*} {G : SimpleGraph V} (f : V → Prop)
    (edges : ∀ x y, G.Adj x y → (f x ↔ f y)) (conn : G.Connected) (v w : V) : f v ↔ f w := by
  obtain ⟨P⟩ := conn.preconnected v w
  induction P with
  | nil => rfl
  | cons e P ih => exact (edges _ _ e).trans ih

private theorem ds1321_connected_bipartite_ramsey_number_ge_two_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y : Finset V) (conn : G.Connected)
    (part : ∀ v, v∈Y ↔ v∉X)
    (bip : ∀ ⦃u v : V⦄, G.Adj u v → (u∈X ∧ v∈Y) ∨ (u∈Y ∧ v∈X))
    (i j : ℕ) (hi : i < Fintype.card V) (hj : j < Fintype.card V)
    (block : ¬ ((X.card ≤ i ∧ Y.card ≤ j) ∨ (X.card ≤ j ∧ Y.card ≤ i))) :
    i+j+1 ≤ simple_graph_ramsey_number G G := by
  classical
  let N := i+j
  obtain ⟨A,_,ac⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin N))) (n:=i)
    (by simp [N])
  let B := Aᶜ
  have bc : B.card=j := by have h := Finset.card_compl_add_card A; simp only [Fintype.card_fin] at h; dsimp [B,N] at *; omega
  let K : SimpleGraph (Fin N) := ⟨fun v w => v≠w ∧ (v∈A ↔ w∈A),
    ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩,⟨fun _ h => h.1 rfl⟩⟩
  by_contra! small
  have hprop := simple_graph_ramsey_property_mono G G (show simple_graph_ramsey_number G G ≤ N by dsimp [N]; omega)
    (ds1321_connected_bipartite_ramsey_number_ge_at_ramsey G) K
  obtain ⟨u⟩ := conn.nonempty
  rcases hprop with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
  · have same := ds1321_connected_bipartite_ramsey_number_ge_const_walk (fun v => f v ∈ A) (fun x y e => (f.toHom.map_rel' e).2) conn
    by_cases h : f u ∈ A
    · let g : V ↪ ↥A := ⟨fun v => ⟨f v,(same v u).mpr h⟩,fun v w eq => f.injective (congrArg Subtype.val eq)⟩
      have c := Fintype.card_le_of_embedding g
      simp only [Fintype.card_coe,ac] at c; omega
    · let g : V ↪ ↥B := ⟨fun v => ⟨f v,Finset.mem_compl.mpr (fun hv => h ((same v u).mp hv))⟩,
          fun v w eq => f.injective (congrArg Subtype.val eq)⟩
      have c := Fintype.card_le_of_embedding g
      simp only [Fintype.card_coe,bc] at c; omega
  · have same := ds1321_connected_bipartite_ramsey_number_ge_const_walk (G:=G) (fun v => v∈X ↔ f v∈A) (by
      intro v w edge
      have col := f.toHom.map_rel' edge
      have diff : ¬(f v∈A ↔ f w∈A) := fun h => col.2 ⟨col.ne,h⟩
      have pq := bip edge
      rw [part v,part w] at pq
      tauto) conn
    have cnt (U : Finset V) (S : Finset (Fin N)) (sub : ∀ v ∈ U, f v∈S) : U.card ≤ S.card := by
      let e : ↥U ↪ ↥S := ⟨fun v => ⟨f v.val,sub v.val v.property⟩,fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))⟩
      simpa using Fintype.card_le_of_embedding e
    apply block
    by_cases pos : u∈X ↔ f u∈A
    · have eq (v) := (same v u).mpr pos
      exact Or.inl ⟨ac ▸ cnt X A (fun v h => (eq v).mp h),
        bc ▸ cnt Y B (fun v h => Finset.mem_compl.mpr (fun ha => (part v).mp h ((eq v).mpr ha)))⟩
    · have neg (v) : ¬(v∈X ↔ f v∈A) := fun hh => pos ((same v u).mp hh)
      exact Or.inr ⟨bc ▸ cnt X B (fun v h => Finset.mem_compl.mpr (fun ha => neg v (iff_of_true h ha))),
        ac ▸ cnt Y A (fun v h => Classical.byContradiction (fun ha => neg v (iff_of_false ((part v).mp h) ha)))⟩

/-- The 2-color Ramsey number of a connected bipartite graph with disjoint parts X and Y covering V, with |Y| ≤ |X|, is at least max(2*|X|-1, |V|+|Y|-1). -/
theorem connected_bipartite_ramsey_number_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y : Finset V)
    (h_conn : G.Connected)
    (h_disj : Disjoint X Y)
    (h_cov : X ∪ Y = Finset.univ)
    (h_bip : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
    (h_order : Y.card ≤ X.card) :
    max (2 * X.card - 1) (Fintype.card V + Y.card - 1) ≤
      simple_graph_ramsey_number G G := by
  have hxy : X.card+Y.card=Fintype.card V := by rw [←Finset.card_union_of_disjoint h_disj,h_cov,Finset.card_univ]
  have part (v) : v∈Y ↔ v∉X := by
    have inU : v∈X∪Y := h_cov ▸ Finset.mem_univ v
    exact ⟨fun vy vx => Finset.disjoint_left.mp h_disj vx vy,fun vx => (Finset.mem_union.mp inU).resolve_left vx⟩
  have h1 : 2*X.card-1 ≤ simple_graph_ramsey_number G G := by
    by_cases z : X.card=0
    · omega
    have h := ds1321_connected_bipartite_ramsey_number_ge_two_blocks G X Y h_conn part h_bip (X.card-1) (X.card-1) (by omega) (by omega) (by omega)
    omega
  refine max_le h1 ?_
  by_cases z : Y.card=0
  · omega
  have h := ds1321_connected_bipartite_ramsey_number_ge_two_blocks G X Y h_conn part h_bip (Fintype.card V-1) (Y.card-1) (by omega) (by omega) (by omega)
  omega
