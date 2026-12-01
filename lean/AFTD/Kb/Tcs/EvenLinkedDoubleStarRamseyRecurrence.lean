import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarRamseyNumberGe
import AFTD.Kb.Tcs.EvenLinkedDoubleStarShorterTreeExtension
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber
import AFTD.Kb.Tcs.SimpleGraphRamseyProperty
import AFTD.Kb.Tcs.SimpleGraphRamseyPropertyMono
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# even_linked_double_star_ramsey_recurrence

Topic: combinatorics   Node: 1f7724f1c09d

Provenance: original. Related work: Structural reductions for OP-1853 from https://arxiv.org/abs/2611.19632, particularly its polarized pair and shorter-tree construction. The diagonal even-cycle input, where assumed, is the upper bound in https://doi.org/10.1016/0012-365X(74)90151-4.

Write R for the two-color diagonal Ramsey number. For p≥4 and 2≤m≤n with m<p and either m≥3 or n≥p−1, R of the linked double star with spine order 2p and arms n,m is at most the maximum of R of the shorter tree with spine order 2p−2 and arms n+2,m, and n+2m+3 plus R of the cycle of order 2p−2.
-/

open SimpleGraph Classical Fin.NatCast
open scoped BigOperators
private theorem ds1321_ramsey_recurrence_clique_copy {V U : Type*} [Fintype U] (F : SimpleGraph U)
    (G : SimpleGraph V) (K : Finset V) (size : Fintype.card U ≤ K.card) (cl : G.IsClique (K : Set V)) :
    F.IsContained G := by
  classical
  obtain ⟨f⟩ : Nonempty (U ↪ ↥K) := Function.Embedding.nonempty_of_card_le (by simpa using size)
  let e := f.trans (Function.Embedding.subtype _)
  refine ⟨⟨⟨e,?_⟩,e.injective⟩⟩
  intro i j h; exact cl (f i).property (f j).property (fun he => h.ne (e.injective he))

private def ds1321_ramsey_recurrence_clique_in {V : Type*} (G : SimpleGraph V) (a : ℕ) (S : Finset V) : Prop :=
  ∃ K ⊆ S, a ≤ K.card ∧ G.IsClique (K : Set V)

private theorem ds1321_ramsey_recurrence_clique_enlarge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a : ℕ)
    {R S : Finset V} (x : V) (xs : x∈S) (sub : R⊆S.erase x) (ed : ∀ v∈R, G.Adj x v) :
    ds1321_ramsey_recurrence_clique_in G a R → ds1321_ramsey_recurrence_clique_in G (a+1) S := by
  rintro ⟨K,hK,hc,cl⟩
  have xK : x∉K := fun h => (Finset.mem_erase.mp (sub (hK h))).1 rfl
  refine ⟨insert x K,Finset.insert_subset xs (hK.trans (sub.trans (Finset.erase_subset ..))),?_,?_⟩
  · rw [Finset.card_insert_of_notMem xK]; omega
  · rw [Finset.coe_insert]; exact cl.insert fun v hv _ => ed v (hK hv)

private theorem ds1321_ramsey_recurrence_finite_ramsey {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (a b : ℕ) : ∀ S : Finset V, 2^(a+b) ≤ S.card →
    ds1321_ramsey_recurrence_clique_in G a S ∨ ds1321_ramsey_recurrence_clique_in Gᶜ b S := by
  classical
  have mono (K : SimpleGraph V) (j : ℕ) {R S : Finset V} (sub : R⊆S) :
      ds1321_ramsey_recurrence_clique_in K j R → ds1321_ramsey_recurrence_clique_in K j S := fun ⟨X,hX,sz,cl⟩ => ⟨X,hX.trans sub,sz,cl⟩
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
        · exact Or.inl (ds1321_ramsey_recurrence_clique_enlarge G a x hx (Finset.filter_subset ..)
            (fun _ hv => (Finset.mem_filter.mp hv).2) h)
        · exact Or.inr (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
      · have blue : 2^(a+1+b) ≤ B.card := by
          rw [show a+1+b=a+b+1 by omega]; change c ≤ B.card; omega
        rcases ib B blue with h|h
        · exact Or.inl (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
        · exact Or.inr (ds1321_ramsey_recurrence_clique_enlarge Gᶜ b x hx (Finset.filter_subset ..) (by
            intro v hv; obtain ⟨vd,neg⟩ := Finset.mem_filter.mp hv
            exact ⟨(Finset.mem_erase.mp vd).1.symm,neg⟩) h)

private theorem ds1321_ramsey_recurrence_at_ramsey {U : Type*} [Fintype U] (F : SimpleGraph U) :
    simple_graph_ramsey_property F F (simple_graph_ramsey_number F F) := by
  let a := Fintype.card U
  let N := 2^(a+a)
  have existsN : {N : ℕ | 0 < N ∧ simple_graph_ramsey_property F F N}.Nonempty := by
    refine ⟨N,by dsimp [N]; positivity,?_⟩
    intro G
    rcases ds1321_ramsey_recurrence_finite_ramsey G a a Finset.univ (by simp [N]) with ⟨K,_,sz,cl⟩|⟨K,_,sz,cl⟩
    · exact Or.inl (ds1321_ramsey_recurrence_clique_copy F G K sz cl)
    · exact Or.inr (ds1321_ramsey_recurrence_clique_copy F Gᶜ K sz cl)
  exact (Nat.sInf_mem existsN).2

private theorem ds1321_ramsey_recurrence_ramsey_subset {U V : Type*} [Fintype U] [DecidableEq V] (F : SimpleGraph U)
    (G : SimpleGraph V) (S : Finset V) (h : simple_graph_ramsey_number F F ≤ S.card) :
    (∃ f : F.Copy G, ∀ u, f u∈S) ∨ (∃ f : F.Copy Gᶜ, ∀ u, f u∈S) := by
  classical
  let e : Fin S.card ↪ V := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have mem (i) : e i ∈ S := Subtype.property _
  let H := G.comap e
  rcases simple_graph_ramsey_property_mono F F h (ds1321_ramsey_recurrence_at_ramsey F) H with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
  · let g : H.Copy G := ⟨⟨e,fun h => h⟩,e.injective⟩
    exact Or.inl ⟨g.comp f,fun _ => mem _⟩
  · let g : Hᶜ.Copy Gᶜ := ⟨⟨e,fun h => ⟨fun eq => h.ne (e.injective eq),h.2⟩⟩,e.injective⟩
    exact Or.inr ⟨g.comp f,fun _ => mem _⟩

private theorem ds1321_ramsey_recurrence_cycle_order {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (S : Finset V) (hs : simple_graph_ramsey_number (cycleGraph (2*k)) (cycleGraph (2*k)) ≤ S.card) :
    ∃ Z : Fin (2*k) ↪ V, Finset.univ.map Z ⊆ S ∧
      ((∀ i, G.Adj (Z i) (Z (finRotate _ i))) ∨ (∀ i, Gᶜ.Adj (Z i) (Z (finRotate _ i)))) := by
  have adj {j : ℕ} (hj : 2 ≤ j) (i : Fin j) : (cycleGraph j).Adj i (finRotate _ i) := by
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero => omega
      | succ n =>
        rw [cycleGraph_adj,finRotate_apply]
        exact Or.inr (by abel)
  have pack (K : SimpleGraph V) (f : (cycleGraph (2*k)).Copy K) (mem : ∀ u, f u∈S) :
      ∃ Z : Fin (2*k) ↪ V, Finset.univ.map Z ⊆ S ∧ ∀ i, K.Adj (Z i) (Z (finRotate _ i)) := by
    refine ⟨⟨f,f.injective⟩,?_,fun i => f.toHom.map_rel' (adj (by omega) i)⟩
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx; exact mem i
  rcases ds1321_ramsey_recurrence_ramsey_subset (cycleGraph (2*k)) G S hs with ⟨f,hf⟩|⟨f,hf⟩
  · obtain ⟨Z,sub,ed⟩ := pack G f hf; exact ⟨Z,sub,Or.inl ed⟩
  · obtain ⟨Z,sub,ed⟩ := pack Gᶜ f hf; exact ⟨Z,sub,Or.inr ed⟩

private theorem ds1321_ramsey_recurrence_even_cycle_lower (k : ℕ) (hk : 2 ≤ k) :
    3*k-1 ≤ simple_graph_ramsey_number (cycleGraph (2*k)) (cycleGraph (2*k)) := by
  classical
  let N := 3*k-2
  obtain ⟨B,_,bc⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin N))) (n:=k-1)
    (by simp [N]; omega)
  let G : SimpleGraph (Fin N) := ⟨fun i j => i≠j ∧ (i∈B ↔ j∈B),
    ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩,⟨fun _ h => h.1 rfl⟩⟩
  let C := cycleGraph (2*k)
  by_contra! small
  have hm := simple_graph_ramsey_property_mono C C (show simple_graph_ramsey_number C C ≤ N by dsimp [N,C]; omega)
    (ds1321_ramsey_recurrence_at_ramsey C) G
  rcases hm with ⟨⟨f⟩⟩|⟨⟨f⟩⟩
  · have same (v w : Fin (2*k)) (P : C.Walk v w) : f v∈B ↔ f w∈B := by
      induction P with
      | nil => rfl
      | cons edge P ih => exact (f.toHom.map_rel' edge).2.trans ih
    let e : Fin (2*k) ↪ Fin N := ⟨f,f.injective⟩
    let u : Fin (2*k) := ⟨0,by omega⟩
    have hh (i : Fin (2*k)) : f i∈B ↔ f u∈B :=
      (cycleGraph_preconnected i u).elim (same i u)
    have hc := Finset.card_compl_add_card B
    simp only [Fintype.card_fin] at hc
    by_cases mem : f u∈B
    · have sub : Finset.univ.map e ⊆ B := by
        intro x h; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h; exact (hh i).mpr mem
      have h := Finset.card_le_card sub; simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h; omega
    · have sub : Finset.univ.map e ⊆ Bᶜ := by
        intro x h; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_compl.mpr (fun h => mem ((hh i).mp h))
      have h := Finset.card_le_card sub; simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at h
      dsimp only [N] at hc; omega
  · let a (i : Fin k) : Fin (2*k) := ⟨2*i.val,by omega⟩
    let b (i : Fin k) : Fin (2*k) := ⟨2*i.val+1,by omega⟩
    have ed (i : Fin k) : C.Adj (a i) (b i) := pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl))
    have hit (i : Fin k) : f (a i)∈B ∨ f (b i)∈B := by
      by_contra! neither
      have e := f.toHom.map_rel' (ed i)
      exact e.2 ⟨e.ne,iff_of_false neither.1 neither.2⟩
    let g (i : Fin k) := if f (a i)∈B then a i else b i
    have mem (i) : f (g i)∈B := by
      by_cases h : f (a i)∈B
      · simpa only [g,if_pos h] using h
      · simpa only [g,if_neg h] using (hit i).resolve_left h
    let e : Fin k ↪ ↥B := ⟨fun i => ⟨_,mem i⟩,by
      intro i j h; have eq := congrArg Fin.val (f.injective (congrArg Subtype.val h))
      change (g i).val=(g j).val at eq
      dsimp only [g] at eq; split at eq <;> split at eq <;> apply Fin.ext <;> dsimp [a,b] at eq <;> omega⟩
    have c := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin,Fintype.card_coe] at c; omega

theorem even_linked_double_star_ramsey_recurrence (p n m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) (hmn : m ≤ n) (hmp : m < p) (arms : 3 ≤ m ∨ p-1 ≤ n) :
    let T := even_linked_double_star p n m
    let U := even_linked_double_star (p-1) (n+2) m
    let C := cycleGraph (2*(p-1))
    simple_graph_ramsey_number T T ≤
      max (simple_graph_ramsey_number U U) (n+2*m+3+simple_graph_ramsey_number C C) := by
  classical
  let T := even_linked_double_star p n m
  let U := even_linked_double_star (p-1) (n+2) m
  let C := cycleGraph (2*(p-1))
  let b := simple_graph_ramsey_number C C
  let N := max (simple_graph_ramsey_number U U) (n+2*m+3+b)
  change simple_graph_ramsey_number T T ≤ N
  have low : 3*(p-1)-1 ≤ b := ds1321_ramsey_recurrence_even_cycle_lower (p-1) (by omega)
  have cn : n+2*m+3+b ≤ N := le_max_right _ _
  have sn : simple_graph_ramsey_number U U ≤ N := le_max_left _ _
  apply Nat.sInf_le
  refine ⟨by omega,?_⟩
  intro G
  have ub : max (2*(n+2)+2*(p-1)-1) (n+2+2*m+3*(p-1)-1) ≤ simple_graph_ramsey_number U U :=
    even_linked_double_star_ramsey_number_ge (p-1) (n+2) m (by omega) (by omega)
  have step (K : SimpleGraph (Fin N)) (short : U.IsContained K) : T.IsContained K ∨ T.IsContained Kᶜ := by
    apply even_linked_double_star_shorter_tree_extension K p n m hp hm hmn hmp arms
      (Or.inr (by rw [Fintype.card_fin]; omega))
      (by rw [Fintype.card_fin]; omega) short
    intro S hS
    apply ds1321_ramsey_recurrence_cycle_order K (p-1) (by omega) S
    rw [Fintype.card_fin] at hS
    change b ≤ S.card; omega
  rcases simple_graph_ramsey_property_mono U U sn (ds1321_ramsey_recurrence_at_ramsey U) G with h|h
  · exact step G h
  · simpa using (step Gᶜ h).symm
