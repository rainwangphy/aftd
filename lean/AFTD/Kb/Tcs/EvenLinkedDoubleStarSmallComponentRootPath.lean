import AFTD.Prelude
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F

/-!
# even_linked_double_star_small_component_root_path

Topic: combinatorics   Node: c1d69dcca24d

Provenance: helper lemma. https://arxiv.org/abs/2611.19632; structural lemma for OP-1853.

In a finite graph of order at most 2n−3, take t≥2 roots from a set S of at least t vertices, contained in B. If each member of S has degree at least n+t−2, a simple path starting in S visits at least t members of B.
-/

open SimpleGraph Classical
open scoped BigOperators

private theorem ds1310_small_component_root_path_embed_fin {V : Type*} (S : Finset V) (k : ℕ) (h : k ≤ S.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ S := by
  classical
  have he : Nonempty (Fin k ↪ ↥S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

private theorem ds1310_small_component_root_path_greedy {V : Type*} [DecidableEq V] {k : ℕ}
    (pool : Fin k → Finset V) (h : ∀ i, i.val < (pool i).card) :
    ∃ f : Fin k ↪ V, ∀ i, f i ∈ pool i := by
  induction k with
  | zero => exact ⟨Function.Embedding.ofIsEmpty, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih (fun i => pool i.castSucc) (fun i => h i.castSucc)
    have hcard : (Finset.univ.map f).card < (pool (Fin.last k)).card := by
      simpa using h (Fin.last k)
    obtain ⟨z,hz,hnew⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hnot : z ∉ Set.range f := by
      rintro ⟨i,rfl⟩; exact hnew (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    refine ⟨⟨Fin.snoc f z,Fin.snoc_injective_of_injective f.injective hnot⟩,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hz
    · simpa using hf j

private theorem ds1310_small_component_root_path_alt_path {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (B S D : Finset V)
    (t : ℕ) (ht : 2 ≤ t) (X : Fin t ↪ V) (hX : ∀ i, X i ∈ S) (hSB : S ⊆ B)
    (hdis : ∀ i, X i ∉ D)
    (hpair : ∀ i j, t-1 ≤ ((D.filter (G.Adj (X i))) ∩ (D.filter (G.Adj (X j)))).card) :
    ∃ s ∈ S, ∃ z, ∃ P : G.Walk s z, P.IsPath ∧ t ≤ (P.support.toFinset∩B).card := by
  classical
  let E (i : Fin (t-1)) := (D.filter (G.Adj (X ⟨i.val,by omega⟩))) ∩
    (D.filter (G.Adj (X ⟨i.val+1,by omega⟩)))
  obtain ⟨Y,hY⟩ := ds1310_small_component_root_path_greedy E (fun i => lt_of_lt_of_le i.isLt (hpair _ _))
  have hn (i j) : X i ≠ Y j := fun he => hdis i (he ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp (hY j)).1).1)
  let F (i : Fin (2*t-1)) := if h : i.val%2=0 then X ⟨i.val/2,by omega⟩ else Y ⟨i.val/2,by omega⟩
  have hf : Function.Injective F := by
    intro i j he; unfold F at he; split at he <;> split at he
    · have h := congrArg Fin.val (X.injective he); apply Fin.ext; dsimp at h; omega
    · exact (hn _ _ he).elim
    · exact (hn _ _ he.symm).elim
    · have h := congrArg Fin.val (Y.injective he); apply Fin.ext; dsimp at h; omega
  let L := List.ofFn F
  have hl : L ≠ [] := by intro h; have hh := congrArg List.length h; simp [L] at hh; omega
  have had : L.IsChain G.Adj := by
    apply List.isChain_ofFn.mpr
    intro i hi
    dsimp [F]
    split <;> split
    · omega
    · have hei : (i+1)/2=i/2 := by omega
      rw [show (⟨(i+1)/2,by omega⟩ : Fin (t-1)) = ⟨i/2,by omega⟩ from Fin.ext hei]
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hY ⟨i/2,by omega⟩)).1).2
    · have hei : (i+1)/2=i/2+1 := by omega
      rw [show (⟨(i+1)/2,by omega⟩ : Fin t) = ⟨i/2+1,by omega⟩ from Fin.ext hei]
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hY ⟨i/2,by omega⟩)).2).2.symm
    · omega
  let P := Walk.ofSupport L hl had
  have hsup : P.support=L := Walk.support_ofSupport hl had
  have hf0 : L.head hl = X ⟨0,by omega⟩ := by
    rw [List.head_eq_getElem]; simp [L,F]
  have hsub : Finset.univ.map X ⊆ P.support.toFinset∩B := by
    intro v hv; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    refine Finset.mem_inter.mpr ⟨?_,hSB (hX i)⟩
    rw [hsup,List.mem_toFinset]
    apply List.mem_ofFn.mpr
    exact ⟨⟨2*i.val,by omega⟩,by simp [F,Nat.mul_comm]⟩
  refine ⟨_,hf0 ▸ hX _,_,P,Walk.IsPath.mk' (by rw [hsup]; exact List.nodup_ofFn_ofInjective hf),?_⟩
  simpa using Finset.card_le_card hsub

theorem even_linked_double_star_small_component_root_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B S : Finset V) (n t : ℕ) (ht : 2 ≤ t)
    (hN : Fintype.card V+3 ≤ 2*n) (hSB : S ⊆ B) (hSc : t ≤ S.card)
    (hdeg : ∀ s ∈ S, n+t-2 ≤ G.degree s) :
    ∃ s ∈ S, ∃ z, ∃ P : G.Walk s z, P.IsPath ∧ t ≤ (P.support.toFinset∩B).card := by
  classical
  obtain ⟨X,hX⟩ := ds1310_small_component_root_path_embed_fin S t (by omega)
  let T := Finset.univ.map X
  have hT (i) : X i ∈ T := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hTc : T.card=t := by simp [T]
  apply ds1310_small_component_root_path_alt_path G B S Tᶜ t ht X hX hSB (fun i h => Finset.mem_compl.mp h (hT i))
  intro i j
  have hCc := Finset.card_compl_add_card T
  have hbd (q) : n+t-2 ≤ (Tᶜ.filter (G.Adj (X q))).card+t := by
    have hs : G.neighborFinset (X q) ⊆ Tᶜ.filter (G.Adj (X q)) ∪ T := by
      intro w hw; by_cases ht : w ∈ T
      · exact Finset.mem_union_right _ ht
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr ht,(G.mem_neighborFinset _ _).mp hw⟩)
    have h1 := Finset.card_le_card hs
    rw [G.card_neighborFinset_eq_degree] at h1
    have h2 := Finset.card_union_le (Tᶜ.filter (G.Adj (X q))) T
    have h3 := hdeg _ (hX q); omega
  have h1 := hbd i; have h2 := hbd j
  have hc := Finset.card_inter_add_card_union (Tᶜ.filter (G.Adj (X i))) (Tᶜ.filter (G.Adj (X j)))
  have hsub := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (G.Adj (X i)) Tᶜ) (Finset.filter_subset (G.Adj (X j)) Tᶜ))
  omega
