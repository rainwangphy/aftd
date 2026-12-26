import AFTD.Prelude
import AFTD.Kb.Tcs.Op1058Sun
import AFTD.Kb.Tcs.Op1058Split
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered

/-!
# op1058_first_power

Topic: graphs   Node: 02ade499ac43

Provenance: helper lemma. Proof of the counterexample to OP-1058, arXiv:2611.03956 Question 1.1.

The Cartesian product of the three-sun, the two-vertex complete graph and the split graph, followed by the complete graph of order 65536, is well-covered.
-/

private theorem op1058_first_power_large_label
    {V : Type*} [Fintype V] (A : SimpleGraph V)
    [∀ x, Fintype (A.neighborSet x)]
    (M : ℕ) (hM : ∀ x, A.degree x < M) :
    simple_graph_is_well_covered (A □ (⊤ : SimpleGraph (Fin M))) := by
  classical
  let F := A □ (⊤ : SimpleGraph (Fin M))
  suffices hall : ∀ s : Finset (V × Fin M),
      Maximal (fun u : Finset (V × Fin M) => F.IsIndepSet (u : Set _)) s →
      s.card = Fintype.card V from
    fun s t hs ht => (hall s hs).trans (hall t ht).symm
  intro s hs
  have hind := (SimpleGraph.isIndepSet_iff _).mp hs.1
  have hi : Set.InjOn Prod.fst (s : Set (V × Fin M)) := by
    intro p hp q hq he
    by_contra hn
    exact hind hp hq hn (Or.inr ⟨fun he' => hn (Prod.ext he he'), he⟩)
  rw [← Finset.card_image_of_injOn hi, ← Finset.card_univ]
  suffices h : s.image Prod.fst = Finset.univ by rw [h]
  apply Finset.eq_univ_iff_forall.mpr
  intro x
  by_contra hx
  have hmiss : ∀ p ∈ s, x ≠ p.1 := fun p hp e =>
    hx (Finset.mem_image.mpr ⟨p, hp, e.symm⟩)
  have blocked : ∀ i : Fin M, ∃ y : A.neighborSet x, (y.val, i) ∈ s := by
    intro i
    by_contra hn
    have noedge : ∀ p ∈ s, ¬ F.Adj (x, i) p := by
      rintro ⟨y, j⟩ hp (⟨hxy, hij⟩ | ⟨_, he⟩)
      · change i = j at hij
        subst j
        exact hn ⟨⟨y, hxy⟩, hp⟩
      · exact hmiss _ hp he
    have hins : F.IsIndepSet ((insert (x, i) s : Finset _) : Set _) := by
      rw [Finset.coe_insert, SimpleGraph.isIndepSet_iff, Set.pairwise_insert]
      exact ⟨hind, fun p hp _ => ⟨noedge p hp, fun h => noedge p hp h.symm⟩⟩
    exact hmiss (x, i) (hs.2 hins (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)) rfl
  choose f hf using blocked
  have hinj : Function.Injective f := by
    intro i j hij
    exact congrArg Prod.snd (hi (hf i) (hf j) (congrArg Subtype.val hij))
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree] at hle
  exact (hM x).not_ge hle

private theorem op1058_split_degree
    (x : (Fin 128 × Fin 128) ⊕ (Fin 128 × Fin 16384))
    [Fintype (op1058_split.neighborSet x)] :
    op1058_split.degree x ≤ 49152 := by
  classical
  let c : Fin 128 × Fin 128 := Sum.elim id (fun _ => (0, 0)) x
  let f : (Fin 128 × Fin 128) ⊕ (Bool × Fin 16384) →
      (Fin 128 × Fin 128) ⊕ (Fin 128 × Fin 16384) :=
    Sum.elim Sum.inl (fun y => Sum.inr (if y.1 then c.1 else c.2, y.2))
  have hsub : ∀ y : op1058_split.neighborSet x, ∃ i, f i = y.val := by
    rintro ⟨y, h⟩
    change op1058_split.Adj x y at h
    rcases y with y | ⟨i, j⟩
    · exact ⟨Sum.inl y, rfl⟩
    · cases x with
      | inr z => exact False.elim h
      | inl z =>
        change i = z.1 ∨ i = z.2 at h
        rcases h with rfl | rfl
        · exact ⟨Sum.inr (true, j), rfl⟩
        · exact ⟨Sum.inr (false, j), rfl⟩
  choose g hg using hsub
  have hinj : Function.Injective g := by
    intro y z hyz
    exact Subtype.ext ((hg y).symm.trans ((congrArg f hyz).trans (hg z)))
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  refine (Fintype.card_le_of_injective g hinj).trans ?_
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]

theorem op1058_first_power :
    simple_graph_is_well_covered
      ((op1058_sun □ ((⊤ : SimpleGraph (Fin 2)) □ op1058_split)) □
        (⊤ : SimpleGraph (Fin 65536))) := by
  classical
  apply op1058_first_power_large_label
  intro x
  rw [SimpleGraph.degree_boxProd, SimpleGraph.degree_boxProd]
  have hs := op1058_sun.degree_lt_card_verts x.1
  have hk := (⊤ : SimpleGraph (Fin 2)).degree_lt_card_verts x.2.1
  have hl := op1058_split_degree x.2.2
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hs
  rw [Fintype.card_fin] at hk
  omega
