import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.TreeMetricHullOfAllTerminals
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreLeafSpan

/-!
# fixed_core_hull_record_coupling

Topic: graphs   Node: 7787b5b54815

Provenance: helper lemma. Finite extraction of the terminal mass flags in arXiv:2612.02091v1, Corollary 4.6.

Given two placements with equal full original leaf-length histograms, there is a bijection between their complete labelled leaf permutations which preserves the cardinality of the attachment-site hull at every prefix, including the empty and singleton prefixes.
-/

open Finset SimpleGraph

theorem tree_metric_hull_mono {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Monotone (tree_metric_hull G) := by
  intro s t h x hx
  obtain ⟨a,ha,b,hb,hh⟩ := tree_metric_hull_mem.mp hx
  exact tree_metric_hull_mem.mpr ⟨a,h ha,b,h hb,hh⟩

theorem tree_metric_hull_insert_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ht : G.IsTree) {s : Finset V} {x : V} :
    tree_metric_hull G (insert x s) = tree_metric_hull G s ↔ x ∈ tree_metric_hull G s := by
  classical
  constructor
  · intro h
    rw [←h]
    exact tree_metric_hull_extensive _ _ (mem_insert_self _ _)
  · intro hx
    have hs : s.Nonempty := by
      obtain ⟨v,hv,_⟩ := tree_metric_hull_mem.mp hx
      exact ⟨v,hv⟩
    refine Finset.Subset.antisymm ?_ (tree_metric_hull_mono G (subset_insert _ _))
    apply tree_metric_hull_le_connected ht (tree_metric_hull_connected ht hs)
    exact insert_subset hx (tree_metric_hull_extensive _ _)


theorem tree_metric_hull_insert_congr {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ht : G.IsTree) {s t : Finset V} (h : tree_metric_hull G s = tree_metric_hull G t) (x : V) :
    tree_metric_hull G (insert x s) = tree_metric_hull G (insert x t) := by
  have sub (a b : Finset V) (e : tree_metric_hull G a = tree_metric_hull G b) :
      tree_metric_hull G (insert x a) ⊆ tree_metric_hull G (insert x b) := by
    apply tree_metric_hull_le_connected ht (tree_metric_hull_connected ht (insert_nonempty _ _))
    apply insert_subset (tree_metric_hull_extensive _ _ (mem_insert_self _ _))
    calc a ⊆ tree_metric_hull G a := tree_metric_hull_extensive _ _
         _ = tree_metric_hull G b := e
         _ ⊆ _ := tree_metric_hull_mono G (subset_insert _ _)
  exact Finset.Subset.antisymm (sub _ _ h) (sub _ _ h.symm)

theorem terminal_flag_histogram_relabel {I V : Type*} [Fintype I] [DecidableEq V]
    (f g : I → V) (h : ∀ z, (univ.filter fun i => f i = z).card =
      (univ.filter fun i => g i = z).card) :
    ∃ e : Equiv.Perm I, ∀ i, g (e i) = f i := by
  classical
  have cards (z : V) : Fintype.card {i // f i = z} = Fintype.card {i // g i = z} := by
    simpa only [Fintype.card_subtype] using h z
  let E (z : V) := Fintype.equivOfCardEq (cards z)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e,fun i => (E (f i) ⟨i,rfl⟩).property⟩
open Finset SimpleGraph

noncomputable def coreDrawPrefix {V : Type*} [DecidableEq V] {m : ℕ} (a : Fin m → V) (j : ℕ) :
    Finset V := (univ.filter (fun i : Fin m => i.val < j)).image a

theorem coreDrawPrefix_mem {V : Type*} [DecidableEq V] {m : ℕ} (a : Fin m → V) (j : ℕ) (x : V) :
    x ∈ coreDrawPrefix a j ↔ ∃ i, i.val < j ∧ a i=x := by simp [coreDrawPrefix]

theorem coreDrawPrefix_mono {V : Type*} [DecidableEq V] {m : ℕ} (a : Fin m → V) :
    Monotone (coreDrawPrefix a) := by
  intro i j hij x hx
  obtain ⟨k,hk,rfl⟩ := (coreDrawPrefix_mem ..).mp hx
  exact (coreDrawPrefix_mem ..).mpr ⟨k,lt_of_lt_of_le hk hij,rfl⟩

theorem coreDrawPrefix_step {V : Type*} [DecidableEq V] {m : ℕ} (a : Fin m → V) (j : Fin m) :
    coreDrawPrefix a (j.val+1) = insert (a j) (coreDrawPrefix a j.val) := by
  ext x
  simp only [coreDrawPrefix_mem,mem_insert]
  constructor
  · rintro ⟨i,h,rfl⟩
    by_cases hij : i=j
    · exact Or.inl (hij ▸ rfl)
    · exact Or.inr ⟨i,by have hne : i.val≠j.val := fun he => hij (Fin.ext he); omega,rfl⟩
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨j,by omega,rfl⟩
    · exact ⟨i,by omega,rfl⟩

noncomputable def coreDrawHull {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (G : SimpleGraph V) (a : Fin m → V) (j : ℕ) := tree_metric_hull G (coreDrawPrefix a j)

theorem coreDrawHull_zero {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (G : SimpleGraph V)
    (a : Fin m → V) : coreDrawHull G a 0 = ∅ := by
  ext x
  simp [coreDrawHull,tree_metric_hull_mem,coreDrawPrefix_mem]

theorem coreDrawHull_mono {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (G : SimpleGraph V)
    (a : Fin m → V) : Monotone (coreDrawHull G a) :=
  (tree_metric_hull_mono G).comp (coreDrawPrefix_mono a)

theorem coreDrawHull_hold {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {G : SimpleGraph V}
    (ht : G.IsTree) (a : Fin m → V) (j : Fin m) :
    coreDrawHull G a (j.val+1) = coreDrawHull G a j.val ↔ a j ∈ coreDrawHull G a j.val := by
  unfold coreDrawHull
  rw [coreDrawPrefix_step,tree_metric_hull_insert_iff ht]

theorem coreDrawHull_size_hold {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {G : SimpleGraph V}
    (ht : G.IsTree) (a : Fin m → V) (j : Fin m) :
    (coreDrawHull G a (j.val+1)).card = (coreDrawHull G a j.val).card ↔ a j ∈ coreDrawHull G a j.val := by
  rw [←coreDrawHull_hold ht]
  exact ⟨fun he => (eq_of_subset_of_card_le (coreDrawHull_mono G a (Nat.le_succ _)) he.le).symm,
    fun he => congrArg card he⟩

theorem coreDrawHull_first {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {G : SimpleGraph V} (ht : G.IsTree) (a : Fin m → V) (hm : 0 < m) :
    coreDrawHull G a 1 = {a ⟨0,hm⟩} := by
  have hP : coreDrawPrefix a 1 = {a ⟨0,hm⟩} := by
    ext x
    simp only [coreDrawPrefix_mem,mem_singleton]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact congrArg a (Fin.ext (by simp; omega))
    · rintro rfl; exact ⟨⟨0,hm⟩,by simp,rfl⟩
  ext x
  simp only [coreDrawHull,hP,tree_metric_hull_mem,mem_singleton,exists_eq_left,SimpleGraph.dist_self]
  constructor
  · intro h
    apply (ht.connected.dist_eq_zero_iff).mp
    omega
  · rintro rfl; simp

open Finset SimpleGraph in
theorem fixed_core_hull_record_coupling {v m : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (a b : Fin m → Fin v)
    (hlaw : ∀ w, fixed_core_record_count G a w = fixed_core_record_count G b w) :
    ∃ E : Equiv.Perm (Equiv.Perm (Fin m)), ∀ p j, j ≤ m →
      (coreDrawHull G (fun i => b (E p i)) j).card = (coreDrawHull G (fun i => a (p i)) j).card := by
  classical
  let F (c : Fin m → Fin v) (p : Equiv.Perm (Fin m)) := fixed_core_leaf_span G c p
  have cards (w : ℕ → ℕ) : (univ.filter fun p => F a p = w).card =
      (univ.filter fun p => F b p = w).card := by
    by_cases hw : ∀ j, ¬(2 ≤ j ∧ j ≤ m) → w j=0
    · have hF (c : Fin m → Fin v) (p : Equiv.Perm (Fin m)) :
          F c p = w ↔ ∀ j, 2 ≤ j → j ≤ m → fixed_core_leaf_span G c p j = w j := by
        constructor
        · intro h j _ _; exact congrFun h j
        · intro h
          funext j
          by_cases hj : 2 ≤ j ∧ j ≤ m
          · exact h j hj.1 hj.2
          · simp [F,fixed_core_leaf_span,hj,hw j hj]
      simpa only [fixed_core_record_count,←hF] using hlaw w
    · have hF (c : Fin m → Fin v) (p : Equiv.Perm (Fin m)) : F c p ≠ w := by
        rintro rfl
        apply hw
        intro j hj
        simp [F,fixed_core_leaf_span,hj]
      simp [hF]
  obtain ⟨E,hE⟩ := terminal_flag_histogram_relabel (F a) (F b) cards
  refine ⟨E,?_⟩
  intro p j hj
  rcases j with _|j
  · simp [coreDrawHull_zero]
  rcases j with _|j
  · simp [coreDrawHull_first ht _ hj]
  have e := congrFun (hE p) (j+2)
  change fixed_core_leaf_span G b (E p) (j+2) = fixed_core_leaf_span G a p (j+2) at e
  rw [fixed_core_leaf_span_metric_hull G ht _ _ _ (by omega) hj,
      fixed_core_leaf_span_metric_hull G ht _ _ _ (by omega) hj] at e
  have pos (c : Fin m → Fin v) (r : Equiv.Perm (Fin m)) :
      0 < (coreDrawHull G (fun i => c (r i)) (j+2)).card := by
    apply card_pos.mpr
    refine ⟨c (r ⟨0,by omega⟩),tree_metric_hull_extensive _ _ ((coreDrawPrefix_mem ..).mpr ?_)⟩
    exact ⟨⟨0,by omega⟩,by simp,rfl⟩
  change j+2+((coreDrawHull G (fun i => b (E p i)) (j+2)).card-1)=
    j+2+((coreDrawHull G (fun i => a (p i)) (j+2)).card-1) at e
  change (coreDrawHull G (fun i => b (E p i)) (j+2)).card =
    (coreDrawHull G (fun i => a (p i)) (j+2)).card
  have he := Nat.add_left_cancel e
  have ha := pos a p
  have hb := pos b (E p)
  omega
