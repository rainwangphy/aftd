import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleCompleteSweep
import AFTD.Kb.GameTheoryEconomics.BalancedTripleDisjointNoFive
import AFTD.Kb.GameTheoryEconomics.BalancedTriplePivotDichotomy
import AFTD.Kb.GameTheoryEconomics.BalancedTripleNoFiveSweep

/-!
# balanced_triple_isolated_five

Topic: fair_division   Node: 645f22459076

Provenance: helper lemma. IN-3445, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7. Towards balanced_triple_disjoint_rank_single_bad for four items per owner. An isolation certificate at the two matching ranks, including any one neutral row. See induction3445.md.

Let H,L be disjoint families of triples of 4n points for n positive, each of matching number less than n. There are n disjoint triples outside L with this property. If e is one of them and d,u are distinct unused points such that all triples of e with d adjoined and all triples of e with u adjoined are in H, then for every selected triple f outside H, among triples disjoint from all selected rows other than e and f, the members of H are exactly the triples of the five-set e with d and u adjoined.
-/

open Finset Pivot3290 Frozen3369
set_option maxHeartbeats 1200000

namespace Local3445
variable {α : Type} [Fintype α] [DecidableEq α]
variable {H : Finset α → Prop} {e C : Finset α} {M : Family α}

lemma confined (hm : optimal H (spare M) M) (he : e ∈ M)
    (sub : C ⊆ e ∪ spare M) (sz : C.card = 5) (hi : ∀ Y ⊆ C, Y.card = 3 → H Y)
    (T : Finset α) (ht : T ⊆ e ∪ spare M) (ct : T.card = 3) (high : H T) : T ⊆ C := by
  by_contra bad
  have lt : (C ∩ T).card < T.card := by
    refine card_lt_card ⟨inter_subset_right,?_⟩
    exact fun back => bad (back.trans inter_subset_left)
  have size := card_sdiff_add_card_inter C T
  obtain ⟨Y,ys,cy⟩ := exists_subset_card_eq (show 3 ≤ (C \ T).card by omega)
  have yc : Y ⊆ C := ys.trans sdiff_subset
  exact augOne hm he ht (yc.trans sub) ct cy (disjoint_sdiff.mono_right ys)
    high (hi _ yc cy)

lemma drop {n : ℕ} (hn : n ≤ M.card)
    (ok : ∀ e ∈ M, e.card = 3 ∧ H e) (ap : apart M)
    (need : ∀ N : Family α, (∀ e ∈ N, e.card = 3 ∧ H e) → apart N →
      n ≤ N.card → e ∈ N) :
    e ∈ M ∧ M.card = n ∧ optimal (fun t => H t ∧ t ≠ e) (spare (M.erase e)) (M.erase e) := by
  have he := need M ok ap hn
  have bound (N : Family α) (row : ∀ t ∈ N, t.card = 3 ∧ (H t ∧ t ≠ e))
      (a : apart N) : N.card < n := by
    by_contra! hc
    have h := need N (fun t ht => ⟨(row t ht).1,(row t ht).2.1⟩) a hc
    exact (row _ h).2.2 rfl
  have row (t) (ht : t ∈ M.erase e) : t.card = 3 ∧ (H t ∧ t ≠ e) := by
    obtain ⟨ne,h⟩ := mem_erase.mp ht
    exact ⟨(ok _ h).1,(ok _ h).2,ne⟩
  have a : apart (M.erase e) := fun x hx y hy => ap x (mem_erase.mp hx).2 y (mem_erase.mp hy).2
  have small := bound _ row a
  have card := card_erase_add_one he
  refine ⟨he,by omega,?_,a,?_⟩
  · intro t ht
    exact ⟨(row t ht).1,(row t ht).2,disjoint_right.mpr fun z hz => (unused z _).mp hz _ ht⟩
  · intro N h g
    have := bound N h g
    omega

end Local3445

theorem balanced_triple_isolated_five (n : ℕ) (hn : 0 < n)
    (H L : Finset (Fin (4*n)) → Prop)
    (sep : ∀ e : Finset (Fin (4*n)), e.card = 3 → H e → ¬ L e)
    (rank : ∀ P, P = H ∨ P = L → ∀ M : Finset (Finset (Fin (4*n))),
      (∀ e ∈ M, e.card = 3 ∧ P e) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card < n) :
    ∃ M : Finset (Finset (Fin (4*n))), M.card = n ∧
      (∀ e ∈ M, e.card = 3 ∧ ¬ L e) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      ∀ e ∈ M, ∀ d u : Fin (4*n), (∀ g ∈ M, d ∉ g) → (∀ g ∈ M, u ∉ g) → d ≠ u →
        (∀ T ⊆ insert d e, T.card = 3 → H T) →
        (∀ T ⊆ insert u e, T.card = 3 → H T) →
        ∀ f ∈ M, ¬ H f → ∀ T : Finset (Fin (4*n)), T.card = 3 →
          (∀ g ∈ M, g ≠ e → g ≠ f → Disjoint T g) →
          (H T ↔ T ⊆ insert d (insert u e)) := by
  classical
  let V := Fin (4*n)
  let allow (K : Family V) (e : Finset V) := H e ∨ e ∈ K
  let feasible (K : Family V) := (∀ e ∈ K, ¬ L e) ∧
    ∃ A : Family V, (∀ e ∈ A, e.card = 3 ∧ allow K e) ∧ apart A ∧ n ≤ A.card
  let R := (univ : Finset (Family V)).filter feasible
  have start : R.Nonempty := by
    obtain ⟨B,cb,ok,ap,-⟩ := balanced_triple_disjoint_no_five n hn (fun _ => False) L
      (by simp) (by
        intro P h D a b
        rcases h with rfl|rfl
        · have : D = ∅ := eq_empty_of_forall_notMem fun e he => (a e he).2
          simpa [this] using hn
        · exact rank P (.inr rfl) D a b)
      (by
        intro A ca
        obtain ⟨T,s,c⟩ := exists_subset_card_eq (show 3 ≤ A.card by omega)
        exact ⟨T,s,c,by simp⟩)
    exact ⟨B,mem_filter.mpr ⟨mem_univ _,fun e he => (ok e he).2,
      B,fun e he => ⟨(ok e he).1,.inr he⟩,ap,cb.ge⟩⟩
  obtain ⟨K,k,minK⟩ := exists_min_image R card start
  obtain ⟨low,B,ok,ap,cb⟩ := (mem_filter.mp k).2
  have essential (f : Finset V) (hf : f ∈ K) (D : Family V)
      (row : ∀ t ∈ D, t.card = 3 ∧ allow K t) (a : apart D) (c : n ≤ D.card) :
      f ∈ D ∧ ¬ H f := by
    by_contra! bad
    have mem : K.erase f ∈ R := by
      refine mem_filter.mpr ⟨mem_univ _,fun t ht => low t (mem_erase.mp ht).2,D,?_,a,c⟩
      intro t ht
      refine ⟨(row _ ht).1,?_⟩
      by_cases ne : t = f
      · subst t
        exact .inl (bad ht)
      exact (row t ht).2.imp_right (fun h => mem_erase.mpr ⟨ne,h⟩)
    have := minK _ mem
    have := card_erase_add_one hf
    omega
  obtain ⟨M,good,dis,mx,sweep⟩ := balanced_triple_complete_sweep (allow K)
  have lb := cb.trans (mx B ok ap)
  have drop (f : Finset V) (hf : f ∈ K) :=
    Local3445.drop lb good dis (fun D r a c => (essential f hf D r a c).1)
  obtain ⟨f,hf⟩ : K.Nonempty := by
    by_contra none
    have h := rank H (.inl rfl) M (by
      intro t ht
      exact ⟨(good _ ht).1,(good _ ht).2.resolve_right fun h => none ⟨t,h⟩⟩) dis
    omega
  refine ⟨M,(drop _ hf).2.1,?_,dis,?_⟩
  · intro e he
    obtain ⟨ce,h⟩ := good e he
    exact ⟨ce,h.elim (sep e ce) (low e)⟩
  intro e he d u hd hu du td tu f hf nf T ct off
  have inK := (good _ hf).2.resolve_left nf
  have ce := (good _ he).1
  have eh := td e (subset_insert _ _) ce
  have ne : e ≠ f := by rintro rfl; exact nf eh
  let C := insert d (insert u e)
  have sz : C.card = 5 := by simp [C,du,hd _ he,hu _ he,ce]
  have full (Y : Finset V) (sy : Y ⊆ C) (cy : Y.card = 3) : H Y := by
    have h := sweep e he d u hd hu du (fun t s c => .inl (td t s c))
      (fun t s c => .inl (tu t s c)) Y sy cy
    refine h.resolve_right ?_
    intro yk
    obtain ⟨ym,ny⟩ := essential Y yk M good dis lb
    have ys : Y ⊆ e := by
      intro a ha
      exact (mem_insert.mp ((mem_insert.mp (sy ha)).resolve_left
        (by rintro rfl; exact hd _ ym ha))).resolve_left (by rintro rfl; exact hu _ ym ha)
    exact ny ((eq_of_subset_of_card_le ys (by omega)).symm ▸ eh)
  refine ⟨?_, fun sub => full T sub ct⟩
  intro ht
  have em : e ∈ M.erase f := mem_erase.mpr ⟨ne,he⟩
  have sub : C ⊆ e ∪ spare (M.erase f) := by
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact mem_union_right _ ((unused _ _).mpr (fun g hg => hd g (mem_erase.mp hg).2))
    rcases mem_insert.mp h with rfl|h
    · exact mem_union_right _ ((unused _ _).mpr (fun g hg => hu g (mem_erase.mp hg).2))
    exact mem_union_left _ h
  refine Local3445.confined (drop _ inK).2.2 em sub sz
    (fun Y s c => ⟨.inl (full Y s c),by rintro rfl; exact nf (full _ s c)⟩)
    T ?_ ct ⟨.inl ht,by rintro rfl; exact nf ht⟩
  intro a ha
  by_cases ae : a ∈ e
  · exact mem_union_left _ ae
  refine mem_union_right _ ((unused _ _).mpr ?_)
  intro g hg
  obtain ⟨gf,gm⟩ := mem_erase.mp hg
  by_cases ge : g = e
  · exact ge.symm ▸ ae
  exact disjoint_left.mp (off _ gm ge gf) ha
