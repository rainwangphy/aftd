import AFTD.Prelude

/-!
# kneser_overlap_floor_transport

Topic: combinatorics   Node: a10bb9e15d07

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Seek an exact simultaneous criterion on changes of several ranks after the one-level tests of 93989, 94034, 94038. The three feasible floors and the gains in 94092 motivate the more general formulation.

Let l and u be natural antitone functions on subsets of a d-set with l ≤ u pointwise. Give each trace Z and rank j<m two natural costs A(Z,j), B(Z,j). The total cost at a cutoff v sums A for j below v(Z) and B otherwise. Then u minimizes cost over all antitone cutoffs at least l if and only if there is a natural r with cost(u)+r=cost(l) and an injection from all B copies into the disjoint union of the A copies and r spare positions. A cost W gives copies numbered 0 through W(Z,j)−1 at all cells with l(Z) ≤ j < m. A B copy sent to an A copy must move to a subset of its trace and a rank at most its own. The spare positions have no such restriction.
-/

open Finset in
theorem kneser_overlap_floor_transport {d m : ℕ}
    (l u : Finset (Fin d) → ℕ) (hl : Antitone l) (hu : Antitone u) (le : l ≤ u)
    (A B : Finset (Fin d) → ℕ → ℕ) :
    let atoms (W : Finset (Fin d) → ℕ → ℕ) :=
      {p : Finset (Fin d) × ℕ × ℕ // l p.1 ≤ p.2.1 ∧ p.2.1 < m ∧ p.2.2 < W p.1 p.2.1}
    let cost (v : Finset (Fin d) → ℕ) :=
      ∑ Z, ∑ j ∈ range m, if j < v Z then A Z j else B Z j
    (∀ v : Finset (Fin d) → ℕ, Antitone v → l ≤ v → cost u ≤ cost v) ↔
    ∃ (r : ℕ) (f : atoms B → (atoms A ⊕ Fin r)), cost u + r = cost l ∧
      Function.Injective f ∧ ∀ p q, f p = Sum.inl q →
        q.val.1 ⊆ p.val.1 ∧ q.val.2.1 ≤ p.val.2.1 := by
  classical
  intro atoms cost
  let V (W : Finset (Fin d) → ℕ → ℕ) (v : Finset (Fin d) → ℕ) :=
    (univ : Finset (Finset (Fin d))).biUnion fun Z =>
      (range m).biUnion fun j =>
        (range (if l Z ≤ j ∧ j < v Z then W Z j else 0)).image
          (fun i => (Z,j,i))
  have memV (W v) (p : Finset (Fin d) × ℕ × ℕ) : p ∈ V W v ↔
      (l p.1 ≤ p.2.1 ∧ p.2.1 < m ∧ p.2.2 < W p.1 p.2.1) ∧ p.2.1 < v p.1 := by
    obtain ⟨Z,j,i⟩ := p
    simp [V]
    split_ifs <;> omega
  have size (W v) : (V W v).card =
      ∑ Z, ∑ j ∈ range m, if l Z ≤ j ∧ j < v Z then W Z j else 0 := by
    unfold V
    rw [card_biUnion]
    · refine sum_congr rfl fun Z _ => ?_
      rw [card_biUnion]
      · refine sum_congr rfl fun j _ => ?_
        rw [card_image_of_injective _ (fun a b e => congrArg (fun p => p.2.2) e),card_range]
      · intro j _ k _ ne
        rw [Function.onFun,disjoint_left]
        intro y hy hz
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        obtain ⟨i',_,e⟩ := mem_image.mp hz
        exact ne (congrArg (fun p => p.2.1) e.symm)
    · intro Z _ T _ ne
      rw [Function.onFun,disjoint_left]
      intro y hy hz
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      obtain ⟨i',_,e⟩ := mem_image.mp hk
      exact ne (congrArg Prod.fst e.symm)
  let inst (W) : Fintype (atoms W) := Fintype.ofFinset (V W (fun _ => m))
    (fun p => by
      rw [memV]
      exact ⟨fun h => h.1,fun h => ⟨h,h.2.1⟩⟩)
  let Q (W) (v : Finset (Fin d) → ℕ) :=
    univ.filter (fun p : atoms W => p.val.2.1 < v p.val.1)
  have count (W v) : (Q W v).card =
      ∑ Z, ∑ j ∈ range m, if l Z ≤ j ∧ j < v Z then W Z j else 0 := by
    have eq : (Q W v).image Subtype.val = V W v := by
      ext p
      rw [memV]
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact ⟨x.property,(mem_filter.mp hx).2⟩
      · rintro ⟨h,h'⟩
        exact mem_image.mpr ⟨⟨p,h⟩,mem_filter.mpr ⟨mem_univ _,h'⟩,rfl⟩
    rw [← size,← eq,card_image_of_injective _ Subtype.val_injective]
  have balance (v) (hv : l ≤ v) : cost v + (Q B v).card = cost l + (Q A v).card := by
    rw [count, count]
    unfold cost
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun Z _ => sum_congr rfl fun j _ => ?_
    have hle : l Z ≤ v Z := hv Z
    split_ifs <;> omega
  let R (r : ℕ) (x : atoms B) (y : atoms A ⊕ Fin r) :=
    ∀ q, y = Sum.inl q → q.val.1 ⊆ x.val.1 ∧ q.val.2.1 ≤ x.val.2.1
  constructor
  · intro opt
    let r := cost l - cost u
    have er : cost u + r = cost l := Nat.add_sub_of_le (opt l hl le_rfl)
    suffices h : ∃ f : atoms B → (atoms A ⊕ Fin r), Function.Injective f ∧
        ∀ x, R r x (f x) by
      obtain ⟨f,hf,h⟩ := h
      exact ⟨r,f,er,hf,h⟩
    apply (Fintype.all_card_le_filter_rel_iff_exists_injective (R r)).mp
    intro S
    rcases S.eq_empty_or_nonempty with hS|⟨z,hz⟩
    · simp [hS]
    let v (Z : Finset (Fin d)) := max (l Z)
      (S.sup fun x => if Z ⊆ x.val.1 then x.val.2.1+1 else 0)
    have hv : Antitone v := by
      intro Z T h
      refine max_le_max (hl h) (Finset.sup_le_iff.mpr fun x hx => ?_)
      refine le_trans ?_ (Finset.le_sup (f := fun x : atoms B =>
        if Z ⊆ x.val.1 then x.val.2.1+1 else 0) hx)
      split_ifs with hT hZ
      · exact le_rfl
      · exact (hZ (Subset.trans h hT)).elim
      all_goals exact Nat.zero_le _
    have hlv : l ≤ v := fun _ => le_max_left _ _
    have left : S ⊆ Q B v := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _,lt_max_iff.mpr (.inr (Finset.lt_sup_iff.mpr
        ⟨x,hx,?_⟩))⟩
      simp
    have right : (Q A v).disjSum (univ : Finset (Fin r)) ⊆
        univ.filter (fun y => ∃ x ∈ S, R r x y) := by
      rintro (q|i) h
      · have hq : q ∈ Q A v := by simpa using h
        have hvq : q.val.2.1 < v q.val.1 := (mem_filter.mp hq).2
        have hs := (lt_max_iff.mp hvq).resolve_left (not_lt.mpr q.property.1)
        obtain ⟨x,hx,he⟩ := Finset.lt_sup_iff.mp hs
        split_ifs at he with hs'
        · refine mem_filter.mpr ⟨mem_univ _,x,hx,?_⟩
          intro q' h'
          cases h'
          exact ⟨hs',Nat.lt_succ_iff.mp he⟩
        · omega
      · exact mem_filter.mpr ⟨mem_univ _,z,hz,fun _ h' => by cases h'⟩
    refine (card_le_card left).trans (le_trans ?_ (card_le_card right))
    rw [card_disjSum,card_univ,Fintype.card_fin]
    have eq := balance v hlv
    have h := opt v hv hlv
    omega
  · rintro ⟨r,f,er,hf,h⟩ v hv hlv
    have he : ∃ g : atoms B → (atoms A ⊕ Fin r), Function.Injective g ∧
        ∀ x, R r x (g x) := ⟨f,hf,h⟩
    have bound := (Fintype.all_card_le_filter_rel_iff_exists_injective (R r)).mpr he (Q B v)
    have right : univ.filter (fun y => ∃ x ∈ Q B v, R r x y) ⊆
        (Q A v).disjSum (univ : Finset (Fin r)) := by
      rintro (q|i) hy
      · obtain ⟨x,hx,hrel⟩ := (mem_filter.mp hy).2
        obtain ⟨hsub,hlt⟩ := hrel q rfl
        have hh : q.val.2.1 < v q.val.1 :=
          lt_of_le_of_lt hlt (lt_of_lt_of_le (mem_filter.mp hx).2 (hv hsub))
        simp [Q,hh]
      · simp
    have hbound := bound.trans (card_le_card right)
    rw [card_disjSum,card_univ,Fintype.card_fin] at hbound
    have eq := balance v hlv
    omega
