import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056HammingPowerFiniteAlphabetReduction
import AFTD.Kb.Tcs.Op1056EdistEqHammingDist
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.C

/-!
# op1056_mixed_repetition_budget_obstruction

Topic: combinatorics   Node: 74d93dd076a5

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. Distribute the q-columns among unordered row pairs with at most m assignments to a pair. Compare the resulting packing of q+1 words to a maximal diagonal code of q words.

Let a be a finite list of positive alphabets, q at least two, b the number of alphabets of size q, and L the number below q. If a positive integer m satisfies q(m+L)<b and b is at most m times the number of unordered pairs among q+1 rows, the Cartesian product of the corresponding complete graphs fails to have all positive powers well-covered.
-/

private theorem pack_vs_cover {t r k l : ℕ} (a : Fin t → ℕ) (larger : k < l)
    (C : Fin k → (i : Fin t) → Fin (a i)) (D : Fin l → (i : Fin t) → Fin (a i))
    (sepC : ∀ u v, u ≠ v → r < hammingDist (C u) (C v))
    (cov : ∀ x, ∃ u, hammingDist x (C u) ≤ r)
    (sepD : ∀ u v, u ≠ v → r < hammingDist (D u) (D v)) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) r) := by
  classical
  obtain ⟨S,cardS,maxS⟩ := (op1056_indexed_code_iff_maximal_size t k r a).mp ⟨C,sepC,cov⟩
  let T := Finset.univ.image D
  have inj : Function.Injective D := by
    intro u v h; by_contra ne
    have H := sepD u v ne
    rw [h] at H; simp at H
  have cardT : T.card=l := by simp [T,Finset.card_image_of_injective _ inj]
  have ind : (simple_graph_power (cartesian_product_complete_graphs a) r).IsIndepSet (T : Set _) := by
    intro x hx y hy ne edge
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    have h := edge.2
    rw [op1056_edist_eq_hamming_dist,ENat.natCast_le_natCast] at h
    exact (not_lt_of_ge h) (sepD u v (fun e => ne (congrArg D e)))
  obtain ⟨U,sub,maxU⟩ := Finite.exists_le_maximal (p:=fun X : Finset ((i : Fin t) → Fin (a i)) =>
    (simple_graph_power (cartesian_product_complete_graphs a) r).IsIndepSet (↑X : Set ((i : Fin t) → Fin (a i)))) (a:=T) ind
  intro wc
  have := wc S U maxS maxU
  have := Finset.card_le_card sub
  omega

private theorem pair_column (q : ℕ) (p : Finset (Fin (q+1))) (card : p.card=2) :
    ∃ f : Fin (q+1) → Fin q, ∀ u v, u ≠ v → f u=f v → p={u,v} := by
  classical
  obtain ⟨b,c,bc,rfl⟩ := Finset.card_eq_two.mp card
  let A := (Finset.univ : Finset (Fin (q+1))).erase c
  have hA : Fintype.card A=q := by simp [A]
  let tag := Fintype.equivFinOfCardEq hA
  let rep (i : Fin (q+1)) : A := if h : i=c then ⟨b,by simp [A,bc]⟩ else ⟨i,by simp [A,h]⟩
  refine ⟨fun i => tag (rep i),?_⟩
  intro u v ne e
  have h := congrArg Subtype.val (tag.injective e)
  by_cases uc : u=c <;> by_cases vc : v=c
  · exact (ne (uc.trans vc.symm)).elim
  · subst u; simp [rep,vc] at h; subst v; exact Finset.pair_comm _ _
  · subst v; simp [rep,uc] at h; subst u; rfl
  · exact (ne (by simpa [rep,uc,vc] using h)).elim

theorem op1056_mixed_repetition_budget_obstruction (t q m : ℕ) (a : Fin t → ℕ) (hq : 2 ≤ q)
    (lo : ∀ i,0 < a i) (hm : 0 < m)
    (below : q*(m+(Finset.univ.filter (fun i => a i<q)).card) < (Finset.univ.filter (fun i => a i=q)).card)
    (capacity : (Finset.univ.filter (fun i => a i=q)).card ≤ (q+1).choose 2*m) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  classical
  let I := Finset.univ.filter (fun i => a i=q)
  let L := Finset.univ.filter (fun i => a i<q)
  change q*(m+L.card)<I.card at below
  change I.card ≤ _ at capacity
  have mlt : m+L.card+1 < t := by
    have H : I.card ≤ t := by simpa using Finset.card_le_univ I
    have K := Nat.mul_le_mul_right (m+L.card) hq
    omega
  let r := t-(m+L.card+1)
  let C (u : Fin q) (i : Fin t) : Fin (a i) := if h : q ≤ a i then ⟨u.val,u.isLt.trans_le h⟩ else ⟨0,lo i⟩
  let pairs := (Finset.univ : Finset (Fin (q+1))).powersetCard 2
  have cardPairs : Fintype.card pairs=(q+1).choose 2 := by simp [pairs,Finset.card_powersetCard]
  have cap : Fintype.card I ≤ Fintype.card (pairs × Fin m) := by
    rw [Fintype.card_prod,cardPairs,Fintype.card_fin,Fintype.card_coe]
    exact capacity
  obtain ⟨assignment⟩ := Function.Embedding.nonempty_of_card_le cap
  have two (p : pairs) : p.val.card=2 := (Finset.mem_powersetCard.mp p.property).2
  choose col hcol using fun p : pairs => pair_column q p.val (two p)
  let D (u : Fin (q+1)) (i : Fin t) : Fin (a i) := if h : i∈I then
      Fin.castLE (le_of_eq (Finset.mem_filter.mp h).2.symm) (col (assignment ⟨i,h⟩).1 u)
    else if hgt : q < a i then ⟨u.val,u.isLt.trans_le hgt⟩ else ⟨0,lo i⟩
  have ct (x y : (i : Fin t) → Fin (a i)) :
      (Finset.univ.filter (fun i => x i=y i)).card+hammingDist x y=t := by
    simpa [hammingDist] using Finset.card_filter_add_card_filter_not
      (s:=(Finset.univ : Finset (Fin t))) (fun i => x i=y i)
  intro wc
  apply pack_vs_cover a (show q < q+1 by omega) C D _ _ _ (wc r (by dsimp [r]; omega))
  · intro u v ne
    have sub : (Finset.univ.filter (fun i => C u i=C v i)) ⊆ L := by
      intro i hi
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      by_contra! h
      have e := congrArg Fin.val (Finset.mem_filter.mp hi).2
      exact ne (Fin.ext (by simpa [C,h] using e))
    have bound := Finset.card_le_card sub
    have d := ct (C u) (C v); dsimp [r]; omega
  · intro x
    let f (i : I) : Fin q := ⟨(x i.val).val,by rw [← (Finset.mem_filter.mp i.property).2]; exact (x i.val).isLt⟩
    have load : Fintype.card (Fin q)*(m+L.card) < Fintype.card I := by simpa using below
    obtain ⟨u,hu⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f:=f) load
    have le : (Finset.univ.filter (fun i : I => f i=u)).card ≤
        (Finset.univ.filter (fun i : Fin t => x i=C u i)).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.ext ?_⟩
        have le : q ≤ a i.val := (Finset.mem_filter.mp i.property).2.ge
        simpa [C,le,f] using congrArg (fun y : Fin q => y.val) (Finset.mem_filter.mp hi).2
      · exact fun _ _ _ _ => Subtype.ext
    have h := ct x (C u); exact ⟨u,by dsimp [r]; omega⟩
  · intro u v ne
    let E := Finset.univ.filter (fun i => D u i=D v i)
    let J := E\L
    have info (i : J) : ∃ h : i.val∈I,(assignment ⟨i.val,h⟩).1.val={u,v} := by
      obtain ⟨im,no⟩ := Finset.mem_sdiff.mp i.property
      have e := congrArg Fin.val (Finset.mem_filter.mp im).2
      have le : q ≤ a i.val := by simpa [L] using no
      by_cases h : i.val∈I
      · refine ⟨h,hcol _ u v ne (Fin.ext ?_)⟩
        simpa [D,h] using e
      · have diff : a i.val≠q := fun eq => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
        exact (ne (Fin.ext (by simpa [D,h,show q < a i.val by omega] using e))).elim
    let z (i : J) : I := ⟨i.val,(info i).choose⟩
    let f (i : J) := (assignment (z i)).2
    have inj : Function.Injective f := by
      intro i k e
      have fst : (assignment (z i)).1=(assignment (z k)).1 :=
        Subtype.ext ((info i).choose_spec.trans (info k).choose_spec.symm)
      have Z := assignment.injective (Prod.ext fst e)
      exact Subtype.ext (congrArg (fun x : I => x.val) Z)
    have small : J.card ≤ m := by simpa using Fintype.card_le_of_injective f inj
    have h := ct (D u) (D v)
    change E.card+hammingDist (D u) (D v)=t at h
    have spl := Finset.card_inter_add_card_sdiff E L
    have sub := Finset.card_le_card (Finset.inter_subset_right (s₁:=E) (s₂:=L))
    change (E∩L).card+J.card=E.card at spl
    dsimp [r]; omega
