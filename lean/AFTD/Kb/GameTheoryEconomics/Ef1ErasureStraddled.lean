import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1ItemExtensionCriterion
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_erasure_straddled

Topic: fair_division   Node: 6e3d7f38f5c1

Provenance: helper lemma. Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Helper toward ef1_arbitrary_valuations_four_agents. Sharp obstruction to the fixed-erasure conclusion of ef1_one_item_two_layers when the common-layer assumptions are removed. Experiments 89463, 89507, 89521 and 89524.

For every n at least four and two distinct distinguished items g and c among n+1 items, give all n observers the same valuation. A bundle containing c scores 2 if it is a singleton and 5 otherwise. Without c, a bundle of size at least n scores 5, a bundle of size 3 through n−1 scores 3, a singleton or pair containing g scores 1, empty scores 4, and all remaining sets score 0. A valid assignment gives every item to exactly one observer and satisfies EF1 with at most one deletion total per comparison. There is a valid assignment. In every valid assignment the holder h of g is different from the holder j of c, the bundle of h is a singleton, and j holds two or three items. Some bundle has score strictly below the score of the bundle of h after removing g, which in turn is strictly below the score of the bundle of j.
-/

namespace EfFork
open Finset EfVacant EfRestore
variable {n : ℕ} {g c : Fin (n+1)}
def val {n : ℕ} (g c : Fin (n+1)) (X : Bag (n+1)) : ℕ :=
  if c ∈ X then (if X.card = 1 then 2 else 5)
  else if n ≤ X.card then 5
  else if 3 ≤ X.card then 3
  else if g ∈ X then 1
  else if X.card = 0 then 4 else 0

def valid (g c : Fin (n+1)) (A : Parts n (n+1)) :=
  Full A ∧ ∀ i j, Test (val g c) (A i) (A j)
end EfFork


namespace EfFork
open Finset EfVacant EfRestore

lemma tally {n : ℕ} (A : Parts n (n+1)) (q : Full A) :
    (∑ i, (A i).card) = n+1 := by
  have hd : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint A := by
    intro i _ j _ ne
    exact EfRestore.apart q ne
  have hu : univ.biUnion A = univ := by
    ext x
    obtain ⟨i, hi, _⟩ := q x
    exact iff_of_true (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩) (mem_univ _)
  have h := card_biUnion hd
  rw [hu, card_univ, Fintype.card_fin] at h
  exact h.symm

lemma sizes {n : ℕ} (A : Parts n (n+1)) (q : Full A) (nz : ∀ i, (A i).Nonempty) :
    ∃ p, (A p).card = 2 ∧ ∀ j, j ≠ p → (A j).card = 1 := by
  have ht := tally A q
  have hp : ∃ p, 1 < (A p).card := by
    by_contra! h
    have hl : (∑ i, (A i).card) ≤ ∑ _i : Fin n, (1 : ℕ) :=
      sum_le_sum fun i _ => h i
    rw [ht] at hl
    simp at hl
  obtain ⟨p, hp⟩ := hp
  let d (i : Fin n) := 1 + if i = p then 1 else 0
  have hle : ∀ i ∈ (univ : Finset (Fin n)), d i ≤ (A i).card := by
    intro i _
    by_cases h : i = p
    · subst i
      simpa [d] using Nat.succ_le_of_lt hp
    · simpa [d, h] using Nat.succ_le_of_lt (Finset.card_pos.mpr (nz i))
  have hd : (∑ i, d i) = ∑ i, (A i).card := by
    rw [ht]
    simp [d, sum_add_distrib]
  have eq (i : Fin n) : (A i).card = d i :=
    ((sum_eq_sum_iff_of_le hle).mp hd i (mem_univ _)).symm
  refine ⟨p, by simp [eq, d], fun j hj => ?_⟩
  simp [eq, d, hj]

end EfFork

namespace EfFork

open Finset EfVacant EfRestore

lemma exampleExists {n : ℕ} (hn : 4 ≤ n) (g c : Fin (n+1)) (gc : g ≠ c) :
    ∃ A : Parts n (n+1), valid g c A := by
  classical
  let U : Bag (n+1) := univ.erase c
  have hU : U.card = n := by
    unfold U
    simp only [card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have hg : g ∈ U := mem_erase.mpr ⟨gc, mem_univ _⟩
  have hpos : 0 < (U.erase g).card := by
    rw [card_erase_of_mem hg, hU]
    omega
  obtain ⟨d, hd⟩ := card_pos.mp hpos
  obtain ⟨dg, du⟩ := mem_erase.mp hd
  have dc : d ≠ c := (mem_erase.mp du).1
  let e : Fin n ≃ ↥U := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, hU])
  let b : Fin n → Fin (n+1) := fun i => (e i).val
  have inj : Function.Injective b := fun _ _ h => e.injective (Subtype.ext h)
  have bc (i : Fin n) : b i ≠ c := (mem_erase.mp (e i).property).1
  let a : Fin n := e.symm ⟨d, du⟩
  have ba : b a = d := by simp [b, a]
  let A : Parts n (n+1) := fun i => if i = a then insert c {b i} else {b i}
  have mem (i : Fin n) (x : Fin (n+1)) :
      x ∈ A i ↔ x = b i ∨ (x = c ∧ i = a) := by
    by_cases h : i = a <;> simp [A, h, or_comm]
  refine ⟨A, ?_, ?_⟩
  · intro x
    by_cases xc : x = c
    · refine ⟨a, (mem a x).2 (.inr ⟨xc, rfl⟩), ?_⟩
      intro j hj
      rcases (mem j x).1 hj with eq | hx
      · exact False.elim (bc j (eq.symm.trans xc))
      · exact hx.2
    · have xu : x ∈ U := mem_erase.mpr ⟨xc, mem_univ _⟩
      let i := e.symm ⟨x, xu⟩
      have bi : b i = x := by simp [b, i]
      refine ⟨i, (mem i x).2 (.inl bi.symm), ?_⟩
      intro j hj
      rcases (mem j x).1 hj with eq | hx
      · exact inj (eq.symm.trans bi.symm)
      · exact False.elim (xc hx.1)
  · have hn1 : ¬n ≤ 1 := by omega
    have ap : A a = insert c {d} := by simp [A, ba]
    have cm : c ∉ ({d} : Bag (n+1)) := by simp [dc.symm]
    have pair : val g c (A a) = 5 := by
      have hcard : (A a).card = 2 := by
        rw [ap, card_insert_of_notMem cm, card_singleton]
      rw [val, if_pos ((mem a c).2 (.inr ⟨rfl, rfl⟩)), hcard]
      simp
    have drop : val g c ((A a).erase c) = 0 := by
      rw [ap, erase_insert cm]
      simp [val, dc.symm, dg.symm, hn1]
    have emp : val g c (∅ : Bag (n+1)) = 4 := by
      simp [val, show ¬n ≤ 0 by omega]
    intro i j
    unfold Test
    by_cases hj : j = a
    · subst j
      refine .inr ⟨c, mem_union_right _ ((mem a c).2 (.inr ⟨rfl, rfl⟩)), ?_⟩
      rw [drop]
      exact Nat.zero_le _
    have small : val g c (A j) ≤ 1 := by
      by_cases ge : g = b j <;> simp [A, hj, val, (bc j).symm, ge, hn1]
    by_cases hi : i = a
    · subst i
      exact .inl (small.trans (by rw [pair]; decide))
    by_cases ij : i = j
    · subst i
      exact .inl le_rfl
    have ne : b i ≠ b j := fun h => ij (inj h)
    have out : b i ∉ A j := by simp [A, hj, ne]
    have gone : (A i).erase (b i) = ∅ := by simp [A, hi]
    refine .inr ⟨b i, mem_union_left _ ((mem i (b i)).2 (.inl rfl)), ?_⟩
    rw [erase_eq_of_notMem out, gone, emp]
    exact small.trans (by decide)

end EfFork

namespace EfFork
open Finset EfVacant EfRestore

variable {n : ℕ} {g c : Fin (n+1)} {A : Parts n (n+1)} {j h : Fin n} {X Z : Bag (n+1)}

lemma bounds (s : Short Z X) : Z.card ≤ X.card ∧ X.card ≤ Z.card+1 := by
  rcases s with rfl|⟨x,hx,rfl⟩
  · omega
  rw [card_erase_of_mem hx]
  omega

lemma against (f : valid g c A) {i j} (ne : i ≠ j)
    (right : ∀ Z, Short Z (A j) → val g c (A i) < val g c Z)
    (left : ∀ Z, Short Z (A i) → val g c Z < val g c (A j)) : False := by
  rcases (test_iff (EfRestore.apart f.1 ne)).mp (f.2 i j) with ⟨Z,d,l⟩|⟨Z,d,l⟩
  · exact (right _ d).not_ge l
  · exact (left _ d).not_ge l

lemma huge (hc : c ∈ X) (sz : 4 ≤ X.card) :
    val g c X = 5 ∧ ∀ Z, Short Z X → 3 ≤ val g c Z := by
  constructor
  · simp [val,hc,show X.card ≠ 1 by omega]
  intro Z hz
  have := bounds hz
  unfold val
  split_ifs <;> omega

lemma singleC (hn : 4 ≤ n) (hx : c ∈ X) (sz : X.card = 1) :
    val g c X = 2 ∧ ∀ Z, Short Z X → 2 ≤ val g c Z ∧ val g c Z ≤ 4 := by
  refine ⟨by simp [val,hx,sz],?_⟩
  intro Z hz
  rcases hz with rfl|⟨x,l,rfl⟩
  · simp [val,hx,sz]
  have e : X.erase x = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem l,sz])
  rw [e]
  simp [val,show ¬n ≤ 0 by omega]

lemma noLarge (hn : 4 ≤ n) (f : valid g c A) (cj : c ∈ A j)
    (i) (ne : i ≠ j) : (A i).card ≤ 1 := by
  have ci : c ∉ A i := fun h => ne ((f.1 c).unique h cj)
  by_contra! hi
  have dj := EfRestore.apart f.1 ne
  have sum : (A i).card + (A j).card ≤ n+1 := by
    rw [← card_union_of_disjoint dj]
    simpa using card_le_univ (A i ∪ A j)
  have jp := Finset.card_pos.mpr (show (A j).Nonempty from ⟨c,cj⟩)
  by_cases hi' : n ≤ (A i).card
  · obtain ⟨cval,cl⟩ := singleC (g := g) hn cj (by omega)
    apply against f (Ne.symm ne)
    · intro Z d
      have := bounds d
      rw [cval]
      have out : c ∉ Z := fun h => ci (EfRestore.subset d h)
      unfold val
      split_ifs <;> omega
    · intro Z d
      have := (cl _ d).2
      rw [show val g c (A i) = 5 by simp [val,ci,hi']]
      omega
  by_cases nz : ∀ x, (A x).Nonempty
  · obtain ⟨p,hp,other⟩ := sizes A f.1 nz
    have eq : i = p := by
      by_contra nie
      have := other i nie
      omega
    subst p
    obtain ⟨cval,cl⟩ := singleC (g := g) hn cj (other _ (Ne.symm ne))
    apply against f ne
    · intro Z d
      have := (cl _ d).1
      suffices val g c (A i) ≤ 1 by omega
      unfold val
      split_ifs <;> omega
    · intro Z d
      have := bounds d
      have out : c ∉ Z := fun h => ci (EfRestore.subset d h)
      rw [cval]
      unfold val
      split_ifs <;> omega
  obtain ⟨l,hl⟩ := not_forall.mp nz
  have el : A l = ∅ := not_nonempty_iff_eq_empty.mp hl
  have il : i ≠ l := fun e => by rw [e,el,card_empty] at hi; omega
  have ql : val g c (A l) = 4 := by simp [el,val,show ¬n ≤ 0 by omega]
  apply against f il
  · intro Z d
    have zz : Z = A l := by
      rw [el] at d ⊢
      exact Finset.Subset.antisymm (EfRestore.subset d) (empty_subset _)
    rw [zz,ql]
    unfold val
    split_ifs <;> omega
  · intro Z d
    have := bounds d
    have out : c ∉ Z := fun h => ci (EfRestore.subset d h)
    rw [ql]
    unfold val
    split_ifs <;> omega

lemma fork (hn : 4 ≤ n) (gc : g ≠ c) (f : valid g c A) (gh : g ∈ A h)
    (cj : c ∈ A j) :
    h ≠ j ∧ (A h).card = 1 ∧ (A j).card ∈ ({2,3} : Finset ℕ) ∧
    ∃ i, val g c (A i) < val g c ((A h).erase g) ∧
      val g c ((A h).erase g) < val g c (A j) := by
  have thin := noLarge hn f cj
  have hj : 2 ≤ (A j).card := by
    by_contra! l
    have b : (∑ i, (A i).card) ≤ ∑ _i : Fin n, (1 : ℕ) := by
      apply sum_le_sum
      intro i _
      by_cases e : i = j
      · subst i; omega
      exact thin i e
    rw [tally A f.1] at b
    simp at b
  have qj : val g c (A j) = 5 := by simp [val,cj,show (A j).card ≠ 1 by omega]
  have apart : h ≠ j := by
    intro eq
    subst h
    have other (i) (ne : i ≠ j) : A i = ∅ := by
      have l := thin i ne
      have ci : c ∉ A i := fun z => ne ((f.1 c).unique z cj)
      have gi : g ∉ A i := fun z => ne ((f.1 g).unique z gh)
      by_contra no
      have nz := card_pos.mpr (nonempty_iff_ne_empty.mpr no)
      apply against f ne
      · intro Z d
        have either : c ∈ Z ∨ g ∈ Z := by
          by_cases y : c ∈ Z
          · exact .inl y
          · rw [EfRestore.missing d cj y]
            exact .inr (mem_erase.mpr ⟨gc,gh⟩)
        have zero : val g c (A i) = 0 := by unfold val; split_ifs <;> omega
        rw [zero]
        rcases either with hc|hg <;> unfold val <;> split_ifs <;> omega
      · intro Z d
        have := bounds d
        have cz : c ∉ Z := fun z => ci (EfRestore.subset d z)
        rw [qj]
        unfold val
        split_ifs <;> omega
    have top : A j = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨i,hi,_⟩ := f.1 x
      by_cases e : i = j
      · exact e ▸ hi
      rw [other i e] at hi
      exact (notMem_empty _ hi).elim
    obtain ⟨i,mi⟩ := card_pos.mp (show 0 < (univ.erase j).card by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega)
    have ij := (mem_erase.mp mi).1
    apply against f ij
    · intro Z d
      have l := bounds d
      rw [top,card_univ,Fintype.card_fin] at l
      rw [other i ij]
      simp only [val,card_empty,notMem_empty]
      split_ifs <;> omega
    · intro Z d
      have l := bounds d
      rw [other i ij,card_empty] at l
      rw [qj]
      have cz : c ∉ Z := fun z => ij ((f.1 c).unique (EfRestore.subset d z) cj)
      unfold val
      split_ifs <;> omega
  have hs : (A h).card = 1 := Nat.le_antisymm (thin _ apart) (card_pos.mpr ⟨g,gh⟩)
  have ch : c ∉ A h := fun z => apart ((f.1 c).unique z cj)
  have jsmall : (A j).card ≤ 3 := by
    by_contra! l
    apply against f apart
    · intro Z d
      have ge := (huge (g := g) cj l).2 Z d
      have one : val g c (A h) = 1 := by unfold val; split_ifs <;> omega
      omega
    · intro Z d
      have := bounds d
      have cz : c ∉ Z := fun z => ch (EfRestore.subset d z)
      rw [qj]
      unfold val
      split_ifs <;> omega
  refine ⟨apart,hs,by simp; omega,?_⟩
  have third : ∃ i, i ≠ h ∧ i ≠ j ∧ (A i).Nonempty := by
    by_contra no
    have le : (∑ i, (A i).card) ≤
        ∑ i : Fin n, ((if i = h then 1 else 0) + (if i = j then 3 else 0) : ℕ) := by
      apply sum_le_sum
      intro i _
      by_cases ih : i = h
      · subst i; simp [hs,apart]
      by_cases ij : i = j
      · subst i; simpa [ih] using jsmall
      have z := not_nonempty_iff_eq_empty.mp (show ¬ (A i).Nonempty from
        fun nz => no ⟨i,ih,ij,nz⟩)
      simp [z]
    rw [tally A f.1] at le
    simp [sum_add_distrib] at le
    omega
  obtain ⟨i,ih,ij,nz⟩ := third
  have t := thin i ij
  have u := card_pos.mpr nz
  have ci : c ∉ A i := fun z => ij ((f.1 c).unique z cj)
  have gi : g ∉ A i := fun z => ih ((f.1 g).unique z gh)
  have eq : (A h).erase g = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem gh,hs])
  have zi : val g c (A i) = 0 := by unfold val; split_ifs <;> omega
  exact ⟨i,by rw [zi,eq,qj]; simp [val,show ¬n ≤ 0 by omega]⟩
end EfFork

open EfVacant EfRestore in
theorem ef1_erasure_straddled {n : ℕ} (hn : 4 ≤ n) (g c : Fin (n+1)) (gc : g ≠ c) :
    (∃ A : Parts n (n+1), EfFork.valid g c A) ∧
    ∀ A : Parts n (n+1), EfFork.valid g c A → ∀ h j, g ∈ A h → c ∈ A j →
      h ≠ j ∧ (A h).card = 1 ∧ (A j).card ∈ ({2,3} : Finset ℕ) ∧
      ∃ i, EfFork.val g c (A i) < EfFork.val g c ((A h).erase g) ∧
        EfFork.val g c ((A h).erase g) < EfFork.val g c (A j) := by
  exact ⟨EfFork.exampleExists hn g c gc, fun _ f _ _ a b => EfFork.fork hn gc f a b⟩
