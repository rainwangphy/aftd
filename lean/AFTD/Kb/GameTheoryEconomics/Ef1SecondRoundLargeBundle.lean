import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1VacancyBlockLift
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1SpareTransfer

/-!
# ef1_second_round_large_bundle

Topic: fair_division   Node: d63a150c5100

Provenance: helper lemma. OP-4560, Section 8, https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . A helper toward ef1_four_vacancy_second_round and ef1_arbitrary_valuations_four_agents. Compare ef1_vacancy_block_lift for a different hypothesis permitting a block to be put in every slot. The present argument only needs a comparison guarantee for adding the extra goods to a bundle of size at least two.

Fix natural numbers m and n and n real set valuations on subsets of Fin m. A seating on a set of goods partitions it into n+1 slots, possibly empty, and matches the n observers to distinct slots with one-deletion EF1 against every slot, including the spare. In EfBlock.Live every bundle survives round zero. A seating supports its spare in the next round if each occupied bundle has a shortening surviving this round. It supports every shortening of its spare if each occupied bundle itself survives this round. A shortening keeps the bundle or removes one good. Let R and D be disjoint sets of goods with at least 2n+3 goods in R. Assume EfCarry.Stable v R D. For each known valuation and any disjoint X,Y contained in R, if X passes the one-deletion EF1 test against Y, then it still passes after adding all of D to X when X has at least two goods, and also after adding all of D to Y when Y has at least two goods, considered separately. If some bundle survives round two on R for v, then some bundle survives round two on R union D for the same valuations.
-/

namespace EfCarry
open Finset EfVacant EfReserve EfBlock
variable {m n : ℕ} {R D : Bag m} {A : Seat n → Bag m}
  {v : Fin n → Bag m → ℝ} {s : Seat n}

/-- A block can be placed on either side of a passing comparison if
the receiving bundle already has at least two goods. -/
def Stable (v : Fin n → Bag m → ℝ) (R D : Bag m) :=
  ∀ i X Y, X ⊆ R → Y ⊆ R → Disjoint X Y → Test (v i) X Y →
    (2 ≤ X.card → Test (v i) (X ∪ D) Y) ∧
    (2 ≤ Y.card → Test (v i) X (Y ∪ D))

def place (D : Bag m) (k : Seat n) (A : Seat n → Bag m) (j : Seat n) :=
  if j = k then A j ∪ D else A j

lemma carry (rd : Disjoint R D) (st : Stable v R D) (pa : OnSet R A)
    (se : Seats v A s) {k} (big : 2 ≤ (A k).card) :
    OnSet (R ∪ D) (place D k A) ∧ Seats v (place D k A) s := by
  constructor
  · let P := fun j : Seat n => if j = k then D else (∅ : Bag m)
    have pp : OnSet D P := by
      refine ⟨fun j => ?_, fun g hg => ⟨k,by simp [P,hg],?_⟩⟩
      · by_cases e : j = k <;> simp [P,e]
      intro l h
      by_contra e
      simp [P,e] at h
    have h : place D k A = fun j => A j ∪ P j := by
      funext j
      by_cases e : j = k <;> simp [place,P,e]
    rw [h]
    exact EfBlock.join pa pp rd
  obtain ⟨f,inj,skip,w⟩ := se
  refine ⟨f,inj,skip,fun i j => ?_⟩
  by_cases e : f i = j
  · rw [e]
    exact Or.inl le_rfl
  have h := st i _ _ (pa.1 (f i)) (pa.1 j) (apart pa e) (w i j)
  by_cases a : f i = k
  · have b : j ≠ k := fun h => e (a.trans h.symm)
    simpa only [place,if_pos a,if_neg b] using h.1 (a.symm ▸ big)
  by_cases b : j = k
  · simpa only [place,if_neg a,if_pos b] using h.2 (b.symm ▸ big)
  simpa only [place,if_neg a,if_neg b] using w i j

lemma bound (pa : OnSet R A) {k : Seat n} {b : ℕ}
    (h : ∀ j, j ≠ k → (A j).card ≤ b) :
    R.card ≤ (A k).card + n*b := by
  let U := (univ : Finset (Seat n)).erase k
  have sub : R ⊆ A k ∪ U.biUnion A := by
    intro g hg
    obtain ⟨j,hj,_⟩ := pa.2 g hg
    by_cases e : j = k
    · exact mem_union_left _ (e ▸ hj)
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨e,mem_univ _⟩,hj⟩)
  have uc : U.card = n := by simp [U,Seat]
  calc
    R.card ≤ (A k ∪ U.biUnion A).card := card_le_card sub
    _ ≤ (A k).card + (U.biUnion A).card := card_union_le _ _
    _ ≤ (A k).card + ∑ j ∈ U, (A j).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ (A k).card + ∑ _j ∈ U, b := by
      exact Nat.add_le_add_left (sum_le_sum fun j hj => h j (mem_erase.mp hj).1) _
    _ = _ := by simp [uc]

lemma short_size {X Y : Bag m} (h : Short X Y) :
    X.card ≤ Y.card ∧ Y.card ≤ X.card + 1 := by
  rcases h with rfl|⟨g,hg,rfl⟩
  · omega
  rw [card_erase_of_mem hg]
  omega

lemma witness {X : Bag m} (h : Live v R 1 X) :
    ∃ (B : Seat n → Bag m) (r : Seat n), OnSet R B ∧ Seats v B r ∧ Short X (B r) := by
  obtain ⟨B,r,p,w,q⟩ := h
  exact ⟨B,r,p,w,q.elim (fun a => Or.inl a.1) (fun a => a.1)⟩

lemma first {X : Bag m} (pa : OnSet R A) (se : Seats v A s) (h : Short X (A s)) :
    Live v R 1 X := by
  exact ⟨A,s,pa,se,Or.inr ⟨h,fun _ _ => trivial⟩⟩

lemma keep {X : Bag m} (rd : Disjoint R D) (st : Stable v R D)
    (h : Live v R 1 X) (sm : X.card + 1 + n < R.card) :
    Live v (R ∪ D) 1 X := by
  obtain ⟨B,r,p,w,q⟩ := witness h
  have ex : ∃ j, j ≠ r ∧ 2 ≤ (B j).card := by
    by_contra! bad
    have t := bound p (k := r) (b := 1) (fun j e => Nat.le_of_lt_succ (bad j e))
    have := (short_size q).2
    omega
  obtain ⟨k,ne,big⟩ := ex
  obtain ⟨p',w'⟩ := carry rd st p w big
  apply first p' w'
  simpa only [place,if_neg (Ne.symm ne)] using q

lemma grow {X : Bag m} (rd : Disjoint R D) (st : Stable v R D)
    (h : Live v R 1 X) (big : 2 ≤ X.card) :
    Live v (R ∪ D) 1 (X ∪ D) := by
  obtain ⟨B,r,p,w,q⟩ := witness h
  obtain ⟨p',w'⟩ := carry rd st p w (big.trans (short_size q).1)
  apply first p' w'
  simpa only [place,if_true] using EfBlock.small q (rd.mono_left (p.1 r))

end EfCarry

open EfBlock EfVacant EfReserve EfCarry Finset in
theorem ef1_second_round_large_bundle {m n : ℕ} {R D : Bag m}
    {v : Fin n → Bag m → ℝ} (rd : Disjoint R D) (st : Stable v R D)
    (many : 2*n + 3 ≤ R.card) (live : ∃ X, Live v R 2 X) :
    ∃ X, Live v (R ∪ D) 2 X := by
  obtain ⟨X,A,s,p,w,q⟩ := live
  have occ : ∀ j, j ≠ s → ∃ Y, Short Y (A j) ∧ Live v R 1 Y := by
    rcases q with a|a
    · exact a.2
    exact fun j e => ⟨A j,Or.inl rfl,a.2 j e⟩
  obtain ⟨k,_,mx⟩ := exists_max_image univ (fun j => (A j).card) univ_nonempty
  have big : 3 ≤ (A k).card := by
    by_contra! bad
    have t := EfCarry.bound p (k := k) (b := 2) (fun j _ =>
      (mx j (mem_univ _)).trans (Nat.le_of_lt_succ bad))
    omega
  obtain ⟨p',w'⟩ := carry rd st p w (by exact le_trans (by decide : 2 ≤ 3) big)
  refine ⟨place D k A s,place D k A,s,p',w',Or.inl ⟨rfl,fun j hj => ?_⟩⟩
  obtain ⟨Y,sh,lo⟩ := occ j hj
  have sz := short_size sh
  by_cases e : j = k
  · subst j
    rw [place,if_pos rfl]
    exact ⟨Y ∪ D, EfBlock.small sh (rd.mono_left (p.1 k)),grow rd st lo (by omega)⟩
  rw [place,if_neg e]
  have mm := mx j (mem_univ _)
  have sub := union_subset (p.1 j) (p.1 k)
  have cs := card_le_card sub
  rw [card_union_of_disjoint (apart p e)] at cs
  exact ⟨Y,sh,keep rd st lo (by omega)⟩
