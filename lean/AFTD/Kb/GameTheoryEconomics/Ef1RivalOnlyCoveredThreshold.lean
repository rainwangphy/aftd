import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_rival_only_covered_threshold

Topic: fair_division   Node: 8c109d823417

Provenance: helper lemma. Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. Direct test of restricting deletions between occupied slots to the rival. Compare the definition of EF1 for chores in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Experiments 87038, 87051, 87053 and 87055.

For all natural m,n with n at least 2, there exists a real valuation u on the subsets of m items satisfying StrictChores. Moreover for every such u, there exist a spare P and occupied bundles R indexed by Fin n satisfying Board u P R, Rival u R, and Hit u n (R i) for at least one observer i if and only if m is at most 2n+1. StrictChores means that fewer items are strictly preferred, a smaller item index is strictly preferred between singletons, and disjoint bundles with the first nonempty have unequal scores. All n observers use this one u. Board requires a partition and EF1 against the spare and each other with at most one deletion total per comparison. Rival further requires each occupied bundle to have score at least that of some shortening of each occupied rival. Hit means that the bundle shares a shortening with the spare of some Board for n observers with this same u, with ordinary EF1 in this witness. A shortening leaves a bundle unchanged or deletes one item.
-/

namespace EfRival
open Finset EfVacant
variable {n m : ℕ}
def StrictChores (u : Bag m → ℝ) :=
  (∀ X Y : Bag m, X.card < Y.card → u Y < u X) ∧
  (∀ x y : Fin m, x.val < y.val → u {y} < u {x}) ∧
  ∀ X Y : Bag m, Disjoint X Y → X.Nonempty → u X ≠ u Y
def Board (u : Bag m → ℝ) (P : Bag m) (R : Fin n → Bag m) :=
  (∀ g, g ∈ P ∨ ∃ i, g ∈ R i) ∧ (∀ i, Disjoint (R i) P) ∧
  (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
  (∀ i, Test u (R i) P) ∧ (∀ i j, Test u (R i) (R j))
variable {u : Bag m → ℝ}


def first (X : Bag m) : ℕ := if h : X.Nonempty then (X.min' h).val else 0
def cost (X : Bag m) : ℕ := X.card*(m+1) + first X
def order (X : Bag m) : ℝ := - (cost X : ℝ)

lemma order_lt {X Y : Bag m} (h : cost X < cost Y) : order Y < order X := by
  unfold order
  exact neg_lt_neg (by exact_mod_cast h)

lemma order_card {X Y : Bag m} (h : X.card < Y.card) : order Y < order X := by
  apply order_lt
  have l : first X ≤ m := by
    unfold first
    split
    · exact Nat.le_of_lt (Fin.isLt _)
    · exact Nat.zero_le _
  have e := Nat.mul_le_mul_right (m+1) h
  change (X.card+1)*(m+1) ≤ Y.card*(m+1) at e
  rw [Nat.add_mul,one_mul] at e
  unfold cost
  omega

lemma order_strict (m : ℕ) : StrictChores (@order m) := by
  refine ⟨fun _ _ => order_card, ?_, ?_⟩
  · intro x y h
    apply order_lt
    simp [cost, first, h]
  intro X Y d hx e
  have hc : X.card = Y.card := by
    rcases lt_trichotomy X.card Y.card with h | h | h
    · exact False.elim ((order_card h).ne e.symm)
    · exact h
    · exact False.elim ((order_card h).ne e)
  have hy : Y.Nonempty := card_pos.mp (by rw [← hc]; exact card_pos.mpr hx)
  have q : cost X = cost Y := by
    unfold order at e
    have t : (cost X : ℝ) = (cost Y : ℝ) := neg_injective e
    exact_mod_cast t
  have eq : X.min' hx = Y.min' hy := by
    apply Fin.ext
    unfold cost at q
    rw [hc] at q
    simpa [first,hx,hy] using Nat.add_left_cancel q
  exact disjoint_left.mp d (min'_mem X hx) (by rw [eq]; exact min'_mem Y hy)

def Rival (u : Bag m → ℝ) (R : Fin n → Bag m) :=
  ∀ i j, ∃ Z, Short Z (R j) ∧ u Z ≤ u (R i)

def Hit (u : Bag m → ℝ) (n : ℕ) (X : Bag m) :=
  ∃ (P : Bag m) (R : Fin n → Bag m) (Z : Bag m), Board u P R ∧ Short Z P ∧ Short Z X

lemma card_short {X Y : Bag m} (h : Short X Y) :
    X.card ≤ Y.card ∧ Y.card ≤ X.card+1 := by
  rcases h with rfl | ⟨g,h,rfl⟩
  · simp
  rw [card_erase_of_mem h]
  omega

lemma tiny {P : Bag m} {R : Fin n → Bag m} (hu : StrictChores u)
    (b : Board u P R) (hr : Rival u R) (hn : 2 ≤ n) (i : Fin n) : R i = ∅ := by
  obtain ⟨j,hj⟩ : ∃ j : Fin n, i ≠ j := by
    by_cases e : i = ⟨0,by omega⟩
    · exact ⟨⟨1,by omega⟩,by rw [e]; simp⟩
    · exact ⟨_,e⟩
  have cmp (k l : Fin n) : u (R l) ≤ u (R k) := by
    obtain ⟨Z,z,v⟩ := hr k l
    refine le_trans ?_ v
    rcases z with rfl | ⟨g,h,rfl⟩
    · exact le_rfl
    · exact (hu.1 _ _ (card_erase_lt_of_mem h)).le
  by_contra e
  exact hu.2.2 _ _ (b.2.2.1 _ _ hj) (nonempty_iff_ne_empty.mpr e) (le_antisymm (cmp j i) (cmp i j))

lemma hit_bound (hu : StrictChores u) (w : Hit u n ∅) : m ≤ 2*n+1 := by
  obtain ⟨P,R,Z,b,z,t⟩ := w
  have a := card_short z
  have c := card_short t
  rw [card_empty] at c
  have hp : P.card ≤ 1 := by omega
  have r (i : Fin n) : (R i).card ≤ 2 := by
    by_contra! h
    rcases b.2.2.2.1 i with e | ⟨g,_,e⟩
    · exact (hu.1 _ _ (show P.card < (R i).card by omega)).not_ge e
    · have p := card_le_card (erase_subset g P)
      have k := pred_card_le_card_erase (s := R i) (a := g)
      exact (hu.1 _ _ (show (P.erase g).card < ((R i).erase g).card by omega)).not_ge e
  have sub : (univ : Bag m) ⊆ P ∪ univ.biUnion R := by
    intro g _
    simpa [mem_biUnion] using b.1 g
  have sz : (univ.biUnion R).card ≤ n*2 := calc
    _ ≤ ∑ i : Fin n, (R i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin n, 2 := sum_le_sum (fun i _ => r i)
    _ = _ := by simp
  have h := le_trans (card_le_card sub) (card_union_le _ _)
  rw [card_univ, Fintype.card_fin] at h
  omega

lemma vacant (hu : StrictChores u) (n : ℕ) :
    Board u univ (fun _ : Fin n => ∅) ∧ Rival u (fun _ : Fin n => ∅) := by
  have h (X : Bag m) : u X ≤ u ∅ := by
    rcases eq_empty_or_nonempty X with rfl | e
    · exact le_rfl
    · exact (hu.1 _ _ (by rw [card_empty]; exact card_pos.mpr e)).le
  refine ⟨⟨fun g => .inl (mem_univ _), fun i => by simp, fun i j _ => by simp,
    fun i => .inl (h _), fun i j => .inl (h _)⟩, fun i j => ⟨∅, .inl rfl, le_rfl⟩⟩

lemma empty_short {P : Bag m} (h : P.card ≤ 1) : Short ∅ P := by
  rcases eq_empty_or_nonempty P with rfl | ne
  · exact .inl rfl
  · obtain ⟨g,hg⟩ := ne
    exact .inr ⟨g,hg,(card_eq_zero.mp (by rw [card_erase_of_mem hg]; omega)).symm⟩

lemma deal_small (hu : StrictChores u) {X Y : Bag m} (hd : Disjoint X Y)
    (hc : X.card ≤ 1) : Test u X Y := by
  refine (test_iff hd).mpr (.inr ⟨∅,?_,?_⟩)
  · by_cases e : X.card = 0
    · exact .inl (card_eq_zero.mp e).symm
    obtain ⟨g,hg⟩ := card_eq_one.mp (show X.card = 1 by omega)
    rw [hg]
    exact .inr ⟨g,by simp,by simp⟩
  by_cases e : Y = ∅
  · exact le_of_eq (congrArg u e)
  exact (hu.1 ∅ Y (by rw [card_empty]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr e))).le

lemma deal_later (hu : StrictChores u) {X Y : Bag m} (hd : Disjoint X Y)
    {x z : Fin m} (h : Short {x} X) (hz : z ∈ Y) (xz : x.val < z.val) : Test u X Y := by
  refine (test_iff hd).mpr (.inr ⟨{x},h,?_⟩)
  have le : u Y ≤ u {z} := by
    by_cases hc : Y.card ≤ 1
    · have e : ({z} : Bag m) = Y :=
        eq_of_subset_of_card_le (singleton_subset_iff.mpr hz) (by rwa [card_singleton])
      exact le_of_eq (congrArg u e.symm)
    exact (hu.1 {z} Y (by rw [card_singleton]; omega)).le
  exact le.trans (hu.2.1 x z xz).le

/-- Reserve the last item if present. Deal the others in order in at most two rounds. -/
lemma deal (hu : StrictChores u) (hn : 0 < n) (hm : m ≤ 2*n+1) :
    ∃ (P : Bag m) (R : Fin n → Bag m), Board u P R ∧ P.card ≤ 1 := by
  let P : Bag m := univ.filter (fun g => g.val + 1 = m)
  let R : Fin n → Bag m := fun i =>
    univ.filter (fun g => g.val + 1 < m ∧ (g.val = i.val ∨ g.val = n + i.val))
  have pm (g : Fin m) : g ∈ P ↔ g.val + 1 = m := by simp [P]
  have rm (i : Fin n) (g : Fin m) :
      g ∈ R i ↔ g.val + 1 < m ∧ (g.val = i.val ∨ g.val = n + i.val) := by
    simp [R]
  have cover (g : Fin m) : g ∈ P ∨ ∃ i, g ∈ R i := by
    by_cases e : g.val + 1 = m
    · exact .inl ((pm g).mpr e)
    right
    by_cases lt : g.val < n
    · exact ⟨⟨g.val,lt⟩,(rm _ _).mpr ⟨by omega,.inl rfl⟩⟩
    let i : Fin n := ⟨g.val - n,by omega⟩
    have hv : i.val = g.val - n := rfl
    exact ⟨i,(rm _ _).mpr ⟨by omega,.inr (by omega)⟩⟩
  have rp (i : Fin n) : Disjoint (R i) P := by
    apply disjoint_left.mpr
    intro g hg h
    exact ((rm i g).mp hg).1.ne ((pm g).mp h)
  have rr (i j : Fin n) (ne : i ≠ j) : Disjoint (R i) (R j) := by
    apply disjoint_left.mpr
    intro g hg h
    have a := ((rm i g).mp hg).2
    have b := ((rm j g).mp h).2
    exact ne (Fin.ext (by omega))
  have pass (i : Fin n) (T : Bag m) (hd : Disjoint (R i) T)
      (later : n + i.val + 1 < m → ∃ z ∈ T, i.val < z.val) : Test u (R i) T := by
    by_cases second : n + i.val + 1 < m
    · let x : Fin m := ⟨i.val,by omega⟩
      let y : Fin m := ⟨n + i.val,by omega⟩
      have xv : x.val = i.val := rfl
      have yv : y.val = n + i.val := rfl
      have hy : y ∈ R i := (rm i y).mpr ⟨second,.inr yv⟩
      have e : ({x} : Bag m) = (R i).erase y := by
        ext g
        rw [mem_singleton,mem_erase,rm]
        omega
      obtain ⟨z,hz,lt⟩ := later second
      exact deal_later hu hd (x := x) (.inr ⟨y,hy,e⟩) hz lt
    apply deal_small hu hd
    apply card_le_one.mpr
    intro a ha b hb
    rw [rm] at ha hb
    exact Fin.ext (by omega)
  refine ⟨P,R,⟨cover,rp,rr,?_,?_⟩,?_⟩
  · intro i
    apply pass i P (rp i)
    intro h
    let z : Fin m := ⟨m-1,by omega⟩
    have zv : z.val = m-1 := rfl
    exact ⟨z,(pm z).mpr (by omega),by omega⟩
  · intro i j
    by_cases e : i = j
    · subst j
      exact .inl le_rfl
    apply pass i (R j) (rr i j e)
    intro h
    by_cases lt : i.val < j.val
    · let z : Fin m := ⟨j.val,by omega⟩
      have zv : z.val = j.val := rfl
      exact ⟨z,(rm j z).mpr ⟨by omega,.inl zv⟩,lt⟩
    have ji : j.val < i.val := by omega
    let z : Fin m := ⟨n + j.val,by omega⟩
    have zv : z.val = n + j.val := rfl
    exact ⟨z,(rm j z).mpr ⟨by omega,.inr zv⟩,by omega⟩
  apply card_le_one.mpr
  intro a ha b hb
  rw [pm] at ha hb
  exact Fin.ext (by omega)

end EfRival

open EfRival EfVacant in
theorem ef1_rival_only_covered_threshold (m n : ℕ) (hn : 2 ≤ n) :
    (∃ u : Bag m → ℝ, StrictChores u) ∧
    ∀ u : Bag m → ℝ, StrictChores u →
      ((∃ (P : Bag m) (R : Fin n → Bag m), Board u P R ∧ Rival u R ∧ ∃ i, Hit u n (R i)) ↔
        m ≤ 2*n+1) := by
  refine ⟨⟨_,order_strict m⟩,?_⟩
  intro u hu
  constructor
  · rintro ⟨P,R,b,r,i,hit⟩
    rw [tiny hu b r hn i] at hit
    exact hit_bound hu hit
  intro h
  obtain ⟨P,R,b,hp⟩ := deal hu (by omega) h
  exact ⟨_,_,(vacant hu n).1,(vacant hu n).2,⟨0,by omega⟩,P,R,∅,b,empty_short hp,.inl rfl⟩
