import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourDisjointSpare
import AFTD.Kb.GameTheoryEconomics.Ef1FourLargerAssignedBundle

/-!
# ef1_four_two_covered_distance

Topic: fair_division   Node: 3a0bcf928c2d

Provenance: original. Related work: Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. An obstruction to augmentation in the four-slot reduction. Related work on EF1 reconfiguration https://arxiv.org/abs/2609.15358 and https://hexagonmath.org/pdf/2612.07852v1, and on restoring EF1 after perturbations https://arxiv.org/abs/2612.18859. Here the valuations are fixed and can be nonmonotone. Experiments 86985, 86993, 86998, 87000.

For each natural number r at least 2 there exists a real valuation profile v of three observers on 6r+2 items with the following five properties. First, for each observer i and bundle X, the score v i X is either 0 or 1. Second, for every i,X,Y, equal cardinalities imply equal scores for i. Third, there are four-slot boards A and B with shape r A, a seating of v on A with at least one covered occupied bundle, distance A B exactly 2r, two v B, and allSpares v B simultaneously. Fourth, for every board A of shape r, two v A is false. Fifth, for every two boards A,B with shape r A and distance A B less than 2r, for every f,d with seat v B f d, shape r B follows. The shape condition gives sizes 3r+1,3r+1,0,0 in order. A seating requires a complete partition with the observers injectively seated away from d, each meeting EF1 against all slots under the one-total-deletion rule. The distance counts items leaving their original labeled slot. Coverage is sharing a shortening, with zero or one deletion, with a spare in any seating for the same profile. The predicate two v B asks for one seating with two distinct occupied bundles covered in this sense. The predicate allSpares v B means that each choice d of spare on B admits a seating.
-/

namespace EfRadius
open EfVacant Finset Function
variable {r m : ℕ}
abbrev Board (m : ℕ) := Fin 4 → Bag m
def partition (A : Board m) := ∀ g, ∃! s, g ∈ A s
def distance (A B : Board m) := ∑ s, (A s \ B s).card
def seat (v : TripleProfile m) (A : Board m) (f : Fin 3 → Fin 4) (d : Fin 4) :=
  partition A ∧ Injective f ∧ (∀ i, f i ≠ d) ∧ ∀ i s, Test (v i) (A (f i)) (A s)
def covered (v : TripleProfile m) (X : Bag m) :=
  ∃ Z, Short Z X ∧ possible v Z
def two (v : TripleProfile m) (A : Board m) :=
  ∃ f d, seat v A f d ∧ ∃ i j, i ≠ j ∧ covered v (A (f i)) ∧ covered v (A (f j))
def shape (r : ℕ) (A : Board m) :=
  (A 0).card = (3*r+1) ∧ (A 1).card = (3*r+1) ∧ A 2 = ∅ ∧ A 3 = ∅

/-- The first two observers accept large bundles. The third has an upper cutoff. -/
def cut (r : ℕ) (i : Fin 3) := if i = 2 then 2*r else 2*r+1
def u (r : ℕ) : TripleProfile (6*r+2) := fun i X =>
  if cut r i ≤ X.card ∧ (i ≠ 2 ∨ X.card < (3*r+1)) then 1 else 0

lemma live {A : Board m} {d : Fin 4} {f : Fin 3 → Fin 4} {v : TripleProfile m}
    (h : seat v A f d) : Available v (A d) (A ∘ f) :=
  ⟨⟨A,h.1,f,h.2.1,d,h.2.2.1,rfl,fun _ => rfl⟩,
    fun i => h.2.2.2 i d,fun i j => h.2.2.2 i (f j)⟩

lemma total {A : Board m} (h : partition A) :
    (A 0).card + (A 1).card + (A 2).card + (A 3).card = m := by
  have hd : (↑(univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint A := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun {x} xi xj => ne ((h x).unique xi xj)
  have union : univ.biUnion A = univ := by
    ext g
    obtain ⟨s,w,_⟩ := h g
    exact iff_of_true (mem_biUnion.mpr ⟨s,mem_univ _,w⟩) (mem_univ _)
  have q := card_biUnion hd
  rw [union,card_univ,Fintype.card_fin,Fin.sum_univ_four] at q
  exact q.symm

lemma erase_bounds (X : Bag m) (g : Fin m) :
    (X.erase g).card ≤ X.card ∧ X.card ≤ (X.erase g).card + 1 := by
  by_cases h : g ∈ X
  · rw [card_erase_of_mem h]
    omega
  simp [erase_eq_of_notMem h]


lemma blocked {i : Fin 3} {X Y : Bag (6*r+2)}
    (small : X.card < cut r i) (big : cut r i < Y.card)
    (top : i ≠ 2 ∨ Y.card < 3*r+1) : ¬ Test (u r i) X Y := by
  have bad (S T : Bag (6*r+2)) (a : S.card < cut r i) (b : cut r i ≤ T.card)
      (c : i ≠ 2 ∨ T.card < 3*r+1) : ¬ u r i T ≤ u r i S := by
    unfold u
    rw [if_pos (show cut r i ≤ T.card ∧ _ from ⟨b,c⟩),if_neg (fun e => a.not_ge e.1)]
    norm_num
  rintro (h|⟨g,_,h⟩)
  · exact bad X Y small big.le top h
  have := erase_bounds Y g
  have x := erase_bounds X g
  exact bad _ _ (by omega) (by omega) (by omega) h

lemma spareBound {X : Bag (6*r+2)} {R} (h : Available (u r) X R) :
    X.card ≤ 2*r+1 := by
  by_contra! big
  have first : 2*r+1 ≤ (R 0).card :=
    le_of_not_gt fun lt => blocked (i := 0) lt big (.inl (by decide)) (h.2.1 0)
  have second : 2*r+1 ≤ (R 1).card :=
    le_of_not_gt fun lt => blocked (i := 1) lt big (.inl (by decide)) (h.2.1 1)
  have hd := EfAnchor.apart2 h 0 1 (by decide)
  have bound := card_le_univ (X ∪ (R 0 ∪ R 1))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨apart h 0,apart h 1⟩),
    card_union_of_disjoint hd,Fintype.card_fin] at bound
  omega

lemma coverBound {X : Bag (6*r+2)} (h : covered (u r) X) : X.card ≤ 2*r+2 := by
  obtain ⟨Z,s,W,R,p,t⟩ := h
  have b := spareBound p
  have z : Z.card ≤ W.card := by
    rcases t with rfl|⟨g,_,rfl⟩
    · exact le_rfl
    exact (erase_bounds _ _).1
  rcases s with rfl|⟨g,_,rfl⟩
  · omega
  have := erase_bounds X g
  omega

lemma fixed {A B : Board (6*r+2)} {f d} (P : shape r A)
    (h : seat (u r) B f d) (near : distance A B < 2*r) : shape r B := by
  obtain ⟨l,g,_,_⟩ := P
  rw [distance,Fin.sum_univ_four] at near
  have bound (i : Fin 4) : (A i).card ≤ (A i \ B i).card + (B i).card := by
    rw [card_sdiff_add_card]
    exact card_le_card subset_union_left
  have left := bound 0
  have right := bound 1
  have tot := total h.1
  obtain ⟨t,large⟩ : ∃ t, 2*r+1 < (B t).card := by
    by_cases p : 2*r+1 < (B 0).card
    · exact ⟨0,p⟩
    exact ⟨1,by omega⟩
  have disj (s : Fin 4) (b : 2*r ≤ (B s).card) : s = 0 ∨ s = 1 := by
    have e : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases e with e|e|e|e <;> subst s <;> omega
  have need (i : Fin 3) (z : i ≠ 2) : 2*r+1 ≤ (B (f i)).card := by
    by_contra! low
    apply blocked (i := i) (X := B (f i)) (Y := B t) _ _ (.inl z) (h.2.2.2 i t)
    · simpa [cut,z] using low
    simpa [cut,z] using large
  have p := need 0 (by decide)
  have q := need 1 (by decide)
  have a := disj (f 0) (by omega)
  have b := disj (f 1) (by omega)
  have x := h.2.1.ne (show (0 : Fin 3) ≠ 1 by decide)
  have y := h.2.1.ne (show (0 : Fin 3) ≠ 2 by decide)
  have z := h.2.1.ne (show (1 : Fin 3) ≠ 2 by decide)
  have low : (B (f 2)).card < 2*r := by
    by_contra! w
    have e := disj _ w
    grind
  have stay (s : Fin 4) (e : s = 0 ∨ s = 1) : 3*r+1 ≤ (B s).card := by
    have first : 2*r < (B s).card := by
      have c : s = f 0 ∨ s = f 1 := by grind
      rcases c with rfl|rfl <;> omega
    by_contra! small
    exact blocked (i := 2) low first (.inr small) (h.2.2.2 2 s)
  have m0 := stay 0 (.inl rfl)
  have m1 := stay 1 (.inr rfl)
  exact ⟨by omega,by omega,card_eq_zero.mp (by omega),card_eq_zero.mp (by omega)⟩

lemma noTwo {A : Board (6*r+2)} (hr : 2 ≤ r) (q : shape r A) :
    ¬ two (u r) A := by
  rintro ⟨f,d,h,i,j,ij,x,y⟩
  have big (s : Fin 4) (hs : covered (u r) (A s)) : s = 2 ∨ s = 3 := by
    have t := coverBound hs
    have l := q.1
    have g := q.2.1
    have e : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases e with e|e|e|e <;> subst s <;> omega
  have z : covered (u r) (A d) :=
    ⟨A d,.inl rfl,A d,A ∘ f,live h,.inl rfl⟩
  have v := big _ x
  have w := big _ y
  have t := big _ z
  have a := h.2.1.ne ij
  have b := h.2.2.1 i
  have c := h.2.2.1 j
  grind

def pair (X : Bag m) : Board m := ![X,univ \ X,∅,∅]

lemma paired (X : Bag m) : partition (pair X) := by
  intro g
  by_cases gx : g ∈ X
  · refine ⟨0,by simpa [pair] using gx,?_⟩
    intro s hs
    fin_cases s <;> simp [pair,gx] at hs ⊢
  refine ⟨1,by simp [pair,gx],?_⟩
  intro s hs
  fin_cases s <;> simp [pair,gx] at hs ⊢

lemma startSeat (hr : 2 ≤ r) {X : Bag (6*r+2)} (x : X.card = 3*r+1) :
    seat (u r) (pair X) Fin.castSucc 3 := by
  have y : (univ \ X).card = 3*r+1 := by
    rw [card_sdiff_of_subset (subset_univ X),card_univ,Fintype.card_fin]
    omega
  refine ⟨paired X,Fin.castSucc_injective _,by decide,?_⟩
  intro i s
  left
  by_cases hi : i = 2
  · subst i
    have low : u r 2 (pair X s) = 0 := by
      fin_cases s <;> simp [u,cut,pair,x,y] <;> omega
    rw [low]
    unfold u
    split <;> norm_num
  have high : 2*r+1 ≤ (pair X i.castSucc).card := by
    fin_cases i
    · change 2*r+1 ≤ X.card
      omega
    · change 2*r+1 ≤ (univ \ X).card
      omega
    contradiction
  unfold u
  rw [if_pos (show cut r i ≤ (pair X i.castSucc).card ∧ _ from
    ⟨by simpa [cut,hi] using high,.inl hi⟩)]
  split <;> norm_num

def allSpares (v : TripleProfile m) (A : Board m) := ∀ d, ∃ f, seat v A f d

lemma full {A : Board m} {v : TripleProfile m} (h : allSpares v A) : two v A := by
  obtain ⟨f,q⟩ := h 3
  have e (s : Fin 4) : covered v (A s) := by
    obtain ⟨g,w⟩ := h s
    exact ⟨_,.inl rfl,A s,A ∘ g,live w,.inl rfl⟩
  exact ⟨f,3,q,0,1,by decide,e _,e _⟩

lemma endSeat {A : Board (6*r+2)} (hr : 2 ≤ r) (part : partition A)
    (top : ∀ s, (A s).card ≤ 2*r+1)
    (ok : ∀ s, s ≠ 3 → 2*r ≤ (A s).card) : allSpares (u r) A := by
  have small (X : Bag (6*r+2)) (i : Fin 3) : 0 ≤ u r i X ∧ u r i X ≤ 1 := by
    unfold u
    split <;> norm_num
  have existsF : ∀ d : Fin 4, ∃ f : Fin 3 → Fin 4,
      (∀ a b, f a = f b → a = b) ∧ (∀ i, f i ≠ d) ∧ f 2 ≠ 3 := by
    intro d
    fin_cases d
    · exact ⟨![3,1,2],by decide⟩
    · exact ⟨![0,3,2],by decide⟩
    · exact ⟨![3,1,0],by decide⟩
    exact ⟨Fin.castSucc,by decide⟩
  intro d
  obtain ⟨f,hf,avoid,peak⟩ := existsF d
  refine ⟨f,part,fun {_ _} => hf _ _,avoid,?_⟩
  intro i s
  by_cases hi : i = 2
  · subst i
    left
    have v : u r 2 (A (f 2)) = 1 := by
      unfold u
      exact if_pos ⟨ok _ peak,.inr (by have := top (f 2); omega)⟩
    rw [v]
    exact (small _ _).2
  by_cases ne : f i = s
  · rw [ne]
    exact .inl le_rfl
  have zero (Y : Bag (6*r+2)) (b : Y.card < 2*r+1) : u r i Y = 0 := by
    unfold u
    exact if_neg fun e => b.not_ge (by simpa [cut,hi] using e.1)
  obtain lt|eq := (top s).lt_or_eq
  · left
    rw [zero _ lt]
    exact (small _ _).1
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (A s).card by omega)
  have g0 : g ∉ A (f i) := fun gi => ne ((part g).unique gi hg)
  right
  refine ⟨g,mem_union_right _ hg,?_⟩
  rw [erase_eq_of_notMem g0,zero _ (by rw [card_erase_of_mem hg]; omega)]
  exact (small _ _).1

lemma witness (r : ℕ) (hr : 2 ≤ r) :
    ∃ A B : Board (6*r+2), shape r A ∧
        (∃ f d, seat (u r) A f d ∧ ∃ i, covered (u r) (A (f i))) ∧
        distance A B = 2*r ∧ allSpares (u r) B := by
  obtain ⟨X,_,x⟩ := exists_subset_card_eq
    (show 3*r+1 ≤ (univ : Bag (6*r+2)).card by simp; omega)
  have xc : (univ \ X).card = 3*r+1 := by
    rw [card_sdiff_of_subset (subset_univ X),card_univ,Fintype.card_fin]
    omega
  obtain ⟨Y,hy,y⟩ := exists_subset_card_eq (show 2*r+1 ≤ X.card by omega)
  obtain ⟨Z,hz,z⟩ := exists_subset_card_eq (show 2*r+1 ≤ (univ \ X).card by omega)
  let W := (univ \ Y) \ Z
  let B : Board (6*r+2) := ![Y,Z,W,∅]
  have sub : Z ⊆ univ \ Y := by
    intro g hg
    exact mem_sdiff.mpr ⟨mem_univ _,fun gy => (mem_sdiff.mp (hz hg)).2 (hy gy)⟩
  have w : W.card = 2*r := by
    unfold W
    rw [card_sdiff_of_subset sub, card_sdiff_of_subset (subset_univ Y), card_univ,
      Fintype.card_fin]
    omega
  have part : partition B := by
    intro g
    by_cases gz : g ∈ Z
    · have gy := (mem_sdiff.mp (sub gz)).2
      refine ⟨1,gz,?_⟩
      intro s h
      fin_cases s <;> simp [B,W,gy,gz] at h ⊢
    by_cases gy : g ∈ Y
    · refine ⟨0,gy,?_⟩
      intro s h
      fin_cases s <;> simp [B,W,gy,gz] at h ⊢
    refine ⟨2,by simp [B,W,gy,gz],?_⟩
    intro s h
    fin_cases s <;> simp [B,W,gy,gz] at h ⊢
  have start := startSeat hr x
  have empty : covered (u r) ∅ := ⟨∅,.inl rfl,∅,_,live start,.inl rfl⟩
  refine ⟨pair X,B,⟨x,xc,rfl,rfl⟩,⟨_,_,start,2,empty⟩,?_,endSeat hr part ?_ ?_⟩
  · rw [distance,Fin.sum_univ_four]
    change (X \ Y).card + ((univ \ X) \ Z).card + (∅ \ W).card + (∅ \ (∅ : Bag (6*r+2))).card = _
    rw [card_sdiff_of_subset hy,card_sdiff_of_subset hz]
    simp only [empty_sdiff,card_empty]
    omega
  · intro s
    fin_cases s <;> simp [B,y,z,w]
  intro s e
  fin_cases s <;> simp [B,y,z,w] at e ⊢

end EfRadius

open EfRadius EfVacant in
theorem ef1_four_two_covered_distance (r : ℕ) (hr : 2 ≤ r) :
    ∃ v : TripleProfile (6*r+2), (∀ i X, v i X = 0 ∨ v i X = 1) ∧
      (∀ i X Y, X.card = Y.card → v i X = v i Y) ∧
      (∃ A B : Board (6*r+2), shape r A ∧
        (∃ f d, seat v A f d ∧ ∃ i, covered v (A (f i))) ∧
        distance A B = 2*r ∧ two v B ∧ allSpares v B) ∧
      (∀ A : Board (6*r+2), shape r A → ¬ two v A) ∧
      (∀ A B : Board (6*r+2), shape r A → distance A B < 2*r →
        ∀ f d, seat v B f d → shape r B) := by
  obtain ⟨A,B,q,s,d,b⟩ := witness r hr
  refine ⟨u r,?_,?_,⟨A,B,q,s,d,full b,b⟩,fun _ h => noTwo hr h,
    fun _ _ h e _ _ w => fixed h w e⟩
  · intro i X
    unfold u
    split <;> simp
  · intro i X Y e
    simp [u,e]
