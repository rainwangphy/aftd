import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoCoveredDistance
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_two_covered_distance_upper

Topic: fair_division   Node: 0a87a13af4d0

Provenance: original. Related work: Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. Matching upper bound to ef1_four_two_covered_distance for three binary cardinality observers. Compare https://arxiv.org/abs/2609.15358, https://hexagonmath.org/pdf/2612.07852v1 and https://arxiv.org/abs/2612.18859. Here valuations stay fixed throughout. Experiments 87037 and 87039.

For every natural number r, for every function v from the three observers and natural sizes to Bool, and every four-slot board A of bundles on 6r+2 items, assume shape r A. For every map f from Fin 3 to Fin 4 and every slot d in Fin 4, if seat (profile r v) A f d holds then there exists a board B with distance A B at most 2r and two (profile r v) B. Here profile r v gives observer i real score 1 on X when v i at the cardinality of X is true, and 0 otherwise. The initial shape fixes sizes 3r+1,3r+1,0,0 in that order. A seat requires a complete partition, f injective and avoiding d, and EF1 by each seated observer against all four slots with at most one deletion total per comparison. Distance counts items leaving their original labeled slot. The two predicate says there exists one seating on B with two distinct observers whose occupied bundles each share a shortening with some possible spare in any seating for this same profile. A shortening keeps a bundle or deletes one item. Different spares may witness the two coverages.
-/

namespace EfRadiusUpper
open Finset Function EfVacant EfRadius
abbrev Scores := Fin 3 → ℕ → Bool
abbrev Counts := Fin 4 → ℕ
def high (v : Scores) (i : Fin 3) (x : ℕ) := v i x = true ∨ v i (x-1) = true
def low (v : Scores) (i : Fin 3) (x : ℕ) := v i x = false ∨ v i (x-1) = false
def ok (v : Scores) (i : Fin 3) (A : Counts) (s : Fin 4) :=
  ∀ t, high v i (A s) ∨ low v i (A t)
def plays (r : ℕ) (v : Scores) (A : Counts) (f : Fin 3 → Fin 4) (d : Fin 4) :=
  A 0 + A 1 + A 2 + A 3 = 6*r+2 ∧ Injective f ∧ (∀ i, f i ≠ d) ∧ ∀ i, ok v i A (f i)
def free (r : ℕ) (v : Scores) (x : ℕ) :=
  ∃ A f d, plays r v A f d ∧ A d = x
def close (r : ℕ) (v : Scores) (x : ℕ) :=
  ∃ z, free r v z ∧ z ≤ x+1 ∧ x ≤ z+1
def goal (r : ℕ) (v : Scores) :=
  ∃ A f d, plays r v A f d ∧ A 0 ≤ 3*r+1 ∧ A 1 ≤ 3*r+1 ∧ 4*r+2 ≤ A 0 + A 1 ∧
    ∃ i j, i ≠ j ∧ close r v (A (f i)) ∧ close r v (A (f j))
def profile (r : ℕ) (v : Scores) : TripleProfile (6*r+2) :=
  fun i X => if v i X.card then 1 else 0

lemma bridge_bit {r : ℕ} (v : Scores) (i : Fin 3) (X : Bag (6*r+2)) (b : Bool) :
    (v i X.card = b ∨ v i (X.card-1) = b) ↔
      ∃ Z, Short Z X ∧ v i Z.card = b := by
  constructor
  · rintro (e|e)
    · exact ⟨X,.inl rfl,e⟩
    by_cases h : X.card = 0
    · exact ⟨X,.inl rfl,by simpa [h] using e⟩
    obtain ⟨g,hg⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    exact ⟨X.erase g,.inr ⟨g,hg,rfl⟩,by rwa [card_erase_of_mem hg]⟩
  rintro ⟨Z,h,e⟩
  rcases h with rfl|⟨g,hg,rfl⟩
  · exact .inl e
  exact .inr (by rwa [card_erase_of_mem hg] at e)

lemma bridge_test {r : ℕ} (v : Scores) (i : Fin 3) {X Y : Bag (6*r+2)}
    (h : Disjoint X Y) : Test (profile r v i) X Y ↔ high v i X.card ∨ low v i Y.card := by
  have cmp (S T : Bag (6*r+2)) :
      profile r v i T ≤ profile r v i S ↔ v i S.card = true ∨ v i T.card = false := by
    unfold profile
    cases hS : v i S.card <;> cases hT : v i T.card <;> norm_num
  rw [test_iff h]
  constructor
  · rintro (⟨T,t,e⟩|⟨S,s,e⟩)
    · rcases (cmp X T).mp e with a|a
      · exact .inl (.inl a)
      exact .inr ((bridge_bit v i Y false).mpr ⟨T,t,a⟩)
    rcases (cmp S Y).mp e with a|a
    · exact .inl ((bridge_bit v i X true).mpr ⟨S,s,a⟩)
    exact .inr (.inl a)
  rintro (a|a)
  · obtain ⟨S,s,e⟩ := (bridge_bit v i X true).mp a
    exact .inr ⟨S,s,(cmp S Y).mpr (.inl e)⟩
  obtain ⟨T,t,e⟩ := (bridge_bit v i Y false).mp a
  exact .inl ⟨T,t,(cmp X T).mpr (.inr e)⟩

lemma bridge_seat {r : ℕ} {v : Scores} {A : Board (6*r+2)} {N : Counts}
    {f : Fin 3 → Fin 4} {d : Fin 4} (p : EfRadius.partition A)
    (c : ∀ s, (A s).card = N s) :
    seat (profile r v) A f d ↔ plays r v N f d := by
  have cmp (i : Fin 3) (s t : Fin 4) :
      Test (profile r v i) (A s) (A t) ↔ high v i (N s) ∨ low v i (N t) := by
    by_cases e : s = t
    · subst t
      refine iff_of_true (.inl le_rfl) ?_
      cases h : v i (N s) with
      | false => exact .inr (.inl h)
      | true => exact .inl (.inl h)
    have hd : Disjoint (A s) (A t) :=
      disjoint_left.mpr fun {g} gs gt => e ((p g).unique gs gt)
    rw [bridge_test v i hd,c s,c t]
  constructor
  · intro w
    refine ⟨?_,w.2.1,w.2.2.1,fun i t => (cmp i _ t).mp (w.2.2.2 i t)⟩
    simpa only [c] using EfRadius.total p
  intro w
  exact ⟨p,w.2.1,w.2.2.1,fun i t => (cmp i _ t).mpr (w.2.2.2 i t)⟩

lemma lift_start {r : ℕ} {v : Scores} {A : Board (6*r+2)} {f d}
    (ha : shape r A) (w : seat (profile r v) A f d) :
    plays r v ![3*r+1,3*r+1,0,0] f d := by
  refine (bridge_seat w.1 ?_).mp w
  intro s
  obtain ⟨a,b,c,d'⟩ := ha
  fin_cases s <;> simp [a,b,c,d']

/-- Fill two remaining slots after fixing the first two bundles. -/
lemma bridge_fill {m : ℕ} (N : Counts) (h : N 0 + N 1 + N 2 + N 3 = m)
    {X Y : Bag m} (hd : Disjoint X Y) (x : X.card = N 0) (y : Y.card = N 1) :
    ∃ B : Board m, EfRadius.partition B ∧ (∀ s, (B s).card = N s) ∧ B 0 = X ∧ B 1 = Y := by
  let P := (univ \ X) \ Y
  have ys : Y ⊆ univ \ X := by
    intro g gy
    exact mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp hd gy⟩
  have pc : P.card = N 2 + N 3 := by
    unfold P
    rw [card_sdiff_of_subset ys,card_sdiff_of_subset (subset_univ X),
      card_univ,Fintype.card_fin,x,y]
    omega
  obtain ⟨Z,zs,z⟩ := exists_subset_card_eq (show N 2 ≤ P.card by omega)
  have wc : (P \ Z).card = N 3 := by
    rw [card_sdiff_of_subset zs,pc,z]
    omega
  let B : Board m := ![X,Y,Z,P \ Z]
  refine ⟨B,?_,?_,rfl,rfl⟩
  · intro g
    by_cases gz : g ∈ Z
    · have gy := (mem_sdiff.mp (zs gz)).2
      have gx := (mem_sdiff.mp (mem_sdiff.mp (zs gz)).1).2
      refine ⟨2,gz,?_⟩
      intro s hs
      fin_cases s <;> simp [B,P,gx,gy,gz] at hs ⊢
    by_cases gy : g ∈ Y
    · have gx := disjoint_right.mp hd gy
      refine ⟨1,gy,?_⟩
      intro s hs
      fin_cases s <;> simp [B,P,gx,gy,gz] at hs ⊢
    by_cases gx : g ∈ X
    · refine ⟨0,gx,?_⟩
      intro s hs
      fin_cases s <;> simp [B,P,gx,gy,gz] at hs ⊢
    refine ⟨3,by simp [B,P,gx,gy,gz],?_⟩
    intro s hs
    fin_cases s <;> simp [B,P,gx,gy,gz] at hs ⊢
  intro s
  fin_cases s
  · exact x
  · exact y
  · exact z
  exact wc

/-- With cardinality scores a free size can realize any prescribed bundle of that size. -/
lemma bridge_free {r : ℕ} {v : Scores} {X : Bag (6*r+2)} (h : free r v X.card) :
    ∃ R, Available (profile r v) X R := by
  obtain ⟨N,f,d,w,e⟩ := h
  let σ := Equiv.swap d (0 : Fin 4)
  let C : Counts := fun j => N (σ j)
  have tot : C 0 + C 1 + C 2 + C 3 = 6*r+2 := by
    have eq : (∑ j, C j) = ∑ j, N j := Equiv.sum_comp σ N
    rw [Fin.sum_univ_four,Fin.sum_univ_four] at eq
    exact eq.trans w.1
  have x : X.card = C 0 := by
    simp only [C,σ,Equiv.swap_apply_right,e]
  obtain ⟨Y,ys,y⟩ := exists_subset_card_eq (show C 1 ≤ (univ \ X).card by
    rw [card_sdiff_of_subset (subset_univ X),card_univ,Fintype.card_fin,x]
    omega)
  have hd : Disjoint X Y := disjoint_left.mpr fun {g} gx gy => (mem_sdiff.mp (ys gy)).2 gx
  obtain ⟨B,p,c,b,_⟩ := bridge_fill C tot hd x y
  have inv (j) : σ (σ j) = j := Equiv.swap_apply_self _ _ _
  have part : EfRadius.partition (B ∘ σ) := by
    intro g
    obtain ⟨s,gs,uniq⟩ := p g
    refine ⟨σ s,by simpa only [comp_apply,inv] using gs,?_⟩
    intro t gt
    have u := uniq (σ t) gt
    exact (inv t).symm.trans (congrArg σ u)
  have card (s) : ((B ∘ σ) s).card = N s := by
    rw [comp_apply,c]
    exact congrArg N (inv s)
  have q : seat (profile r v) (B ∘ σ) f d := (bridge_seat part card).mpr w
  have atD : (B ∘ σ) d = X := by
    simp only [comp_apply,σ,Equiv.swap_apply_left,b]
  refine ⟨(B ∘ σ) ∘ f,?_⟩
  rw [← atD]
  exact live q

lemma bridge_short {m : ℕ} {X Y : Bag m} (h : X ⊆ Y) (a : Y.card ≤ X.card + 1) :
    Short X Y := by
  by_cases e : X = Y
  · exact .inl e
  obtain ⟨g,gy,gx⟩ := Finset.not_subset.mp (show ¬ Y ⊆ X from fun t => e (Subset.antisymm h t))
  refine .inr ⟨g,gy,eq_of_subset_of_card_le (subset_erase.mpr ⟨h,gx⟩) ?_⟩
  rw [card_erase_of_mem gy]
  omega

lemma bridge_close {r : ℕ} {v : Scores} {X : Bag (6*r+2)} (h : close r v X.card) :
    covered (profile r v) X := by
  obtain ⟨z,w,l,u⟩ := h
  rcases le_total z X.card with le|le
  · obtain ⟨Y,ys,y⟩ := exists_subset_card_eq le
    obtain ⟨R,p⟩ := bridge_free (X := Y) (v := v) (by rwa [y])
    exact ⟨Y,bridge_short ys (by omega),Y,R,p,.inl rfl⟩
  have bound : z ≤ (univ : Bag (6*r+2)).card := by
    obtain ⟨N,f,d,q,e⟩ := w
    have t := q.1
    rw [card_univ,Fintype.card_fin]
    have casesD : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases casesD with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨Y,ys,_,y⟩ := exists_subsuperset_card_eq (subset_univ X) le bound
  obtain ⟨R,p⟩ := bridge_free (X := Y) (v := v) (by rwa [y])
  exact ⟨X,.inl rfl,Y,R,p,bridge_short ys (by omega)⟩

lemma lift_goal {r : ℕ} {v : Scores} (h : goal r v) {A : Board (6*r+2)}
    (ha : shape r A) (p : EfRadius.partition A) :
    ∃ B, distance A B ≤ 2*r ∧ EfRadius.two (profile r v) B := by
  obtain ⟨N,f,d,w,l,u,t,i,j,ne,ci,cj⟩ := h
  obtain ⟨a,b,c,e⟩ := ha
  obtain ⟨X,xs,x⟩ := exists_subset_card_eq (show N 0 ≤ (A 0).card by omega)
  obtain ⟨Y,ys,y⟩ := exists_subset_card_eq (show N 1 ≤ (A 1).card by omega)
  have hd : Disjoint X Y := disjoint_left.mpr fun {g} gx gy =>
    (show (0 : Fin 4) ≠ 1 by decide) ((p g).unique (xs gx) (ys gy))
  obtain ⟨B,q,card,b0,b1⟩ := bridge_fill N w.1 hd x y
  refine ⟨B,?_,f,d,(bridge_seat q card).mpr w,i,j,ne,bridge_close ?_,bridge_close ?_⟩
  · rw [distance,Fin.sum_univ_four,b0,b1,c,e,card_sdiff_of_subset xs,card_sdiff_of_subset ys]
    simp only [empty_sdiff,card_empty]
    omega
  · rwa [card]
  rwa [card]

variable {v : Scores} {r a b c d s : ℕ} {i j k : Fin 3}

def beats (v : Scores) (i : Fin 3) (a b : ℕ) :=
  ¬ low v i a ∧ ¬ high v i b
def maj (v : Scores) (a b : ℕ) :=
  ∃ i j, i ≠ j ∧ beats v i a b ∧ beats v j a b

lemma yesHigh (h : ¬ low v i a) : high v i a := by unfold low at h; unfold high; grind
lemma yesLow (h : ¬ high v i a) : low v i a := by unfold high at h; unfold low; grind
lemma easy {A : Counts} {s' : Fin 4} (h : high v i (A s')) : ok v i A s' := fun _ => .inl h

lemma pick3 (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases i <;> decide

lemma last3 (i j : Fin 3) (e : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
  have t : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide
  exact t i j e

lemma trio (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by
  have h : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide
  exact h i j k l ij ik jk

lemma play {A : Counts} {x y z w : Fin 4}
    (h : A 0 + A 1 + A 2 + A 3 = 6*r+2)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (apart : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w)
    (u : ok v i A x) (q : ok v j A y) (p : ok v k A z) :
    ∃ f, plays r v A f w ∧ f i = x ∧ f j = y ∧ f k = z := by
  let f := fun l : Fin 3 => if l = i then x else if l = j then y else z
  have fi : f i = x := by simp [f]
  have fj : f j = y := by simp [f,ij.symm]
  have fk : f k = z := by simp [f,ik.symm,jk.symm]
  refine ⟨f,⟨h,?_,?_,?_⟩,fi,fj,fk⟩
  · intro l m e
    have := trio ij ik jk l
    have := trio ij ik jk m
    grind
  · intro l
    have := trio ij ik jk l
    grind
  intro l
  rcases trio ij ik jk l with e|e|e <;> subst l
  · rwa [fi]
  · rwa [fj]
  rwa [fk]

lemma allLow {A : Counts} (h : ∀ t, low v i (A t)) (x : Fin 4) : ok v i A x :=
  fun t => .inr (h t)

lemma balanced (h : a ≤ 2*r) (l : ∀ i, low v i a) : free r v a := by
  let q := 6*r+2-a
  let A : Counts := ![q/3,(q+1)/3,(q+2)/3,a]
  have n : A 0 + A 1 + A 2 + A 3 = 6*r+2 := by simp [A,q]; omega
  have cmp {s t : ℕ} (i : Fin 3) (st : s ≤ t+1) (ts : t ≤ s+1) :
      high v i s ∨ low v i t := by
    unfold high low
    rcases (show s = t ∨ s = t-1 ∨ s-1 = t by omega) with e|e|e <;> grind
  refine ⟨A,Fin.castSucc,3,⟨n,Fin.castSucc_injective _,by decide,?_⟩,rfl⟩
  intro i t
  by_cases e : t = 3
  · subst t
    exact .inr (l _)
  apply cmp <;> fin_cases i <;> fin_cases t <;> simp [A] at e ⊢ <;> omega

/-- A non-pure high score below a third of the total already gives a spare. -/
lemma free_of_low (h : a ≤ 2*r) (l : low v i a) : free r v a := by
  by_cases all : ∀ k, low v k a
  · exact balanced h all
  push Not at all
  obtain ⟨k,nk⟩ := all
  have ik : i ≠ k := by grind
  obtain ⟨j,ij,kj⟩ := last3 i k ik
  by_cases lj : low v j a
  · let A : Counts := ![a,3*r+1-a,3*r+1-a,a]
    have n : A 0 + A 1 + A 2 + A 3 = 6*r+2 := by simp [A]; omega
    have go (p : Fin 3) (t : Fin 4) (e : t = 1 ∨ t = 2) (u : low v p a) :
        ok v p A t := by
      by_cases g : high v p (3*r+1-a)
      · apply easy
        rcases e with rfl|rfl <;> exact g
      apply allLow
      intro s
      have z := yesLow g
      fin_cases s <;> first | exact u | exact z
    obtain ⟨f,w,_⟩ := play (r := r) (v := v) (x := 1) (y := 2) (z := 0) (w := 3)
      n ij ik kj.symm (by decide) (go _ _ (.inl rfl) l) (go _ _ (.inr rfl) lj)
      (easy (yesHigh nk))
    exact ⟨A,f,3,w,rfl⟩
  let A : Counts := ![a,a,6*r+2-3*a,a]
  have n : A 0 + A 1 + A 2 + A 3 = 6*r+2 := by simp [A]; omega
  have oi : ok v i A 2 := by
    by_cases g : high v i (6*r+2-3*a)
    · exact easy g
    apply allLow
    intro s
    have z := yesLow g
    fin_cases s <;> first | exact l | exact z
  obtain ⟨f,w,_⟩ := play (r := r) (v := v) (x := 2) (y := 0) (z := 1) (w := 3)
    n ij ik kj.symm (by decide) oi (easy (yesHigh lj)) (easy (yesHigh nk))
  exact ⟨A,f,3,w,rfl⟩


def twin (v : Scores) (a b : ℕ) :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ¬ beats v i b a ∧ ¬ beats v j b a ∧ ¬ beats v k a b

lemma makeTwin (h : ¬ maj v b a) (ex : ∃ k, ¬ beats v k a b) : twin v a b := by
  obtain ⟨k,n,others⟩ : ∃ k, ¬ beats v k a b ∧ (∀ i, i ≠ k → ¬ beats v i b a) := by
    by_cases e : ∃ k, beats v k b a
    · obtain ⟨k,w⟩ := e
      exact ⟨k,fun g => g.1 (yesLow w.2), fun i ik u => h ⟨i,k,ik,u,w⟩⟩
    obtain ⟨k,w⟩ := ex
    exact ⟨k,w,fun i _ g => e ⟨i,g⟩⟩
  obtain ⟨i,j,ki,kj,ij⟩ := pick3 k
  exact ⟨i,j,k,ij,ki.symm,kj.symm,others i ki.symm,others j kj.symm,n⟩

lemma pairOk {A : Counts} {x : Fin 4} (t : ∀ s, A s = a ∨ A s = b)
    (e : A x = a) (h : ¬ beats v i b a) : ok v i A x := by
  intro s
  rw [e]
  by_cases hi : high v i a
  · exact .inl hi
  right
  rcases t s with g|g
  · rw [g]
    exact yesLow hi
  rw [g]
  by_contra n
  exact h ⟨n,hi⟩

lemma useTwin (sum : a + b = 3*r+1) (near : a ≤ r ∨ b ≤ r) (q : twin v a b) :
    free r v b ∧ (close r v a → goal r v) := by
  obtain ⟨i,j,k,ij,ik,jk,hi,hj,hk⟩ := q
  have aux (A : Counts) (x y z w : Fin 4)
      (apart : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w)
      (n : A 0 + A 1 + A 2 + A 3 = 6*r+2)
      (dim : A 0 ≤ 3*r+1 ∧ A 1 ≤ 3*r+1 ∧ 4*r+2 ≤ A 0 + A 1)
      (t : ∀ s, A s = a ∨ A s = b)
      (hx : A x = a) (hy : A y = a) (hz : A z = b) (hw : A w = b) :
      free r v b ∧ (close r v a → goal r v) := by
    obtain ⟨f,h,fi,fj,_⟩ := play n ij ik jk apart (pairOk t hx hi) (pairOk t hy hj)
      (pairOk (fun s => (t s).symm) hz hk)
    exact ⟨⟨A,f,w,h,hw⟩,fun c => ⟨A,f,w,h,dim.1,dim.2.1,dim.2.2,
      i,j,ij,by rwa [fi,hx],by rwa [fj,hy]⟩⟩
  rcases near with p|p
  · refine aux ![b,b,a,a] 2 3 0 1 (by decide) (by simp; omega)
      (by simp; omega) ?_ rfl rfl rfl rfl
    intro s
    fin_cases s <;> simp
  refine aux ![a,a,b,b] 0 1 2 3 (by decide) (by simp; omega)
    (by simp; omega) ?_ rfl rfl rfl rfl
  intro s
  fin_cases s <;> simp

lemma bothMaj (h : ¬ goal r v) (sum : a + b = 3*r+1) (near : a ≤ r) :
    maj v a b ∨ maj v b a := by
  by_contra! n
  have x : twin v a b := by
    apply makeTwin n.2
    by_contra! all
    exact n.1 ⟨0,1,by decide,all 0,all 1⟩
  have y : twin v b a := by
    apply makeTwin n.1
    by_contra! all
    exact n.2 ⟨0,1,by decide,all 0,all 1⟩
  exact h ((useTwin sum (.inl near) x).2 ⟨a,(useTwin (r := r) (by omega) (.inr near) y).1,
    by omega,by omega⟩)

lemma opposite {c d : ℕ} (u : maj v a b) (w : maj v c d)
    (ad : a ≤ d+1) (da : d ≤ a+1) : False := by
  obtain ⟨i,j,ij,g,f⟩ := u
  obtain ⟨k,l,kl,t,p⟩ := w
  have aux (s : Fin 3) (r1 : beats v s a b) (r2 : beats v s c d) : False := by
    have m := r1.1
    have n := r2.2
    unfold low at m
    unfold high at n
    rcases (show a = d ∨ a = d-1 ∨ a-1 = d by omega) with e|e|e <;> grind
  have inter : ∀ i j k l : Fin 3, i ≠ j → k ≠ l → i = k ∨ i = l ∨ j = k ∨ j = l := by
    decide
  rcases inter _ _ _ _ ij kl with e|e|e|e <;> subst_vars <;> first
    | exact aux _ g t
    | exact aux _ g p
    | exact aux _ f t
    | exact aux _ f p

lemma corridor (h : ¬ goal r v) (near : a ≤ r) (sum : a+b = 3*r+1)
    (u : maj v 0 (3*r+1)) : maj v a b := by
  induction a generalizing b with
  | zero =>
    have : b = 3*r+1 := by omega
    rwa [this]
  | succ a ih =>
    have prior := ih (b := b+1) (by omega) (by omega)
    exact (bothMaj h sum near).resolve_right fun w => opposite prior w (by omega) (by omega)

lemma corridor' (h : ¬ goal r v) (near : a ≤ r) (sum : a+b = 3*r+1)
    (u : maj v (3*r+1) 0) : maj v b a := by
  induction a generalizing b with
  | zero =>
    have : b = 3*r+1 := by omega
    rwa [this]
  | succ a ih =>
    have prior := ih (b := b+1) (by omega) (by omega)
    exact (bothMaj h sum near).resolve_left fun w => opposite prior w (by omega) (by omega)

lemma forced (h : ¬ goal r v) (sum : a + b = 3*r+1) (near : a ≤ r ∨ b ≤ r)
    (m : maj v a b) (c : close r v a) (i : Fin 3) : beats v i a b := by
  by_contra e
  exact h ((useTwin sum near (makeTwin (fun y => opposite m y (by omega) (by omega))
    ⟨i,e⟩)).2 c)

lemma crossing {P : ℕ → Prop} (l : a ≤ b) (p : P a) (q : ¬ P b) :
    ∃ s, a ≤ s ∧ s < b ∧ P s ∧ ¬ P (s+1) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact (q p).elim
  | succ b ih =>
    by_cases e : a = b+1
    · subst a
      contradiction
    by_cases u : P b
    · exact ⟨b,by omega,by omega,u,q⟩
    obtain ⟨s,w,x,y,z⟩ := ih (by omega) u
    exact ⟨s,w,by omega,y,z⟩

def bright (v : Scores) (a : ℕ) := ∀ i, v i a = true

lemma darkFree (h : a ≤ 2*r) (l : ¬ bright v a) : free r v a := by
  unfold bright at l
  push Not at l
  obtain ⟨i,u⟩ := l
  exact free_of_low (i := i) h (.inl (by grind))

lemma largeSide (h : ¬ goal r v) (u : maj v (3*r+1) 0) : False := by
  have m := corridor' h (a := r) (b := 2*r+1) le_rfl (by omega) u
  have top : bright v (2*r) := by
    intro i
    by_contra e
    have c : close r v (2*r+1) :=
      ⟨2*r,free_of_low (i := i) le_rfl (.inl (by grind)),by omega,by omega⟩
    have y := (forced h (by omega) (.inr le_rfl) m c i).1
    apply y
    right
    rw [show 2*r+1-1 = 2*r by omega]
    grind
  have bottom : ¬ bright v r := by
    obtain ⟨i,_,_,w,_⟩ := m
    intro e
    exact w.2 (.inl (e i))
  obtain ⟨s,rs,s2,v0,v1⟩ := crossing (P := fun z => ¬ bright v z)
    (show r ≤ 2*r by omega) bottom (not_not.mpr top)
  have light : bright v (s+1) := not_not.mp v1
  have c : close r v (s+1) := ⟨s,darkFree (by omega) v0,by omega,by omega⟩
  let w := 4*r+2-(s+1)
  let z := 2*r-(s+1)
  have wz : w+z+(s+1)+(s+1) = 6*r+2 := by unfold w z; omega
  have lo : 2*r+1 ≤ w := by unfold w; omega
  have hi : w ≤ 3*r+1 := by unfold w; omega
  obtain ⟨i,_,_,first,_⟩ := corridor' h (a := 3*r+1-w) (b := w) (by omega) (by omega) u
  obtain ⟨j,k,ij,ik,jk⟩ := pick3 i
  let A : Counts := ![w,s+1,s+1,z]
  have t : A 0 + A 1 + A 2 + A 3 = 6*r+2 := by simp [A]; omega
  have wi : ok v i A 0 := easy (yesHigh first.1)
  have bj : ok v j A 1 := easy (.inl (light _))
  have bk : ok v k A 2 := easy (.inl (light _))
  obtain ⟨f,y,_,fj,fk⟩ := play (w := 3) t ij ik jk (by decide) wi bj bk
  exact h ⟨A,f,3,y,hi,by simp [A]; omega,by simp [A,w]; omega,j,k,jk,
    by rw [fj]; exact c,by rw [fk]; exact c⟩

lemma smallSide (h : ¬ goal r v) (u : maj v 0 (3*r+1)) {f : Fin 3 → Fin 4} {d : Fin 4}
    (start : plays r v ![3*r+1,3*r+1,0,0] f d) : False := by
  obtain ⟨i,fi⟩ : ∃ i, f i = 0 ∨ f i = 1 := by
    have p : ∀ g : Fin 3 → Fin 4, (∀ a b, g a = g b → a = b) →
        ∃ i, g i = 0 ∨ g i = 1 := by decide
    exact p f (fun _ _ e => start.2.1 e)
  have take : ¬ beats v i 0 (3*r+1) := by
    intro e
    have t := start.2.2.2 i 2
    rcases fi with m|m <;> rw [m] at t <;> exact t.elim e.2 e.1
  have none : ¬ free r v 0 := fun w =>
    take (forced h (by omega) (.inl (Nat.zero_le _)) u ⟨0,w,by omega,by omega⟩ i)
  have reach : high v i (3*r+1) := by
    by_contra q
    exact take ⟨fun l => none (free_of_low (i := i) (Nat.zero_le _) l),q⟩
  have p := makeTwin (a := 0) (b := 3*r+1)
    (fun e => opposite u e (by omega) (by omega)) ⟨i,take⟩
  have c : close r v (3*r+1) :=
    ⟨_,(useTwin (r := r) (by omega) (.inl (Nat.zero_le _)) p).1,by omega,by omega⟩
  have top : ¬ bright v (2*r) := by
    intro all
    let A : Counts := ![2*r+1,2*r+1,2*r,0]
    have n : A 0 + A 1 + A 2 + A 3 = 6*r+2 := by simp [A]; omega
    apply none
    refine ⟨A,Fin.castSucc,3,⟨n,Fin.castSucc_injective _,by decide,?_⟩,rfl⟩
    intro j
    apply easy
    fin_cases j
    · exact .inr (all _)
    · exact .inr (all _)
    exact .inl (all _)
  have bottom : bright v r := by
    intro j
    have w := corridor h (a := r) (b := 2*r+1) le_rfl (by omega) u
    by_contra n
    have l : low v j r := .inl (by grind)
    have x : close r v r := ⟨_,free_of_low (by omega) l,by omega,by omega⟩
    exact (forced h (by omega) (.inl le_rfl) w x j).1 l
  obtain ⟨s,rs,s2,v0,v1⟩ := crossing (P := bright v) (by omega) bottom top
  have y : close r v s := ⟨s+1,darkFree (by omega) v1,by omega,by omega⟩
  obtain ⟨j,k,ij,ik,jk⟩ := pick3 i
  let A : Counts := ![3*r+1,3*r+1-s,s,0]
  have t : A 0 + A 1 + A 2 + A 3 = 6*r+2 := by simp [A]; omega
  have wi : ok v i A 0 := easy reach
  have bj : ok v j A 2 := easy (.inl (v0 _))
  have bk : ok v k A 3 := easy (yesHigh fun l =>
    none (free_of_low (i := k) (a := 0) (Nat.zero_le _) l))
  obtain ⟨g,w,gi,gj,_⟩ := play (w := 1) t ij ik jk (by decide) wi bj bk
  exact h ⟨A,g,1,w,le_rfl,by simp [A],by simp [A]; omega,i,j,ij,
    by rw [gi]; exact c,by rw [gj]; exact y⟩

lemma reach (r : ℕ) (v : Scores) {f d}
    (start : plays r v ![3*r+1,3*r+1,0,0] f d) : goal r v := by
  by_contra h
  rcases bothMaj h (a := 0) (b := 3*r+1) (by omega) (Nat.zero_le _) with u|u
  · exact smallSide h u start
  exact largeSide h u

end EfRadiusUpper

open EfRadiusUpper EfRadius in
theorem ef1_four_two_covered_distance_upper (r : ℕ) (v : Scores) (A : Board (6*r+2))
    (ha : shape r A) (f : Fin 3 → Fin 4) (d : Fin 4)
    (s : seat (profile r v) A f d) :
    ∃ B, distance A B ≤ 2*r ∧ two (profile r v) B := by
  exact lift_goal (reach r v (lift_start ha s)) ha s.1
