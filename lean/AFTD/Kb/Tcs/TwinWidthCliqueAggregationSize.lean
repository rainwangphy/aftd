import AFTD.Prelude
import AFTD.Kb.Tcs.TwinWidthContraction
import AFTD.Kb.Tcs.TwinWidthRedNeighbors
import AFTD.Kb.Tcs.IsCliqueAggregator
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.C

/-!
# twin_width_clique_aggregation_size

Topic: algorithms   Node: 3e55ec09dae2

Provenance: original. Related work: OP-3915, arXiv:2612.27179, Definition 1 and Open Question 10. Section 7 gives an order n^{O(1/ε)} construction for cographs. Theorem 8 gives polynomial aggregation with class-dependent exponents under its hereditary hypothesis. This is a size result with the width removed from the exponent. The machine running time in Open Question 10 remains a separate obligation.

Let n,k,q be natural numbers, G a simple graph on Fin n, and C a sequence of n maps from Fin n to Fin n satisfying twin_width_contraction G C k. Let ε be real with q ≥ 1 and 1 ≤ ε q. There exists a list L of finite subsets of Fin n satisfying is_clique_aggregator G ε L, whose length satisfies both inequalities |L| ≤ 2^(2 ((1+6q (2(k+1)))^2 (4q(k+1)))) (max(2,n))^(18q) and |L| ≤ 2^(676 (k+1)^6) (max(2,n))^(676 q^6+18q).
-/

namespace WidthCover
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {n k b : ℕ} {G : SimpleGraph (Fin n)} {C : Fin n → Fin n → Fin n}
variable {U A B E P K : (Finset (Fin n))}
lemma two {i j : (Fin n)} (hw : twin_width_contraction G C k)
    (hij : i.val + 1 = j.val) {a : (Fin n)} (ha : ∀ x ∈ A, C j x = a) :
    (A.image (C i)).card ≤ 2 := by
  let f (u : (Fin n)) := if h : ∃ x, C i x = u then C j h.choose else a
  have fe (x : (Fin n)) : f (C i x) = C j x := by
    have h : ∃ z, C i z = C i x := ⟨x,rfl⟩
    dsimp [f]
    rw [dif_pos h]
    exact hw.2.1 i j (by omega) _ _ h.choose_spec
  let D := (univ.image (C i)) \ A.image (C i)
  have sub : univ.image (C j) ⊆ insert a (D.image f) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    rw [mem_insert]
    by_cases h : C i x ∈ A.image (C i)
    · obtain ⟨z,hz,eq⟩ := mem_image.mp h
      exact Or.inl ((hw.2.1 i j (by omega) z x eq).symm.trans (ha z hz))
    · exact Or.inr (mem_image.mpr ⟨C i x,mem_sdiff.mpr
        ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,h⟩,fe x⟩)
  have d : D.card + (A.image (C i)).card = (univ.image (C i)).card :=
    card_sdiff_add_card_eq_card (image_mono _ (subset_univ _))
  have u := (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le 1))
  rw [hw.1] at u d
  omega

lemma stage (hw : twin_width_contraction G C k) (bp : 0 < b) (big : b ≤ U.card) :
    ∃ i : (Fin n), (∃ a, b ≤ (U.filter fun x => C i x = a).card) ∧
       ∀ a, (U.filter fun x => C i x = a).card ≤ 2*b := by
  have un := card_le_univ U
  rw [Fintype.card_fin] at un
  let j : (Fin n) := ⟨n-1, by omega⟩
  have sj : (univ.image (C j)).card = 1 := by rw [hw.1]; dsimp [j]; omega
  obtain ⟨a,ha⟩ := card_eq_one.mp sj
  let Z := univ.filter fun i : (Fin n) => ∃ a, b ≤ (U.filter fun x => C i x = a).card
  have jz : j ∈ Z := by
    refine mem_filter.mpr ⟨mem_univ _,a,?_⟩
    have h : (U.filter fun x => C j x = a) = U := by
      apply filter_true_of_mem
      intro x _
      exact mem_singleton.mp (ha ▸ (show C j x ∈ univ.image (C j) from mem_image_of_mem _ (mem_univ _)))
    rwa [h]
  obtain ⟨i,hi,m⟩ := exists_min_image Z Fin.val ⟨j,jz⟩
  refine ⟨i,(mem_filter.mp hi).2,?_⟩
  intro t
  let S := U.filter fun x => C i x = t
  change S.card ≤ 2*b
  by_cases iz : i.val = 0
  · have eq : (univ.image (C i)).card = (univ : (Finset (Fin n))).card := by
      rw [hw.1,card_univ,Fintype.card_fin,iz,Nat.sub_zero]
    have inj := injOn_of_card_image_eq eq
    have e : S.card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      exact inj (mem_univ x) (mem_univ y) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    omega
  let l : (Fin n) := ⟨i.val-1,by omega⟩
  have il : l.val + 1 = i.val := by dsimp [l]; omega
  have cap (d : (Fin n)) : (U.filter fun x => C l x = d).card ≤ b := by
    by_contra! h
    have w := m l (mem_filter.mpr ⟨mem_univ _,d,h.le⟩)
    omega
  let R := S.image (C l)
  have lim : R.card ≤ 2 := two hw il (a:=t) (fun x hx => (mem_filter.mp hx).2)
  let H := fun d => U.filter fun x => C l x = d
  have sub : S ⊆ R.biUnion H := by
    intro x hx
    exact mem_biUnion.mpr ⟨C l x,mem_image_of_mem _ hx,mem_filter.mpr ⟨(mem_filter.mp hx).1,rfl⟩⟩
  calc
    _ ≤ (R.biUnion H).card := card_le_card sub
    _ ≤ ∑ d ∈ R, (H d).card := card_biUnion_le
    _ ≤ ∑ _d ∈ R, b := sum_le_sum fun d _ => cap d
    _ = R.card*b := by simp
    _ ≤ 2*b := Nat.mul_le_mul_right b lim

structure Piece (G : SimpleGraph (Fin n)) (k b : ℕ) (U A E P : (Finset (Fin n))) : Prop where
  lower : b ≤ A.card
  upper : A.card ≤ 2*b
  width : E.card ≤ 2*(k+1)*b
  ae : A ⊆ E
  eu : E ⊆ U
  pu : P ⊆ U \ A
  full : ∀ x ∈ A, ∀ y ∈ P, G.Adj x y
  reach : ∀ x ∈ A, ∀ y ∈ U, G.Adj x y → y ∈ E ∪ P

lemma piece (hw : twin_width_contraction G C k) (bp : 0 < b) (big : b ≤ U.card) :
    ∃ A E P, Piece G k b U A E P := by
  obtain ⟨i,⟨a,ha⟩,cap⟩ := stage hw bp big
  let H := fun d => U.filter fun x => C i x = d
  let A := H a
  let R := insert a (twin_width_red_neighbors G (C i) a)
  let E := R.biUnion H
  let P := (U \ E).filter fun y => ∃ x ∈ A, G.Adj x y
  have ae : A ⊆ E := fun x h => mem_biUnion.mpr ⟨a,mem_insert_self _ _,h⟩
  have w : R.card ≤ k+1 := (card_insert_le _ _).trans (Nat.add_le_add_right (hw.2.2 i a) 1)
  refine ⟨A,E,P,ha,cap a,?_,ae,?_,?_,?_,?_⟩
  · calc
      E.card ≤ ∑ d ∈ R, (H d).card := card_biUnion_le
      _ ≤ ∑ _d ∈ R, 2*b := sum_le_sum fun d _ => cap d
      _ = R.card*(2*b) := by simp
      _ ≤ (k+1)*(2*b) := Nat.mul_le_mul_right (2*b) w
      _ = _ := by ring
  · intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  · intro y hy
    obtain ⟨u,v⟩ := mem_sdiff.mp (mem_filter.mp hy).1
    exact mem_sdiff.mpr ⟨u,fun h => v (ae h)⟩
  · intro x hx y hy
    obtain ⟨h,z,hz,e⟩ := mem_filter.mp hy
    obtain ⟨yu,ye⟩ := mem_sdiff.mp h
    have no : C i y ∉ R := fun r => ye (mem_biUnion.mpr ⟨C i y,r,mem_filter.mpr ⟨yu,rfl⟩⟩)
    by_contra hn
    apply no
    have t : C i y ≠ a := fun he => no (mem_insert.mpr (.inl he))
    refine mem_insert.mpr (.inr ?_)
    unfold twin_width_red_neighbors
    exact mem_filter.mpr ⟨mem_univ _,t,⟨z,y,(mem_filter.mp hz).2,rfl,e⟩,
      x,y,(mem_filter.mp hx).2,rfl,hn⟩
  · intro x hx y hy e
    by_cases h : y ∈ E
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,h⟩,x,hx,e⟩)

lemma Piece.rest (p : Piece G k b U A E P) (sub : K ⊆ U)
    (cl : G.IsClique (K : Set (Fin n))) (hit : ¬ K ⊆ U \ A) : K ⊆ E ∪ P := by
  have t : ∃ x ∈ K, x ∈ A := by
    by_contra! h
    exact hit fun x hx => mem_sdiff.mpr ⟨sub hx,h x hx⟩
  obtain ⟨x,hx,xa⟩ := t
  intro y hy
  by_cases h : x = y
  · subst y
    exact mem_union_left _ (p.ae xa)
  exact p.reach x xa y (sub hy) (cl hx hy h)

def miss (G : SimpleGraph (Fin n)) (A B : (Finset (Fin n))) : ℕ :=
  ∑ x ∈ A, (B.filter fun y => ¬G.Adj x y).card

lemma symm (G : SimpleGraph (Fin n)) (A B : (Finset (Fin n))) : miss G A B = miss G B A := by
  simp only [miss,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [G.adj_comm]

lemma add (G : SimpleGraph (Fin n)) (A B S : (Finset (Fin n))) :
    miss G (A ∪ B) S ≤ miss G A S + miss G B S := by
  unfold miss
  rw [← sum_union_inter]
  omega

lemma join (G : SimpleGraph (Fin n)) (A B : (Finset (Fin n))) :
    miss G (A ∪ B) (A ∪ B) ≤ 2 * miss G A (A ∪ B) + miss G B B := by
  have h := add G A B (A ∪ B)
  have g := add G A B B
  rw [symm G (A ∪ B) B] at g
  have t : miss G A B ≤ miss G A (A ∪ B) := by
    apply sum_le_sum
    intro x _
    exact card_le_card (filter_subset_filter _ subset_union_right)
  omega

lemma charge {w : ℕ} (e : E.card ≤ w) (sub : B ⊆ E ∪ P)
    (full : ∀ x ∈ A, ∀ y ∈ P, G.Adj x y) : miss G A B ≤ A.card*w := by
  unfold miss
  calc
    _ ≤ ∑ _x ∈ A, w := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ e
      apply card_le_card
      intro y hy
      obtain ⟨hy,bad⟩ := mem_filter.mp hy
      exact (mem_union.mp (sub hy)).resolve_right (fun z => bad (full x hx y z))
    _ = _ := by simp

lemma extend {w : ℕ} (e : E.card ≤ w) (ae : A ⊆ E) (sub : B ⊆ E ∪ P)
    (full : ∀ x ∈ A, ∀ y ∈ P, G.Adj x y) (dis : Disjoint A B)
    (low : miss G B B ≤ 2*w*B.card) :
    miss G (A ∪ B) (A ∪ B) ≤ 2*w*(A ∪ B).card := by
  have o : A ∪ B ⊆ E ∪ P := union_subset (ae.trans subset_union_left) sub
  have h := charge e o full
  refine (join G A B).trans ?_
  rw [card_union_of_disjoint dis]
  nlinarith

def covers (G : SimpleGraph (Fin n)) (U : (Finset (Fin n))) (L : List (Finset (Fin n))) : Prop :=
  ∀ K : (Finset (Fin n)), K ⊆ U → G.IsClique (K : Set (Fin n)) → ∃ S ∈ L, K ⊆ S
def inside (U : (Finset (Fin n))) (L : List (Finset (Fin n))) : Prop := ∀ S ∈ L, S ⊆ U
lemma smallMiss (G : SimpleGraph (Fin n)) (A : (Finset (Fin n))) : miss G A A ≤ A.card*A.card := by
  simpa [miss] using (sum_le_card_nsmul A (fun x => (A.filter fun y => ¬G.Adj x y).card) A.card
    (fun _ _ => card_filter_le _ _))

lemma depth {t : ℕ} (big : U.card < (t+1)*b) (lo : b ≤ A.card)
    (au : A ⊆ U) : (U \ A).card < t*b := by
  rw [Nat.add_mul,one_mul] at big
  have := card_sdiff_add_card_eq_card au
  omega

lemma fine (hw : twin_width_contraction G C k) (bp : 0 < b)
    (t : ℕ) (size : U.card < t*b) :
    ∃ L, covers G U L ∧ inside U L ∧ L.length ≤ 2^t ∧
      ∀ S ∈ L, miss G S S ≤ 2*(2*(k+1)*b)*S.card := by
  induction t generalizing U with
  | zero => simp at size
  | succ t ih =>
    by_cases big : b ≤ U.card
    · obtain ⟨A,E,P,p⟩ := piece hw bp big
      have au := p.ae.trans p.eu
      have room := depth size p.lower au
      let W := (E ∪ P) \ A
      have wu : W ⊆ U \ A := sdiff_subset_sdiff (union_subset p.eu (p.pu.trans sdiff_subset)) Subset.rfl
      obtain ⟨L,lc,li,ll,lm⟩ := ih room
      obtain ⟨R,rc,ri,rl,rm⟩ := ih (lt_of_le_of_lt (card_le_card wu) room)
      refine ⟨L ++ R.map (fun S => A ∪ S),?_,?_,?_,?_⟩
      · intro K ku cl
        by_cases z : K ⊆ U \ A
        · obtain ⟨S,s,v⟩ := lc K z cl
          exact ⟨S,List.mem_append_left _ s,v⟩
        have he := p.rest ku cl z
        obtain ⟨S,s,v⟩ := rc (K \ A) (sdiff_subset_sdiff he Subset.rfl)
          (SimpleGraph.IsClique.subset (show (↑(K \ A) : Set (Fin n)) ⊆ ↑K from
            fun _ h => sdiff_subset h) cl)
        refine ⟨A ∪ S,List.mem_append_right _ (List.mem_map.mpr ⟨S,s,rfl⟩),?_⟩
        intro x hx
        by_cases h : x ∈ A
        · exact mem_union_left _ h
        exact mem_union_right _ (v (mem_sdiff.mpr ⟨hx,h⟩))
      · intro S hs
        rcases List.mem_append.mp hs with h|h
        · exact (li S h).trans sdiff_subset
        obtain ⟨T,ht,rfl⟩ := List.mem_map.mp h
        exact union_subset au (((ri T ht).trans wu).trans sdiff_subset)
      · rw [List.length_append,List.length_map,pow_succ]
        omega
      · intro S hs
        rcases List.mem_append.mp hs with h|h
        · exact lm S h
        obtain ⟨T,ht,rfl⟩ := List.mem_map.mp h
        refine extend p.width p.ae ((ri T ht).trans sdiff_subset) p.full ?_ (rm T ht)
        exact disjoint_left.mpr fun _ ha h => (mem_sdiff.mp (ri T ht h)).2 ha
    · refine ⟨[U],fun K ku _ => ⟨U,by simp,ku⟩,?_,?_,?_⟩
      · intro S h; simpa [List.mem_singleton.mp h]
      · simp only [List.length_singleton]; exact Nat.one_le_pow _ _ (by decide)
      · intro S h
        rw [List.mem_singleton.mp h]
        have l : b ≤ 2*(2*(k+1)*b) := by nlinarith [Nat.zero_le (k*b)]
        exact (smallMiss G U).trans (Nat.mul_le_mul_right _ (by omega))

lemma coarse (hw : twin_width_contraction G C k) (bp : 0 < b) (h r : ℕ)
    (size : U.card < r*b) :
    (∃ D ⊆ U, h*b ≤ D.card ∧ miss G D D ≤ 2*(2*b)*D.card) ∨
    (∃ L, covers G U L ∧ inside U L ∧ L.length ≤ r^h ∧
      ∀ S ∈ L, S.card ≤ b+h*(2*(k+1)*b)) := by
  induction h generalizing U r with
  | zero =>
    left
    exact ⟨∅,empty_subset _,by simp,by simp [miss]⟩
  | succ h ih =>
    induction r generalizing U with
    | zero => simp at size
    | succ r ir =>
      by_cases big : b ≤ U.card
      · obtain ⟨A,E,P,p⟩ := piece hw bp big
        have au := p.ae.trans p.eu
        have room := depth size p.lower au
        rcases ir room with ⟨D,d,m,o⟩ | ⟨L,lc,li,ll,lm⟩
        · exact Or.inl ⟨D,d.trans sdiff_subset,m,o⟩
        have small : P.card < r*b := (card_le_card p.pu).trans_lt room
        rcases ih r small with ⟨D,d,m,o⟩ | ⟨R,rc,ri,rl,rm⟩
        · left
          have dis : Disjoint A D := disjoint_left.mpr fun _ ha hd =>
            (mem_sdiff.mp (p.pu (d hd))).2 ha
          refine ⟨A ∪ D,union_subset au ((d.trans p.pu).trans sdiff_subset),?_,?_⟩
          · rw [card_union_of_disjoint dis, Nat.succ_mul]
            have := p.lower
            omega
          exact extend p.upper Subset.rfl (d.trans subset_union_right) p.full dis o
        right
        refine ⟨L ++ R.map (fun S => E ∪ S),?_,?_,?_,?_⟩
        · intro K ku cl
          by_cases z : K ⊆ U \ A
          · obtain ⟨S,s,v⟩ := lc K z cl
            exact ⟨S,List.mem_append_left _ s,v⟩
          have he := p.rest ku cl z
          have sub : K \ E ⊆ P := by
            intro x hx
            exact (mem_union.mp (he (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
          obtain ⟨S,s,v⟩ := rc (K \ E) sub
            (SimpleGraph.IsClique.subset (show (↑(K \ E) : Set (Fin n)) ⊆ ↑K from
              fun _ h => sdiff_subset h) cl)
          refine ⟨E ∪ S,List.mem_append_right _ (List.mem_map.mpr ⟨S,s,rfl⟩),?_⟩
          intro x hx
          by_cases h : x ∈ E
          · exact mem_union_left _ h
          exact mem_union_right _ (v (mem_sdiff.mpr ⟨hx,h⟩))
        · intro S hs
          rcases List.mem_append.mp hs with a|a
          · exact (li S a).trans sdiff_subset
          obtain ⟨T,ht,rfl⟩ := List.mem_map.mp a
          exact union_subset p.eu (((ri T ht).trans p.pu).trans sdiff_subset)
        · rw [List.length_append,List.length_map]
          calc
            _ ≤ r^(h+1)+r^h := Nat.add_le_add ll rl
            _ = r^h*(r+1) := by rw [pow_succ]; ring
            _ ≤ (r+1)^(h+1) := by
              rw [pow_succ]
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) h)
        · intro S hs
          rcases List.mem_append.mp hs with a|a
          · exact lm S a
          obtain ⟨T,ht,rfl⟩ := List.mem_map.mp a
          have x := (card_union_le E T).trans (Nat.add_le_add p.width (rm T ht))
          rw [Nat.succ_mul]
          omega
      · right
        refine ⟨[U],fun K ku _ => ⟨U,by simp,ku⟩,?_,?_,?_⟩
        · intro S s; simpa [List.mem_singleton.mp s]
        · exact Nat.one_le_pow _ _ (by omega)
        · intro S s
          rw [List.mem_singleton.mp s]
          omega

set_option linter.unusedVariables false
def good (G : SimpleGraph (Fin n)) (q : ℕ) (S : Finset (Fin n)) : Prop :=
  G.IsClique (S : Set (Fin n)) ∨ q*miss G S S ≤ S.card*S.card

lemma pad {q : ℕ} {D Y : Finset (Fin n)}
    (lo : 6*q*b ≤ D.card) (m : miss G D D ≤ 2*(2*b)*D.card)
    (small : Y.card < b) : good G q (Y ∪ D) := by
  right
  have g : miss G Y (Y ∪ D) ≤ Y.card * (Y ∪ D).card := by
    unfold miss
    simpa using (sum_le_card_nsmul Y (fun x => ((Y ∪ D).filter fun y => ¬G.Adj x y).card)
      (Y ∪ D).card (fun _ _ => card_filter_le _ _))
  have up : D.card ≤ (Y ∪ D).card := card_le_card subset_union_right
  have w : miss G (Y ∪ D) (Y ∪ D) ≤ 6*b*(Y ∪ D).card := by
    refine (join G Y D).trans ?_
    have e := g.trans (Nat.mul_le_mul_right _ small.le)
    have d := m.trans (Nat.mul_le_mul_left _ up)
    nlinarith
  refine (Nat.mul_le_mul_left q w).trans ?_
  rw [← mul_assoc,show q*(6*b) = 6*q*b by ring]
  exact Nat.mul_le_mul_right _ (lo.trans up)

lemma finish {q z t : ℕ} {D : Finset (Fin n)} (hw : twin_width_contraction G C k)
    (zp : 0 < z) (size : U.card < t*z)
    (lo : 6*q*(4*q*(k+1)*z) ≤ D.card)
    (m : miss G D D ≤ 2*(2*(4*q*(k+1)*z))*D.card) :
    ∃ L, covers G U L ∧ L.length ≤ 2^t ∧ ∀ S ∈ L, good G q S := by
  obtain ⟨L,lc,_,hl,lm⟩ := fine hw zp t size
  let f := fun Y : Finset (Fin n) => if Y.card < 4*q*(k+1)*z then Y ∪ D else Y
  refine ⟨L.map f,?_,by simpa using hl,?_⟩
  · intro K ku cl
    obtain ⟨Y,hy,sub⟩ := lc K ku cl
    refine ⟨f Y,List.mem_map.mpr ⟨Y,hy,rfl⟩,sub.trans ?_⟩
    unfold f
    split
    · exact subset_union_left
    exact Subset.rfl
  intro S hs
  obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp hs
  unfold f
  split
  · exact pad lo m (by assumption)
  · rename_i h
    right
    calc
      _ ≤ q*(2*(2*(k+1)*z)*Y.card) := Nat.mul_le_mul_left _ (lm Y hy)
      _ = 4*q*(k+1)*z*Y.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_of_not_gt h)

lemma brute (U : Finset (Fin n)) (G : SimpleGraph (Fin n)) (q : ℕ) :
    ∃ L, covers G U L ∧ L.length ≤ 2^U.card ∧ ∀ S ∈ L, good G q S := by
  refine ⟨(U.powerset.filter fun K : Finset (Fin n) => G.IsClique (K : Set (Fin n))).toList,?_,?_,?_⟩
  · intro K ku cl
    exact ⟨K,by simp [ku,cl],Subset.rfl⟩
  · rw [length_toList,← card_powerset]
    exact card_filter_le _ _
  · intro S h
    exact Or.inl (mem_filter.mp (mem_toList.mp h)).2

def solved (G : SimpleGraph (Fin n)) (q : ℕ) (U : Finset (Fin n)) (B : ℕ) :=
  ∃ L, covers G U L ∧ L.length ≤ B ∧ ∀ S ∈ L, good G q S

lemma combine {q B : ℕ} {L : List (Finset (Fin n))} (lc : covers G U L)
    (ih : ∀ S ∈ L, solved G q S B) : solved G q U (L.length * B) := by
  suffices ∃ R : List (Finset (Fin n)), R.length ≤ L.length*B ∧
      (∀ S ∈ R, good G q S) ∧ ∀ S ∈ L, covers G S R by
    obtain ⟨R,a,h,v⟩ := this
    refine ⟨R,?_,a,h⟩
    intro K ku cl
    obtain ⟨S,s,t⟩ := lc K ku cl
    exact v S s K t cl
  clear lc
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons x xs h =>
    obtain ⟨A,c,f,g⟩ := ih x List.mem_cons_self
    obtain ⟨R,d,e,t⟩ := h (fun S s => ih S (List.mem_cons_of_mem x s))
    refine ⟨A++R,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · intro S s
      exact (List.mem_append.mp s).elim (g S) (e S)
    · intro S s K ku cl
      rcases List.mem_cons.mp s with rfl | v
      · obtain ⟨Y,y,z⟩ := c K ku cl
        exact ⟨Y,List.mem_append_left _ y,z⟩
      obtain ⟨Y,y,z⟩ := t S v K ku cl
      exact ⟨Y,List.mem_append_right _ y,z⟩

lemma lower (N a : ℕ) (pos : 0 < a) (enough : a ≤ N) :
    0 < N/a ∧ a*(N/a) ≤ N ∧ N < 2*a*(N/a) := by
  have l : 1 ≤ N/a := (Nat.le_div_iff_mul_le pos).mpr (by simpa using enough)
  refine ⟨l,Nat.mul_div_le _ _,?_⟩
  have h := Nat.lt_div_mul_add (a:=N) pos
  nlinarith [Nat.mul_le_mul_left a l]

lemma alg {q p h w : ℕ} (hw : twin_width_contraction G C k) (qp : 1 ≤ q)
    (he : h = 6*q) (pe : p = 1+h*(2*(k+1))) (we : w = 4*q*(k+1))
    (N : ℕ) (np : 1 ≤ N) (nu : U.card ≤ N) :
    solved G q U (2^(2*(p^2*w))*N^(3*h)) := by
  have hp : 0 < h := by omega
  have wp : 0 < w := by rw [we]; positivity
  have pp : 2 ≤ p := by nlinarith [Nat.zero_le (h*k)]
  have pos : 0 < p^2*w := by positivity
  induction N using Nat.strong_induction_on generalizing U with
  | h N ih =>
    by_cases big : p^2*w ≤ N
    · let z := N / (p^2*w)
      obtain ⟨zp,zn,nz⟩ := lower N _ pos big
      change 0 < z at zp
      let b := w*z
      have bp : 0 < b := Nat.mul_pos wp zp
      have w0 : N < 2*p^2*b := by
        dsimp [b,z]
        convert nz using 1
        ring
      have w1 : p*(p*b) ≤ N := by
        dsimp [b,z]
        convert zn using 1
        ring
      rcases coarse hw bp h (2*p^2) (nu.trans_lt w0) with ⟨D,_,d,m⟩|⟨L,c,_,l,s⟩
      · unfold b at d m
        rw [he,we] at d
        rw [we] at m
        obtain ⟨Y,y,t,r⟩ := finish hw zp (nu.trans_lt nz) d m
        exact ⟨Y,y,t.trans (Nat.le_mul_of_pos_right _ (by positivity)),r⟩
      · have nb : p*b < N := lt_of_lt_of_le (by nlinarith [Nat.mul_le_mul_right (p*b) pp]) w1
        have v (S) (a : S ∈ L) :
            solved G q S (2^(2*(p^2*w))*(p*b)^(3*h)) := by
          apply ih (p*b) nb (by exact Nat.mul_pos (by omega) bp)
          apply (s S a).trans
          rw [pe]
          exact le_of_eq (by ring)
        obtain ⟨R,t,rl,x⟩ := combine c v
        refine ⟨R,t,rl.trans ?_,x⟩
        have l0 : L.length ≤ p^(3*h) := by
          rw [pow_mul]
          apply l.trans
          apply Nat.pow_le_pow_left
          rw [pow_succ p 2,mul_comm (p^2)]
          exact Nat.mul_le_mul_right _ pp
        calc
          _ ≤ p^(3*h)*(2^(2*(p^2*w))*(p*b)^(3*h)) := Nat.mul_le_mul_right _ l0
          _ = 2^(2*(p^2*w))*(p*(p*b))^(3*h) := by rw [mul_pow p (p*b)]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w1 _)
    · obtain ⟨L,c,l,m⟩ := brute U G q
      exact ⟨L,c,l.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) (show U.card ≤ 2*(p^2*w) by omega)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))),m⟩

lemma valid {S : Finset (Fin n)} {q : ℕ} (qp : 1 ≤ q) {ε : ℝ} (e : 1 ≤ ε*q)
    (g : good G q S) :
    (1-ε)*S.card*(S.card-1 : ℝ) ≤ ∑ x ∈ S, ((S.filter (G.Adj x)).card : ℝ) := by
  have qp' : (1 : ℝ) ≤ q := by exact_mod_cast qp
  have ep : 0 ≤ ε := by nlinarith
  by_cases z : S = ∅
  · subst S
    simp
  have sp : (1 : ℝ) ≤ S.card := by exact_mod_cast (one_le_card.mpr (nonempty_iff_ne_empty.mpr z))
  have de : (∑ x ∈ S, ((S.filter (G.Adj x)).card : ℝ)) + (miss G S S : ℝ) =
      S.card*(S.card : ℝ) := by
    unfold miss
    rw [Nat.cast_sum,← sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, (S.card : ℝ) := by
        apply sum_congr rfl
        intro x _
        exact_mod_cast card_filter_add_card_filter_not (s:=S) (G.Adj x)
      _ = _ := by simp
  rcases g with cl|ag
  · have t : miss G S S ≤ S.card := by
      unfold miss
      calc
        _ ≤ ∑ _x ∈ S, 1 := by
          apply sum_le_sum
          intro x hx
          have a : S.filter (fun y => ¬G.Adj x y) ⊆ {x} := by
            intro y hy
            obtain ⟨hy,hn⟩ := mem_filter.mp hy
            exact mem_singleton.mpr (by_contra fun h => hn (cl hx hy (Ne.symm h)))
          exact (card_le_card a).trans (by simp)
        _ = _ := by simp
    have t' : (miss G S S : ℝ) ≤ S.card := by exact_mod_cast t
    nlinarith [mul_nonneg (mul_nonneg ep (Nat.cast_nonneg S.card)) (sub_nonneg.mpr sp)]
  · have t : (q : ℝ)*miss G S S ≤ (S.card : ℝ)*S.card := by exact_mod_cast ag
    have t' : (miss G S S : ℝ) ≤ ε*(S.card*S.card : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left t ep,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (miss G S S))]
    by_cases le : ε ≤ 1
    · nlinarith [mul_nonneg (sub_nonneg.mpr le) (Nat.cast_nonneg S.card)]
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)) (sub_nonneg.mpr sp))
        (sum_nonneg (fun _ _ => Nat.cast_nonneg _))

lemma separate (q k : ℕ) (qp : 1 ≤ q) :
    2*((1+6*q*(2*(k+1)))^2*(4*q*(k+1))) ≤ 676*(k+1)^6+676*q^6 := by
  have e : 1+6*q*(2*(k+1)) ≤ 13*q*(k+1) := by nlinarith
  calc
    _ ≤ 2*((13*q*(k+1))^2*(4*q*(k+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e _))
    _ = 1352*((k+1)^3*q^3) := by ring
    _ ≤ _ := by
      zify
      nlinarith [sq_nonneg (((k:ℤ)+1)^3-(q:ℤ)^3)]

end
end WidthCover

theorem twin_width_clique_aggregation_size {n k q : ℕ} (G : SimpleGraph (Fin n))
    (C : Fin n → Fin n → Fin n) (hw : twin_width_contraction G C k)
    (ε : ℝ) (qp : 1 ≤ q) (e : 1 ≤ ε*q) :
    ∃ L : List (Finset (Fin n)), is_clique_aggregator G ε L ∧
      L.length ≤ 2^(2*((1+6*q*(2*(k+1)))^2*(4*q*(k+1)))) * (max 2 n)^(18*q) ∧
      L.length ≤ 2^(676*(k+1)^6) * (max 2 n)^(676*q^6+18*q) := by
  have u : (Finset.univ : Finset (Fin n)).card ≤ max 2 n := by simp
  obtain ⟨L,c,l,m⟩ := WidthCover.alg hw qp rfl rfl rfl (max 2 n) (by omega) u
  rw [show 3*(6*q) = 18*q by ring] at l
  refine ⟨L,⟨fun S h => WidthCover.valid qp e (m S h),fun K cl =>
    c K (Finset.subset_univ _) cl⟩,l,l.trans ?_⟩
  rw [pow_add (max 2 n),← mul_assoc (2^(676*(k+1)^6))]
  apply Nat.mul_le_mul_right
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (WidthCover.separate q k qp)
  rw [pow_add] at a
  exact a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) _))
