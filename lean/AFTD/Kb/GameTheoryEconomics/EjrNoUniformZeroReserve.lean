import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_no_uniform_zero_reserve

Topic: social_choice   Node: 93c0fc55e348

Provenance: original. Related work: OP-22, IN-3090. Counterexample to the allocation step in ejr_mixed_high_bases, inspired by the complete product behind ejr_local_credit_criterion and verified numerically in experiment 84887. Compare arXiv:2007.01795 Q2, arXiv:2302.01989 Propositions 7–8 on prices and adjacent committees and arXiv:2612.35194 pp. 2–3 on the open problem. This concerns a sufficient reserve condition, leaving existence of EJR rankings open.

For every positive integer c there exist natural numbers n,m,a,b with n positive, 0<a≤b≤m, 4a<b<5a and 5a<2b, an approval profile on n voters and m candidates and a voter subset S with these properties. Inside S every positive cohesive demand at b has level at most five. Consider any two sets U,W of candidates, without requiring inclusion. Let Z consist of the members of S who approve no member of U. Suppose n|U|+a|Z|≤a|S|, each level-two a-cohesive group in S has some member approving at least two members of U, and each level-five b-cohesive group in S has some member approving at least five members of W. Then c n|W|+a|Z|>c b|S|.
-/

open Finset
namespace EJRSparse
set_option maxHeartbeats 600000 in
theorem arith (c : ℕ) (hc : 0<c) :
    ∃ k Q x y a b n : ℕ, 0<k ∧ 0<Q ∧ 0<x ∧ 0<y ∧ 0<a ∧ 0<n ∧
      a≤b ∧ b<5*a ∧ 4*a<b ∧ 5*a<2*b ∧ Q*a=n ∧ 10*k*y=2*Q ∧ (x+y)*b=5*n ∧
      6*k*x+10*k*y≤n ∧
      ∀ p z v : ℕ, p*Q+z ≤ 6*k*x+10*k*y →
        (p*x+p*y ≥ p*Q+y ∨ (p+1)*Q ≤ 2*Q+p*x) →
        6*k*x ≤ z+p*x → 30*k ≤ v →
        b*(6*k*x+10*k*y)*c < v*n*c+z*a := by
  let k := 10*c
  let Q := 100*k^2
  let y := 20*k
  let x := Q+1-y
  let a := Q+1
  let b := 5*Q
  let n := Q*a
  have hk : 0 < k := by unfold k; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hy : 0 < y := by unfold y; positivity
  have ha : 0 < a := by unfold a; positivity
  have hn : 0 < n := by unfold n; positivity
  have hQeq : 5*k*y = Q := by unfold y Q; ring
  have hy2 : 2*y ≤ Q := by
    rw [← hQeq]
    exact Nat.mul_le_mul_right y (by omega)
  have hky : 6*k+2 < y := by unfold y; omega
  have hxy : x+y = Q+1 := Nat.sub_add_cancel (by omega)
  have hx : 0 < x := by omega
  have hxQ : x ≤ Q := by omega
  have hrow : 10*k*y = 2*Q := by unfold y Q; ring
  have harm : (x+y)*b = 5*n := by rw [hxy]; unfold b n a; ring
  have hcap : 6*k*x+10*k*y ≤ (6*k+2)*Q := by
    have h := Nat.mul_le_mul_left (6*k) hxQ
    rw [hrow, add_mul]
    omega
  have hsize : 6*k*x+10*k*y ≤ n := by
    apply hcap.trans
    unfold n
    rw [Nat.mul_comm Q a]
    exact Nat.mul_le_mul_right Q (by unfold a; omega)
  refine ⟨k, Q, x, y, a, b, n, hk, hQ, hx, hy, ha, hn, ?_, ?_, ?_, ?_, rfl,
    hrow, harm, hsize, ?_⟩
  · unfold a b
    omega
  · unfold a b
    omega
  · unfold a b
    omega
  · unfold a b
    omega
  intro p z v hbnd hor hz hv
  have hp0 : p ≤ 6*k+2 := by
    apply Nat.le_of_mul_le_mul_right _ hQ
    exact (Nat.le_add_right _ z).trans (hbnd.trans hcap)
  have hpy : p < y := hp0.trans_lt hky
  have hpq : p*x+p*y = p*Q+p := by
    rw [← mul_add, hxy, mul_add, mul_one]
  have hp5 : p ≤ 5*k := by
    rcases hor with h | h
    · omega
    · rw [add_mul, one_mul] at h
      have hlt : p*y < (5*k+1)*y := by
        rw [add_mul, one_mul, hQeq]
        omega
      by_contra hnot
      exact (not_le_of_gt hlt) (Nat.mul_le_mul_right y (by omega))
  have hz0 : k*x ≤ z := by
    have hx' := Nat.mul_le_mul_right x hp5
    have h6 : 6*k*x = 5*k*x+k*x := by ring
    omega
  have hlow : 4*Q*c < z := by
    calc
      4*Q*c < 10*x*c := Nat.mul_lt_mul_of_pos_right (by omega) hc
      _ = k*x := by unfold k; ring
      _ ≤ z := hz0
  have hstrict : 4*k*y*b*c < z*a := by
    calc
      4*k*y*b*c = (4*Q*c)*Q := by unfold b y Q; ring
      _ < z*Q := Nat.mul_lt_mul_of_pos_right hlow hQ
      _ ≤ z*a := Nat.mul_le_mul_left z (by unfold a; omega)
  have hleft : b*(6*k*x+10*k*y)*c = 30*k*n*c+4*k*y*b*c := by
    calc
      b*(6*k*x+10*k*y)*c = 6*k*((x+y)*b)*c+4*k*y*b*c := by ring
      _ = _ := by rw [harm]; ring
  have hv' : 30*k*n*c ≤ v*n*c := Nat.mul_le_mul_right c (Nat.mul_le_mul_right n hv)
  rw [hleft]
  omega


set_option maxHeartbeats 500000 in
theorem ballots (k b : ℕ) :
    ∃ (m : ℕ) (B : Fin (6*k) → Finset (Fin m)) (F : Fin (10*k) → Finset (Fin m))
      (D : Finset (Fin m)), b ≤ m ∧ D.card = 2 ∧
      (∀ i, Disjoint (B i) D) ∧ (∀ j, D ⊆ F j) ∧
      (∀ i i', i ≠ i' → Disjoint (B i) (B i')) ∧
      (∀ j j', j ≠ j' → Disjoint (F j \ D) (F j' \ D)) ∧
      (∀ i j, 5 ≤ (B i ∩ F j).card) := by
  let T := (Fin (6*k) × Fin (10*k) × Fin 5) ⊕ Fin 2
  let m := Fintype.card T + b
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T) (β := Fin m)
    (by rw [Fintype.card_fin]; exact Nat.le_add_right _ _)
  let d : Fin 2 → Fin m := fun t => e (Sum.inr t)
  let c : Fin (6*k) → Fin (10*k) → Fin 5 → Fin m :=
    fun i j t => e (Sum.inl (i,j,t))
  let D := univ.image d
  let B := fun i : Fin (6*k) =>
    univ.image fun p : Fin (10*k) × Fin 5 => c i p.1 p.2
  let R := fun j : Fin (10*k) =>
    univ.image fun p : Fin (6*k) × Fin 5 => c p.1 j p.2
  let F := fun j => R j ∪ D
  have di : Function.Injective d := fun _ _ h => Sum.inr.inj (e.injective h)
  have unique (i i' : Fin (6*k)) (j j' : Fin (10*k)) (t t' : Fin 5)
      (h : c i j t = c i' j' t') : i = i' ∧ j = j' ∧ t = t' := by
    simpa only [Prod.mk.injEq] using Sum.inl.inj (e.injective h)
  refine ⟨m, B, F, D, Nat.le_add_left _ _, ?_, ?_, fun j => subset_union_right, ?_, ?_, ?_⟩
  · unfold D
    rw [card_image_of_injective _ di, card_univ, Fintype.card_fin]
  · intro i
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨⟨j,t⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨a,_,eq⟩ := mem_image.mp hy
    cases e.injective eq
  · intro i i' ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨⟨j,t⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨j',t'⟩,_,eq⟩ := mem_image.mp hy
    exact ne (unique i' i j' j t' t eq).1.symm
  · have back (j : Fin (10*k)) : F j \ D ⊆ R j := by
      intro x hx
      obtain ⟨inF, out⟩ := mem_sdiff.mp hx
      exact (mem_union.mp inF).resolve_right out
    intro j j' ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_image.mp (back j hx)
    obtain ⟨⟨i',t'⟩,_,eq⟩ := mem_image.mp (back j' hy)
    exact ne (unique i' i j' j t' t eq).2.1.symm
  · intro i j
    have ci : Function.Injective (c i j) :=
      fun t t' h => (unique i i j j t t' h).2.2
    have sub : univ.image (c i j) ⊆ B i ∩ F j := by
      intro x hx
      obtain ⟨t,_,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨mem_image.mpr ⟨(j,t),mem_univ _,rfl⟩,
        mem_union_left _ (mem_image.mpr ⟨(i,t),mem_univ _,rfl⟩)⟩
    simpa only [card_image_of_injective _ ci, card_univ, Fintype.card_fin] using
      card_le_card sub


private theorem armSum {α : Type} {m : ℕ} (s : Finset α)
    (A : α → Finset (Fin m)) (S : Finset (Fin m))
    (sep : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (sub : ∀ i, A i ⊆ S) :
    (∑ i ∈ s, (A i).card) ≤ S.card := by
  have hd : (s : Set α).PairwiseDisjoint A := by
    intro i _ j _ hij
    exact sep i j hij
  rw [← card_biUnion hd]
  apply card_le_card
  intro c hc
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hc
  exact sub i hi

set_option maxHeartbeats 700000 in
theorem armCount {k m : ℕ} (B : Fin (6*k) → Finset (Fin m))
    (F : Fin (10*k) → Finset (Fin m)) (D : Finset (Fin m))
    (ds : D.card=2) (db : ∀ i, Disjoint (B i) D)
    (bb : ∀ i i', i≠i' → Disjoint (B i) (B i'))
    (ff : ∀ j j', j≠j' → Disjoint (F j \ D) (F j' \ D))
    (U W : Finset (Fin m)) (early : ∃ j, 2 ≤ (F j ∩ U).card)
    (late : ∀ i j, 5 ≤ (B i ∩ W).card ∨ 5 ≤ (F j ∩ W).card) :
    let p := (U \ D).card
    let l := (univ.filter fun i => 0 < (B i ∩ U).card).card
    let r := (univ.filter fun j => 0 < (F j ∩ U).card).card
    l ≤ p ∧ (r+1 ≤ p ∨ p+1 ≤ U.card) ∧ 30*k ≤ W.card := by
  let L := univ.filter fun i => 0 < (B i ∩ U).card
  let R := univ.filter fun j => 0 < (F j ∩ U).card
  have bsep (S : Finset (Fin m)) (i i' : Fin (6*k)) (h : i ≠ i') :
      Disjoint (B i ∩ S) (B i' ∩ S) :=
    disjoint_left.mpr fun _ x y =>
      disjoint_left.mp (bb i i' h) (mem_inter.mp x).1 (mem_inter.mp y).1
  refine ⟨?_, ?_, ?_⟩
  · calc
      L.card = ∑ _i ∈ L, 1 := by simp
      _ ≤ ∑ i ∈ L, (B i ∩ U).card :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ (U \ D).card := by
        refine armSum L (fun i => B i ∩ U) (U \ D) (bsep U) ?_
        intro i c hc
        exact mem_sdiff.mpr ⟨(mem_inter.mp hc).2,
          disjoint_left.mp (db i) (mem_inter.mp hc).1⟩
  · by_cases hd : (U ∩ D).Nonempty
    · right
      have h1 := card_pos.mpr hd
      have h2 := card_sdiff_add_card_inter U D
      omega
    · left
      obtain ⟨j, hj⟩ := early
      have jr : j ∈ R := mem_filter.mpr ⟨mem_univ _, by omega⟩
      have cut (q : Fin (10*k)) (c : Fin m) (hc : c ∈ F q ∩ U) : c ∈ F q \ D :=
        mem_sdiff.mpr ⟨(mem_inter.mp hc).1,
          fun h => hd ⟨c, mem_inter.mpr ⟨(mem_inter.mp hc).2, h⟩⟩⟩
      have small : (R.erase j).card ≤ ∑ q ∈ R.erase j, (F q ∩ U).card := by
        calc
          _ = ∑ _q ∈ R.erase j, 1 := by simp
          _ ≤ _ := sum_le_sum fun _ hq => (mem_filter.mp (mem_erase.mp hq).2).2
      calc
        R.card + 1 = (R.erase j).card + 2 := by have := card_erase_add_one jr; omega
        _ ≤ (∑ q ∈ R.erase j, (F q ∩ U).card) + (F j ∩ U).card :=
          Nat.add_le_add small hj
        _ = ∑ q ∈ R, (F q ∩ U).card :=
          sum_erase_add _ (fun q => (F q ∩ U).card) jr
        _ ≤ (U \ D).card := by
          refine armSum R (fun q => F q ∩ U) (U \ D) ?_ ?_
          · intro q q' h
            exact disjoint_left.mpr fun c x y =>
              disjoint_left.mp (ff q q' h) (cut q c x) (cut q' c y)
          · intro q c hc
            exact mem_sdiff.mpr ⟨(mem_inter.mp hc).2, (mem_sdiff.mp (cut q c hc)).2⟩
  · by_cases allB : ∀ i, 5 ≤ (B i ∩ W).card
    · calc
        30*k = ∑ _i : Fin (6*k), 5 := by simp <;> omega
        _ ≤ ∑ i, (B i ∩ W).card := sum_le_sum fun i _ => allB i
        _ ≤ W.card := armSum univ (fun i => B i ∩ W) W (bsep W)
          (fun _ => inter_subset_right)
    · obtain ⟨i, hi⟩ := not_forall.mp allB
      have allF (j : Fin (10*k)) : 3 ≤ ((F j \ D) ∩ W).card := by
        have h5 := (late i j).resolve_left hi
        have hcut := card_sdiff_add_card_inter (F j ∩ W) D
        have h2 : ((F j ∩ W) ∩ D).card ≤ D.card := card_le_card inter_subset_right
        have hs : (F j ∩ W) \ D ⊆ (F j \ D) ∩ W := by
          intro c hc
          obtain ⟨h, hn⟩ := mem_sdiff.mp hc
          exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp h).1, hn⟩, (mem_inter.mp h).2⟩
        have h3 := card_le_card hs
        omega
      calc
        30*k = ∑ _j : Fin (10*k), 3 := by simp <;> omega
        _ ≤ ∑ j, ((F j \ D) ∩ W).card := sum_le_sum fun j _ => allF j
        _ ≤ W.card := by
          refine armSum univ (fun j => (F j \ D) ∩ W) W ?_ (fun _ => inter_subset_right)
          intro j j' h
          exact disjoint_left.mpr fun _ x y =>
            disjoint_left.mp (ff j j' h) (mem_inter.mp x).1 (mem_inter.mp y).1


end EJRSparse

theorem ejr_no_uniform_zero_reserve (c : ℕ) (hc : 0 < c) :
    ∃ (n m a b : ℕ) (A : Fin n → Finset (Fin m)) (S : Finset (Fin n)),
      0 < n ∧ 0 < a ∧ a ≤ b ∧ b ≤ m ∧ 4*a < b ∧ b < 5*a ∧ 5*a < 2*b ∧
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → r ≤ 5) ∧
      (∀ U W : Finset (Fin m),
        U.card*n + (S.filter fun i => (A i ∩ U).card = 0).card*a ≤ S.card*a →
        (∀ G ⊆ S, is_ejr_cohesive_group A a 2 G → ∃ i ∈ G, 2 ≤ (A i ∩ U).card) →
        (∀ G ⊆ S, is_ejr_cohesive_group A b 5 G → ∃ i ∈ G, 5 ≤ (A i ∩ W).card) →
        b*S.card*c < W.card*n*c + (S.filter fun i => (A i ∩ U).card = 0).card*a) := by
  classical
  obtain ⟨k,Q,x,y,a,b,n,pk,pQ,px,py,pa,pn,ab,lt5,gt4,small,qn,Y,xy,space,fail⟩ :=
    EJRSparse.arith c hc
  obtain ⟨m,B,F,D,bm,ds,db,df,bb,ff,overlap⟩ := EJRSparse.ballots k b
  let L := Fin (6*k)
  let R := Fin (10*k)
  let I := (L × Fin x) ⊕ (R × Fin y)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Fin n)
    (by simpa [I,L,R] using space)
  let ballot : I → Finset (Fin m) := Sum.elim (fun l => B l.1) (fun r => F r.1)
  let A := Function.extend e ballot (fun _ => ∅)
  let S := univ.map e
  have ss : S.card = 6*k*x+10*k*y := by simp [S,I,L,R]
  have ba (i : I) : A (e i) = ballot i := e.injective.extend_apply ballot _ _
  have be (i : I) : e i ∈ S := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let pair (i : L) (j : R) : Finset (Fin n) :=
    univ.image fun p : Fin x ⊕ Fin y => e (p.elim (fun z => .inl (i,z)) (fun z => .inr (j,z)))
  have pairSize (i : L) (j : R) : (pair i j).card = x+y := by
    have inj : Function.Injective (fun p : Fin x ⊕ Fin y =>
        e (p.elim (fun z => .inl (i,z)) (fun z => .inr (j,z)))) := by
      rintro (a|a) (b|b) eq
      · exact congrArg Sum.inl (congrArg Prod.snd (Sum.inl.inj (e.injective eq)))
      · cases e.injective eq
      · cases e.injective eq
      · exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr.inj (e.injective eq)))
    unfold pair
    rw [card_image_of_injective _ inj]
    simp
  refine ⟨n,m,a,b,A,S,pn,pa,ab,bm,gt4,lt5,small,?_,?_⟩
  · intro r _ G gs hg
    by_contra! big
    obtain ⟨d,hd,nd⟩ := not_subset.mp (show ¬ (univ.filter fun d => ∀ i ∈ G, d ∈ A i) ⊆ D
      from fun sub => by have := (hg.2).trans (card_le_card sub); omega)
    have mi := (mem_filter.mp hd).2
    let i : L := ⟨0,by omega⟩
    let j : R := ⟨0,by omega⟩
    have left : ∃ i : L, ∀ l, d ∈ B l → i = l := by
      by_cases some : ∃ i, d ∈ B i
      · obtain ⟨l,hl⟩ := some
        exact ⟨l,fun l' h => Classical.byContradiction fun ne => disjoint_left.mp (bb l l' ne) hl h⟩
      exact ⟨i,fun l h => (some ⟨l,h⟩).elim⟩
    have right : ∃ j : R, ∀ l, d ∈ F l → j = l := by
      by_cases some : ∃ j, d ∈ F j
      · obtain ⟨l,hl⟩ := some
        exact ⟨l,fun l' h => Classical.byContradiction fun ne => disjoint_left.mp (ff l l' ne)
          (mem_sdiff.mpr ⟨hl,nd⟩) (mem_sdiff.mpr ⟨h,nd⟩)⟩
      exact ⟨j,fun l h => (some ⟨l,h⟩).elim⟩
    obtain ⟨l,hl⟩ := left
    obtain ⟨t,ht⟩ := right
    have sub : G ⊆ pair l t := by
      intro z hz
      obtain ⟨v,_,rfl⟩ := mem_map.mp (gs hz)
      have md := mi _ hz
      rw [ba] at md
      rcases v with ⟨q,f⟩|⟨q,f⟩
      · exact mem_image.mpr ⟨Sum.inl f,mem_univ _,by simp [hl q md]⟩
      · exact mem_image.mpr ⟨Sum.inr f,mem_univ _,by simp [ht q md]⟩
    have lt := hg.1.trans (Nat.mul_le_mul_right b (card_le_card sub))
    rw [pairSize, xy] at lt
    exact (Nat.not_le.mpr big) (Nat.le_of_mul_le_mul_right lt pn)
  intro U W budget early late
  have hitY : ∃ j, 2 ≤ (F j ∩ U).card := by
    let g := fun v : R × Fin y => e (Sum.inr v)
    let H := univ.image g
    have hs : H ⊆ S := by
      intro z hz
      obtain ⟨v,_,rfl⟩ := mem_image.mp hz
      exact be _
    have hh : is_ejr_cohesive_group A a 2 H := by
      constructor
      · have inj : Function.Injective g := fun _ _ h => Sum.inr.inj (e.injective h)
        have hs' : H.card = 2*Q := by simp [H,card_image_of_injective _ inj,R,Y]
        rw [hs',mul_assoc,qn]
      · have sub : D ⊆ univ.filter fun d => ∀ z ∈ H, d ∈ A z := by
          intro d hd
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          intro z hz
          obtain ⟨v,_,rfl⟩ := mem_image.mp hz
          unfold g
          rw [ba]
          exact df v.1 hd
        exact ds.ge.trans (card_le_card sub)
    obtain ⟨z,hz,v⟩ := early H hs hh
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    unfold g at v
    rw [ba] at v
    exact ⟨p.1,v⟩
  have hitXY (i : L) (j : R) : 5 ≤ (B i ∩ W).card ∨ 5 ≤ (F j ∩ W).card := by
    have ps : pair i j ⊆ S := by
      intro z hz
      obtain ⟨v,_,rfl⟩ := mem_image.mp hz
      exact be _
    have ph : is_ejr_cohesive_group A b 5 (pair i j) := by
      constructor
      · rw [pairSize,xy]
      · have sub : B i ∩ F j ⊆ univ.filter fun d => ∀ z ∈ pair i j, d ∈ A z := by
          intro d hd
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          intro z hz
          obtain ⟨v,_,rfl⟩ := mem_image.mp hz
          rw [ba]
          cases v
          · exact (mem_inter.mp hd).1
          · exact (mem_inter.mp hd).2
        exact (overlap i j).trans (card_le_card sub)
    obtain ⟨z,hz,v⟩ := late _ ps ph
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    rw [ba] at v
    cases p
    · exact Or.inl v
    · exact Or.inr v
  let p := (U \ D).card
  let z := (S.filter fun i => (A i ∩ U).card = 0).card
  let l := (univ.filter fun i => 0 < (B i ∩ U).card).card
  let r := (univ.filter fun i => 0 < (F i ∩ U).card).card
  have su : U.card*Q+z ≤ 6*k*x+10*k*y := by
    apply Nat.le_of_mul_le_mul_right _ pa
    rw [add_mul,mul_assoc,qn,← ss]
    exact budget
  have score : z + (l*x+r*y) = 6*k*x+10*k*y := by
    have hs : (S.filter fun i => 0 < (A i ∩ U).card).card = l*x+r*y := by
      have hit : (S.filter fun i => 0 < (A i ∩ U).card).card =
          ∑ i ∈ S, if 0 < (A i ∩ U).card then 1 else 0 := by simp
      rw [hit,show S = univ.map e by rfl,sum_map]
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
      simp only [ba,ballot,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,
        Fintype.card_fin,smul_eq_mul,mul_ite,mul_one,mul_zero,← sum_filter]
      simp [l,r,L,R]
    rw [← hs,← ss,add_comm]
    simpa only [z,not_lt,Nat.le_zero] using
      (card_filter_add_card_filter_not (s := S) (fun i => 0 < (A i ∩ U).card))
  obtain ⟨lp,rp,cost⟩ := EJRSparse.armCount B F D ds db bb ff U W hitY hitXY
  have low : p ≤ U.card := card_le_card sdiff_subset
  rw [ss]
  refine fail p z W.card ((Nat.add_le_add_right (Nat.mul_le_mul_right _ low) _).trans su) ?_ ?_ cost
  · have lx := Nat.mul_le_mul_right x lp
    rcases rp with h|h
    · left
      have ry := Nat.mul_le_mul_right y h
      rw [add_mul,one_mul] at ry
      have pc := Nat.mul_le_mul_right Q low
      change l*x ≤ p*x at lx
      change r*y + y ≤ p*y at ry
      omega
    · right
      have maxY : r*y ≤ 2*Q := by
        rw [← Y]
        exact Nat.mul_le_mul_right y ((card_filter_le _ _).trans_eq (by simp))
      have pc := Nat.mul_le_mul_right Q h
      change (p+1)*Q ≤ U.card*Q at pc
      change l*x ≤ p*x at lx
      omega
  · have maxY : r*y ≤ 10*k*y :=
      Nat.mul_le_mul_right y ((card_filter_le _ _).trans_eq (by simp))
    have lx : l*x ≤ p*x := Nat.mul_le_mul_right _ lp
    omega
