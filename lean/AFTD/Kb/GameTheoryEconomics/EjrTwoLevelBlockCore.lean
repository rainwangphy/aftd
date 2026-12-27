import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrTwoLevelHighCore

/-!
# ejr_two_level_block_core

Topic: social_choice   Node: eeada9928566

Provenance: helper lemma. OP-22, IN-3040. The disjoint-block induction on arbitrary residual sets used in ejr_two_level_block_pair and the proposed proof of ejr_two_level_mixed_core, via ejr_two_level_high_core. Experiments 83958 and 84265.

Let A be any approval profile on n voters and m candidates, n positive. Let a and b be integers with 0 < a ≤ b. Fix a voter subset S. Suppose D is any finite set of pairs (s,H) of a natural number and a voter set contained in S, each satisfying sa>b with H a level-s b-cohesive group. Distinct pairs in D must have disjoint voter sets. Suppose that for every natural r with ra>b and every level-r b-cohesive group G inside S there exists (s,H) in D with G meeting H and r≤s and at least one of the following conditions holds. Either sa≥2b, or r+2≤s, or both r<s and a|G∩H|≥n, or b|G∩H|≥rn. Then there exist candidate sets U contained in V of sizes at most a|S|/n and b|S|/n respectively. Each level-r a-cohesive group inside S for r equal to one or two has a voter approving at least r members of U. Each level-r b-cohesive group inside S for any r≥1 has a voter approving at least r members of V.
-/

namespace EJRBlock
open Finset
variable {n m a b : ℕ}

private def hit (A : Fin n → Finset (Fin m)) (V : Finset (Fin m)) (i : Fin n) := (A i ∩ V).card

private def hold (a b u v : ℕ) : ℕ :=
  if u = 0 then max a (b-v*a) else if b < (v+1)*a then 0 else b-v*a

private def bank (A : Fin n → Finset (Fin m)) (a b : ℕ) (S : Finset (Fin n))
    (U V : Finset (Fin m)) := ∑ i ∈ S, hold a b (hit A U i) (hit A V i)

private def zeroes (A : Fin n → Finset (Fin m)) (S : Finset (Fin n)) (U : Finset (Fin m)) :=
  S.filter fun i => hit A U i = 0

private def meets (A : Fin n → Finset (Fin m)) (b r : ℕ) (S : Finset (Fin n))
    (V : Finset (Fin m)) :=
  ∀ G ⊆ S, is_ejr_cohesive_group A b r G → ∃ i ∈ G, r ≤ hit A V i

private def high (A : Fin n → Finset (Fin m)) (a b : ℕ) (S : Finset (Fin n))
    (V : Finset (Fin m)) := ∀ r, b < r*a → meets A b r S V

private lemma more (A : Fin n → Finset (Fin m)) {U V : Finset (Fin m)} (h : U ⊆ V) (i : Fin n) :
    hit A U i ≤ hit A V i := card_le_card (inter_subset_inter_left h)

private lemma cheaper {u v u' v' : ℕ} (h : u ≤ u') (k : v ≤ v') :
    hold a b u' v' ≤ hold a b u v := by
  have l := Nat.mul_le_mul_right a k
  have j := Nat.mul_le_mul_right a (show v+1 ≤ v'+1 by omega)
  unfold hold
  split_ifs <;> omega

private lemma localBound {x z s : ℕ} (_hn : 0 < n) (ha : 0 < a) (ab : a ≤ b)
    (big : b < s*a) (small : s*a < 2*b) (mass : s*n ≤ (x+z)*b) :
    let l := if n ≤ x*a then (if s*n ≤ x*b then s else s-1) else s-2
    l*n + z*a + (if n ≤ x*a then 0 else x*(max a (b-l*a))) ≤ (x+z)*b := by
  have hs : 2 ≤ s := by
    by_contra h
    have hsa := Nat.mul_le_mul_right a (show s ≤ 1 by omega)
    rw [one_mul] at hsa
    omega
  dsimp only
  by_cases hx : n ≤ x*a
  · simp only [if_pos hx, Nat.add_zero]
    by_cases hfull : s*n ≤ x*b
    · rw [if_pos hfull, add_mul]
      exact Nat.add_le_add hfull (Nat.mul_le_mul_left z ab)
    rw [if_neg hfull]
    set k := s-1
    have hks : k+1 = s := Nat.sub_add_cancel (show 1 ≤ s by omega)
    rw [← hks] at mass small
    by_cases hz : z*a ≤ n
    · nlinarith only [mass, hz]
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le ab
    subst b
    apply Nat.le_of_mul_le_mul_right _ ha
    nlinarith only [Nat.mul_le_mul_right n small.le,
      Nat.mul_le_mul_right (a+c) hx, Nat.mul_le_mul_right c (le_of_not_ge hz)]
  · simp only [if_neg hx]
    set k := s-2
    have hks : k+2 = s := Nat.sub_add_cancel hs
    rw [← hks] at mass big small
    by_cases hq : b-k*a ≤ a
    · rw [max_eq_left hq]
      apply Nat.le_of_mul_le_mul_right _ (show 0 < k+2 by omega)
      nlinarith only [Nat.mul_le_mul_right k mass, Nat.mul_le_mul_right (x+z) small.le]
    rw [max_eq_right (le_of_not_ge hq)]
    have htot : n ≤ (x+z)*a := by
      apply Nat.le_of_mul_le_mul_right _ (ha.trans_le ab)
      nlinarith only [Nat.mul_le_mul_right n big.le, Nat.mul_le_mul_right a mass]
    have hk : k*a + a ≤ b := by omega
    have hsum : b-k*a + k*a = b := Nat.sub_add_cancel (by omega)
    generalize b-k*a = q at hsum ⊢
    have hpay : x*(q+k*a) = x*b := congrArg (fun r : ℕ => x*r) hsum
    nlinarith only [hpay, Nat.mul_le_mul_right k htot, Nat.mul_le_mul_right z hk]

private lemma locPush (A : Fin n → Finset (Fin m)) (V : Finset (Fin m))
    {G : Finset (Fin n)} {r k : ℕ} (h : is_ejr_cohesive_group A k r G) (hr : 0 < r) :
    ∃ c : Fin m, (∀ i ∈ G, c ∈ A i) ∧
      ∀ i ∈ G, min r (hit A V i + 1) ≤ hit A (insert c V) i := by
  classical
  let C := univ.filter fun c => ∀ i ∈ G, c ∈ A i
  have big : r ≤ C.card := h.2
  by_cases hC : C ⊆ V
  · obtain ⟨c,hc⟩ := card_pos.mp (hr.trans_le big)
    refine ⟨c,(mem_filter.mp hc).2,fun i hi => (min_le_left _ _).trans (big.trans (card_le_card ?_))⟩
    exact fun d hd => mem_inter.mpr ⟨(mem_filter.mp hd).2 i hi,mem_insert_of_mem (hC hd)⟩
  obtain ⟨c,hc,hv⟩ := not_subset.mp hC
  refine ⟨c,(mem_filter.mp hc).2,fun i hi => (min_le_right _ _).trans ?_⟩
  unfold hit
  rw [inter_insert_of_mem ((mem_filter.mp hc).2 i hi),card_insert_of_notMem (fun he => hv (mem_inter.mp he).2)]

private lemma locActions (A : Fin n → Finset (Fin m)) (H : Finset (Fin n))
    (U : Finset (Fin m)) {s : ℕ} (co : is_ejr_cohesive_group A b s H)
    (pos : 0 < s) (l : ℕ) :
    ∃ L : Finset (Fin m), L.card ≤ l ∧
      (∀ i ∈ H, min s (hit A U i + l) ≤ hit A (U ∪ L) i) ∧
      (0 < l → ∃ c ∈ L, ∀ i ∈ H, c ∈ A i) := by
  classical
  induction l with
  | zero =>
    refine ⟨∅,by simp,?_,by simp⟩
    intro i _
    simpa only [add_zero,union_empty] using (min_le_right s (hit A U i))
  | succ l ih =>
    obtain ⟨L,cl,gain,_⟩ := ih
    obtain ⟨c,common,step⟩ := locPush A (U ∪ L) co pos
    refine ⟨insert c L,(card_insert_le _ _).trans (Nat.succ_le_succ cl),?_,
      fun _ => ⟨c,mem_insert_self _ _,common⟩⟩
    intro i hi
    rw [union_insert]
    have g := gain i hi
    have h := step i hi
    omega

private lemma locEarly (A : Fin n → Finset (Fin m)) (Z H : Finset (Fin n))
    (U L : Finset (Fin m)) (hitZ : ∀ i ∈ Z, 2 ≤ hit A U i)
    (one : n ≤ (H \ Z).card*a → ∃ c ∈ L, ∀ i ∈ H, c ∈ A i) :
    ∃ E : Finset (Fin m), E ⊆ L ∧
      E.card*n + (zeroes A H (U ∪ E)).card*a ≤ (H \ Z).card*a ∧
      (n ≤ (H \ Z).card*a → ∀ i ∈ H, 0 < hit A (U ∪ E) i) := by
  classical
  by_cases enough : n ≤ (H \ Z).card*a
  · obtain ⟨c,cl,common⟩ := one enough
    have pos (i : Fin n) (hi : i ∈ H) : 0 < hit A (U ∪ {c}) i := by
      apply card_pos.mpr
      exact ⟨c,mem_inter.mpr ⟨common i hi,mem_union_right _ (mem_singleton_self _)⟩⟩
    have none : zeroes A H (U ∪ {c}) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ih,h0⟩ := mem_filter.mp hi
      exact (pos i ih).ne' h0
    refine ⟨{c},singleton_subset_iff.mpr cl,?_,fun _ => pos⟩
    simpa only [none,card_empty,card_singleton,one_mul,zero_mul,add_zero] using enough
  · have sub : zeroes A H U ⊆ H \ Z := by
      intro i hi
      obtain ⟨ih,h0⟩ := mem_filter.mp hi
      refine mem_sdiff.mpr ⟨ih,fun iz => ?_⟩
      have := hitZ i iz
      omega
    refine ⟨∅,empty_subset _,?_,fun h => (enough h).elim⟩
    simpa only [union_empty,card_empty,zero_mul,zero_add] using
      (Nat.mul_le_mul_right a (card_le_card sub))

private lemma locZero {u v s : ℕ} (big : b < s*a) (pos : 0 < u) (near : s ≤ v+1) :
    hold a b u v = 0 := by
  have h := big.trans_le (Nat.mul_le_mul_right a near)
  simp only [hold,if_neg pos.ne',if_pos h]

private lemma locBank (A : Fin n → Finset (Fin m)) (Z H : Finset (Fin n))
    (W V : Finset (Fin m)) {s l : ℕ} (big : b < s*a)
    (hitZ : ∀ i ∈ Z, 2 ≤ hit A W i) (doneZ : ∀ i ∈ H ∩ Z, s ≤ hit A V i)
    (base : ∀ i ∈ H, l ≤ hit A V i)
    (extra : n ≤ (H \ Z).card*a → ∀ i ∈ H, 0 < hit A W i)
    (near : n ≤ (H \ Z).card*a → s ≤ l+1) :
    bank A a b H W V ≤ (if n ≤ (H \ Z).card*a then 0 else
      (H \ Z).card * max a (b-l*a)) := by
  classical
  unfold bank
  by_cases enough : n ≤ (H \ Z).card*a
  · rw [if_pos enough]
    apply le_of_eq
    apply sum_eq_zero
    intro i hi
    exact locZero big (extra enough i hi) ((near enough).trans (Nat.succ_le_succ (base i hi)))
  rw [if_neg enough]
  calc
    _ = ∑ i ∈ H \ Z, hold a b (hit A W i) (hit A V i) := by
      symm
      apply sum_subset sdiff_subset
      intro i ih hnot
      have iz : i ∈ Z := by
        by_contra bad
        exact hnot (mem_sdiff.mpr ⟨ih,bad⟩)
      have z2 := hitZ i iz
      have sz := doneZ i (mem_inter.mpr ⟨ih,iz⟩)
      exact locZero big (by omega) (by omega)
    _ ≤ ∑ _i ∈ H \ Z, max a (b-l*a) := by
      apply sum_le_sum
      intro i hi
      have h := cheaper (a := a) (b := b) (Nat.zero_le (hit A W i))
        (base i (mem_sdiff.mp hi).1)
      have h0 : hold a b 0 l = max a (b-l*a) := by simp [hold]
      exact h.trans h0.le
    _ = _ := by rw [sum_const,smul_eq_mul]

private lemma locMass {r x : ℕ} (hn : 0 < n) (hi : b < r*a)
    (mass : r*n ≤ x*b) : n ≤ x*a := by
  have h : n*b < x*a*b := by
    calc
      _ < n*(r*a) := Nat.mul_lt_mul_of_pos_left hi hn
      _ = r*n*a := by ring
      _ ≤ x*b*a := Nat.mul_le_mul_right a mass
      _ = _ := by ring
  by_contra bad
  exact h.not_ge (Nat.mul_le_mul_right b (le_of_not_ge bad))

private lemma locMeets (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (Z H : Finset (Fin n)) (V : Finset (Fin m)) {s l : ℕ}
    (doneZ : ∀ i ∈ H ∩ Z, s ≤ hit A V i) (base : ∀ i ∈ H, l ≤ hit A V i)
    (near : n ≤ (H \ Z).card*a → s ≤ l+1)
    (full : n ≤ (H \ Z).card*a → s*n ≤ (H \ Z).card*b → s ≤ l) :
    ∀ r, b < r*a → r ≤ s → meets A b r H V := by
  classical
  intro r hi rs G gh cg
  by_contra bad
  have sub : G ⊆ H \ Z := by
    intro i ig
    exact mem_sdiff.mpr ⟨gh ig,fun iz =>
      bad ⟨i,ig,rs.trans (doneZ i (mem_inter.mpr ⟨gh ig,iz⟩))⟩⟩
  have mass := cg.1.trans (Nat.mul_le_mul_right b (card_le_card sub))
  have enough := locMass hn hi mass
  have rl : r ≤ l := by
    by_cases h : r = s
    · subst r
      exact full enough mass
    have := near enough
    omega
  have ne : G.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have h := cg.1
    rw [card_empty,zero_mul] at h
    have rp : 0 < r := by
      by_contra! he
      have er : r = 0 := by omega
      rw [er,zero_mul] at hi
      omega
    exact (Nat.mul_pos rp hn).not_ge h
  obtain ⟨i,ig⟩ := ne
  exact bad ⟨i,ig,rl.trans (base i (gh ig))⟩

private lemma single (A : Fin n → Finset (Fin m)) (hn : 0 < n) (ha : 0 < a) (ab : a ≤ b)
    (Z H : Finset (Fin n)) (U : Finset (Fin m))
    (hitZ : ∀ i ∈ Z, 2 ≤ hit A U i)
    {s : ℕ} (co : is_ejr_cohesive_group A b s H) (big : b < s*a) (small : s*a < 2*b) :
    ∃ E L : Finset (Fin m), E ⊆ L ∧
      E.card*n + (zeroes A H (U ∪ E)).card*a ≤ (H \ Z).card*a ∧
      L.card*n + (H ∩ Z).card*a + bank A a b H (U ∪ E) (U ∪ L) ≤ H.card*b ∧
      (∀ i ∈ H, s-2 ≤ hit A (U ∪ L) i) ∧ (∀ i ∈ H ∩ Z, s ≤ hit A (U ∪ L) i) ∧
      (n ≤ (H \ Z).card*a → ∀ i ∈ H, s-1 ≤ hit A (U ∪ L) i) ∧
      (∀ r, b < r*a → r ≤ s → meets A b r H (U ∪ L)) := by
  classical
  let x := (H \ Z).card
  let z := (H ∩ Z).card
  let l := if n ≤ x*a then (if s*n ≤ x*b then s else s-1) else s-2
  have part : x+z = H.card := card_sdiff_add_card_inter H Z
  have mass : s*n ≤ (x+z)*b := by rw [part]; exact co.1
  have hs : 2 ≤ s := by
    by_contra! h
    have hsa := Nat.mul_le_mul_right a (show s ≤ 1 by omega)
    rw [one_mul] at hsa
    omega
  have bounds : s-2 ≤ l ∧ l ≤ s := by
    unfold l
    split_ifs <;> omega
  have near (enough : n ≤ x*a) : s ≤ l+1 := by
    unfold l
    rw [if_pos enough]
    split <;> omega
  have full (enough : n ≤ x*a) (h : s*n ≤ x*b) : s ≤ l := by
    unfold l
    simp only [if_pos enough,if_pos h,le_refl]
  obtain ⟨L,cl,gain,one⟩ := locActions A H U co (by omega) l
  obtain ⟨E,el,early,pos⟩ := locEarly (a := a) A Z H U L hitZ
    (fun enough => one (by have := near enough; omega))
  have base (i : Fin n) (hi : i ∈ H) : l ≤ hit A (U ∪ L) i :=
    (le_min bounds.2 (Nat.le_add_left l (hit A U i))).trans (gain i hi)
  have doneZ (i : Fin n) (hi : i ∈ H ∩ Z) : s ≤ hit A (U ∪ L) i := by
    obtain ⟨ih,iz⟩ := mem_inter.mp hi
    have z2 := hitZ i iz
    have sh : s ≤ hit A U i + l := by omega
    exact (le_min le_rfl sh).trans (gain i ih)
  refine ⟨E,L,el,early,?_,fun i hi => bounds.1.trans (base i hi),doneZ,
    fun enough i hi => (show s-1 ≤ l by have := near enough; omega).trans (base i hi),
    locMeets A hn Z H (U ∪ L) doneZ base near full⟩
  have z2 (i : Fin n) (iz : i ∈ Z) : 2 ≤ hit A (U ∪ E) i :=
    (hitZ i iz).trans (more A subset_union_left i)
  have reserve := locBank A Z H (U ∪ E) (U ∪ L) big z2 doneZ base pos near
  have budget : l*n + z*a + (if n ≤ x*a then 0 else x*(max a (b-l*a))) ≤ (x+z)*b :=
    localBound hn ha ab big small mass
  rw [part] at budget
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right n cl) le_rfl) reserve).trans budget
private lemma triplePairs (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (a : ℕ) (S : Finset (Fin n)) :
    ∃ (U : Finset (Fin m)) (Z : Finset (Fin n)), Z ⊆ S ∧ U.card*n ≤ Z.card*a ∧
      (∀ i ∈ Z, 2 ≤ hit A U i) ∧ meets A a 2 S U := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : ∃ G ⊆ S, is_ejr_cohesive_group A a 2 G
    · obtain ⟨G,gs,cg⟩ := h
      have ne : G.Nonempty := by
        rw [nonempty_iff_ne_empty]
        rintro rfl
        have bad := cg.1
        rw [card_empty,zero_mul] at bad
        omega
      obtain ⟨U,Z,zs,paid,z2,pairs⟩ := ih (S \ G) (sdiff_ssubset gs ne)
      obtain ⟨C,common,sz⟩ := exists_subset_card_eq cg.2
      have dis : Disjoint Z G := by
        apply disjoint_left.mpr
        intro i hi
        exact (mem_sdiff.mp (zs hi)).2
      have gain (i : Fin n) (hi : i ∈ G) : 2 ≤ hit A (U ∪ C) i := by
        unfold hit
        rw [← sz]
        apply card_le_card
        intro c hc
        exact mem_inter.mpr ⟨(mem_filter.mp (common hc)).2 i hi,mem_union_right _ hc⟩
      have sub : U ⊆ U ∪ C := subset_union_left
      refine ⟨U ∪ C,Z ∪ G,?_,?_,?_,?_⟩
      · intro i hi
        rcases mem_union.mp hi with hz | hg
        · exact (mem_sdiff.mp (zs hz)).1
        · exact gs hg
      · calc
          _ ≤ (U.card + C.card)*n := Nat.mul_le_mul_right n (card_union_le U C)
          _ = U.card*n + 2*n := by rw [add_mul,sz]
          _ ≤ Z.card*a + G.card*a := Nat.add_le_add paid cg.1
          _ = (Z ∪ G).card*a := by rw [card_union_of_disjoint dis,add_mul]
      · intro i hi
        rcases mem_union.mp hi with hz | hg
        · exact (z2 i hz).trans (more A sub i)
        · exact gain i hg
      · intro B bs cb
        by_contra! missed
        have rem : B ⊆ S \ G := by
          intro i hi
          exact mem_sdiff.mpr ⟨bs hi,fun hg => (missed i hi).not_ge (gain i hg)⟩
        obtain ⟨i,hi,sat⟩ := pairs B rem cb
        exact (missed i hi).not_ge (sat.trans (more A sub i))
    · refine ⟨∅,∅,empty_subset _,by simp,by simp,?_⟩
      intro G gs cg
      exact (h ⟨G,gs,cg⟩).elim


private def family (A : Fin n → Finset (Fin m)) (a b : ℕ) (R : Finset (Fin n))
    (D : Finset (ℕ × Finset (Fin n))) :=
  (∀ e ∈ D, b < e.1*a ∧ e.2 ⊆ R ∧ is_ejr_cohesive_group A b e.1 e.2) ∧
  ∀ e ∈ D, ∀ f ∈ D, e ≠ f → Disjoint e.2 f.2

private def service (a b : ℕ) (s : ℕ) (H : Finset (Fin n)) (r : ℕ) (G : Finset (Fin n)) :=
  (G ∩ H).Nonempty ∧ r ≤ s ∧
    (2*b ≤ s*a ∨ r+2 ≤ s ∨ (r < s ∧ n ≤ (G ∩ H).card*a) ∨ r*n ≤ (G ∩ H).card*b)

private lemma remove (A : Fin n → Finset (Fin m)) (R : Finset (Fin n))
    {D : Finset (ℕ × Finset (Fin n))} (fam : family A a b R D) {e} (he : e ∈ D) :
    family A a b (R \ e.2) (D.erase e) := by
  constructor
  · intro f hf
    obtain ⟨ne,fd⟩ := mem_erase.mp hf
    obtain ⟨big,sub,co⟩ := fam.1 f fd
    exact ⟨big,fun i hi => mem_sdiff.mpr ⟨sub hi,disjoint_left.mp (fam.2 f fd e he ne) hi⟩,co⟩
  exact fun f hf g hg => fam.2 f (mem_erase.mp hf).2 g (mem_erase.mp hg).2

private lemma zeroJoin (A : Fin n → Finset (Fin m)) (R H : Finset (Fin n))
    (U E F : Finset (Fin m)) :
    (zeroes A R (U ∪ (E ∪ F))).card ≤
      (zeroes A H (U ∪ E)).card + (zeroes A (R \ H) (U ∪ F)).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  obtain ⟨ir,low⟩ := mem_filter.mp hi
  by_cases ih : i ∈ H
  · have sub : U ∪ E ⊆ U ∪ (E ∪ F) := union_subset_union Subset.rfl subset_union_left
    exact mem_union_left _ (mem_filter.mpr ⟨ih,Nat.eq_zero_of_le_zero ((more A sub i).trans low.le)⟩)
  have sub : U ∪ F ⊆ U ∪ (E ∪ F) := union_subset_union Subset.rfl subset_union_right
  exact mem_union_right _ (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨ir,ih⟩,Nat.eq_zero_of_le_zero ((more A sub i).trans low.le)⟩)

private lemma bankJoin (A : Fin n → Finset (Fin m)) (a b : ℕ) (R H : Finset (Fin n))
    (sub : H ⊆ R) (U E L F M : Finset (Fin m)) :
    bank A a b R (U ∪ (E ∪ F)) (U ∪ (L ∪ M)) ≤
      bank A a b H (U ∪ E) (U ∪ L) + bank A a b (R \ H) (U ∪ F) (U ∪ M) := by
  have e : U ∪ E ⊆ U ∪ (E ∪ F) := union_subset_union Subset.rfl subset_union_left
  have l : U ∪ L ⊆ U ∪ (L ∪ M) := union_subset_union Subset.rfl subset_union_left
  have f : U ∪ F ⊆ U ∪ (E ∪ F) := union_subset_union Subset.rfl subset_union_right
  have m' : U ∪ M ⊆ U ∪ (L ∪ M) := union_subset_union Subset.rfl subset_union_right
  unfold bank
  rw [← sum_sdiff sub, add_comm]
  exact Nat.add_le_add (sum_le_sum fun i _ => cheaper (more A e i) (more A l i))
    (sum_le_sum fun i _ => cheaper (more A f i) (more A m' i))

private lemma divide (R H Z : Finset (Fin n)) (sub : H ⊆ R) (a : ℕ) :
    (H \ Z).card*a + ((R \ H) \ Z).card*a = (R \ Z).card*a ∧
    (H ∩ Z).card*a + ((R \ H) ∩ Z).card*a = (R ∩ Z).card*a := by
  have eq1 : (R \ Z) \ (H \ Z) = (R \ H) \ Z := by ext; simp; tauto
  have eq2 : (R ∩ Z) \ (H ∩ Z) = (R \ H) ∩ Z := by ext; simp; tauto
  have h1 : H \ Z ⊆ R \ Z := sdiff_subset_sdiff sub Subset.rfl
  have h2 : H ∩ Z ⊆ R ∩ Z := inter_subset_inter sub Subset.rfl
  constructor
  · rw [← Nat.add_mul, ← eq1, Nat.add_comm,card_sdiff_add_card_eq_card h1]
  · rw [← Nat.add_mul, ← eq2, Nat.add_comm,card_sdiff_add_card_eq_card h2]


private lemma bare (A : Fin n → Finset (Fin m)) (ab : a ≤ b)
    (R Z : Finset (Fin n)) (U : Finset (Fin m)) (z2 : ∀ i ∈ Z, 2 ≤ hit A U i) :
    (zeroes A R U).card*a ≤ (R \ Z).card*a ∧
      (R ∩ Z).card*a + bank A a b R U U ≤ R.card*b := by
  constructor
  · apply Nat.mul_le_mul_right
    apply card_le_card
    intro i hi
    obtain ⟨ir,low⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨ir,fun j => by have h := z2 i j; omega⟩
  have eq : (R ∩ Z).card*a = ∑ i ∈ R, if i ∈ Z then a else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]
  unfold bank
  rw [eq, ← sum_add_distrib]
  apply le_trans _ (show (∑ _i ∈ R, b) ≤ R.card*b by simp)
  apply sum_le_sum
  intro i _
  have mul : 0 < hit A U i → a ≤ hit A U i * a := fun h => by
    simpa using Nat.mul_le_mul_right a (show 1 ≤ hit A U i from h)
  by_cases iz : i ∈ Z
  · have h := z2 i iz
    have := mul (by omega)
    rw [if_pos iz]
    unfold hold
    split_ifs <;> omega
  rw [if_neg iz]
  unfold hold
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
private lemma pack (A : Fin n → Finset (Fin m)) (hn : 0 < n) (ha : 0 < a) (ab : a ≤ b)
    (Z : Finset (Fin n)) (U : Finset (Fin m))
    (z2 : ∀ i ∈ Z, 2 ≤ hit A U i) (R : Finset (Fin n))
    (D : Finset (ℕ × Finset (Fin n))) (fam : family A a b R D)
    (small : ∀ e ∈ D, e.1*a < 2*b) :
    ∃ E L : Finset (Fin m), E ⊆ L ∧
      E.card*n + (zeroes A R (U ∪ E)).card*a ≤ (R \ Z).card*a ∧
      L.card*n + (R ∩ Z).card*a + bank A a b R (U ∪ E) (U ∪ L) ≤ R.card*b ∧
      ∀ e ∈ D, ∀ r, b < r*a → ∀ G, is_ejr_cohesive_group A b r G → service a b e.1 e.2 r G →
        ∃ i ∈ G, r ≤ hit A (U ∪ L) i := by
  classical
  induction D using Finset.strongInduction generalizing R with
  | H D ih =>
    by_cases yes : D.Nonempty
    case neg =>
      obtain ⟨f,g⟩ := bare A ab R Z U z2
      refine ⟨∅,∅,Subset.rfl,by simpa using f,by simpa using g,?_⟩
      exact fun e ed => (yes ⟨e,ed⟩).elim
    obtain ⟨⟨s,H⟩,hd⟩ := yes
    obtain ⟨bs,hr,ch⟩ := fam.1 (s,H) hd
    change H ⊆ R at hr
    have sm : s*a < 2*b := small (s,H) hd
    obtain ⟨E,L,el,ce,cl,weak,strong,near,meet⟩ :=
      single A hn ha ab Z H U z2 ch bs sm
    obtain ⟨F,M,fm,cf,cm,rest⟩ := ih _ (erase_ssubset hd) (R \ H) (remove A R fam hd)
      (fun f hf => small f (mem_erase.mp hf).2)
    refine ⟨E ∪ F,L ∪ M,union_subset_union el fm,?_,?_,?_⟩
    · have c := Nat.mul_le_mul_right n (card_union_le E F)
      have z := Nat.mul_le_mul_right a (zeroJoin A R H U E F)
      have left := (divide R H Z hr a).1
      rw [Nat.add_mul] at c z
      omega
    · have c := Nat.mul_le_mul_right n (card_union_le L M)
      have z := bankJoin A a b R H hr U E L F M
      have left := (divide R H Z hr a).2
      have add : (R \ H).card*b + H.card*b = R.card*b := by
        rw [← Nat.add_mul,card_sdiff_add_card_eq_card hr]
      rw [Nat.add_mul] at c
      omega
    intro e ed r big G cg srv
    by_cases neq : e ≠ (s,H)
    · obtain ⟨i,gi,ok⟩ := rest e (mem_erase.mpr ⟨neq,ed⟩) r big G cg srv
      exact ⟨i,gi,ok.trans (more A (union_subset_union Subset.rfl subset_union_right) i)⟩
    have ee : e = (s,H) := Classical.byContradiction neq
    subst e
    obtain ⟨link,le,caseH⟩ := (show service a b s H r G from srv)
    have raise (i) : hit A (U ∪ L) i ≤ hit A (U ∪ (L ∪ M)) i :=
      more A (union_subset_union Subset.rfl subset_union_left) i
    rcases caseH with huge | gap | ⟨lt,large⟩ | large
    · exact (sm.not_ge huge).elim
    · obtain ⟨i,hi⟩ := link
      obtain ⟨gi,fi⟩ := mem_inter.mp hi
      exact ⟨i,gi,(show r ≤ s-2 by omega).trans ((weak i fi).trans (raise i))⟩
    · by_cases yesZ : ∃ i ∈ G ∩ H, i ∈ Z
      · obtain ⟨i,hi,iz⟩ := yesZ
        obtain ⟨gi,fi⟩ := mem_inter.mp hi
        exact ⟨i,gi,lt.le.trans ((strong i (mem_inter.mpr ⟨fi,iz⟩)).trans (raise i))⟩
      have sub : G ∩ H ⊆ H \ Z := fun i hi => mem_sdiff.mpr
        ⟨(mem_inter.mp hi).2,fun iz => yesZ ⟨i,hi,iz⟩⟩
      have enough := large.trans (Nat.mul_le_mul_right _ (card_le_card sub))
      obtain ⟨i,hi⟩ := link
      obtain ⟨gi,fi⟩ := mem_inter.mp hi
      exact ⟨i,gi,(show r ≤ s-1 by omega).trans ((near enough i fi).trans (raise i))⟩
    have valid : is_ejr_cohesive_group A b r (G ∩ H) := by
      refine ⟨large,cg.2.trans (card_le_card ?_)⟩
      intro c hc
      exact mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp hc).2 i (mem_inter.mp hi).1⟩
    obtain ⟨i,hi,ok⟩ := meet r big le _ inter_subset_right valid
    exact ⟨i,(mem_inter.mp hi).1,ok.trans (raise i)⟩


private def covers (A : Fin n → Finset (Fin m)) (a b : ℕ) (S : Finset (Fin n))
    (D : Finset (ℕ × Finset (Fin n))) :=
  ∀ r, b < r*a → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
    ∃ e ∈ D, service a b e.1 e.2 r G

private lemma smallFamily (A : Fin n → Finset (Fin m)) (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b)
    (S : Finset (Fin n)) (D : Finset (ℕ × Finset (Fin n))) (fam : family A a b S D)
    (cover : covers A a b S D) (small : ∀ e ∈ D, e.1*a < 2*b) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ U.card*n ≤ S.card*a ∧ V.card*n ≤ S.card*b ∧
      (∀ r, 1 ≤ r → r ≤ 2 → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
        ∃ i ∈ G, r ≤ (A i ∩ U).card) ∧
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → ∃ i ∈ G, r ≤ (A i ∩ V).card) := by
  obtain ⟨U,Z,zs,paid,z2,pairs⟩ := triplePairs A hn a S
  obtain ⟨E,L,el,early,late,top⟩ := pack A hn ha hab Z U z2 S D fam small
  refine ejr_two_level_high_core A hn ha hab S (U ∪ E) (U ∪ L)
    (Finset.union_subset_union Subset.rfl el) ?_ ?_ ?_ ?_
  · change (U ∪ E).card*n + (zeroes A S (U ∪ E)).card*a ≤ S.card*a
    have h := Nat.mul_le_mul_right n (Finset.card_union_le U E)
    have split : (S \ Z).card*a + Z.card*a = S.card*a := by
      rw [← Nat.add_mul,Finset.card_sdiff_add_card_eq_card zs]
    rw [Nat.add_mul] at h
    omega
  · change (U ∪ L).card*n + bank A a b S (U ∪ E) (U ∪ L) ≤ S.card*b
    have h := Nat.mul_le_mul_right n (Finset.card_union_le U L)
    rw [Nat.add_mul] at h
    rw [Finset.inter_eq_right.mpr zs] at late
    omega
  · intro G gs co
    obtain ⟨i,gi,hit2⟩ := pairs G gs co
    exact ⟨i,gi,hit2.trans (more A Finset.subset_union_left i)⟩

  intro r big G gs co
  obtain ⟨e,ed,srv⟩ := cover r big G gs co
  exact top e ed r big G co srv

set_option maxHeartbeats 1200000 in
private lemma allBlocks (A : Fin n → Finset (Fin m)) (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b)
    (S : Finset (Fin n)) (D : Finset (ℕ × Finset (Fin n))) (fam : family A a b S D)
    (cover : covers A a b S D) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ U.card*n ≤ S.card*a ∧ V.card*n ≤ S.card*b ∧
      (∀ r, 1 ≤ r → r ≤ 2 → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
        ∃ i ∈ G, r ≤ (A i ∩ U).card) ∧
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → ∃ i ∈ G, r ≤ (A i ∩ V).card) := by
  classical
  induction D using Finset.strongInduction generalizing S with
  | H D ih =>
    by_cases small : ∀ e ∈ D, e.1*a < 2*b
    · exact smallFamily A hn ha hab S D fam cover small
    push Not at small
    obtain ⟨e,ed,big⟩ := small
    obtain ⟨⟨s,H⟩,hd,best⟩ := D.exists_max_image Prod.fst ⟨e,ed⟩
    have large : 2*b ≤ s*a := big.trans (Nat.mul_le_mul_right a (best e ed))
    obtain ⟨sup,hs,ch⟩ := fam.1 (s,H) hd
    change H ⊆ S at hs
    change b < s*a at sup
    change is_ejr_cohesive_group A b s H at ch
    have two : 2 ≤ s := by
      by_contra! low
      have mul := Nat.mul_le_mul_right a (show s ≤ 1 by omega)
      rw [one_mul] at mul
      omega
    have fee : 2*n ≤ H.card*a := by
      apply Nat.le_of_mul_le_mul_right _ (ha.trans_le hab)
      calc
        _ = (2*b)*n := by ring
        _ ≤ (s*a)*n := Nat.mul_le_mul_right _ large
        _ = (s*n)*a := by ring
        _ ≤ (H.card*b)*a := Nat.mul_le_mul_right a ch.1
        _ = _ := by ring
    have rem : covers A a b (S \ H) (D.erase (s,H)) := by
      intro r high G gs cg
      obtain ⟨f,fd,srv⟩ := cover r high G (gs.trans sdiff_subset) cg
      refine ⟨f,mem_erase.mpr ⟨?_,fd⟩,srv⟩
      rintro rfl
      obtain ⟨i,hi⟩ := srv.1
      exact (mem_sdiff.mp (gs (mem_inter.mp hi).1)).2 (mem_inter.mp hi).2
    obtain ⟨U,V,uv,cu,cv,ear,lat⟩ := ih _ (erase_ssubset hd) (S \ H) (remove A S fam hd) rem
    obtain ⟨F,fa,fc⟩ := exists_subset_card_eq ch.2
    obtain ⟨E,ef,ec⟩ := exists_subset_card_eq (two.trans fc.ge)
    have add {k : ℕ} {W X : Finset (Fin m)}
        (c : W.card*n ≤ (S \ H).card*k) (z : X.card*n ≤ H.card*k) :
        (W ∪ X).card*n ≤ S.card*k := by
      calc
        _ ≤ (W.card + X.card)*n := Nat.mul_le_mul_right n (card_union_le _ _)
        _ = W.card*n + X.card*n := Nat.add_mul _ _ _
        _ ≤ (S \ H).card*k + H.card*k := Nat.add_le_add c z
        _ = S.card*k := by rw [← Nat.add_mul,card_sdiff_add_card_eq_card hs]
    have boost (i) (h : i ∈ H) (W : Finset (Fin m)) {X} (xf : X ⊆ F) :
        X.card ≤ (A i ∩ (W ∪ X)).card := by
      apply card_le_card
      exact fun c hc => mem_inter.mpr ⟨(mem_filter.mp (fa (xf hc))).2 i h, mem_union_right _ hc⟩
    refine ⟨U ∪ E,V ∪ F,union_subset_union uv ef,add cu (by rw [ec]; exact fee),
      add cv (by rw [fc]; exact ch.1),?_,?_⟩
    · intro r hr r2 G gs cg
      by_cases touch : (G ∩ H).Nonempty
      · obtain ⟨i,h⟩ := touch
        exact ⟨i,(mem_inter.mp h).1,r2.trans (ec.ge.trans (boost i (mem_inter.mp h).2 U ef))⟩
      have sub : G ⊆ S \ H := fun i hi =>
        mem_sdiff.mpr ⟨gs hi,fun h => touch ⟨i,mem_inter.mpr ⟨hi,h⟩⟩⟩
      obtain ⟨i,hi,sat⟩ := ear r hr r2 G sub cg
      exact ⟨i,hi,sat.trans (card_le_card (inter_subset_inter_left subset_union_left))⟩
    intro r hr G gs cg
    by_cases touch : (G ∩ H).Nonempty
    · have rs : r ≤ s := by
        by_contra! gt
        obtain ⟨f,fd,srv⟩ := cover r (sup.trans_le (Nat.mul_le_mul_right _ gt.le)) G gs cg
        exact gt.not_ge (srv.2.1.trans (best f fd))
      obtain ⟨i,h⟩ := touch
      exact ⟨i,(mem_inter.mp h).1,rs.trans (fc.ge.trans (boost i (mem_inter.mp h).2 V Subset.rfl))⟩
    have sub : G ⊆ S \ H := fun i hi =>
      mem_sdiff.mpr ⟨gs hi,fun h => touch ⟨i,mem_inter.mpr ⟨hi,h⟩⟩⟩
    obtain ⟨i,hi,sat⟩ := lat r hr G sub cg
    exact ⟨i,hi,sat.trans (card_le_card (inter_subset_inter_left subset_union_left))⟩

end EJRBlock

theorem ejr_two_level_block_core {n m a b : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b) (S : Finset (Fin n))
    (D : Finset (ℕ × Finset (Fin n)))
    (valid : ∀ e ∈ D, b < e.1*a ∧ e.2 ⊆ S ∧ is_ejr_cohesive_group A b e.1 e.2)
    (dis : ∀ e ∈ D, ∀ f ∈ D, e ≠ f → Disjoint e.2 f.2)
    (cover : ∀ r, b < r*a → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
      ∃ e ∈ D, (G ∩ e.2).Nonempty ∧ r ≤ e.1 ∧
        (2*b ≤ e.1*a ∨ r+2 ≤ e.1 ∨ (r < e.1 ∧ n ≤ (G ∩ e.2).card*a) ∨ r*n ≤ (G ∩ e.2).card*b)) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ U.card*n ≤ S.card*a ∧ V.card*n ≤ S.card*b ∧
      (∀ r, 1 ≤ r → r ≤ 2 → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
        ∃ i ∈ G, r ≤ (A i ∩ U).card) ∧
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → ∃ i ∈ G, r ≤ (A i ∩ V).card) := by
  exact EJRBlock.allBlocks A hn ha hab S D ⟨valid,dis⟩ cover
