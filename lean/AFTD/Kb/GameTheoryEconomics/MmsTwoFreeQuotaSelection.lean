import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsQuotaLabelReserve
import AFTD.Kb.GameTheoryEconomics.MmsQuotaObstructionBound

/-!
# mms_two_free_quota_selection

Topic: fair_division   Node: 14fe7917345b

Provenance: original. Related work: OP-4106, session 6 on subadditive_half_mms, state/campaigns/subadditive_half_mms/two_free.md. Compare arXiv:2612.31277 §4 and the three-agent mixed benchmarks in arXiv:2502.05141 §4.1.

For every natural k and type of goods with decidable equality, k rows each have k+1 finite classes B i j, pairwise disjoint within each row. Each class has a positive integer quota q i j and at least 2(q i j)−1 goods. There are two further rows X and Y, each of k+2 pairwise disjoint finite classes, with predicates U and V respectively on finite sets. Neither accepts the empty set and for every split of any class of the respective row the predicate accepts at least one side. Then k+2 pairwise disjoint finite sets can be chosen, one per row, with the last two accepted by U and V respectively and each earlier set contained in some class of its row with size exactly the corresponding quota.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsFlex
open Finset MmsReserve
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
variable {s i : ι} {L X Y : Finset ι} {C : ι → Finset α} {r : ι → ℕ} {D : Finset α}

def prize (s : ι) (r : ι → ℕ) (X : Finset ι) := if s ∈ X then r s else 1

def allow (s : ι) (L : Finset ι) (C : ι → Finset α) (r : ι → ℕ) (D : Finset α) :=
  ∀ X ⊆ L, (∑ i ∈ X, r i) < (X.biUnion C \ D).card + prize s r X

def cost (s : ι) (C : ι → Finset α) (r : ι → ℕ) (X : Finset ι) :=
  (X.biUnion C).card + prize s r X - ∑ i ∈ X, r i

structure Safe (s : ι) (L : Finset ι) (C : ι → Finset α) (r : ι → ℕ) : Prop where
  pos : ∀ i ∈ L, 0 < r i
  hall : ∀ X ⊆ L, (∑ i ∈ X, r i) ≤ (X.biUnion C).card
  extra : ∀ X ⊆ L, ∀ i ∈ X, (∑ j ∈ X, r j) + r i ≤ (X.biUnion C).card + prize s r X

lemma prize_pos (h : Safe s L C r) (a : X ⊆ L) : 0 < prize s r X := by
  unfold prize
  split
  · exact h.pos _ (a ‹s ∈ X›)
  decide

lemma union_cost (h : Safe s L C r) (X : Finset ι) (a : X ⊆ L) (Y : Finset ι)
    (b : Y ⊆ L) (i : ι) (u : i ∈ X ∩ Y) :
    cost s C r (X ∪ Y) + r i ≤ cost s C r X + cost s C r Y := by
  have ub : (X ∩ Y).biUnion C ⊆ X.biUnion C ∩ Y.biUnion C :=
    subset_inter (biUnion_subset_biUnion_of_subset_left C inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left C inter_subset_right)
  have p := h.extra _ (inter_subset_left.trans a) _ u
  have card := card_le_card ub
  have w : prize s r (X ∪ Y) + prize s r (X ∩ Y) = prize s r X + prize s r Y := by
    by_cases g : s ∈ X <;> by_cases f : s ∈ Y <;> simp [prize,g,f,add_comm]
  have sum := card_union_add_card_inter (X.biUnion C) (Y.biUnion C)
  have e : (∑ j ∈ X ∪ Y, r j) + (∑ j ∈ X ∩ Y, r j) = (∑ j ∈ X, r j) + ∑ j ∈ Y, r j := sum_union_inter
  have t := h.hall _ (union_subset a b)
  unfold cost
  rw [union_biUnion] at t ⊢
  omega

lemma ticket (h : Safe s L C r)
    (J : Finset E) (D : E → Finset α) (dis : Set.Pairwise (↑J) fun j k => Disjoint (D j) (D k))
    (many : L.card < J.card) :
    ∃ j ∈ J, allow s L C r (D j) := by
  unfold allow
  by_contra! fail
  have chooseX (j : E) : ∃ X : Finset ι, X ⊆ L ∧
      (j ∈ J → (X.biUnion C \ D j).card + prize s r X ≤ ∑ i ∈ X, r i) := by
    by_cases a : j ∈ J
    · obtain ⟨X,b,l⟩ := fail j a
      exact ⟨_,b,fun _ => l⟩
    exact ⟨∅,empty_subset _,fun u => (a u).elim⟩
  choose A scope g using chooseX
  have sub (K : Finset E) : K.biUnion A ⊆ L := by
    intro x hx
    obtain ⟨j,_,u⟩ := mem_biUnion.mp hx
    exact scope j u
  obtain ⟨K,inc,t⟩ := deficient ((card_le_card (sub J)).trans_lt many)
  have low := tree (cost s C r) r (union_cost h) (fun j _ => scope j) t
  let B (j : E) := (A j).biUnion C ∩ D j
  have le (j) (m : j ∈ K) : cost s C r (A j) ≤ (B j).card := by
    have v := g j (inc m)
    have e := card_sdiff_add_card_inter ((A j).biUnion C) (D j)
    unfold cost B
    omega
  have pair : Set.Pairwise (↑K) fun j k => Disjoint (B j) (B k) :=
    fun _ hj _ hk ne => (dis (inc hj) (inc hk) ne).mono inter_subset_right inter_subset_right
  have incl : K.biUnion B ⊆ (K.biUnion A).biUnion C := by
    intro x m
    obtain ⟨j,mj,jx⟩ := mem_biUnion.mp m
    obtain ⟨i,mi,e⟩ := mem_biUnion.mp (mem_inter.mp jx).1
    exact mem_biUnion.mpr ⟨i,mem_biUnion.mpr ⟨j,mj,mi⟩,e⟩
  have hi := card_le_card incl
  rw [card_biUnion pair] at hi
  have out := low.trans ((sum_le_sum le).trans hi)
  unfold cost at out
  have pay := prize_pos h (sub K)
  omega
end
end MmsFlex

namespace MmsFlex
open Finset MmsReserve
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
variable {s i : ι} {L X Y : Finset ι} {C : ι → Finset α} {r : ι → ℕ} {D : Finset α}

lemma agree {q : ℕ} (ni : i ∉ L) (a : X ⊆ L) :
    let C' := Function.update C i D
    let r' := Function.update r i q
    (∑ j ∈ X, r' j) = (∑ j ∈ X, r j) ∧ X.biUnion C' = X.biUnion C ∧
      prize s r' X = prize s r X := by
  have ne (j) (u : j ∈ X) : j ≠ i := fun e => ni (e ▸ a u)
  refine ⟨sum_congr rfl (fun j m => Function.update_of_ne (ne j m) _ _),?_,?_⟩
  · ext y
    simp only [mem_biUnion]
    exact exists_congr fun j => and_congr_right fun m => by rw [Function.update_of_ne (ne _ m)]
  unfold prize
  split
  · exact Function.update_of_ne (ne _ ‹s ∈ X›) _ _
  rfl

lemma old_allow {q : ℕ} {Z : Finset α} (ni : i ∉ L)
    (a : allow s (insert i L) (Function.update C i D) (Function.update r i q) Z) :
    allow s L C r Z := by
  intro X x
  have t := a X (x.trans (subset_insert _ _))
  obtain ⟨e,f,g⟩ := agree (s:=s) (C:=C) (D:=D) (r:=r) (q:=q) ni x
  rwa [e,f,g] at t

lemma fit_join {q : ℕ} (h : Safe s L C r) (ni : i ∉ L) (pos : 0 < q)
    (big : if i=s then D.card = q else 2*q ≤ D.card+1)
    (ok : allow s L C r D)
    (more : ∀ l ∈ L, r l ≤ q)
    (X : Finset ι) (sub : X ⊆ insert i L) :
    let r' := Function.update r i q
    let C' := Function.update C i D
    (∑ j ∈ X, r' j) ≤ (X.biUnion C').card ∧
      ∀ l ∈ X, (∑ j ∈ X, r' j) + r' l ≤ (X.biUnion C').card + prize s r' X := by
  let r' := Function.update r i q
  let C' := Function.update C i D
  have v (l) (m : l ∈ L) : r' l = r l :=
    Function.update_of_ne (show l ≠ i from fun e => ni (e ▸ m)) _ _
  have ri : r' i = q := Function.update_self ..
  have ci : C' i = D := Function.update_self ..
  have same := fun {Y : Finset ι} (b : Y ⊆ L) =>
    agree (s:=s) (C:=C) (D:=D) (r:=r) (q:=q) ni b
  by_cases k : i ∈ X
  · let Z := X.erase i
    have z : Z ⊆ L := by
      intro l u
      obtain ⟨d,w⟩ := mem_erase.mp u
      exact (mem_insert.mp (sub w)).resolve_left d
    have eq : X = insert i Z := (insert_erase k).symm
    have iz : i ∉ Z := notMem_erase _ _
    have bound (l) (ml : l ∈ X) : r' l ≤ q := by
      rcases mem_insert.mp (sub ml) with e | e
      · rw [e,ri]
      rw [v l e]
      exact more l e
    have val := ok Z z
    obtain ⟨e,f,_⟩ := same z
    have sum : (∑ j ∈ X, r' j) = q + ∑ j ∈ Z, r j := by
      rw [eq,sum_insert iz,ri,e]
    have card : (X.biUnion C').card = (Z.biUnion C \ D).card + D.card := by
      rw [eq,biUnion_insert,ci,f,union_comm,card_sdiff_add_card]
    have pay : (∑ j ∈ X, r' j) ≤ (X.biUnion C').card ∧
        (∑ j ∈ X, r' j) + q ≤ (X.biUnion C').card + prize s r' X := by
      split at big
      · subst i
        have b : prize s r Z = 1 := if_neg iz
        have a : prize s r' X = q := (if_pos k).trans ri
        omega
      rename_i is
      have a : prize s r' X = prize s r Z := by
        have eq' : s ∈ X ↔ s ∈ Z := by rw [eq,mem_insert]; simp [Ne.symm is]
        unfold prize
        simp only [r', eq', Function.update_of_ne (Ne.symm is)]
      have b : prize s r Z ≤ q := by
        unfold prize
        split
        · exact more _ (z ‹s ∈ Z›)
        omega
      omega
    exact ⟨pay.1,fun l m => (Nat.add_le_add_left (bound l m) _).trans pay.2⟩
  have b : X ⊆ L := by
    intro l m
    exact (mem_insert.mp (sub m)).resolve_left (by rintro rfl; contradiction)
  obtain ⟨e,f,g⟩ := same b
  dsimp only
  rw [e,f,g]
  exact ⟨h.hall _ b,fun l m => by rw [show Function.update r i q l = r l from v _ (b m)]; exact h.extra _ b _ m⟩
end
end MmsFlex

namespace MmsFlex
open Finset MmsReserve
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
variable {s i : ι} {L X Y : Finset ι} {C : ι → Finset α} {r : ι → ℕ} {D : Finset α}

variable {Q : ι → Finset α → ℕ → Prop}

structure State (s : ι) (Q : ι → Finset α → ℕ → Prop)
    (L : Finset ι) (C : ι → Finset α) (r : ι → ℕ) : Prop where
  safe : Safe s L C r
  seen : ∀ i ∈ L, Q i (C i) (r i)
  least : ∀ i ∉ L, ∀ D q, Q i D q → allow s L C r D → ∀ l ∈ L, r l ≤ q
  first : s ∈ L → ∀ D q, Q s D q → allow s (L.erase s) C r D → r s ≤ q

lemma state_join {q : ℕ} (h : State s Q L C r) (ni : i ∉ L)
    (good : Q i D q) (pos : 0 < q)
    (big : if i=s then D.card = q else 2*q ≤ D.card+1)
    (ok : allow s L C r D)
    (low : ∀ u ∉ L, ∀ B t, Q u B t → allow s L C r B → q ≤ t) :
    State s Q (insert i L) (Function.update C i D) (Function.update r i q) := by
  have ne (l) (m : l ∈ L) : l ≠ i := fun e => ni (e ▸ m)
  have fit := fit_join h.safe ni pos big ok (h.least _ ni _ _ good ok)
  refine ⟨⟨?_,fun X sub => (fit X sub).1,fun X sub => (fit X sub).2⟩,?_,?_,?_⟩
  · intro l m
    rcases mem_insert.mp m with e | e
    · simpa [e] using pos
    rw [Function.update_of_ne (ne _ e)]
    exact h.safe.pos _ e
  · intro l m
    rcases mem_insert.mp m with e | e
    · simpa [e] using good
    rw [Function.update_of_ne (ne _ e),Function.update_of_ne (ne _ e)]
    exact h.seen _ e
  · intro u nu B t a g l m
    have n : u ∉ L := fun y => nu (mem_insert_of_mem y)
    have prev := old_allow ni g
    rcases mem_insert.mp m with e | e
    · simpa [e] using low _ n _ _ a prev
    rw [Function.update_of_ne (ne _ e)]
    exact h.least _ n _ _ a prev _ e
  intro x B t a g
  rcases mem_insert.mp x with e | e
  · subst i
    rw [Function.update_self]
    apply low _ ni _ _ a
    rw [erase_insert ni] at g
    intro X z
    obtain ⟨u,v,w⟩ := agree (s:=s) (C:=C) (r:=r) (D:=D) (q:=q) ni z
    have b := g X z
    rwa [u,v,w] at b
  rw [Function.update_of_ne (ne _ e)]
  apply h.first e _ _ a
  rw [erase_insert_of_ne (ne _ e).symm] at g
  exact old_allow (fun v => ni (mem_erase.mp v).2) g
end
end MmsFlex

namespace MmsFlex
open Finset MmsReserve
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
variable {s i : ι} {L X Y : Finset ι} {C : ι → Finset α} {r : ι → ℕ} {D : Finset α}

variable {Q : ι → Finset α → ℕ → Prop}

lemma build [Fintype ι] {L : Finset ι} {C : ι → Finset α} {r : ι → ℕ} (h : State s Q L C r)
    (size : ∀ i D q, Q i D q → 0 < q ∧ (if i=s then D.card = q else 2*q ≤ D.card+1))
    (options : ∀ i, ∃ D : ι → Finset α, (Pairwise fun j l => Disjoint (D j) (D l)) ∧
        ∀ j, ∃ q, Q i (D j) q) :
    ∃ C r, State s Q univ C r := by
  by_cases e : L = univ
  · exact ⟨C,r,e ▸ h⟩
  have lt : L.card < (univ : Finset ι).card := card_lt_card
    ⟨subset_univ _,fun z => e (Subset.antisymm (subset_univ _) z)⟩
  let P (q : ℕ) := ∃ i ∉ L, ∃ D, Q i D q ∧ allow s L C r D
  have ex : ∃ q, P q := by
    obtain ⟨i,_,ni⟩ := not_subset.mp (show ¬(univ : Finset ι) ⊆ L from
      fun z => e (Subset.antisymm (subset_univ _) z))
    obtain ⟨D,p,g⟩ := options i
    obtain ⟨j,_,a⟩ := ticket h.safe univ D (fun _ _ _ _ n => p n) lt
    obtain ⟨q,w⟩ := g j
    exact ⟨q,i,ni,_,w,a⟩
  obtain ⟨i,ni,D,g,a⟩ := Nat.find_spec ex
  obtain ⟨p,b⟩ := size i D _ g
  have low (u) (n : u ∉ L) (B) (t) (v : Q u B t) (m : allow s L C r B) : Nat.find ex ≤ t :=
    Nat.find_min' ex ⟨u,n,B,v,m⟩
  exact build (state_join h ni g p b a low) size options
termination_by Fintype.card ι - L.card
decreasing_by
  rw [card_insert_of_notMem ni]
  rw [card_univ] at lt
  omega
end
end MmsFlex

namespace MmsFlex
open Finset MmsReserve
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
variable {s i : ι} {L X Y : Finset ι} {C : ι → Finset α} {r : ι → ℕ} {D : Finset α}

lemma reserve_cap [Fintype ι] {c : ℕ}
    (hall : ∀ X : Finset ι, (∑ i ∈ X, r i) ≤ (X.biUnion C).card)
    (cap : ∀ X : Finset ι, (∑ i ∈ X, r i) < (X.biUnion C \ D).card + c) :
    ∃ (A : ι → Finset α) (T : Finset α),
      (∀ i, A i ⊆ C i ∧ (A i).card = r i ∧ Disjoint (A i) T) ∧
      (Pairwise fun i j => Disjoint (A i) (A j)) ∧ T ⊆ D ∧ (D \ T).card < c := by
  let C' : Option ι → Finset α := fun z => Option.elim z D C
  let r' : Option ι → ℕ := fun z => Option.elim z (D.card + 1 - c) r
  have full : ∀ Y ⊆ univ, (∑ i ∈ Y, r' i) ≤ (Y.biUnion C' \ ∅).card := by
    intro Y _
    let X := (univ : Finset ι).filter fun i => some i ∈ Y
    let Z := X.image some
    have su : (∑ i ∈ Z, r' i) = ∑ i ∈ X, r i := by
      unfold Z
      rw [sum_image (fun _ _ _ _ e => Option.some.inj e)]
      rfl
    have ne : (none : Option ι) ∉ Z := by simp [Z]
    have un : Z.biUnion C' = X.biUnion C := by
      ext a
      simp [Z,C']
    rw [sdiff_empty]
    by_cases m : none ∈ Y
    · have e : Y = insert none Z := by
        ext a
        cases a <;> simp [m,Z,X]
      rw [e,sum_insert ne,biUnion_insert,su,un]
      change D.card + 1 - c + (∑ i ∈ X, r i) ≤ (D ∪ X.biUnion C).card
      have le := card_le_card (show X.biUnion C ⊆ D ∪ X.biUnion C from subset_union_right)
      have u := hall X
      have b := cap X
      rw [union_comm,← card_sdiff_add_card] at le ⊢
      omega
    have e : Y = Z := by
      ext a
      cases a <;> simp [m,Z,X]
    rw [e,su,un]
    exact hall X
  obtain ⟨A,p,pair⟩ := allocate C' r' ∅ full
  have sub : A none ⊆ D := (p none).1
  refine ⟨fun i => A (some i),A none,fun i =>
      ⟨(p (some i)).1,(p (some i)).2.1,pair (by simp)⟩,
      fun _ _ ne => pair (fun e => ne (Option.some.inj e)),sub,?_⟩
  have e : (A none).card = D.card + 1 - c := (p none).2.1
  rw [card_sdiff_of_subset sub,e]
  have v := cap ∅
  simp at v
  omega
end
end MmsFlex

namespace MmsFlex
open Finset MmsReserve
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
variable {s i : ι} {L X Y : Finset ι} {C : ι → Finset α} {r : ι → ℕ} {D : Finset α}

lemma last_row [Fintype ι] {Q : ι → Finset α → ℕ → Prop} (h : State s Q univ C r)
    (W : Finset α → Prop) (off : ∀ T, W T → Q s T T.card)
    {n : ℕ} (E : Fin n → Finset α) (many : Fintype.card ι < n)
    (dis : Pairwise fun j l => Disjoint (E j) (E l))
    (cuts : ∀ j T, T ⊆ E j → W T ∨ W (E j \ T)) :
    ∃ (A : ι → Finset α) (T : Finset α),
      (∀ i, A i ⊆ C i ∧ (A i).card = r i ∧ Disjoint (A i) T) ∧
      (Pairwise fun i j => Disjoint (A i) (A j)) ∧ W T := by
  obtain ⟨j,_,ok⟩ := ticket h.safe univ E (fun _ _ _ _ n => dis n) (by simpa)
  have cap (X : Finset ι) : (∑ i ∈ X, r i) < (X.biUnion C \ E j).card + r s := by
    have hi := ok X (subset_univ _)
    have p := h.safe.pos s (mem_univ _)
    unfold prize at hi
    split at hi <;> omega
  obtain ⟨A,T,u,v,b,g⟩ := reserve_cap (fun X => h.safe.hall X (subset_univ _)) cap
  refine ⟨A,T,u,v,?_⟩
  refine (cuts j T b).resolve_right ?_
  intro w
  apply g.not_ge
  apply h.first (mem_univ _) _ _ (off _ w)
  intro X x
  exact (ok X (x.trans (erase_subset _ _))).trans_le
    (Nat.add_le_add_right (card_le_card (sdiff_subset_sdiff Subset.rfl sdiff_subset)) _)

def offer (B : ι → E → Finset α) (q : ι → E → ℕ) (U V : Finset α → Prop) :
    Option ι → Finset α → ℕ → Prop
  | none, Z, t => Z.card = t ∧ (U Z ∨ V Z)
  | some i, Z, t => ∃ j, B i j = Z ∧ q i j = t

lemma option_start [Fintype ι]
    (B : ι → Option ι → Finset α) (q : ι → Option ι → ℕ)
    (U V : Finset α → Prop) (X : Option ι → Finset α)
    (pos : ∀ i j, 0 < q i j ∧ 2*q i j ≤ (B i j).card+1)
    (dis : ∀ i, Pairwise fun j l => Disjoint (B i j) (B i l))
    (ne : ¬ U ∅) (ne' : ¬ V ∅)
    (dx : Pairwise fun j l => Disjoint (X j) (X l)) (ux : ∀ j, U (X j)) :
    ∃ C r, State none (offer B q U V) univ C r := by
  have start : State none (offer B q U V) ∅ (fun _ => ∅) (fun _ => 0) := by
    refine ⟨⟨by simp,?_,by simp⟩,by simp,by simp,by simp⟩
    intro X h
    simp [subset_empty.mp h]
  apply build start
  · intro i D t g
    cases i with
    | none =>
      obtain ⟨e,w⟩ := g
      have m : D ≠ ∅ := by
        rintro rfl
        exact w.elim ne ne'
      exact ⟨e ▸ card_pos.mpr (nonempty_iff_ne_empty.mpr m),by simpa⟩
    | some i =>
      obtain ⟨j,rfl,rfl⟩ := g
      simpa using pos i j
  intro i
  cases i with
  | none => exact ⟨X,dx,fun j => ⟨_,rfl,Or.inl (ux j)⟩⟩
  | some i => exact ⟨B i,dis i,fun j => ⟨q i j,j,rfl,rfl⟩⟩
end
end MmsFlex

open MmsFlex

theorem mms_two_free_quota_selection {α : Type} [DecidableEq α] (k : ℕ)
    (B : Fin k → Fin (k+1) → Finset α) (q : Fin k → Fin (k+1) → ℕ)
    (X Y : Fin (k+2) → Finset α) (U V : Finset α → Prop) :
    (∀ i j, 0 < q i j ∧ 2*q i j ≤ (B i j).card + 1) →
    (∀ i, Pairwise fun j l => Disjoint (B i j) (B i l)) →
    (Pairwise fun j l => Disjoint (X j) (X l)) →
    (Pairwise fun j l => Disjoint (Y j) (Y l)) →
    (¬ U ∅) → (¬ V ∅) →
    (∀ j T, T ⊆ X j → U T ∨ U (X j \ T)) →
    (∀ j T, T ⊆ Y j → V T ∨ V (Y j \ T)) →
    ∃ (A : Fin k → Finset α) (S T : Finset α),
      U S ∧ V T ∧ Disjoint S T ∧
      (Pairwise fun i l => Disjoint (A i) (A l)) ∧
      ∀ i, Disjoint (A i) S ∧ Disjoint (A i) T ∧
        ∃ j, A i ⊆ B i j ∧ (A i).card = q i j := by
  classical
  intro pos dis dx dy nu nv ux vy
  let e := (finSuccEquiv k).symm
  let f (j : Option (Fin k)) : Fin (k+2) := (e j).castSucc
  have inj : Function.Injective f := fun _ _ h => e.injective (Fin.castSucc_injective _ h)
  have win (j) : U (X (f j)) := by simpa using (ux (f j) ∅ (Finset.empty_subset _)).resolve_left nu
  obtain ⟨C,r,h⟩ := option_start (fun i j => B i (e j)) (fun i j => q i (e j))
    U V (fun j => X (f j)) (fun i j => pos i (e j))
    (fun i _ _ n => dis i (e.injective.ne n)) nu nv (fun _ _ n => dx (inj.ne n)) win
  obtain ⟨eq,w⟩ := h.seen none (Finset.mem_univ _)
  have many : Fintype.card (Option (Fin k)) < k+2 := by simp
  have pick (A : Option (Fin k) → Finset α)
      (a : ∀ i, A i ⊆ C i ∧ (A i).card = r i) :
      A none = C none ∧
      ∀ i, ∃ j, A (some i) ⊆ B i j ∧ (A (some i)).card = q i j := by
    refine ⟨Finset.eq_of_subset_of_card_le (a none).1
        (le_of_eq (eq.trans (a none).2.symm)),?_⟩
    intro i
    obtain ⟨j,x,y⟩ := h.seen (some i) (Finset.mem_univ _)
    dsimp only at x y
    exact ⟨e j,by rw [x]; exact (a _).1,by rw [y]; exact (a _).2⟩
  rcases w with w|w
  · obtain ⟨A,T,g,p,v⟩ := last_row h V (fun _ b => ⟨rfl,Or.inr b⟩) Y many dy vy
    obtain ⟨a,b⟩ := pick A (fun i => ⟨(g i).1,(g i).2.1⟩)
    exact ⟨fun i => A (some i),A none,T,by rwa [a],v,(g _).2.2,
      fun _ _ n => p (fun z => n (Option.some.inj z)),fun i => ⟨p (by simp),(g _).2.2,b i⟩⟩
  obtain ⟨A,S,g,p,u⟩ := last_row h U (fun _ b => ⟨rfl,Or.inl b⟩) X many dx ux
  obtain ⟨a,b⟩ := pick A (fun i => ⟨(g i).1,(g i).2.1⟩)
  exact ⟨fun i => A (some i),S,A none,u,by rwa [a],(g _).2.2.symm,
    fun _ _ n => p (fun z => n (Option.some.inj z)),fun i => ⟨(g _).2.2,p (by simp),b i⟩⟩
