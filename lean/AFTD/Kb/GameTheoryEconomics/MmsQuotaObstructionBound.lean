import AFTD.Prelude

/-!
# mms_quota_obstruction_bound

Topic: fair_division   Node: 5310caaf008f

Provenance: helper lemma. OP-4106, session 6 of subadditive_half_mms. See state/campaigns/subadditive_half_mms/reserve.md. Compare arXiv:2612.31277 §4 on the open problem and arXiv:2502.05141 §4.1 on three-agent mixed benchmarks.

On a type α of goods with decidable equality, let L be a finite set of rows of type ι and J a finite set of tests of type E, both types with decidable equality. Row i has a finite set C i of goods and a natural quota r i positive for i in L. For every subset X of L and every i in X, the sum of quotas on X plus r i is at most one plus the cardinality of the union of the classes C on X. Tests D j for j in J are pairwise disjoint finite sets of goods and |J|>|L|. Then some j in J has the following property for every X contained in L. The union of C over X, after removing D j, still has size at least the sum of quotas over X.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsReserve
open Finset
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]

def nbr (J : Finset E) (A : E → Finset ι) (S : Finset ι) :=
  J.filter fun j => ∃ i ∈ S, i ∈ A j

def tight (J : Finset E) (A : E → Finset ι) (T : Finset ι) :=
  J.card = T.card+1 ∧ ∀ S ⊆ T, S.Nonempty → S.card < (nbr J A S).card

variable {J : Finset E} {A : E → Finset ι} {T : Finset ι}

lemma hit {S : Finset ι} {i : ι} {p : E} (hp : p ∈ J) (u : i ∈ A p)
    (m : i ∈ S) : p ∈ nbr J A S := mem_filter.mpr ⟨hp,i,m,u⟩

lemma crossing (h : tight J A T) (t : T.Nonempty) :
    ∃ i ∈ T, ∃ p ∈ J, ∃ q ∈ J, p ≠ q ∧ i ∈ A p ∧ i ∈ A q ∧
    ∀ S ⊆ T.erase i, S.Nonempty → p ∈ nbr J A S → q ∈ nbr J A S →
      S.card+1 < (nbr J A S).card := by
  let B := T.powerset.filter fun S => S.Nonempty ∧ (nbr J A S).card = S.card+1
  have tB : T ∈ B := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,t,by
    have sub : nbr J A T ⊆ J := filter_subset _ _
    have l := card_le_card sub
    have u := h.2 T Subset.rfl t
    have w := h.1
    omega⟩
  obtain ⟨R,hR,low⟩ := exists_min_image B card ⟨T,tB⟩
  obtain ⟨sR,ne,cR⟩ := mem_filter.mp hR
  have sr := mem_powerset.mp sR
  obtain ⟨i,hi⟩ := ne
  have a : i ∈ T := sr hi
  have two : 1 < (nbr J A {i}).card := by simpa using h.2 {i} (singleton_subset_iff.mpr a) (singleton_nonempty _)
  obtain ⟨p,mp,q,mq,pq⟩ := one_lt_card.mp two
  simp only [nbr,mem_filter,mem_singleton,exists_eq_left] at mp mq
  refine ⟨i,a,p,mp.1,q,mq.1,pq,mp.2,mq.2,?_⟩
  intro S sub nS pS qS
  have sS := sub.trans (erase_subset _ _)
  have u := h.2 (R ∪ S) (union_subset sr sS) ⟨i,mem_union_left _ hi⟩
  have un : nbr J A (R ∪ S) = nbr J A R ∪ nbr J A S := by
    ext j
    simp only [nbr,mem_filter,mem_union]
    grind
  rw [un] at u
  have pair : 1 < (nbr J A R ∩ nbr J A S).card := one_lt_card.mpr
    ⟨p,mem_inter.mpr ⟨hit mp.1 mp.2 hi,pS⟩,q,mem_inter.mpr ⟨hit mq.1 mq.2 hi,qS⟩,pq⟩
  have sum := card_union_add_card_inter (nbr J A R) (nbr J A S)
  have sum' := card_union_add_card_inter R S
  by_contra! small
  have ni : (R ∩ S).Nonempty := card_pos.mp (by omega)
  have ub : nbr J A (R ∩ S) ⊆ nbr J A R ∩ nbr J A S := by
    intro j m
    obtain ⟨jJ,l,w,g⟩ := mem_filter.mp m
    exact mem_inter.mpr ⟨hit jJ g (mem_inter.mp w).1,hit jJ g (mem_inter.mp w).2⟩
  have hi' := card_le_card ub
  have lo := h.2 (R ∩ S) (inter_subset_left.trans sr) ni
  have mem : R ∩ S ∈ B := mem_filter.mpr ⟨mem_powerset.mpr
    (inter_subset_left.trans sr),ni,by omega⟩
  have eq := eq_of_subset_of_card_le inter_subset_left (low _ mem)
  have ii : i ∈ S := (mem_inter.mp (show i ∈ R ∩ S by rw [eq]; exact hi)).2
  exact (mem_erase.mp (sub ii)).1 rfl
end
end MmsReserve

namespace MmsReserve
open Finset
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
variable {J : Finset E} {A : E → Finset ι} {T : Finset ι}

def fused (A : E → Finset ι) (p q j : E) := if j=p then A p ∪ A q else A j

lemma fuse_step {p q : E} {i : ι} (h : tight J A T) (a : i ∈ T) (u : p ∈ J) (v : q ∈ J)
    (pq : p ≠ q) (g : ∀ S ⊆ T.erase i, S.Nonempty → p ∈ nbr J A S → q ∈ nbr J A S →
      S.card+1 < (nbr J A S).card) :
    tight (J.erase q) (fused A p q) (T.erase i) := by
  constructor
  · have z := h.1
    have tpos := card_pos.mpr (show T.Nonempty from ⟨_,a⟩)
    rw [card_erase_of_mem v,card_erase_of_mem a]
    omega
  intro S sub n
  have b := h.2 S (sub.trans (erase_subset _ _)) n
  let K := nbr J A S
  let L := nbr (J.erase q) (fused A p q) S
  have inc : K.erase q ⊆ L := by
    intro j m
    obtain ⟨jq,m⟩ := mem_erase.mp m
    obtain ⟨mj,l,w,f⟩ := mem_filter.mp m
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨jq,mj⟩,l,w,?_⟩
    unfold fused
    split <;> grind
  change S.card < L.card
  change S.card < K.card at b
  by_cases y : q ∈ K
  · have c := card_le_card inc
    rw [card_erase_of_mem y] at c
    by_cases x : p ∈ K
    · have l : S.card+1 < K.card := g _ sub n x y
      omega
    obtain ⟨_,l,w,f⟩ := mem_filter.mp y
    have lp : p ∈ L := mem_filter.mpr ⟨mem_erase.mpr ⟨pq,u⟩,l,w,
      by simp [fused,f]⟩
    have r := card_le_card (insert_subset lp inc)
    rw [card_insert_of_notMem (fun m => x (mem_erase.mp m).2),card_erase_of_mem y] at r
    omega
  rw [erase_eq_of_notMem y] at inc
  exact b.trans_le (card_le_card inc)

lemma fuse_union {p q : E} (u : p ∈ J) (v : q ∈ J) (pq : p ≠ q) :
    (J.erase q).biUnion (fused A p q) = J.biUnion A := by
  ext i
  simp only [mem_biUnion,mem_erase,fused]
  constructor
  · rintro ⟨j,⟨_,e⟩,d⟩
    split at d
    · rcases mem_union.mp d with x|x
      · exact ⟨_,u,x⟩
      exact ⟨_,v,x⟩
    exact ⟨_,e,d⟩
  rintro ⟨j,e,d⟩
  by_cases x : j=q
  · exact ⟨p,⟨pq,u⟩,by simp [←x,d]⟩
  exact ⟨j,⟨x,e⟩,by split <;> grind⟩

lemma fuse_sum {p q : E} (u : p ∈ J) (v : q ∈ J) (pq : p ≠ q) (f : Finset ι → ℕ) :
    (∑ j ∈ J.erase q, f (fused A p q j)) + (f (A p)+f (A q)) =
      (∑ j ∈ J, f (A j)) + f (A p ∪ A q) := by
  have a := mem_erase.mpr ⟨pq,u⟩
  have s : ∑ j ∈ (J.erase q).erase p, f (fused A p q j) =
      ∑ j ∈ (J.erase q).erase p, f (A j) := Finset.sum_congr rfl fun j m => by
    simp [fused,(mem_erase.mp m).1]
  have s₁ := sum_erase_add _ (fun j => f (fused A p q j)) a
  have s₂ := sum_erase_add _ (fun j => f (A j)) a
  have s₃ := sum_erase_add _ (fun j => f (A j)) v
  rw [s,show fused A p q p = A p ∪ A q by simp [fused]] at s₁
  omega
end
end MmsReserve

namespace MmsReserve
open Finset
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
variable {J : Finset E} {A : E → Finset ι} {T L : Finset ι}

lemma tree (f : Finset ι → ℕ) (r : ι → ℕ)
    (sub : ∀ X ⊆ L, ∀ Y ⊆ L, ∀ i ∈ X ∩ Y, f (X ∪ Y) + r i ≤ f X + f Y)
    (ok : ∀ j ∈ J, A j ⊆ L) (h : tight J A T) :
    f (J.biUnion A) + ∑ i ∈ T, r i ≤ ∑ j ∈ J, f (A j) := by
  induction T using Finset.strongInductionOn generalizing J A with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|t
    · subst T
      obtain ⟨p,rfl⟩ := card_eq_one.mp (show J.card=1 by simpa using h.1)
      simp
    obtain ⟨i,a,p,u,q,v,pq,m,w,g⟩ := crossing h t
    have hh := fuse_step h a u v pq g
    have new (j) (z : j ∈ J.erase q) : fused A p q j ⊆ L := by
      unfold fused
      split
      · exact union_subset (ok p u) (ok q v)
      exact ok _ (mem_erase.mp z).2
    have h' := ih _ (erase_ssubset a) new hh
    rw [fuse_union u v pq] at h'
    have s := fuse_sum (A:=A) u v pq f
    have l := sub _ (ok p u) _ (ok q v) i (mem_inter.mpr ⟨m,w⟩)
    have y := sum_erase_add T r a
    omega

lemma deficient (h : (J.biUnion A).card < J.card) :
    ∃ K ⊆ J, tight K A (K.biUnion A) := by
  let W := J.powerset.filter fun U => (U.biUnion A).card < U.card
  obtain ⟨K,m,low⟩ := exists_min_image W card
    ⟨J,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨s,l⟩ := mem_filter.mp m
  have proper (V : Finset E) (b : V ⊆ K) (c : V.card < K.card) :
      V.card ≤ (V.biUnion A).card := by
    by_contra! small
    exact c.not_ge (low V (mem_filter.mpr
      ⟨mem_powerset.mpr (b.trans (mem_powerset.mp s)),small⟩))
  have en : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨j,mj⟩ := en
  have hi := (proper (K.erase j) (erase_subset _ _) (card_erase_lt_of_mem mj)).trans
    (card_le_card (show (K.erase j).biUnion A ⊆ K.biUnion A from
      biUnion_subset_biUnion_of_subset_left A (erase_subset _ _)))
  rw [card_erase_of_mem mj] at hi
  refine ⟨K,mem_powerset.mp s,by omega,?_⟩
  intro S sub ne
  obtain ⟨i,a⟩ := ne
  obtain ⟨p,mp,ip⟩ := mem_biUnion.mp (sub a)
  have sp := hit mp ip a
  have inc : nbr K A S ⊆ K := filter_subset _ _
  have c : (K \ nbr K A S).card < K.card := by
    rw [card_sdiff_of_subset inc]
    have pos := card_pos.mpr (show (nbr K A S).Nonempty from ⟨_,sp⟩)
    omega
  have ub : (K \ nbr K A S).biUnion A ⊆ (K.biUnion A) \ S := by
    intro x m
    obtain ⟨y,w,b⟩ := mem_biUnion.mp m
    obtain ⟨e,r⟩ := mem_sdiff.mp w
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨y,e,b⟩,fun z => r (hit e b z)⟩
  have a' := (proper _ sdiff_subset c).trans (card_le_card ub)
  rw [card_sdiff_of_subset inc,card_sdiff_of_subset sub] at a'
  have so := card_le_card sub
  omega
end
end MmsReserve

namespace MmsReserve
open Finset
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]

def stable (L : Finset ι) (C : ι → Finset α) (r : ι → ℕ) :=
  ∀ X ⊆ L, ∀ i ∈ X, (∑ j ∈ X, r j) + r i ≤ (X.biUnion C).card + 1

def fee (C : ι → Finset α) (r : ι → ℕ) (X : Finset ι) :=
  (X.biUnion C).card + 1 - ∑ j ∈ X, r j

variable {C : ι → Finset α} {r : ι → ℕ} {X Y L : Finset ι}

lemma affordable (h : stable L C r) (good : ∀ i ∈ L, 0 < r i)
    (a : X ⊆ L) : (∑ i ∈ X, r i) ≤ (X.biUnion C).card := by
  rcases X.eq_empty_or_nonempty with e|⟨i,m⟩
  · simp [e]
  have b := h _ a _ m
  have p := good _ (a m)
  omega

lemma merge_cost (h : stable L C r) (good : ∀ i ∈ L, 0 < r i)
    (X : Finset ι) (a : X ⊆ L) (Y : Finset ι) (b : Y ⊆ L) (i : ι) (u : i ∈ X ∩ Y) :
    fee C r (X ∪ Y) + r i ≤ fee C r X + fee C r Y := by
  have ub : (X ∩ Y).biUnion C ⊆ X.biUnion C ∩ Y.biUnion C :=
    subset_inter (biUnion_subset_biUnion_of_subset_left C inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left C inter_subset_right)
  have p := (h _ (inter_subset_left.trans a) _ u).trans (Nat.add_le_add_right (card_le_card ub) 1)
  have s := card_union_add_card_inter (X.biUnion C) (Y.biUnion C)
  have e : (∑ j ∈ X ∪ Y, r j) + (∑ j ∈ X ∩ Y, r j) = (∑ j ∈ X, r j) + ∑ j ∈ Y, r j := sum_union_inter
  have t := affordable h good (union_subset a b)
  unfold fee
  rw [union_biUnion] at t ⊢
  omega

lemma miss (h : stable L C r) (good : ∀ i ∈ L, 0 < r i)
    (J : Finset E) (D : E → Finset α) (dis : Set.Pairwise (↑J) fun j k => Disjoint (D j) (D k))
    (many : L.card < J.card) :
    ∃ j ∈ J, ∀ X ⊆ L, (∑ i ∈ X, r i) ≤ (X.biUnion C \ D j).card := by
  by_contra! fail
  have chooseX (j : E) : ∃ X : Finset ι, X ⊆ L ∧
      (j ∈ J → (X.biUnion C \ D j).card < ∑ i ∈ X, r i) := by
    by_cases a : j ∈ J
    · obtain ⟨X,b,l⟩ := fail j a
      exact ⟨_,b,fun _ => l⟩
    exact ⟨∅,empty_subset _,fun u => (a u).elim⟩
  choose A s g using chooseX
  have sub (K : Finset E) : K.biUnion A ⊆ L := by
    intro x hx
    obtain ⟨j,_,u⟩ := mem_biUnion.mp hx
    exact s j u
  obtain ⟨K,inc,t⟩ := deficient ((card_le_card (sub J)).trans_lt many)
  have low := tree (fee C r) r (merge_cost h good) (fun j _ => s j) t
  let B (j : E) := (A j).biUnion C ∩ D j
  have le (j) (m : j ∈ K) : fee C r (A j) ≤ (B j).card := by
    have v := g j (inc m)
    have e := card_sdiff_add_card_inter ((A j).biUnion C) (D j)
    unfold fee B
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
  unfold fee at out
  omega
end
end MmsReserve

theorem mms_quota_obstruction_bound {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
    (L : Finset ι) (C : ι → Finset α) (r : ι → ℕ) (J : Finset E) (D : E → Finset α) :
    (∀ i ∈ L, 0 < r i) →
    (∀ X ⊆ L, ∀ i ∈ X, (∑ j ∈ X, r j) + r i ≤ (X.biUnion C).card + 1) →
    (Set.Pairwise (↑J) fun j k => Disjoint (D j) (D k)) →
    L.card < J.card →
    ∃ j ∈ J, ∀ X ⊆ L, (∑ i ∈ X, r i) ≤ (X.biUnion C \ D j).card := by
  exact fun g h => MmsReserve.miss h g J D
