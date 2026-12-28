import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOfPivotBudget

/-!
# matching_retention_pool_witness

Topic: combinatorics   Node: 7a7294653731

Provenance: helper lemma. OP-4566. Structural step for the proposed obstruction to matching_retention_pivot_budget. The conclusion is conditional on the prescribed blocks and promotion rules.

Consider disjoint blocks of size 2k. The base family accepts q+1 blocks with more than k points each, or a tie of k points with q such full partners in a pool of 2q−1 other blocks. Complementary ties have the same pool and pool incidence is oriented. Extend the family with matching number at most p on p(q+1)+q blocks. Delete v and add traces so that every omitted trace has a complementary p-packing. For any omitted trace using k points at the pivot block, meeting all other blocks and having q full blocks, one added trace takes the entire remaining pivot block and has q full partners in the prescribed pool. It also satisfies the spare capacity bounds of Retain.Pool.Scheme.Witness.
-/

namespace Retain.Pool
open Finset

structure Scheme (V ι : Type) [DecidableEq V] [DecidableEq ι] (k q : ℕ) where
  part : ι → Finset V
  pool : ι → Finset V → Finset ι
  positive : 0 < k
  width : ∀ i, (part i).card = 2 * k
  apart : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  capacity : ∀ i A, (pool i A).card + 1 = 2 * q
  oriented : ∀ i j A C, j ∈ pool i A → i ∉ pool j C
  opposite : ∀ i A C, A ⊆ part i → C ⊆ part i → A.card = k → C.card = k →
    Disjoint A C → pool i A = pool i C

namespace Scheme
variable {V ι : Type} [DecidableEq V] [DecidableEq ι] [Fintype ι]
  {k q p : ℕ} (B : Scheme V ι k q)

def mask (X : Finset V) (i : ι) := X ∩ B.part i
def active (X : Finset V) := univ.filter fun i => k ≤ (B.mask X i).card
def full (X : Finset V) := univ.filter fun i => k < (B.mask X i).card

@[simp] lemma mem_active {X : Finset V} {i : ι} :
    i ∈ B.active X ↔ k ≤ (B.mask X i).card := by simp [active]

@[simp] lemma mem_full {X : Finset V} {i : ι} :
    i ∈ B.full X ↔ k < (B.mask X i).card := by simp [full]

structure Cert (X : Finset V) (L : Finset ι) : Prop where
  count : L.card = q + 1
  used : L ⊆ B.active X
  rule : ∀ i ∈ L, (B.mask X i).card = k →
    L.erase i ⊆ B.pool i (B.mask X i) ∩ B.full X

lemma mask_disjoint {X Y : Finset V} (hd : Disjoint X Y) (i : ι) :
    Disjoint (B.mask X i) (B.mask Y i) :=
  Disjoint.mono inter_subset_left inter_subset_left hd

lemma mask_bound {X Y : Finset V} (hd : Disjoint X Y) (i : ι) :
    (B.mask X i).card + (B.mask Y i).card ≤ 2 * k := by
  rw [← card_union_of_disjoint (B.mask_disjoint hd i), ← B.width i]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

/-- Certificates of disjoint old edges cannot spend the same label. -/
lemma cert_disjoint {X Y : Finset V} {L M : Finset ι}
    (a : B.Cert X L) (b : B.Cert Y M) (hd : Disjoint X Y) : Disjoint L M := by
  apply disjoint_left.mpr
  intro i hi hj
  have h₁ := B.mem_active.mp (a.used hi)
  have h₂ := B.mem_active.mp (b.used hj)
  have hb := B.mask_bound hd i
  have hx : (B.mask X i).card = k := by omega
  have hy : (B.mask Y i).card = k := by omega
  have hs := B.opposite i (B.mask X i) (B.mask Y i)
    inter_subset_right inter_subset_right hx hy (B.mask_disjoint hd i)
  have hL := a.rule i hi hx
  have hM := b.rule i hj hy
  rw [← hs] at hM
  have hsep : Disjoint (L.erase i) (M.erase i) := by
    apply disjoint_left.mpr
    intro j h h'
    have := B.mask_bound hd j
    have hxf := B.mem_full.mp (mem_inter.mp (hL h)).2
    have hyf := B.mem_full.mp (mem_inter.mp (hM h')).2
    omega
  have hh : L.erase i ∪ M.erase i ⊆ B.pool i (B.mask X i) :=
    union_subset (hL.trans inter_subset_left) (hM.trans inter_subset_left)
  have hc := card_le_card hh
  rw [card_union_of_disjoint hsep] at hc
  have ha := a.count
  have hbb := b.count
  have hla := card_erase_add_one hi
  have hmb := card_erase_add_one hj
  have hcap := B.capacity i (B.mask X i)
  omega

/-- Restrict a physical set to the indicated labels. -/
def cut (X : Finset V) (S : Finset ι) := X ∩ S.biUnion B.part

lemma mask_cut {X : Finset V} {S : Finset ι} {i : ι} (hi : i ∈ S) :
    B.mask (B.cut X S) i = B.mask X i := by
  ext x
  simp only [mask, cut, mem_inter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,mem_biUnion.mpr ⟨i,hi,h.2⟩⟩,h.2⟩⟩

lemma mask_rest {X : Finset V} {S : Finset ι} {i : ι} (hi : i ∉ S) :
    B.mask (X \ B.cut X S) i = B.mask X i := by
  ext x
  simp only [mask, cut, mem_inter, mem_sdiff]
  refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  rintro ⟨_, hu⟩
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hu
  exact disjoint_left.mp (B.apart i j (fun he => hi (he.symm ▸ hj))) h.2 hx

lemma cert_same {X Y : Finset V} {L : Finset ι} (c : B.Cert X L)
    (hs : ∀ i ∈ L, B.mask Y i = B.mask X i) : B.Cert Y L := by
  refine ⟨c.count, ?_, ?_⟩
  · intro i hi
    rw [B.mem_active, hs i hi]
    exact B.mem_active.mp (c.used hi)
  · intro i hi ht j hj
    rw [hs i hi] at ht ⊢
    obtain ⟨h₁,h₂⟩ := mem_inter.mp (c.rule i hi ht hj)
    refine mem_inter.mpr ⟨h₁,?_⟩
    rw [B.mem_full, hs j (mem_erase.mp hj).2]
    exact B.mem_full.mp h₂

lemma full_cert {X : Finset V} {L : Finset ι} (hs : L ⊆ B.full X)
    (hc : L.card = q + 1) : B.Cert X L := by
  refine ⟨hc, fun _ hi => B.mem_active.mpr (B.mem_full.mp (hs hi)).le, ?_⟩
  intro i hi ht
  exact ((Nat.ne_of_lt (B.mem_full.mp (hs hi))) ht.symm).elim

lemma tie_cert {X : Finset V} {i : ι} {P : Finset ι}
    (ht : (B.mask X i).card = k) (hc : P.card = q)
    (hs : P ⊆ B.pool i (B.mask X i) ∩ B.full X) : B.Cert X (insert i P) := by
  have hf : ∀ j ∈ P, k < (B.mask X j).card :=
    fun _ hj => B.mem_full.mp (mem_inter.mp (hs hj)).2
  have hn : i ∉ P := fun hi => (Nat.ne_of_lt (hf i hi)) ht.symm
  refine ⟨by rw [card_insert_of_notMem hn,hc], ?_, ?_⟩
  · intro j hj
    apply B.mem_active.mpr
    rcases mem_insert.mp hj with rfl | h
    · exact ht.ge
    · exact (hf j h).le
  · intro j hj he
    rcases mem_insert.mp hj with rfl | h
    · rwa [erase_insert hn]
    · exact ((Nat.ne_of_lt (hf j h)) he.symm).elim

variable [Fintype V]

noncomputable def old : Finset (Finset V) := by
  classical
  exact (univ : Finset V).powerset.filter (fun X => ∃ L, B.Cert X L)

lemma mem_old {X : Finset V} : X ∈ B.old ↔ ∃ L, B.Cert X L := by
  classical
  simp [old]

lemma old_nonempty (X : Finset V) (hX : X ∈ B.old) : X.Nonempty := by
  obtain ⟨L,hL⟩ := B.mem_old.mp hX
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < L.card by rw [hL.count]; omega)
  have hm := B.mem_active.mp (hL.used hi)
  obtain ⟨x,hx⟩ := card_pos.mp (B.positive.trans_le hm)
  exact ⟨x,(mem_inter.mp hx).1⟩

lemma old_upper (hm : Fintype.card ι = p * (q + 1) + q) :
    ¬ Pack B.old univ (p+1) := by
  classical
  intro h
  obtain ⟨M,hc,he,hd⟩ := pack_iff.mp h
  have hex : ∀ X : Finset V, ∃ L : Finset ι, X ∈ M → B.Cert X L := by
    intro X
    by_cases hx : X ∈ M
    · obtain ⟨L,hL⟩ := B.mem_old.mp (he X hx).1
      exact ⟨L,fun _ => hL⟩
    · exact ⟨∅,fun h => (hx h).elim⟩
  choose S hs using hex
  have sep : (M : Set (Finset V)).PairwiseDisjoint S := by
    intro X hx Y hy hxy
    exact B.cert_disjoint (hs X hx) (hs Y hy) (hd X hx Y hy hxy)
  have hi : M.card * (q+1) ≤ Fintype.card ι := by
    calc
      _ = ∑ _X ∈ M, (q+1) := by simp
      _ = ∑ X ∈ M, (S X).card := sum_congr rfl fun X hX => (hs X hX).count.symm
      _ = (M.biUnion S).card := (card_biUnion sep).symm
      _ ≤ _ := card_le_univ _
  have hbound := (Nat.mul_le_mul_right (q+1) hc).trans hi
  rw [Nat.succ_mul,hm] at hbound
  omega

/-- Cut out one certificate and continue packing in the unused part. -/
lemma take_cert {L : Finset ι} {X : Finset V} (h : B.Cert X L)
    (hr : Pack B.old (X \ B.cut X L) p) : Pack B.old X (p+1) := by
  have he : B.cut X L ∈ B.old :=
    B.mem_old.mpr ⟨L,B.cert_same h (fun _ hi => B.mask_cut hi)⟩
  exact extend he (B.old_nonempty _ he) inter_subset_left hr

lemma full_after {X : Finset V} {S : Finset ι} :
    B.full X \ S ⊆ B.full (X \ B.cut X S) := by
  intro i hi
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hi
  rw [B.mem_full,B.mask_rest hn]
  exact B.mem_full.mp hx

lemma pack_full {X : Finset V} (hc : p * (q+1) ≤ (B.full X).card) :
    Pack B.old X p := by
  induction p generalizing X with
  | zero => exact pack_zero
  | succ p ih =>
    rw [Nat.succ_mul] at hc
    obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (show q+1 ≤ (B.full X).card by omega)
    apply B.take_cert (B.full_cert hS hs)
    apply ih
    refine le_trans ?_ (card_le_card (B.full_after (X := X) (S := S)))
    rw [card_sdiff_of_subset hS,hs]
    omega

lemma old_lower (hm : Fintype.card ι = p * (q+1) + q) :
    Pack B.old univ p := by
  have hf : B.full univ = univ := by
    ext i
    have := B.positive
    simp only [B.mem_full,mask,univ_inter,B.width,mem_univ,iff_true]
    omega
  apply B.pack_full
  rw [hf,card_univ,hm]
  omega

lemma pack_one_tie {X : Finset V} {i : ι} (ht : (B.mask X i).card = k)
    (hc : p * (q+1) + q ≤ (B.full X).card)
    (hd : q ≤ (B.pool i (B.mask X i) ∩ B.full X).card) :
    Pack B.old X (p+1) := by
  obtain ⟨P,hP,hs⟩ := exists_subset_card_eq hd
  apply B.take_cert (B.tie_cert ht hs hP)
  apply B.pack_full
  have hsub : B.full X \ P ⊆ B.full X \ insert i P := by
    intro j hj
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hj
    refine mem_sdiff.mpr ⟨ha,fun h => ?_⟩
    rcases mem_insert.mp h with rfl | h
    · have := B.mem_full.mp ha
      omega
    · exact hb h
  refine le_trans ?_ (card_le_card (hsub.trans B.full_after))
  rw [card_sdiff_of_subset (hP.trans inter_subset_right),hs]
  omega

/-- A simultaneous choice of certificates can be removed before
grouping the remaining full labels. -/
lemma pack_certificates {α : Type} [DecidableEq α] {J : Finset α} {S : α → Finset ι}
    {X : Finset V} (hc : ∀ j ∈ J, B.Cert X (S j))
    (hd : (J : Set α).PairwiseDisjoint S)
    (hf : p * (q+1) ≤ (B.full X \ J.biUnion S).card) :
    Pack B.old X (p + J.card) := by
  induction J using Finset.induction_on generalizing X with
  | empty =>
    simpa using B.pack_full (X := X) (p := p) (by simpa using hf)
  | @insert a J ha ih =>
    rw [card_insert_of_notMem ha,← Nat.add_assoc]
    apply B.take_cert (hc a (mem_insert_self _ _))
    apply ih
    · intro j hj
      apply B.cert_same (hc j (mem_insert_of_mem hj))
      intro i hi
      have hja : j ≠ a := fun he => ha (he ▸ hj)
      have sep : Disjoint (S j) (S a) :=
        hd (mem_insert_of_mem hj) (mem_insert_self _ _) hja
      exact B.mask_rest (disjoint_left.mp sep hi)
    · intro i hi j hj hij
      exact hd (mem_insert_of_mem hi) (mem_insert_of_mem hj) hij
    · apply hf.trans
      apply card_le_card
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
      have hn : i ∉ S a := fun h => h₂ (mem_biUnion.mpr ⟨a,mem_insert_self _ _,h⟩)
      refine mem_sdiff.mpr ⟨B.full_after (mem_sdiff.mpr ⟨h₁,hn⟩),?_⟩
      intro h
      obtain ⟨j,hj,hij⟩ := mem_biUnion.mp h
      exact h₂ (mem_biUnion.mpr ⟨j,mem_insert_of_mem hj,hij⟩)

/-- In a complement with exactly p(q+1) active labels, assigning
disjoint full partners to every tie suffices for a p-packing. -/
lemma pack_ties {X : Finset V} {T : Finset ι} {P : ι → Finset ι}
    (ha : (B.active X).card = p * (q+1))
    (ht : ∀ i, i ∈ T ↔ (B.mask X i).card = k)
    (hc : ∀ i ∈ T, (P i).card = q)
    (hs : ∀ i ∈ T, P i ⊆ B.pool i (B.mask X i) ∩ B.full X)
    (hd : (T : Set ι).PairwiseDisjoint P) :
    Pack B.old X p := by
  let S := fun i => insert i (P i)
  have hcert : ∀ i ∈ T, B.Cert X (S i) :=
    fun i hi => B.tie_cert ((ht i).mp hi) (hc i hi) (hs i hi)
  have hneq : ∀ i ∈ T, ∀ j ∈ T, i ∉ P j := by
    intro i hi j hj hmem
    have htie := (ht i).mp hi
    have hfull := B.mem_full.mp (mem_inter.mp (hs j hj hmem)).2
    omega
  have hsep : (T : Set ι).PairwiseDisjoint S := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro a hai haj
    rcases mem_insert.mp hai with rfl | h
    · rcases mem_insert.mp haj with h' | h'
      · exact hij h'
      · exact hneq _ hi _ hj h'
    · rcases mem_insert.mp haj with rfl | h'
      · exact hneq _ hj _ hi h
      · exact disjoint_left.mp (hd hi hj hij) h h'
  have sub : T.biUnion S ⊆ B.active X := by
    intro a h
    obtain ⟨i,hi,hai⟩ := mem_biUnion.mp h
    exact (hcert i hi).used hai
  have hcnt : (T.biUnion S).card = T.card * (q+1) := by
    rw [card_biUnion hsep]
    calc
      _ = ∑ _i ∈ T, (q+1) := sum_congr rfl fun i hi => (hcert i hi).count
      _ = _ := by simp
  have htp : T.card ≤ p := by
    have := card_le_card sub
    rw [hcnt,ha] at this
    exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos q)
  have hf : B.active X \ T.biUnion S ⊆ B.full X \ T.biUnion S := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨B.mem_full.mpr ?_,h₂⟩
    have hm := B.mem_active.mp h₁
    by_contra hlt
    have hit : i ∈ T := (ht i).mpr (by omega)
    exact h₂ (mem_biUnion.mpr ⟨i,hit,mem_insert_self _ _⟩)
  have hh := card_le_card hf
  rw [card_sdiff_of_subset sub,ha,hcnt,← Nat.sub_mul] at hh
  have hp := B.pack_certificates hcert hsep hh
  rwa [Nat.sub_add_cancel htp] at hp

/-! The deterministic part of the spoiler estimate. The set T consists
of the tied labels in the region X in which we want to pack. -/

def demand (X : Finset V) (i : ι) := B.pool i (B.mask X i)

def loss (X : Finset V) (i j : ι) :=
  B.demand X i ∩ insert j (B.demand X j)

def spoilers (X : Finset V) (T : Finset ι) (i : ι) :=
  (T.erase i).filter fun j => 0 < (B.loss X i j).card

def blocked (X : Finset V) (T : Finset ι) (i : ι) :=
  (B.demand X i \ B.active X) ∪ (B.spoilers X T i).biUnion (B.loss X i)

def available (X : Finset V) (T : Finset ι) (i : ι) :=
  B.demand X i \ B.blocked X T i

lemma available_avoids {X : Finset V} {T : Finset ι} {i j a : ι}
    (ha : a ∈ B.available X T i) (hj : j ∈ T) (hne : j ≠ i) :
    a ∉ insert j (B.demand X j) := by
  intro h
  obtain ⟨hd,hb⟩ := mem_sdiff.mp ha
  have hl : a ∈ B.loss X i j := mem_inter.mpr ⟨hd,h⟩
  have hsp : j ∈ B.spoilers X T i :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hj⟩,card_pos.mpr ⟨a,hl⟩⟩
  exact hb (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j,hsp,hl⟩)))

lemma available_full {X : Finset V} {T : Finset ι} {i : ι}
    (ht : ∀ j, j ∈ T ↔ (B.mask X j).card = k) :
    B.available X T i ⊆ B.pool i (B.mask X i) ∩ B.full X := by
  intro j hj
  obtain ⟨hd,hb⟩ := mem_sdiff.mp hj
  have ha : j ∈ B.active X := by
    by_contra h
    exact hb (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hd,h⟩)))
  refine mem_inter.mpr ⟨hd,B.mem_full.mpr ?_⟩
  have hl := B.mem_active.mp ha
  by_contra h
  have hjt : j ∈ T := (ht j).mpr (by omega)
  have hne : j ≠ i := by
    intro he
    subst j
    exact B.oriented i i (B.mask X i) (B.mask X i) hd hd
  exact B.available_avoids hj hjt hne (mem_insert_self _ _)

lemma available_count {X : Finset V} {T : Finset ι} {i : ι} {r : ℕ}
    (hl : ∀ j ∈ B.spoilers X T i, (B.loss X i j).card ≤ r)
    (hc : (B.demand X i \ B.active X).card + (B.spoilers X T i).card * r < q) :
    q ≤ (B.available X T i).card := by
  have h₁ := card_biUnion_le_card_mul (B.spoilers X T i) (B.loss X i) r hl
  have h₂ : (B.blocked X T i).card < q := by
    unfold blocked
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add_left h₁ _)) hc
  have h₃ : (B.demand X i).card + 1 = 2*q := B.capacity i (B.mask X i)
  have h₄ : (B.demand X i).card ≤
      (B.available X T i).card + (B.blocked X T i).card := card_le_card_sdiff_add_card
  omega

/-- The number of spoilers at each tie can be bounded separately.
The assignments can then be chosen independently. -/
theorem pack_sparse {X : Finset V} {T : Finset ι} {r : ℕ}
    (ha : (B.active X).card = p * (q+1))
    (ht : ∀ i, i ∈ T ↔ (B.mask X i).card = k)
    (hl : ∀ i ∈ T, ∀ j ∈ B.spoilers X T i, (B.loss X i j).card ≤ r)
    (hc : ∀ i ∈ T, (B.demand X i \ B.active X).card + (B.spoilers X T i).card * r < q) :
    Pack B.old X p := by
  classical
  have hex : ∀ i : ι, ∃ P : Finset ι, i ∈ T → P ⊆ B.available X T i ∧ P.card = q := by
    intro i
    by_cases hi : i ∈ T
    · obtain ⟨P,hP,hcP⟩ := exists_subset_card_eq (B.available_count (hl i hi) (hc i hi))
      exact ⟨P,fun _ => ⟨hP,hcP⟩⟩
    · exact ⟨∅,fun h => (hi h).elim⟩
  choose P hP using hex
  refine B.pack_ties (P := P) ha ht (fun i hi => (hP i hi).2)
    (fun i hi => (hP i hi).1.trans (B.available_full ht)) ?_
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro a hai haj
  have h₁ := (hP i hi).1 hai
  have h₂ : a ∈ B.demand X j := (mem_sdiff.mp ((hP j hj).1 haj)).1
  exact B.available_avoids h₁ hj hij.symm (mem_insert_of_mem h₂)

lemma complement_sum (X : Finset V) (i : ι) :
    (B.mask (univ \ X) i).card + (B.mask X i).card = 2 * k := by
  have he : B.mask (univ \ X) i = B.part i \ B.mask X i := by
    ext x
    simp only [mask,mem_inter,mem_sdiff,mem_univ,true_and]
    tauto
  rw [he,card_sdiff_add_card_eq_card (show B.mask X i ⊆ B.part i from inter_subset_right),
    B.width]

lemma complement_full (X : Finset V) :
    B.full (univ \ X) = univ \ B.active X := by
  ext i
  rw [B.mem_full,mem_sdiff,B.mem_active]
  have := B.complement_sum X i
  simp only [mem_univ,true_and]
  omega

lemma complement_count (X : Finset V) :
    (B.full (univ \ X)).card + (B.active X).card = Fintype.card ι := by
  rw [B.complement_full,card_sdiff_add_card_eq_card (subset_univ _),card_univ]

/-- A tie with an active nonpartner still has q available partners
in the complement. -/
lemma exposed {X : Finset V} {i j : ι} (hc : (B.active X).card = q+1)
    (ht : (B.mask X i).card = k) (hj : j ∈ (B.active X).erase i)
    (hout : j ∉ B.pool i (B.mask X i)) :
    q ≤ (B.pool i (B.mask (univ \ X) i) ∩ B.full (univ \ X)).card := by
  let D := B.pool i (B.mask X i)
  have hi : i ∈ B.active X := B.mem_active.mpr ht.ge
  have hn : i ∉ D := fun h => B.oriented i i _ _ h h
  have hlt : B.active X ∩ D ⊂ (B.active X).erase i := by
    constructor
    · intro a ha
      obtain ⟨ha,hD⟩ := mem_inter.mp ha
      exact mem_erase.mpr ⟨fun h => hn (h ▸ hD),ha⟩
    · exact fun h => hout (mem_inter.mp (h hj)).2
  have h₁ := card_lt_card hlt
  have h₂ := card_erase_add_one hi
  have h₃ : D.card + 1 = 2 * q := B.capacity _ _
  have hs : D \ B.active X ⊆ D ∩ B.full (univ \ X) := by
    rw [B.complement_full]
    intro a ha
    obtain ⟨hD,ha⟩ := mem_sdiff.mp ha
    exact mem_inter.mpr ⟨hD,mem_sdiff.mpr ⟨mem_univ _,ha⟩⟩
  have htc : (B.mask (univ \ X) i).card = k := by
    have := B.complement_sum X i
    omega
  have he : B.pool i (B.mask (univ \ X) i) = D :=
    B.opposite i _ _ inter_subset_right inter_subset_right htc ht
      (B.mask_disjoint disjoint_sdiff_self_left i)
  rw [he]
  refine le_trans ?_ (card_le_card hs)
  rw [card_sdiff]
  omega

/-- A set whose complement lacks the old packing uses at least q+1
active labels. At equality those labels themselves certify an old edge. -/
lemma support_of_gap {X : Finset V} (hm : Fintype.card ι = p * (q+1) + q)
    (hg : ¬ Pack B.old (univ \ X) p) :
    q+1 ≤ (B.active X).card ∧
      ((B.active X).card = q+1 → B.Cert X (B.active X)) := by
  have hcnt := B.complement_count X
  constructor
  · by_contra h
    exact hg (B.pack_full (by omega))
  intro hc
  have forced : ∀ i, (B.mask X i).card = k →
      (B.active X).erase i ⊆ B.pool i (B.mask X i) := by
    intro i ht j hj
    by_contra hmiss
    have hpool := B.exposed hc ht hj hmiss
    have htc : (B.mask (univ \ X) i).card = k := by
      have := B.complement_sum X i
      omega
    cases p with
    | zero => exact hg pack_zero
    | succ p =>
      rw [Nat.succ_mul] at hm
      exact hg (B.pack_one_tie htc (by omega) hpool)
  refine ⟨hc,Subset.refl _,?_⟩
  intro i hi ht j hj
  have hji := forced i ht hj
  refine mem_inter.mpr ⟨hji,B.mem_full.mpr ?_⟩
  obtain ⟨hne,hja⟩ := mem_erase.mp hj
  have hl := B.mem_active.mp hja
  by_contra h
  have hjt : (B.mask X j).card = k := by omega
  exact B.oriented i j _ _ hji (forced j hjt (mem_erase.mpr ⟨hne.symm,hi⟩))

/-- The minimum support rule holds in every rank-preserving extension,
including a saturated extension supplied by Retain.Budget.close. -/
theorem support {H : Finset (Finset V)} {X : Finset V}
    (hm : Fintype.card ι = p * (q+1) + q) (hs : B.old ⊆ H)
    (hn : ∀ e ∈ H, e.Nonempty) (hr : ¬ Pack H univ (p+1))
    (hx : Pack H X 1) :
    q+1 ≤ (B.active X).card ∧
      ((B.active X).card = q+1 → B.Cert X (B.active X)) := by
  apply B.support_of_gap hm
  intro h
  have hp : Pack H (univ \ X) p := change_edges h (fun _ ha _ => hs ha)
  exact hr (grow (join_pack hn hp hx disjoint_sdiff_self_left) (subset_univ _))

theorem at_threshold {H : Finset (Finset V)} {X : Finset V}
    (hm : Fintype.card ι = p * (q+1) + q) (hs : B.old ⊆ H)
    (hn : ∀ e ∈ H, e.Nonempty) (hr : ¬ Pack H univ (p+1))
    (hc : (B.active X).card = q+1) : Pack H X 1 ↔ X ∈ B.old := by
  constructor
  · exact fun hx => B.mem_old.mpr ⟨_,(B.support hm hs hn hr hx).2 hc⟩
  · exact fun hx => extend (hs hx) (hn X (hs hx)) (Subset.refl X) pack_zero

theorem physical_minimum {H : Finset (Finset V)} {X : Finset V}
    (hm : Fintype.card ι = p * (q+1) + q) (hs : B.old ⊆ H)
    (hn : ∀ e ∈ H, e.Nonempty) (hr : ¬ Pack H univ (p+1))
    (hx : Pack H X 1) : (q+1)*k ≤ X.card := by
  have hsep : (B.active X : Set ι).PairwiseDisjoint (B.mask X) := by
    intro i _ j _ hij
    exact Disjoint.mono inter_subset_right inter_subset_right (B.apart i j hij)
  have hsub : (B.active X).biUnion (B.mask X) ⊆ X := by
    intro a ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    exact (mem_inter.mp hi).1
  calc
    _ ≤ (B.active X).card * k := Nat.mul_le_mul_right k (B.support hm hs hn hr hx).1
    _ = ∑ _i ∈ B.active X, k := by simp
    _ ≤ ∑ i ∈ B.active X, (B.mask X i).card :=
      sum_le_sum (fun _ hi => B.mem_active.mp hi)
    _ = ((B.active X).biUnion (B.mask X)).card := (card_biUnion hsep).symm
    _ ≤ _ := card_le_card hsub

/-- If a third disjoint set is active, the first two sets together
occupy at most half of this block. -/
lemma spare {X Y Z : Finset V} {i : ι}
    (hxy : Disjoint X Y) (hxz : Disjoint X Z) (hyz : Disjoint Y Z)
    (hi : i ∈ B.active Z) :
    (B.mask X i).card + (B.mask Y i).card ≤ k := by
  have hu : B.mask (X ∪ Y) i = B.mask X i ∪ B.mask Y i := by
    ext a
    simp only [mask,mem_union,mem_inter]
    tauto
  have hc := B.mask_bound (disjoint_union_left.mpr ⟨hxz,hyz⟩) i
  rw [hu,card_union_of_disjoint (B.mask_disjoint hxy i)] at hc
  have := B.mem_active.mp hi
  omega

lemma mask_insert_at {v : V} {z : ι} (hv : v ∈ B.part z) (X : Finset V) :
    B.mask (insert v X) z = insert v (B.mask X z) := by
  ext a
  simp only [mask,mem_inter,mem_insert]
  by_cases h : a = v
  · subst a
    simp [hv]
  · simp [h]

lemma mask_insert_off {v : V} {z i : ι} (hv : v ∈ B.part z)
    (hi : i ≠ z) (X : Finset V) : B.mask (insert v X) i = B.mask X i := by
  have hn : v ∉ B.part i := disjoint_left.mp (B.apart z i hi.symm) hv
  ext a
  simp only [mask,mem_inter,mem_insert]
  by_cases h : a = v
  · subst a
    simp [hn]
  · simp [h]

/-- Realize a large trace from the complement assignment of all tied blocks. -/
theorem sparse_trace {H : Finset (Finset V)} {Y : Finset V}
    {v : V} {z : ι} {T : Finset ι} {r : ℕ}
    (hm : Fintype.card ι = p * (q+1) + q) (hs : B.old ⊆ H)
    (hn : ∀ e ∈ H, e.Nonempty) (hr : ¬ Pack H univ (p+1))
    (hv : v ∈ B.part z) (hnv : v ∉ Y)
    (hg : (B.mask Y z).card = k) (hf : (B.full Y).card = q)
    (ht : ∀ i, i ∈ T ↔ (B.mask (univ \ Y) i).card = k)
    (hl : ∀ i ∈ T, ∀ j ∈ B.spoilers (univ \ Y) T i, (B.loss (univ \ Y) i j).card ≤ r)
    (hc : ∀ i ∈ T, (B.demand (univ \ Y) i \ B.active (univ \ Y)).card +
      (B.spoilers (univ \ Y) T i).card * r < q) :
    ¬ Pack H Y 1 ∧ Pack H (insert v Y) 1 := by
  have ha : (B.active (univ \ Y)).card = p * (q+1) := by
    have h := B.complement_count (univ \ Y)
    rw [Finset.sdiff_sdiff_eq_self (subset_univ Y),hf,hm] at h
    omega
  have hp := B.pack_sparse ha ht hl hc
  constructor
  · intro h
    have h' : Pack H (univ \ Y) p := change_edges hp (fun _ ha _ => hs ha)
    exact hr (grow (join_pack hn h' h disjoint_sdiff_self_left) (subset_univ _))
  · have hz : z ∉ B.full Y := fun h => (Nat.ne_of_lt (B.mem_full.mp h)) hg.symm
    have hcount : (insert z (B.full Y)).card = q+1 := by
      rw [card_insert_of_notMem hz,hf]
    have hfull : insert z (B.full Y) ⊆ B.full (insert v Y) := by
      intro i hi
      apply B.mem_full.mpr
      rcases mem_insert.mp hi with h | h
      · subst i
        have hv' : v ∉ B.mask Y z := fun h => hnv (mem_inter.mp h).1
        rw [B.mask_insert_at hv,card_insert_of_notMem hv',hg]
        omega
      · have hiz : i ≠ z := fun he => hz (he ▸ h)
        rw [B.mask_insert_off hv hiz Y]
        exact B.mem_full.mp h
    have he : insert v Y ∈ H := hs (B.mem_old.mpr ⟨_,B.full_cert hfull hcount⟩)
    exact extend he (hn _ he) (Subset.refl _) pack_zero

/-- When fewer than k physical items remain locally, activity after
inserting the pivot forces the whole remaining guard to be spent. -/
lemma takes_guard {v : V} {z : ι} {R X : Finset V} (hv : v ∈ B.part z)
    (hn : v ∉ R) (hg : (B.mask R z).card + 1 = k)
    (hx : X ⊆ R) (hz : z ∈ B.active (insert v X)) :
    B.mask X z = B.mask R z := by
  have hs : B.mask X z ⊆ B.mask R z := inter_subset_inter hx (Subset.refl _)
  have hn' : v ∉ B.mask X z := fun h => hn (hx (mem_inter.mp h).1)
  have hc := B.mem_active.mp hz
  rw [B.mask_insert_at hv,card_insert_of_notMem hn'] at hc
  exact eq_of_subset_of_card_le hs (by omega)

lemma charge_disjoint {v : V} {z : ι} {R Y X T : Finset V} (hk : 2 ≤ k)
    (hv : v ∈ B.part z) (hn : v ∉ R) (hg : (B.mask R z).card + 1 = k)
    (hry : Disjoint R Y) (hy : ∀ i, i ≠ z → (B.mask Y i).Nonempty)
    (hx : X ⊆ R) (ht : T ⊆ R) (hd : Disjoint X T) :
    Disjoint (B.active (insert v X)) (B.active (insert v T)) := by
  apply disjoint_left.mpr
  intro i h₁ h₂
  by_cases hi : i = z
  · subst i
    have hs := B.mask_disjoint hd z
    rw [B.takes_guard hv hn hg hx h₁,B.takes_guard hv hn hg ht h₂] at hs
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (B.mask R z).card by omega)
    exact disjoint_left.mp hs ha ha
  · rw [B.mem_active,B.mask_insert_off hv hi X] at h₁
    rw [B.mem_active,B.mask_insert_off hv hi T] at h₂
    have hc := B.spare (Disjoint.mono_left hx hry) hd
      (Disjoint.mono_left ht hry).symm (B.mem_active.mpr h₂)
    have hp := card_pos.mpr (hy i hi)
    omega

lemma charge_avoids {v : V} {z : ι} {Y X : Finset V}
    (hv : v ∈ B.part z) (hz : z ∉ B.full Y) (hd : Disjoint X Y) :
    B.active (insert v X) ⊆ univ \ B.full Y := by
  intro i hi
  refine mem_sdiff.mpr ⟨mem_univ _,fun hf => ?_⟩
  have hiz : i ≠ z := fun h => hz (h ▸ hf)
  rw [B.mem_active,B.mask_insert_off hv hiz X] at hi
  have h := B.mem_full.mp hf
  have := B.mask_bound hd i
  omega

/-- Disjoint charges of size at least q+1 exhaust an exact capacity. -/
lemma exact_charges {α : Type} [DecidableEq α] {M : Finset α}
    {S : α → Finset ι} {L : Finset ι} (hm : p ≤ M.card)
    (hc : L.card = p * (q+1)) (hd : (M : Set α).PairwiseDisjoint S)
    (hs : ∀ x ∈ M, S x ⊆ L) (hl : ∀ x ∈ M, q+1 ≤ (S x).card) :
    M.biUnion S = L ∧ ∀ x ∈ M, (S x).card = q+1 := by
  have hsub : M.biUnion S ⊆ L := by
    intro i hi
    obtain ⟨x,hx,hix⟩ := mem_biUnion.mp hi
    exact hs x hx hix
  have h₁ : L.card ≤ ∑ _x ∈ M, (q+1) := by
    rw [hc]
    simpa using Nat.mul_le_mul_right (q+1) hm
  have h₂ : (∑ _x ∈ M, (q+1)) ≤ ∑ x ∈ M, (S x).card := sum_le_sum hl
  have h₃ : (∑ x ∈ M, (S x).card) ≤ L.card := by
    rw [← card_biUnion hd]
    exact card_le_card hsub
  have eq := le_antisymm h₂ (h₃.trans h₁)
  refine ⟨eq_of_subset_of_card_le hsub ?_,?_⟩
  · rw [card_biUnion hd]
    exact h₁.trans h₂
  · exact fun x hx => ((sum_eq_sum_iff_of_le hl).mp eq x hx).symm

/-- The entire guard, q full partners drawn from its pool, and a bound
on the physical items spent at every other exterior position. -/
def Witness (v : V) (z : ι) (R Y X : Finset V) : Prop :=
  X ⊆ R ∧ B.mask X z = B.mask R z ∧
    ∃ P : Finset ι, P.card = q ∧
      P ⊆ B.pool z (insert v (B.mask R z)) ∩ B.full X ∧
      Disjoint P (B.full Y) ∧
      ∀ i, i ≠ z → i ∉ B.full Y → i ∉ P →
        (B.mask X i).card + (B.mask Y i).card ≤ k

/-- Every packing after deletion which accounts for an omitted large
trace contains a promotion with precisely the guard and partner behavior
required by the two-guard obstruction. No closure property of U is used. -/
theorem promoted_witness {H U : Finset (Finset V)} {R Y : Finset V} {v : V} {z : ι}
    (hm : Fintype.card ι = p * (q+1) + q) (hs : B.old ⊆ H)
    (hn : ∀ e ∈ H, e.Nonempty) (hr : ¬ Pack H univ (p+1))
    (hu : ∀ X ∈ U, Pack H (insert v X) 1)
    (hk : 2 ≤ k) (hv : v ∈ B.part z) (hnv : v ∉ R)
    (hg : (B.mask R z).card + 1 = k) (hry : Disjoint R Y)
    (hy : ∀ i, i ≠ z → (B.mask Y i).Nonempty)
    (hf : (B.full Y).card = q) (hz : z ∉ B.full Y)
    (hp : Pack (H ∪ U) R p) :
    ∃ X ∈ U, B.Witness v z R Y X := by
  obtain ⟨M,hc,he,hd⟩ := pack_iff.mp hp
  let S := fun X => B.active (insert v X)
  have pos : ∀ X ∈ M, Pack H (insert v X) 1 := by
    intro X hX
    rcases mem_union.mp (he X hX).1 with h | h
    · exact extend h (hn X h) (subset_insert _ _) pack_zero
    · exact hu X h
  have hmin : ∀ X ∈ M, q+1 ≤ (S X).card :=
    fun X hX => (B.support hm hs hn hr (pos X hX)).1
  have hsep : (M : Set (Finset V)).PairwiseDisjoint S := by
    intro X hX T hT hne
    exact B.charge_disjoint hk hv hnv hg hry hy
      (he X hX).2 (he T hT).2 (hd X hX T hT hne)
  have hsub : ∀ X ∈ M, S X ⊆ univ \ B.full Y :=
    fun X hX => B.charge_avoids hv hz (Disjoint.mono_left (he X hX).2 hry)
  have hcap : (univ \ B.full Y).card = p * (q+1) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hf,hm]
    omega
  obtain ⟨cover,each⟩ := exact_charges hc hcap hsep hsub hmin
  have hz' : z ∈ M.biUnion S := by
    rw [cover]
    exact mem_sdiff.mpr ⟨mem_univ _,hz⟩
  obtain ⟨X,hX,hzx⟩ := mem_biUnion.mp hz'
  have hx := (he X hX).2
  have hguard := B.takes_guard hv hnv hg hx hzx
  have hcert := (B.support hm hs hn hr (pos X hX)).2 (each X hX)
  have hsize : ((S X).erase z).card = q := by
    have := card_erase_add_one hzx
    rw [each X hX] at this
    omega
  have hnew : X ∉ H := by
    intro ho
    have hpositive : Pack H X 1 := extend ho (hn X ho) (Subset.refl X) pack_zero
    have hbound := (B.support hm hs hn hr hpositive).1
    have hsmall : B.active X ⊆ (S X).erase z := by
      intro i hi
      have h₁ := B.mem_active.mp hi
      have hiz : i ≠ z := by
        intro h
        subst i
        rw [hguard] at h₁
        omega
      refine mem_erase.mpr ⟨hiz,B.mem_active.mpr ?_⟩
      rw [B.mask_insert_off hv hiz X]
      exact h₁
    have hle := card_le_card hsmall
    omega
  have hmask : B.mask (insert v X) z = insert v (B.mask R z) := by
    rw [B.mask_insert_at hv,hguard]
  have htie : (B.mask (insert v X) z).card = k := by
    have hnv' : v ∉ B.mask R z := fun h => hnv (mem_inter.mp h).1
    rw [hmask,card_insert_of_notMem hnv',hg]
  have hall := hcert.rule z hzx htie
  rw [hmask] at hall
  refine ⟨X,(mem_union.mp (he X hX).1).resolve_left hnew,hx,hguard,
    (S X).erase z,hsize,?_,?_,?_⟩
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_inter.mp (hall hi)
    rw [B.mem_full,B.mask_insert_off hv (mem_erase.mp hi).1 X] at hb
    exact mem_inter.mpr ⟨ha,B.mem_full.mpr hb⟩
  · exact Disjoint.mono_left (erase_subset _ _) (subset_sdiff.mp (hsub X hX)).2
  · intro i hiz hnf hnp
    have hcov : i ∈ M.biUnion S := by
      rw [cover]
      exact mem_sdiff.mpr ⟨mem_univ _,hnf⟩
    obtain ⟨T,hT,hiT⟩ := mem_biUnion.mp hcov
    have hne : X ≠ T := by
      intro h
      subst T
      exact hnp (mem_erase.mpr ⟨hiz,hiT⟩)
    have hTi : i ∈ B.active T := by
      have hact := B.mem_active.mp hiT
      rw [B.mask_insert_off hv hiz T] at hact
      exact B.mem_active.mpr hact
    exact B.spare (Disjoint.mono_left hx hry) (hd X hX T hT hne)
      (Disjoint.mono_left (he T hT).2 hry).symm hTi

/-- The physical trace family from the pivot rule. -/
def traces (H : Finset (Finset V)) (v : V) :=
  ((univ : Finset V).erase v).powerset.filter
    fun X => ¬ Pack H X 1 ∧ Pack H (insert v X) 1

end Scheme
end Retain.Pool

open Finset Retain Retain.Pool Retain.Pool.Scheme in
theorem matching_retention_pool_witness {V ι : Type} [DecidableEq V] [DecidableEq ι]
    [Fintype ι] [Fintype V] {k q p : ℕ} (B : Scheme V ι k q)
    {H U : Finset (Finset V)} {Y : Finset V} {v : V} {z : ι}
    (hm : Fintype.card ι = p * (q+1) + q) (hs : B.old ⊆ H)
    (hn : ∀ e ∈ H, e.Nonempty) (hr : ¬ Pack H univ (p+1))
    (hu : U ⊆ traces H v)
    (hcover : ∀ C ∈ traces H v, C ∉ U → Pack (H ∪ U) (univ.erase v \ C) p)
    (hk : 2 ≤ k) (hv : v ∈ B.part z) (hg : (B.mask Y z).card = k)
    (hy : ∀ i, i ≠ z → (B.mask Y i).Nonempty) (hf : (B.full Y).card = q)
    (ht : Y ∈ traces H v) (hout : Y ∉ U) :
    ∃ X ∈ U, B.Witness v z (univ.erase v \ Y) Y X := by
  have hsub := mem_powerset.mp (mem_filter.mp ht).1
  have hvy : v ∉ Y := fun h => (mem_erase.mp (hsub h)).1 rfl
  have hv' : v ∉ B.mask Y z := fun h => hvy (mem_inter.mp h).1
  have he : (univ : Finset V).erase v \ Y = univ \ insert v Y := by
    ext a
    simp only [mem_sdiff,mem_erase,mem_univ,mem_insert]
    tauto
  have hlocal : (B.mask (univ.erase v \ Y) z).card + 1 = k := by
    rw [he]
    have h := B.complement_sum (insert v Y) z
    rw [B.mask_insert_at hv,card_insert_of_notMem hv',hg] at h
    omega
  have hz : z ∉ B.full Y := fun h => (Nat.ne_of_lt (B.mem_full.mp h)) hg.symm
  exact B.promoted_witness hm hs hn hr (fun _ h => (mem_filter.mp (hu h)).2.2)
    hk hv (by simp) hlocal disjoint_sdiff_self_left hy hf hz (hcover Y ht hout)
