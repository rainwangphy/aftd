import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitSystemLogarithmicBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.M

/-!
# two_weakly_compatible_split_deletion_exceptions_bound

Topic: combinatorics   Node: e7216c0f467d

Provenance: helper lemma. Structural lemma for OP-2807. The bounded ball argument is related to arXiv:2612.01710, Section 3. The deletion grids and their obstruction are new in this route.

There is an absolute constant L such that for every positive n and compatible family S of subsets of Fin n, at most L times (n squared plus the size of X) members have size at most n/2, provided the following holds outside the exception family X. Every member of size at least 500 and at most n/2 outside X admits at least two distinct single-element deletions in S. For any two such deletions, if the first child lies outside X then deleting the other element there also stays in S.
-/

namespace OP2807.Exact
open Finset OP2807.Bridge OP2807.Log
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 512
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {S T W : Finset (Finset (Fin n))} {A B C D P Q U V Z : Finset (Fin n)}
  {a b c d p q r s t u v x y z : Fin n} {k m : ℕ}

def SmallCommon (A B C D : Finset (Fin n)) := ((A ∩ B) ∩ (C ∩ D)).card ≤ 1

lemma deny (h : split_sides_two_weakly_compatible S)
    (hA : Side S A) (hB : Side S B) (hC : Side S C) (hD : Side S D)
    (aa : a ∈ A) (ab : a ∉ B) (ac : a ∉ C) (ad : a ∉ D)
    (ba : b ∉ A) (bb : b ∈ B) (bc : b ∉ C) (bd : b ∉ D)
    (ca : c ∉ A) (cb : c ∉ B) (cc : c ∈ C) (cd : c ∉ D)
    (da : d ∉ A) (db : d ∉ B) (dc : d ∉ C) (dd : d ∈ D) : SmallCommon A B C D := by
  unfold SmallCommon
  by_contra! e
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp e
  simp only [mem_inter] at hp hq
  exact four h ne hA hB hC hD hp.1.1 hp.1.2 hp.2.1 hp.2.2
    hq.1.1 hq.1.2 hq.2.1 hq.2.2 aa ab ac ad ba bb bc bd ca cb cc cd da db dc dd

lemma SmallCommon.le (h : SmallCommon A B C D) (s : Z ⊆ A ∩ B ∩ (C ∩ D)) : Z.card ≤ 1 :=
  (card_le_card s).trans h

lemma four_of_large {α : Type*} [DecidableEq α] {L : Finset α} (h : 3 < L.card) :
    ∃ i ∈ L, ∃ j ∈ L, ∃ k ∈ L, ∃ l ∈ L, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  obtain ⟨R,sub,eqR⟩ := exists_subset_card_eq (show 4 ≤ L.card from h)
  obtain ⟨i,j,k,l,a,b,c,d,e,f,rfl⟩ := card_eq_four.mp eqR
  exact ⟨i,sub (by simp),j,sub (by simp),k,sub (by simp),l,sub (by simp),a,b,c,d,e,f⟩

lemma few {α : Type*} [DecidableEq α] {L : Finset α} {F : α → Finset (Fin n)}
    (h : split_sides_two_weakly_compatible S) (pq : p ≠ q)
    (rows : ∀ i ∈ L, Side S (F i) ∧ p ∈ F i ∧ q ∈ F i)
    (priv : ∀ i ∈ L, ∃ x ∈ F i, ∀ j ∈ L, i ≠ j → x ∉ F j) : L.card ≤ 3 := by
  by_contra! bad
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,ik,il,jk,jl,kl⟩ := four_of_large bad
  obtain ⟨a,ai,ax⟩ := priv i hi
  obtain ⟨b,bj,bx⟩ := priv j hj
  obtain ⟨c,ck,cx⟩ := priv k hk
  obtain ⟨d,dl,dx⟩ := priv l hl
  obtain ⟨si,pi,qi⟩ := rows i hi
  obtain ⟨sj,pj,qj⟩ := rows j hj
  obtain ⟨sk,pk,qk⟩ := rows k hk
  obtain ⟨sl,pl,ql⟩ := rows l hl
  exact four h pq si sj sk sl pi pj pk pl qi qj qk ql
    ai (ax _ hj ij) (ax _ hk ik) (ax _ hl il)
    (bx _ hi ij.symm) bj (bx _ hk jk) (bx _ hl jl)
    (cx _ hi ik.symm) (cx _ hj jk.symm) ck (cx _ hl kl)
    (dx _ hi il.symm) (dx _ hj jl.symm) (dx _ hk kl.symm) dl

lemma span (h : split_sides_two_weakly_compatible S)
    (rows : ∀ C ∈ T, Side S C ∧ (C \ B).card ≤ k)
    (big : ∀ A ∈ T, ∀ C ∈ T, ∀ D ∈ T, ∀ Z ∈ T, ¬ SmallCommon A C D Z) :
    (T.biUnion fun C => C \ B).card ≤ 3*k := by
  classical
  let f := fun C : Finset (Fin n) => C \ B
  let L := T.powerset.filter fun J => J.biUnion f = T.biUnion f
  obtain ⟨J,hj,mi⟩ := exists_min_image L Finset.card
    (show L.Nonempty from ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),rfl⟩⟩)
  obtain ⟨sub,eq⟩ := mem_filter.mp hj
  have sj := mem_powerset.mp sub
  have pr : ∀ C ∈ J, ∃ a ∈ C, ∀ D ∈ J, C ≠ D → a ∉ D := by
    intro C hc
    have hn : ¬ J.biUnion f ⊆ (J.erase C).biUnion f := by
      intro u
      have hm := mi (J.erase C) (mem_filter.mpr ⟨mem_powerset.mpr
        ((erase_subset _ _).trans sj), (Subset.antisymm (biUnion_subset_biUnion_of_subset_left _ (erase_subset C J)) u).trans eq⟩)
      exact (Nat.not_lt.mpr hm) (card_erase_lt_of_mem hc)
    obtain ⟨a,ha,han⟩ := not_subset.mp hn
    obtain ⟨D,hd,hD⟩ := mem_biUnion.mp ha
    have dc : D = C := by
      by_contra ne
      exact han (mem_biUnion.mpr ⟨D,mem_erase.mpr ⟨ne,hd⟩,hD⟩)
    subst D
    obtain ⟨ac,ab⟩ := mem_sdiff.mp hD
    exact ⟨a,ac,fun E he ne ae => han (mem_biUnion.mpr
      ⟨E,mem_erase.mpr ⟨ne.symm,he⟩,mem_sdiff.mpr ⟨ae,ab⟩⟩)⟩
  have hj3 : J.card ≤ 3 := by
    by_contra! bad
    obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,ik,il,jk,jl,kl⟩ := four_of_large bad
    obtain ⟨a,ai,ax⟩ := pr i hi
    obtain ⟨b,bj,bx⟩ := pr j hj
    obtain ⟨c,ck,cx⟩ := pr k hk
    obtain ⟨d,dl,dx⟩ := pr l hl
    exact big _ (sj hi) _ (sj hj) _ (sj hk) _ (sj hl)
      (deny h (rows i (sj hi)).1 (rows j (sj hj)).1 (rows k (sj hk)).1 (rows l (sj hl)).1
        ai (ax _ hj ij) (ax _ hk ik) (ax _ hl il)
        (bx _ hi ij.symm) bj (bx _ hk jk) (bx _ hl jl)
        (cx _ hi ik.symm) (cx _ hj jk.symm) ck (cx _ hl kl)
        (dx _ hi il.symm) (dx _ hj jl.symm) (dx _ hk kl.symm) dl)
  change (T.biUnion f).card ≤ _
  rw [← eq]
  calc
    _ ≤ ∑ _ ∈ J, k := card_biUnion_le.trans (sum_le_sum fun C hc => (rows C (sj hc)).2)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right k hj3

lemma common_big (e : 4*k + 1 < B.card) (a : (B \ A).card ≤ k)
    (c : (B \ C).card ≤ k) (d : (B \ D).card ≤ k) (u : (B \ U).card ≤ k) :
    ¬ SmallCommon A C D U := by
  intro z
  have hs : B ⊆ (((B \ A) ∪ (B \ C)) ∪ ((B \ D) ∪ (B \ U))) ∪ (A ∩ C ∩ (D ∩ U)) := by
    intro x hx
    simp only [mem_union,mem_inter,mem_sdiff,hx]
    tauto
  have v := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))) z))
  omega

lemma ball (h : split_sides_two_weakly_compatible S) (hi : 4*k + 1 < B.card)
    (ho : 4*k + 1 < Bᶜ.card)
    (ht : ∀ C ∈ T, C ∈ S ∧ (C \ B).card ≤ k ∧ (B \ C).card ≤ k) :
    T.card ≤ 2^(6*k) := by
  let W := T.image (·ᶜ)
  have hw : ∀ C ∈ W, Side S C ∧ (C \ Bᶜ).card ≤ k ∧ (Bᶜ \ C).card ≤ k := by
    intro C hc
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
    obtain ⟨hs,x,y⟩ := ht A ha
    refine ⟨(Side.flip (Or.inl hs)),?_,?_⟩
    · rwa [sdiff_eq_inter_compl,compl_compl,inter_comm,← sdiff_eq_inter_compl]
    · rwa [sdiff_eq_inter_compl,compl_compl,inter_comm,← sdiff_eq_inter_compl]
  let Z := (T.biUnion fun C => C \ B) ∪ (W.biUnion fun C => C \ Bᶜ)
  have hz : Z.card ≤ 6*k := by
    have h₁ := span (B := B) (k := k) (T := T) h
      (fun C hc => ⟨Or.inl (ht C hc).1,(ht C hc).2.1⟩)
      (fun _ a _ b _ c _ d => common_big hi (ht _ a).2.2 (ht _ b).2.2 (ht _ c).2.2 (ht _ d).2.2)
    have h₂ := span (B := Bᶜ) (k := k) (T := W) h
      (fun C hc => ⟨(hw C hc).1,(hw C hc).2.1⟩)
      (fun _ a _ b _ c _ d => common_big ho (hw _ a).2.2 (hw _ b).2.2 (hw _ c).2.2 (hw _ d).2.2)
    exact ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂)).trans (by omega)
  have he : ∀ C ∈ T, ∀ a ∉ Z, a ∈ C ↔ a ∈ B := by
    intro C hc a ha
    constructor
    · intro ac
      by_contra ab
      exact ha (mem_union_left _ (mem_biUnion.mpr ⟨C,hc,mem_sdiff.mpr ⟨ac,ab⟩⟩))
    · intro ab
      by_contra ac
      exact ha (mem_union_right _ (mem_biUnion.mpr ⟨Cᶜ,mem_image_of_mem _ hc,
        mem_sdiff.mpr ⟨mem_compl.mpr ac,by simp [ab]⟩⟩))
  have bound : T.card ≤ Z.powerset.card := by
    apply card_le_card_of_injOn (fun C => C ∩ Z)
    · exact fun _ _ => mem_powerset.mpr inter_subset_right
    · intro C hc D hd u
      change C ∩ Z = D ∩ Z at u
      ext x
      by_cases hx : x ∈ Z
      · simpa [hx] using (show x ∈ C ∩ Z ↔ x ∈ D ∩ Z by rw [u])
      · exact (he C hc x hx).trans (he D hd x hx).symm
  rw [card_powerset] at bound
  exact bound.trans (Nat.pow_le_pow_right (by decide) hz)

section Colors
variable {α : Type*} [DecidableEq α]
def Cap (R : α → α → Prop) (T : Finset α) (m : ℕ) : Prop :=
  ∀ L ⊆ T, (∀ i ∈ L, ∀ j ∈ L, i ≠ j → R i j) → L.card ≤ m

lemma Cap.sub {R : α → α → Prop} {T L : Finset α} (h : Cap R T m) (e : L ⊆ T) :
    Cap R L m := fun _ a => h _ (a.trans e)

lemma Cap.shrink {R : α → α → Prop} {T : Finset α} {i : α} (h : Cap R T (m+1))
    (hi : i ∈ T) (L : Finset α) (sub : L ⊆ T) (ne : i ∉ L)
    (e : ∀ j ∈ L, R i j ∧ R j i) : Cap R L m := by
  intro M sm hm
  have z : i ∉ M := fun x => ne (sm x)
  have g := h (insert i M) (insert_subset hi (sm.trans sub)) (by
    intro a ha b hb ab
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · exact (ab rfl).elim
    · exact (e _ (sm hb')).1
    · exact (e _ (sm ha')).2
    · exact hm _ ha' _ hb' ab)
  rw [card_insert_of_notMem z] at g
  omega

lemma colors (R G B K : α → α → Prop) (c : ℕ) (T : Finset α)
    (a b d : ℕ) (z : ℕ) (hz : a+b+d ≤ z)
    (red : Cap R T a) (green : Cap G T b) (blue : Cap B T d)
    (black : ∀ i ∈ T, ∀ L ⊆ T, (∀ j ∈ L, K i j) → L.card ≤ c)
    (cover : ∀ i ∈ T, ∀ j ∈ T, (R i j ∧ R j i) ∨ (G i j ∧ G j i) ∨
        (B i j ∧ B j i) ∨ K i j) : T.card ≤ (c+1) * 4^z := by
  classical
  have pos : ∀ (F : α → α → Prop) (e : ℕ) (T : Finset α), T.Nonempty → Cap F T e → 0 < e := by
    rintro F e T ⟨i,hi⟩ h
    change 1 ≤ e
    simpa using h {i} (singleton_subset_iff.mpr hi) (by simp)
  induction z generalizing T a b d with
  | zero =>
    by_cases t : T.Nonempty
    · have := pos _ _ _ t red; omega
    · simp [not_nonempty_iff_eq_empty.mp t]
  | succ z ih =>
    by_cases t : T.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp t]
    obtain ⟨i,hi⟩ := t
    have lt : T.Nonempty := ⟨i,hi⟩
    obtain _|a := a
    · have := pos _ _ _ lt red; omega
    obtain _|b := b
    · have := pos _ _ _ lt green; omega
    obtain _|d := d
    · have := pos _ _ _ lt blue; omega
    let L := fun F : α → α → Prop => T.filter fun j => i ≠ j ∧ F i j ∧ F j i
    let N := T.filter (K i)
    have sub : ∀ F, L F ⊆ T := fun _ => filter_subset _ _
    have step : ∀ F, ∀ x y w : ℕ, x+y+w ≤ z → Cap R (L F) x → Cap G (L F) y →
        Cap B (L F) w → (L F).card ≤ (c+1)*4^z := by
      intro F x y w e u v t
      exact ih _ x y w e u v t (fun j hj W hw => black j (sub F hj) W (hw.trans (sub F)))
        (fun j hj l hl => cover _ (sub F hj) _ (sub F hl))
    have dec : ∀ F m, Cap F T (m+1) → Cap F (L F) m := by
      intro F m hf
      exact hf.shrink hi _ (sub F) (by simp [L]) (fun _ hx => (mem_filter.mp hx).2.2)
    have x := step R a (b+1) (d+1) (by omega) (dec _ _ red) (green.sub (sub _)) (blue.sub (sub _))
    have y := step G (a+1) b (d+1) (by omega) (red.sub (sub _)) (dec _ _ green) (blue.sub (sub _))
    have w := step B (a+1) (b+1) d (by omega) (red.sub (sub _)) (green.sub (sub _)) (dec _ _ blue)
    have e := black i hi N (filter_subset _ _) (fun _ hn => (mem_filter.mp hn).2)
    have ss : T ⊆ insert i ((L R ∪ L G) ∪ (L B ∪ N)) := by
      intro j hj
      by_cases eq : i = j
      · rw [eq]; simp
      simp only [L,N,mem_insert,mem_union,mem_filter,hj,eq,true_and,ne_eq,not_false_eq_true]
      have := cover i hi j hj
      tauto
    have q := (card_le_card ss).trans (card_insert_le _ _)
    have u := (card_union_le (L R ∪ L G) (L B ∪ N)).trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
    have v : c+1 ≤ (c+1) * 4^z := Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_succ,← mul_assoc]
    omega

end Colors

structure Turn (S : Finset (Finset (Fin n))) (C : Finset (Fin n)) (p q r s : Fin n) : Prop where
  base : C ∈ S
  hp : p ∈ C
  hq : q ∈ C
  ne : p ≠ q
  cp : C.erase p ∈ S
  cq : C.erase q ∈ S
  bot : (C.erase p).erase q ∈ S
  hr : r ∈ (C.erase p).erase q
  hs : s ∈ (C.erase p).erase q
  rs : r ≠ s
  cr : ((C.erase p).erase q).erase r ∈ S
  cs : ((C.erase p).erase q).erase s ∈ S
  pr : (C.erase p).erase r ∈ S
  qs : (C.erase q).erase s ∈ S

def Pos (S : Finset (Finset (Fin n))) (C : Finset (Fin n)) (p q : Fin n) : Prop :=
  500 ≤ C.card ∧ 2*C.card ≤ n ∧ ∃ r s, Turn S C p q r s

def Scarce (S : Finset (Finset (Fin n))) (C : Finset (Fin n)) (p q : Fin n) : Prop :=
  Pos S C p q ∧ ¬ ∃ D, Pos S D p q ∧ (C \ D).card ≤ 1 ∧ 82 < (D \ C).card

lemma common_core (he : 4 ≤ (C ∩ D).card) (p q : Fin n) :
    1 < (((C ∩ D).erase p).erase q).card := by
  by_cases hp : p ∈ C ∩ D
  · have a := card_erase_of_mem hp
    by_cases hq : q ∈ (C ∩ D).erase p
    · rw [card_erase_of_mem hq]; omega
    · rw [erase_eq_of_notMem hq]; omega
  · rw [erase_eq_of_notMem hp]
    by_cases hq : q ∈ C ∩ D
    · rw [card_erase_of_mem hq]; omega
    · rw [erase_eq_of_notMem hq]; omega

lemma split_pair (h : split_sides_two_weakly_compatible S)
    (hc : Turn S C p q r s) (hd : Turn S D p q u v)
    (big : 4 ≤ (C ∩ D).card) (far : 1 < (C \ D).card) :
    (r ∉ D ∧ s ∈ D) ∨ (s ∉ D ∧ r ∈ D) := by
  have pD := hd.hp
  have qD := hd.hq
  have rs := hc.rs
  have pq := hc.ne
  have hr := hc.hr
  have hs := hc.hs
  have n1 : ¬ (r ∈ D ∧ s ∈ D) := by
    rintro ⟨rd,sd⟩
    have e := deny (a:=r) (b:=s) (c:=p) (d:=q) h
      (A:=((C.erase p).erase q).erase s) (B:=((C.erase p).erase q).erase r)
      (C:=(D.erase p)ᶜ) (D:=(D.erase q)ᶜ)
      (Or.inl hc.cs) (Or.inl hc.cr) (Side.flip (Or.inl hd.cp)) (Side.flip (Or.inl hd.cq))
      (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff])
      (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff])
    exact (not_lt_of_ge (e.le (Z:=C \ D) (by intro z hz; grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]))) far
  have n2 : ¬ (r ∉ D ∧ s ∉ D) := by
    rintro ⟨rd,sd⟩
    have e := deny (a:=r) (b:=s) (c:=p) (d:=q) h
      (A:=((C.erase p).erase q).erase s) (B:=((C.erase p).erase q).erase r)
      (C:=D.erase q) (D:=D.erase p)
      (Or.inl hc.cs) (Or.inl hc.cr) (Or.inl hd.cq) (Or.inl hd.cp)
      (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff])
      (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff])
    exact (not_lt_of_ge (e.le (Z:=((C ∩ D).erase p).erase q) (by intro z hz; grind only [mem_compl,mem_inter,mem_erase,mem_sdiff])))
      (common_core big p q)
  tauto

lemma no_cross (h : split_sides_two_weakly_compatible S)
    (hc : Turn S C p q r s) (hd : Turn S D p q u v)
    (big : 4 ≤ (C ∩ D).card) (rd : r ∉ D) (vc : v ∉ C) : False := by
  have pD := hd.hp
  have qC := hc.hq
  have pq := hc.ne
  have hr := hc.hr
  have hv := hd.hs
  have e := deny (a:=r) (b:=v) (c:=q) (d:=p) h
    (A:=(C.erase p).erase q) (B:=(D.erase p).erase q)
    (C:=(C.erase p).erase r) (D:=(D.erase q).erase v)
    (Or.inl hc.bot) (Or.inl hd.bot) (Or.inl hc.pr) (Or.inl hd.qs)
    (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff])
    (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff]) (by grind only [mem_compl,mem_inter,mem_erase,mem_sdiff])
  exact (not_lt_of_ge (e.le (Z:=((C ∩ D).erase p).erase q) (by intro z hz; grind only [mem_compl,mem_inter,mem_erase,mem_sdiff])))
    (common_core big p q)

lemma small_private (h : 10 ≤ A.card) (ab : (A ∩ B).card ≤ 3)
    (ac : (A ∩ C).card ≤ 3) (ad : (A ∩ D).card ≤ 3) :
    ∃ x ∈ A, x ∉ B ∧ x ∉ C ∧ x ∉ D := by
  have e := (card_union_le ((A ∩ B) ∪ (A ∩ C)) (A ∩ D)).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl)
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ((A ∩ B) ∪ (A ∩ C) ∪ (A ∩ D)).card < A.card by omega)
  exact ⟨x,hx,by simpa [hx] using hn⟩

lemma rare_bound (h : split_sides_two_weakly_compatible S)
    (p q : Fin n) (ht : ∀ C ∈ T, Scarce S C p q) :
    T.card ≤ (2^492+1)*4^9 := by
  classical
  by_cases hn : T.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨X,hx⟩ := hn
  have : Nonempty (Fin n) := ⟨p⟩
  choose! r s turns using (show ∀ C ∈ T, ∃ r s, Turn S C p q r s from
    fun C hc => (ht C hc).1.2.2)
  have a := turns X hx
  let R := fun C D : Finset (Fin n) => (C ∩ D).card ≤ 3
  let K := fun C D : Finset (Fin n) => (C \ D).card ≤ 82 ∧ (D \ C).card ≤ 82
  let Z := fun (f : Finset (Fin n) → Fin n) (C D : Finset (Fin n)) => f C ∉ D
  have cap : ∀ f, (∀ C ∈ T, f C ∈ C) → Cap (Z f) T 3 := by
    intro f m L sub pair
    exact few (F:=id) h a.ne
      (fun C hc => ⟨Or.inl (turns _ (sub hc)).base,(turns _ (sub hc)).hp,(turns _ (sub hc)).hq⟩)
      (fun C hc => ⟨f C,m C (sub hc),fun D hd ne => pair C hc D hd ne⟩)
  apply colors R (Z r) (Z s) K (2^492) T 3 3 3 9 (by decide) _
    (cap r (fun C hc => (mem_erase.mp (mem_erase.mp (turns C hc).hr).2).2))
    (cap s (fun C hc => (mem_erase.mp (mem_erase.mp (turns C hc).hs).2).2))
  · intro C hc L sub e
    have le := (ht C hc).1.2.1
    have lt := (ht C hc).1.1
    apply ball (k:=82) (B:=C) h (by omega) (by rw [card_compl,Fintype.card_fin]; omega)
    exact fun D hd => ⟨(turns D (sub hd)).base,(e D hd).2,(e D hd).1⟩
  · intro C hc D hd
    by_cases i : (C ∩ D).card ≤ 3
    · exact Or.inl ⟨i,by simpa [R,inter_comm] using i⟩
    right
    by_cases f : (C \ D).card ≤ 1
    · exact Or.inr (Or.inr ⟨by omega,le_of_not_gt fun v => (ht C hc).2 ⟨D,(ht D hd).1,f,v⟩⟩)
    by_cases g : (D \ C).card ≤ 1
    · exact Or.inr (Or.inr ⟨le_of_not_gt fun v => (ht D hd).2 ⟨C,(ht C hc).1,g,v⟩,by omega⟩)
    have m := turns C hc
    have l := turns D hd
    have ct : 4 ≤ (C ∩ D).card := by omega
    have dt : 4 ≤ (D ∩ C).card := by rwa [inter_comm]
    rcases split_pair h m l ct (by omega) with ⟨x,_⟩|⟨x,_⟩ <;>
      rcases split_pair h l m dt (by omega) with ⟨y,_⟩|⟨y,_⟩
    · exact Or.inl ⟨x,y⟩
    · exact (no_cross h m l ct x y).elim
    · exact (no_cross h l m dt y x).elim
    · exact Or.inr (Or.inl ⟨x,y⟩)
  · intro L sub pair
    by_contra! bad
    obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,ik,il,jk,jl,kl⟩ := four_of_large bad
    have m : ∀ C ∈ L, 10 ≤ C.card := fun C hc => le_trans (by decide : 10 ≤ 500) (ht C (sub hc)).1.1
    obtain ⟨x,xi,xj,xk,xl⟩ := small_private (m i hi) (pair _ hi _ hj ij) (pair _ hi _ hk ik) (pair _ hi _ hl il)
    obtain ⟨y,yj,yi,yk,yl⟩ := small_private (m j hj) (pair _ hj _ hi ij.symm) (pair _ hj _ hk jk) (pair _ hj _ hl jl)
    obtain ⟨z,zk,zi,zj,zl⟩ := small_private (m k hk) (pair _ hk _ hi ik.symm) (pair _ hk _ hj jk.symm) (pair _ hk _ hl kl)
    obtain ⟨w,wl,wi,wj,wk⟩ := small_private (m l hl) (pair _ hl _ hi il.symm) (pair _ hl _ hj jl.symm) (pair _ hl _ hk kl.symm)
    have b := turns i (sub hi)
    have c := turns j (sub hj)
    have d := turns k (sub hk)
    have e := turns l (sub hl)
    exact four h a.ne (Or.inl b.base) (Or.inl c.base) (Or.inl d.base) (Or.inl e.base)
      b.hp c.hp d.hp e.hp b.hq c.hq d.hq e.hq xi xj xk xl yi yj yk yl zi zj zk zl wi wj wk wl

lemma avoid (k : ℕ) (F : Fin n → Finset (Fin n)) (P : Finset (Fin n))
    (h : ∀ x ∈ P, (P \ F x).card ≤ k) (m : ℕ) (hm : (2*k+1)*m ≤ P.card + 2*k) :
    ∃ L ⊆ P, m ≤ L.card ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → y ∈ F x := by
  classical
  induction m generalizing P with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ m ih =>
    have step : ∃ x ∈ P, (P.filter fun y => x ∉ F y).card ≤ k := by
      by_contra! ne
      have g : P.card * (k+1) ≤ P.card*k := by
        calc
          _ = ∑ _x ∈ P, (k+1) := by simp
          _ ≤ ∑ x ∈ P, (P.filter fun y => x ∉ F y).card :=
            sum_le_sum fun x hx => ne x hx
          _ = ∑ y ∈ P, (P \ F y).card := by
            have e : ∀ y, P \ F y = P.filter fun x => x ∉ F y := by intros; ext; simp
            simp_rw [e,card_filter]
            rw [sum_comm] 
          _ ≤ ∑ _y ∈ P, k := sum_le_sum h
          _ = _ := by simp
      rw [Nat.mul_add,Nat.mul_one] at g
      rw [Nat.mul_succ] at hm
      omega
    obtain ⟨x,hx,he⟩ := step
    let B := insert x ((P \ F x) ∪ (P.filter fun y => x ∉ F y))
    have eb : B.card ≤ 2*k+1 := by
      have hh := (card_union_le _ _).trans (Nat.add_le_add (h x hx) he)
      exact (card_insert_le _ _).trans (by omega)
    have le : (2*k+1)*m ≤ (P \ B).card + 2*k := by
      rw [Nat.mul_succ] at hm
      have e := card_sdiff_add_card_inter P B
      have u : (P ∩ B).card ≤ B.card := card_le_card inter_subset_right
      omega
    have sub : P \ B ⊆ P := sdiff_subset
    obtain ⟨L,hl,cm,f⟩ := ih (P \ B) (fun i hi => le_trans (card_le_card
      (sdiff_subset_sdiff sub (Subset.refl _))) (h _ (sub hi))) le
    have ok : ∀ y ∈ L, y ≠ x ∧ y ∈ F x ∧ x ∈ F y := by
      intro y hy
      obtain ⟨hyP,hn⟩ := mem_sdiff.mp (hl hy)
      simpa [B,hyP] using hn
    refine ⟨insert x L,insert_subset hx (hl.trans sub),?_,?_⟩
    · rw [card_insert_of_notMem (fun e => (ok _ e).1 rfl)]
      omega
    · intro i hi j hj e
      rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hj with rfl|hj'
      · exact (e rfl).elim
      · exact (ok j hj').2.1
      · exact (ok i hi').2.2
      · exact f _ hi' _ hj' e

lemma row_limit (h : split_sides_two_weakly_compatible S)
    (L : Finset (Fin n)) (p : Fin n) (F : Fin n → Finset (Fin n))
    (hf : ∀ i ∈ L, p ∈ F i ∧ i ∈ F i ∧ p ≠ i ∧
       ((F i).erase p).erase i ∈ S ∧ 2*(F i).card ≤ n ∧ (L \ F i).card ≤ 1) :
    L.card ≤ 18 := by
  have lim : ∀ z : Fin n, (L.filter fun i => z ∉ F i).card ≤ 9 := by
    intro z
    let I := L.filter fun i => z ∉ F i
    by_contra! bad
    change 9 < I.card at bad
    have hi : I ⊆ L := filter_subset _ _
    obtain ⟨W,sub,big,good⟩ := avoid 1 F I (fun i e =>
      (card_le_card (sdiff_subset_sdiff hi (Subset.refl _))).trans (hf i (hi e)).2.2.2.2.2) 4 (by omega)
    have mem : ∀ i ∈ W, i ∈ L := fun _ e => hi (sub e)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
    have pq := ne_of_mem_of_not_mem (hf x (mem _ hx)).1 (mem_filter.mp (sub hx)).2
    have e : W.card ≤ 3 := by
      refine few (F:=fun i => ((F i).erase p |>.erase i)ᶜ) h pq ?_ ?_
      · intro i wi
        obtain ⟨_,_,_,hs,_⟩ := hf i (mem _ wi)
        have zn := (mem_filter.mp (sub wi)).2
        exact ⟨Or.inr (by simpa using hs),by simp,by simp [zn]⟩
      · intro i wi
        have pi := (hf i (mem _ wi)).2.2.1
        exact ⟨i,by simp,fun j wj ij => by simpa [ij,pi.symm] using good j wj i wi ij.symm⟩
    omega
  have count : L.card*n ≤ 2*(n*9) := by
    calc
      _ = ∑ _i ∈ L, n := by simp
      _ ≤ ∑ i ∈ L, 2 * (F i)ᶜ.card := by
        apply sum_le_sum
        intro i hi
        have := (hf i hi).2.2.2.2.1
        rw [card_compl,Fintype.card_fin]; omega
      _ = 2 * ∑ z : Fin n, (L.filter fun i => z ∉ F i).card := by
        rw [← mul_sum]
        congr 1
        have f : ∀ i, (F i)ᶜ = univ.filter fun z => z ∉ F i := by intros; ext; simp
        simp_rw [f,card_filter]
        rw [sum_comm]
      _ ≤ 2 * ∑ _z : Fin n, 9 := Nat.mul_le_mul_left _ (sum_le_sum fun z _ => lim z)
      _ = _ := by simp
  apply le_of_mul_le_mul_right _ (show 0 < n from Nat.zero_lt_of_lt p.isLt)
  nlinarith

lemma advance (h : split_sides_two_weakly_compatible S) (P Q : Finset (Fin n))
    (hp : P.card ≤ 40) (hq : Q.card ≤ 40)
    (cp : p ∈ C) (cq : q ∈ C) (e : Pos S D p q)
    (nc : (C \ D).card ≤ 1) (far : 82 < (D \ C).card)
    (sp : C ∪ P ∈ S) (sq : C ∪ Q ∈ S) (dis : Disjoint P Q) :
    (P \ D).card ≤ 1 ∨ (Q \ D).card ≤ 1 := by
  by_contra! bad
  obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card
    (show (C \ D).card < (P \ D).card by omega)
  obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card
    (show (C \ D).card < (Q \ D).card by omega)
  obtain ⟨ap,ad⟩ := mem_sdiff.mp ha
  obtain ⟨bq,bd⟩ := mem_sdiff.mp hb
  have aq := disjoint_left.mp dis ap
  have bp := disjoint_left.mp dis.symm bq
  obtain ⟨r,s,t⟩ := e.2.2
  have pd := t.hp
  have qd := t.hq
  have pq := t.ne
  have ee := deny (a:=a) (b:=b) (c:=p) (d:=q) h
    (A:=(C ∪ Q)ᶜ) (B:=(C ∪ P)ᶜ) (C:=D.erase q) (D:=D.erase p)
    (Side.flip (Or.inl sq)) (Side.flip (Or.inl sp)) (Or.inl t.cq) (Or.inl t.cp)
    (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union])
    (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union]) (by grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union])
  have z := ee.le (Z:=(D \ C) \ (P ∪ Q)) (by intro w hw; grind only [mem_compl,mem_erase,mem_sdiff,mem_inter,mem_union])
  have x := card_sdiff_add_card_inter (D \ C) (P ∪ Q)
  have y : ((D \ C) ∩ (P ∪ Q)).card ≤ 80 :=
    (card_le_card inter_subset_right).trans ((card_union_le _ _).trans (by omega))
  omega

lemma no_grid (h : split_sides_two_weakly_compatible S)
    (P Q : Finset (Fin n)) (hp : P.card = 39) (hq : Q.card = 39)
    (dis : Disjoint P Q)
    (cells : ∀ p ∈ P, ∀ q ∈ Q, ∃ C, Pos S C p q ∧ ¬ Scarce S C p q ∧
        C ∪ P ∈ S ∧ C ∪ Q ∈ S) : False := by
  classical
  have good : ∀ p ∈ P, ∀ q ∈ Q, ∃ D, Pos S D p q ∧
      ((P \ D).card ≤ 1 ∨ (Q \ D).card ≤ 1) := by
    intro p pp q qq
    obtain ⟨C,ct,ok,cp,cq⟩ := cells p pp q qq
    obtain ⟨r,s,z⟩ := ct.2.2
    obtain ⟨D,u,v,w⟩ := not_not.mp fun e => ok ⟨ct,e⟩
    exact ⟨D,u,advance h P Q (by omega) (by omega) z.hp z.hq u v w cp cq dis⟩
  choose! F fs ff using good
  let R := P ×ˢ Q
  let I := R.filter fun z => (P \ F z.1 z.2).card ≤ 1
  let J := R.filter fun z => (Q \ F z.1 z.2).card ≤ 1
  have cover : R ⊆ I ∪ J := by
    intro z hz
    obtain ⟨u,v⟩ := mem_product.mp hz
    rcases ff _ u _ v with a|a
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,a⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,a⟩)
  have il : I.card ≤ Q.card * 18 := by
    have maps : Set.MapsTo (fun z : Fin n × Fin n => z.2) (↑I) (↑Q) :=
      fun _ e => (mem_product.mp (mem_filter.mp e).1).2
    rw [card_eq_sum_card_fiberwise maps]
    calc
      _ ≤ ∑ _ ∈ Q, 18 := by
        apply sum_le_sum
        intro q qq
        let L := P.filter fun p => (P \ F p q).card ≤ 1
        have low : L.card ≤ 18 := by
          apply row_limit h L q (fun p => F p q)
          intro p pl
          obtain ⟨pp,le⟩ := mem_filter.mp pl
          obtain ⟨_,sz,r,s,t⟩ := fs p pp q qq
          refine ⟨t.hq,t.hp,t.ne.symm,?_,sz,?_⟩
          · rw [erase_right_comm]; exact t.bot
          · exact (card_le_card (sdiff_subset_sdiff (show L ⊆ P from filter_subset _ _) (Subset.refl _))).trans le
        apply le_trans _ low
        apply card_le_card_of_injOn Prod.fst
        · intro z hz
          obtain ⟨hz,e⟩ := mem_filter.mp hz
          obtain ⟨r,u⟩ := mem_filter.mp hz
          change z.2 = q at e
          rw [e] at u
          exact mem_filter.mpr ⟨(mem_product.mp r).1,u⟩
        · intro i hi j hj e
          exact Prod.ext e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      _ = _ := by simp
  have jl : J.card ≤ P.card * 18 := by
    have maps : Set.MapsTo (fun z : Fin n × Fin n => z.1) (↑J) (↑P) :=
      fun _ e => (mem_product.mp (mem_filter.mp e).1).1
    rw [card_eq_sum_card_fiberwise maps]
    calc
      _ ≤ ∑ _ ∈ P, 18 := by
        apply sum_le_sum
        intro p pp
        let L := Q.filter fun q => (Q \ F p q).card ≤ 1
        have low : L.card ≤ 18 := by
          apply row_limit h L p (F p)
          intro q ql
          obtain ⟨qq,le⟩ := mem_filter.mp ql
          obtain ⟨_,sz,r,s,t⟩ := fs p pp q qq
          exact ⟨t.hp,t.hq,t.ne,t.bot,sz,
            (card_le_card (sdiff_subset_sdiff (show L ⊆ Q from filter_subset _ _) (Subset.refl _))).trans le⟩
        apply le_trans _ low
        apply card_le_card_of_injOn Prod.snd
        · intro z hz
          obtain ⟨hz,e⟩ := mem_filter.mp hz
          obtain ⟨r,u⟩ := mem_filter.mp hz
          change z.1 = p at e
          rw [e] at u
          exact mem_filter.mpr ⟨(mem_product.mp r).2,u⟩
        · intro i hi j hj e
          exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e
      _ = _ := by simp
  have e := (card_le_card cover).trans (card_union_le _ _)
  have r : R.card = 39*39 := by simp [R,hp,hq]
  omega

def Next (S : Finset (Finset (Fin n))) (C : Finset (Fin n)) (x : Fin n) : Prop :=
  x ∈ C ∧ C.erase x ∈ S

def Many (S : Finset (Finset (Fin n))) (C : Finset (Fin n)) : Prop :=
  ∀ x : Fin n, ∃ y, y ≠ x ∧ Next S C y

def Around (S : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  ∀ C ∈ S, C ⊆ B → B.card ≤ C.card + 30000 →
    Many S C ∧ (∀ x y, Next S C x → Next S C y → x ≠ y → Next S (C.erase x) y) ∧
      ∀ x y, ¬ Scarce S C x y

inductive Desc (S : Finset (Finset (Fin n))) (B : Finset (Fin n)) :
    Finset (Fin n) → Prop
  | refl : Desc S B B
  | step {C : Finset (Fin n)} (pr : Desc S B C) (x : Fin n)
      (hx : Next S C x) : Desc S B (C.erase x)

lemma Desc.sub (h : Desc S B C) : C ⊆ B := by
  induction h with
  | refl => exact Subset.refl _
  | step _ x _ ih => exact (erase_subset _ _).trans ih

lemma Desc.mem (h : Desc S B C) (b : B ∈ S) : C ∈ S := by
  cases h with
  | refl => exact b
  | step _ _ hx => exact hx.2

lemma Desc.trans (h : Desc S B C) (g : Desc S C D) : Desc S B D := by
  induction g with
  | refl => exact h
  | step _ x hx ih => exact ih.step x hx

lemma shift (reg : Around S B) (bc : C ⊆ B) (cs : C ∈ S)
    (d : Desc S C D) (e : Next S C x) (le : B.card ≤ D.card + 30000) :
    (x ∈ D → Next S D x) ∧ Desc S (C.erase x) (D.erase x) := by
  induction d with
  | refl => exact ⟨fun _ => e, .refl⟩
  | @step A g y hy ih =>
    have sz : B.card ≤ A.card + 30000 :=
      le.trans (Nat.add_le_add_right (card_le_card (erase_subset _ _)) _)
    obtain ⟨i,j⟩ := ih sz
    have cm := (reg A (g.mem cs) (g.sub.trans bc) sz).2.1
    by_cases eq : x = y
    · subst y
      exact ⟨by simp, by simpa using j⟩
    refine ⟨fun hx => cm y x hy (i (mem_erase.mp hx).2) (Ne.symm eq), ?_⟩
    by_cases hx : x ∈ A
    · rw [erase_right_comm]
      exact j.step y (cm x y (i hx) hy eq)
    · rw [erase_eq_of_notMem hx] at j
      rw [erase_eq_of_notMem (show x ∉ A.erase y from fun z => hx (mem_erase.mp z).2)]
      exact j.step y hy

lemma inter_size (ac : C ⊆ A) (ad : D ⊆ A) :
    C.card + D.card ≤ (C ∩ D).card + A.card := by
  have := card_le_card (union_subset ac ad)
  have := card_union_add_card_inter C D
  omega

lemma cross (reg : Around S B) (ba : A ⊆ B) (ha : A ∈ S)
    (c : Desc S A C) (d : Desc S A D) (le : B.card ≤ (C ∩ D).card + 30000) :
    Desc S C (C ∩ D) ∧ Desc S D (C ∩ D) := by
  induction d with
  | refl => rw [inter_eq_left.mpr c.sub]; exact ⟨.refl,c⟩
  | @step U g x hx ih =>
    have eq : C ∩ U.erase x = (C ∩ U).erase x := by ext; simp; tauto
    rw [eq] at le ⊢
    have sz : B.card ≤ (C ∩ U).card + 30000 :=
      le.trans (Nat.add_le_add_right (card_le_card (erase_subset _ _)) _)
    obtain ⟨i,j⟩ := ih sz
    obtain ⟨l,m⟩ := shift reg (g.sub.trans ba) (g.mem ha) j hx sz
    refine ⟨?_,m⟩
    by_cases h : x ∈ C ∩ U
    · exact i.step x (l h)
    · rwa [erase_eq_of_notMem h]

lemma walk (reg : Around S B) (bc : C ⊆ B) (cs : C ∈ S)
    (x : Fin n) (k : ℕ) (le : B.card + k ≤ C.card + 30000) :
    ∃ D, Desc S C D ∧ D.card + k = C.card ∧ (x ∈ C → x ∈ D) := by
  induction k generalizing C with
  | zero => exact ⟨C,.refl,rfl,fun h => h⟩
  | succ k ih =>
    obtain ⟨y,ne,hy⟩ := (reg C cs bc (by omega)).1 x
    have eq := card_erase_of_mem hy.1
    have pos := card_pos.mpr ⟨y,hy.1⟩
    obtain ⟨D,d,e,f⟩ := ih ((erase_subset y C).trans bc) hy.2 (by omega)
    exact ⟨D,(Desc.step .refl y hy).trans d,by omega,fun h => f (mem_erase.mpr ⟨ne.symm,h⟩)⟩

lemma run (reg : Around S B) (bc : C ⊆ B) (cs : C ∈ S)
    (xc : x ∈ C) (hi : (C ∩ P).card ≤ k) (le : B.card + 40*(k+1) ≤ C.card + 30000) :
    ∃ U V, Desc S C U ∧ Desc S U V ∧ x ∈ U ∧ C.card ≤ U.card + 40*k ∧
      V.card + 40 = U.card ∧ U ∩ P ⊆ V := by
  induction k generalizing C with
  | zero =>
    by_cases xp : x ∈ P
    · have := card_pos.mpr ⟨x,mem_inter.mpr ⟨xc,xp⟩⟩
      omega
    · obtain ⟨V,d,e,_⟩ := walk reg bc cs x 40 (by omega)
      exact ⟨C,V,.refl,d,xc,by simp,e,by rw [card_eq_zero.mp (by omega : (C ∩ P).card = 0)]; simp⟩
  | succ k ih =>
    obtain ⟨D,d,e,f⟩ := walk reg bc cs x 40 (by omega)
    by_cases sub : C ∩ P ⊆ D
    · exact ⟨C,D,.refl,d,xc,by omega,e,sub⟩
    have lt : (D ∩ P).card < (C ∩ P).card := by
      apply card_lt_card
      exact ⟨inter_subset_inter d.sub (Subset.refl _),fun h => sub (h.trans inter_subset_left)⟩
    obtain ⟨U,V,u,v,i,j,g,l⟩ := ih (d.sub.trans bc) (d.mem cs) (f xc) (by omega) (by omega)
    exact ⟨U,V,d.trans u,v,i,by omega,g,l⟩

lemma shorten (d : Desc S A C) (k : ℕ) (le : C.card + k ≤ A.card) :
    ∃ U, Desc S A U ∧ C ⊆ U ∧ U.card + k = A.card := by
  induction d with
  | refl => exact ⟨A,.refl,Subset.refl _,by omega⟩
  | @step V g x hx ih =>
    by_cases e : V.card + k ≤ A.card
    · obtain ⟨U,u,v,i⟩ := ih e
      exact ⟨U,u,(erase_subset _ _).trans v,i⟩
    · exact ⟨_,g.step x hx,Subset.refl _,by rw [card_erase_of_mem hx.1] at le ⊢; omega⟩

lemma arms (h : split_sides_two_weakly_compatible S) (reg : Around S B)
    (bs : B ∈ S) (big : 130000 ≤ B.card) :
    ∃ A C D, A ∈ S ∧ A ⊆ B ∧ B.card ≤ A.card + 16000 ∧
      Desc S A C ∧ Desc S A D ∧ C.card + 40 = A.card ∧ D.card + 40 = A.card ∧
        Disjoint (A \ C) (A \ D) := by
  classical
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨T,t,tb,_⟩ := walk reg (Subset.refl _) bs z 400 (by omega)
  let P := B \ T
  have sz : P.card = 400 := by unfold P; rw [card_sdiff_of_subset t.sub]; omega
  have runs := fun (x : Fin n) (hx : x ∈ P) =>
    run (P:=P) (k:=400) reg (Subset.refl _) bs (mem_sdiff.mp hx).1
      (le_trans (card_le_card inter_subset_right) sz.le) (by omega)
  choose! F G u v fx lo eq sub using runs
  have ex : ∃ x ∈ P, 40 ≤ (F x ∩ P).card := by
    by_contra! ne
    obtain ⟨L,l,ll,g⟩ := avoid 40 (fun i => (F i)ᶜ) P (fun i hi => by
      rw [sdiff_eq_inter_compl,compl_compl,inter_comm]
      exact (ne i hi).le) 4 (by omega)
    obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,ac,ad,bc,bd,cd⟩ := four_of_large (show 3 < L.card by omega)
    have diff : ∀ i ∈ L, (B \ F i).card ≤ 16000 := by
      intro i hi
      rw [card_sdiff_of_subset (u i (l hi)).sub]
      have := lo i (l hi)
      omega
    have m := fun i hi => (u i (l hi)).mem bs
    have ng := fun i hi j hj e => mem_compl.mp (g j hj i hi (Ne.symm e))
    exact common_big (B:=B) (k:=16000) (by omega)
      (diff _ ha) (diff _ hb) (diff _ hc) (diff _ hd)
      (deny h (Or.inl (m _ ha)) (Or.inl (m _ hb)) (Or.inl (m _ hc)) (Or.inl (m _ hd))
        (fx _ (l ha)) (ng _ ha _ hb ab) (ng _ ha _ hc ac) (ng _ ha _ hd ad)
        (ng _ hb _ ha ab.symm) (fx _ (l hb)) (ng _ hb _ hc bc) (ng _ hb _ hd bd)
        (ng _ hc _ ha ac.symm) (ng _ hc _ hb bc.symm) (fx _ (l hc)) (ng _ hc _ hd cd)
        (ng _ hd _ ha ad.symm) (ng _ hd _ hb bd.symm) (ng _ hd _ hc cd.symm) (fx _ (l hd)))
  obtain ⟨x,hx,nx⟩ := ex
  have b := lo x hx
  have i := u x hx
  have j := inter_size i.sub t.sub
  have reach := (cross reg (Subset.refl _) bs i t (by omega)).1
  have ep : F x ∩ P = F x \ T := by
    ext y
    have hy : y ∈ F x → y ∈ B := fun e => i.sub e
    simp only [mem_inter,P,mem_sdiff]
    tauto
  rw [ep] at nx
  have := card_sdiff_add_card_inter (F x) T
  obtain ⟨C,c,z,e⟩ := shorten reach 40 (by omega)
  refine ⟨F x,C,G x,i.mem bs,i.sub,b,c,v _ hx,e,eq _ hx,disjoint_left.mpr ?_⟩
  intro y hy gy
  obtain ⟨fy,cy⟩ := mem_sdiff.mp hy
  exact (mem_sdiff.mp gy).2 (sub x hx (mem_inter.mpr
    ⟨fy,mem_sdiff.mpr ⟨i.sub fy,fun a => cy (z (mem_inter.mpr ⟨fy,a⟩))⟩⟩))

lemma locate (d : Desc S A C) (xA : x ∈ A) (xC : x ∉ C) :
    ∃ U, Desc S A U ∧ Next S U x ∧ Desc S (U.erase x) C := by
  induction d with
  | refl => exact (xC xA).elim
  | @step U g y hy ih =>
    by_cases e : x = y
    · subst y; exact ⟨U,g,hy,.refl⟩
    obtain ⟨V,v,m,j⟩ := ih (fun h => xC (mem_erase.mpr ⟨e,h⟩))
    exact ⟨V,v,m,j.step y hy⟩

lemma first_step (d : Desc S A C) (ne : C ≠ A) :
    ∃ y, Next S A y ∧ y ∉ C := by
  induction d with
  | refl => contradiction
  | @step U g y hy ih =>
    by_cases e : U = A
    · subst U; exact ⟨y,hy,notMem_erase _ _⟩
    obtain ⟨z,hz,a⟩ := ih e
    exact ⟨z,hz,fun m => a (mem_erase.mp m).2⟩

def Arm (S : Finset (Finset (Fin n))) (A C P : Finset (Fin n)) : Prop :=
  P.card = 39 ∧ P ⊆ A \ C ∧ ∀ p ∈ P, ∃ U r, Desc S A U ∧ U ∪ P = A ∧
    Next S U p ∧ Next S (U.erase p) r ∧ r ∈ A \ C ∧ C ⊆ (U.erase p).erase r

lemma arm (d : Desc S A C) (eq : C.card + 40 = A.card) :
    ∃ P, Arm S A C P := by
  cases d with
  | refl => omega
  | @step V g x hx =>
    have ce := card_erase_of_mem hx.1
    have pos := card_pos.mpr ⟨x,hx.1⟩
    refine ⟨A \ V,by rw [card_sdiff_of_subset g.sub]; omega,
      sdiff_subset_sdiff (Subset.refl _) (erase_subset _ _),?_⟩
    intro p hp
    obtain ⟨U,u,pU,uv⟩ := locate g (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
    have vu := uv.sub.trans (erase_subset _ _)
    have un : U ∪ (A \ V) = A := by
      apply Subset.antisymm (union_subset u.sub sdiff_subset)
      intro a ha
      by_cases av : a ∈ V
      · exact mem_union_left _ (vu av)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,av⟩)
    have ne : V.erase x ≠ U.erase p := by
      intro e
      have i := uv.sub hx.1
      rw [← e] at i
      exact notMem_erase x V i
    obtain ⟨r,ru,rc⟩ := first_step (uv.step x hx) ne
    refine ⟨U,r,u,un,pU,ru,mem_sdiff.mpr ⟨u.sub (mem_erase.mp ru.1).2,rc⟩,?_⟩
    intro z hz
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hz rc,uv.sub (mem_erase.mp hz).2⟩

lemma imerase (U V : Finset (Fin n)) (p : Fin n) :
    (U ∩ V).erase p = U.erase p ∩ V := (Finset.erase_inter p U V).symm

lemma imerase' (U V : Finset (Fin n)) (p : Fin n) :
    (U ∩ V).erase p = U ∩ V.erase p := by ext; simp; tauto

lemma grid (h : split_sides_two_weakly_compatible S) (reg : Around S B)
    (bs : B ∈ S) (big : 130000 ≤ B.card) (low : 2*B.card ≤ n) : False := by
  obtain ⟨A,C,D,ha,ba,sz,c,d,ec,ed,ds⟩ := arms h reg bs big
  obtain ⟨P,hp,sp,f⟩ := arm c ec
  obtain ⟨Q,hq,sq,g⟩ := arm d ed
  have key : ∀ U V, Desc S A U → Desc S A V → C ⊆ U → D ⊆ V →
      U ∩ V ∈ S ∧ B.card ≤ (U ∩ V).card + 30000 := by
    intro U V u v cu dv
    have e := inter_size u.sub v.sub
    have := card_le_card cu
    have := card_le_card dv
    have le : B.card ≤ (U ∩ V).card + 30000 := by omega
    exact ⟨(cross reg ba ha u v le).1.mem (u.mem ha),le⟩
  apply no_grid h P Q hp hq (Disjoint.mono sp sq ds)
  intro p pp q qq
  obtain ⟨U,r,u,up,pu,ru,rc,cu⟩ := f p pp
  obtain ⟨V,s,v,vq,qv,sv,sd,dv⟩ := g q qq
  have sub : A \ C ⊆ D := by
    intro x hx
    by_contra xd
    exact disjoint_left.mp ds hx (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,xd⟩)
  have sub' : A \ D ⊆ C := by
    intro x hx
    by_contra xc
    exact disjoint_left.mp ds (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,xc⟩) hx
  have cu' := cu.trans (erase_subset _ _)
  have dv' := dv.trans (erase_subset _ _)
  have cu0 := cu'.trans (erase_subset _ _)
  have dv0 := dv'.trans (erase_subset _ _)
  have uv : U ∩ V ⊆ B := inter_subset_left.trans (u.sub.trans ba)
  have hi := card_le_card uv
  obtain ⟨base,le⟩ := key _ _ u v cu0 dv0
  refine ⟨U ∩ V,⟨by omega,by omega,r,s,?_⟩,
    (reg _ base uv le).2.2 p q,?_,?_⟩
  · have up1 := u.step p pu
    have vq1 := v.step q qv
    have up2 := up1.step r ru
    have vq2 := vq1.step s sv
    refine ⟨base,mem_inter.mpr ⟨pu.1,dv0 (sub (sp pp))⟩,
      mem_inter.mpr ⟨cu0 (sub' (sq qq)),qv.1⟩,
      ne_of_mem_of_not_mem (sub (sp pp)) (mem_sdiff.mp (sq qq)).2,?_,?_,?_,?_,?_,
      ne_of_mem_of_not_mem (sub rc) (mem_sdiff.mp sd).2,?_,?_,?_,?_⟩
    · rw [imerase]; exact (key _ _ up1 v cu' dv0).1
    · rw [imerase']; exact (key _ _ u vq1 cu0 dv').1
    · rw [imerase,imerase']; exact (key _ _ up1 vq1 cu' dv').1
    · rw [imerase,imerase']; exact mem_inter.mpr ⟨ru.1,dv' (sub rc)⟩
    · rw [imerase,imerase']; exact mem_inter.mpr ⟨cu' (sub' sd),sv.1⟩
    · rw [imerase,imerase',imerase]; exact (key _ _ up2 vq1 cu dv').1
    · rw [imerase,imerase',imerase']; exact (key _ _ up1 vq2 cu' dv).1
    · rw [imerase,imerase]; exact (key _ _ up2 v cu dv0).1
    · rw [imerase',imerase']; exact (key _ _ u vq2 cu0 dv).1
  · have pv := (sp.trans sub).trans dv0
    rw [inter_union_distrib_right,up,union_eq_left.mpr pv,inter_eq_right.mpr v.sub]
    exact v.mem ha
  · have qu := (sq.trans sub').trans cu0
    rw [inter_union_distrib_right,vq,union_eq_left.mpr qu,inter_eq_left.mpr u.sub]
    exact u.mem ha

lemma cone (h : split_sides_two_weakly_compatible S) (big : 2 ≤ C.card)
    (ht : ∀ D ∈ T, D ∈ S ∧ C ⊆ D ∧ D.card ≤ C.card + k) :
    T.card ≤ 2^(3*k) := by
  let V := T.biUnion fun D => D \ C
  have cnt : V.card ≤ 3*k := by
    apply span h
    · intro D hd
      obtain ⟨d,c,e⟩ := ht D hd
      exact ⟨Or.inl d,by rw [card_sdiff_of_subset c]; omega⟩
    · intro A ha B hb D hd E he z
      have i := z.le (Z:=C) (subset_inter
        (subset_inter (ht A ha).2.1 (ht B hb).2.1)
        (subset_inter (ht D hd).2.1 (ht E he).2.1))
      omega
  have e : T.card ≤ V.powerset.card := by
    apply card_le_card_of_injOn (fun D => D \ C)
    · intro D hd
      exact mem_powerset.mpr fun x hx => mem_biUnion.mpr ⟨D,hd,hx⟩
    · intro D hd E he eq
      change D \ C = E \ C at eq
      have u := congrArg (fun W => W ∪ C) eq
      simpa only [sdiff_union_of_subset (ht D hd).2.1,sdiff_union_of_subset (ht E he).2.1] using u
  rw [card_powerset] at e
  exact e.trans (Nat.pow_le_pow_right (by decide) cnt)

lemma small_sides (h : split_sides_two_weakly_compatible S) (hn : 1 ≤ n) (k : ℕ) :
    (S.filter fun D => D.card ≤ k).card ≤ (2 + 2^(3*k))*n^2 := by
  let F := fun z : Fin n × Fin n => S.filter fun D =>
    z.1 ≠ z.2 ∧ ({z.1,z.2} : Finset (Fin n)) ⊆ D ∧ D.card ≤ k
  have cnt : ∀ z, (F z).card ≤ 2^(3*k) := by
    intro z
    by_cases e : z.1 = z.2
    · simp [F,e]
    apply cone (C:={z.1,z.2}) h (by simp [e])
    intro D hd
    obtain ⟨s,_,c,l⟩ := mem_filter.mp hd
    exact ⟨s,c,by omega⟩
  let R : Finset (Finset (Fin n)) := insert ∅ (univ.image fun x => {x})
  have rc : R.card ≤ 2*n^2 := by
    have l : (univ.image fun x : Fin n => ({x} : Finset (Fin n))).card ≤ n :=
      card_image_le.trans (by simp)
    exact (card_insert_le _ _).trans (by nlinarith)
  have sub : (S.filter fun D => D.card ≤ k) ⊆ R ∪ univ.biUnion F := by
    intro D hd
    obtain ⟨s,l⟩ := mem_filter.mp hd
    by_cases two : 1 < D.card
    · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
      exact mem_union_right _ (mem_biUnion.mpr ⟨(x,y),mem_univ _,
        mem_filter.mpr ⟨s,ne,insert_subset hx (singleton_subset_iff.mpr hy),l⟩⟩)
    apply mem_union_left
    rcases (show D.card = 0 ∨ D.card = 1 by omega) with e|e
    · rw [card_eq_zero.mp e]; exact mem_insert_self _ _
    obtain ⟨x,rfl⟩ := card_eq_one.mp e
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ x))
  have lim : (univ.biUnion F).card ≤ 2^(3*k)*n^2 :=
    card_biUnion_le.trans ((sum_le_sum (s:=univ) (fun z _ => cnt z)).trans
      (by simp [pow_two,mul_comm]))
  rw [add_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add rc lim))

def Regular (S X : Finset (Finset (Fin n))) : Prop :=
  ∀ C ∈ S, C ∉ X → 500 ≤ C.card → 2*C.card ≤ n →
    Many S C ∧ ∀ x y, Next S C x → Next S C y → x ≠ y → C.erase x ∉ X → Next S (C.erase x) y

lemma count (h : split_sides_two_weakly_compatible S) (hn : 1 ≤ n)
    (X : Finset (Finset (Fin n))) (good : Regular S X)
    (a b c : ℕ) (la : 2 + 2^(3*130000) ≤ a) (lb : (2^492+1)*4^9 ≤ b)
    (lc : 2^(3*30001) ≤ c) :
    (S.filter fun B => 2*B.card ≤ n).card ≤ (a + c*(b+1))*(n^2+X.card) := by
  classical
  let F := fun z : Fin n × Fin n => S.filter fun C => Scarce S C z.1 z.2
  let T := univ.biUnion F
  have tc : T.card ≤ b*n^2 := by
    have le : ∀ z, (F z).card ≤ b := fun z =>
      (rare_bound h z.1 z.2 (fun C hc => (mem_filter.mp hc).2)).trans lb
    exact card_biUnion_le.trans ((sum_le_sum (s:=univ) (fun z _ => le z)).trans
      (by simp [pow_two,mul_comm]))
  let G := fun C : Finset (Fin n) => S.filter fun B =>
    2 ≤ C.card ∧ C ⊆ B ∧ B.card ≤ C.card + 30001
  let W := (X ∪ T).biUnion G
  have wc : W.card ≤ c*(X.card+b*n^2) := by
    have le : ∀ C, (G C).card ≤ c := by
      intro C
      by_cases e : 2 ≤ C.card
      · apply le_trans _ lc
        exact cone h e fun B hb =>
          ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.2⟩
      · simp [G,e]
    calc
      _ ≤ ∑ _C ∈ X ∪ T, c := card_biUnion_le.trans (sum_le_sum fun C _ => le C)
      _ = c*(X ∪ T).card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ ((card_union_le _ _).trans (Nat.add_le_add le_rfl tc))
  let R := S.filter fun B => B.card ≤ 130000
  have rc : R.card ≤ a*n^2 := (small_sides h hn _).trans (Nat.mul_le_mul_right _ la)
  have sub : (S.filter fun B => 2*B.card ≤ n) ⊆ R ∪ W := by
    intro B hb
    obtain ⟨bs,bl⟩ := mem_filter.mp hb
    by_cases big : 130000 ≤ B.card
    case neg => exact mem_union_left _ (mem_filter.mpr ⟨bs,by omega⟩)
    apply mem_union_right
    by_contra bw
    have miss : ∀ C ⊆ B, B.card ≤ C.card + 30001 → C ∉ X ∪ T := by
      intro C cb sz ct
      exact bw (mem_biUnion.mpr ⟨C,ct,mem_filter.mpr ⟨bs,by omega,cb,sz⟩⟩)
    refine grid h ?_ bs big bl
    intro C cs cb sz
    have le := card_le_card cb
    have m := miss C cb (by omega)
    obtain ⟨r,g⟩ := good C cs (fun i => m (mem_union_left _ i)) (by omega) (by omega)
    refine ⟨r,?_,?_⟩
    · intro x y dx dy ne
      apply g x y dx dy ne
      intro i
      exact miss _ ((erase_subset _ _).trans cb) (by rw [card_erase_of_mem dx.1]; omega)
        (mem_union_left _ i)
    · intro p q t
      exact m (mem_union_right _ (mem_biUnion.mpr ⟨(p,q),mem_univ _,mem_filter.mpr ⟨cs,t⟩⟩))
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add rc wc))
  apply bound.trans
  nlinarith only [Nat.zero_le (a*X.card),Nat.zero_le (c*b*X.card),Nat.zero_le (c*n^2)]

end OP2807.Exact

theorem two_weakly_compatible_split_deletion_exceptions_bound :
    ∃ L : ℕ, ∀ (n : ℕ) (S X : Finset (Finset (Fin n))), 1 ≤ n →
      split_sides_two_weakly_compatible S →
      (∀ C ∈ S, C ∉ X → 500 ≤ C.card → 2*C.card ≤ n →
        (∀ x : Fin n, ∃ y, y ≠ x ∧ y ∈ C ∧ C.erase y ∈ S) ∧
        ∀ x y, (x ∈ C ∧ C.erase x ∈ S) → (y ∈ C ∧ C.erase y ∈ S) →
          x ≠ y → C.erase x ∉ X → y ∈ C.erase x ∧ (C.erase x).erase y ∈ S) →
      (S.filter fun B => 2*B.card ≤ n).card ≤ L*(n^2+X.card) := by
  let a : ℕ := 2 + 2^(3*130000)
  let b : ℕ := (2^492+1)*4^9
  let c : ℕ := 2^(3*30001)
  exact ⟨a + c*(b+1),fun _ _ X hn h g => OP2807.Exact.count h hn X g a b c le_rfl le_rfl le_rfl⟩
