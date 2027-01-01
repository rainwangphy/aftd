import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_common_order_core

Topic: combinatorics   Node: 6f7e03878223

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. A structural alternative for arbitrary diameters, of use beyond the point-transitive tests 97562, 97677 and 97805. Uses rank recovery and fiber counting in ulam_merge_orders.

Write t=n−d and suppose h!≥D binom(n,h). If a diameter-d family F has more than n!/D^r members, there are at most (r−1)h labels and a reference row such that every row agrees with it in order on more than t−h of these labels. Moreover any other such set R and reference order must overlap the first set in more than t+1−h−k labels whenever k≤h and k!≥D binom(|R|,k).
-/

namespace UGrow
open UBound Finset
-- An order-preserving rearrangement of a finite list of ranks fixes them all.
private lemma shuffle_le {α : Type} [Fintype α] (r : α → ℕ) (e f : Equiv.Perm α)
    (ord : ∀ i j, r (e i) < r (e j) → r (f i) < r (f j)) (i : α) :
    r (f i) ≤ r (e i) := by
  classical
  by_contra! bad
  let L := univ.filter fun j => r (e j) < r (f j)
  have ne : L.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, bad⟩⟩
  obtain ⟨j, hj, mx⟩ := L.exists_max_image (fun x => r (e x)) ne
  let k := e.symm (f j)
  have ek : e k = f j := e.apply_symm_apply _
  have jk : r (e j) < r (e k) := by
    rw [ek]
    exact (mem_filter.mp hj).2
  have hk : k ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change r (e k) < r (f k)
    rw [ek]
    exact ord j k jk
  exact jk.not_ge (mx k hk)

private lemma shuffle_inj {n : ℕ} {p q : Word n} {S : Pool n} (same : Same p q S)
    (e f : Equiv.Perm ↥S)
    (eq : ∀ i : ↥S, p.symm (e i).val = q.symm (f i).val) : e = f := by
  let r (i : ↥S) := pos p i.val
  have ord (i j : ↥S) : r (e i) < r (e j) ↔ r (f i) < r (f j) := by
    dsimp only [r]
    rw [same _ (f i).property _ (f j).property]
    unfold pos
    rw [eq i, eq j]
  apply Equiv.ext
  intro i
  have he : r (e i) = r (f i) := le_antisymm
    (shuffle_le r f e (fun j k => (ord j k).mpr) i)
    (shuffle_le r e f (fun j k => (ord j k).mp) i)
  exact Subtype.ext (p.symm.injective (Fin.ext he))


lemma cap {n : ℕ} (F : Fam n) (S : Pool n) (fixed : ∀ a ∈ F, ∀ b ∈ F, Same a b S) :
    F.card * S.card.factorial ≤ n.factorial := by
  classical
  let enc : ↥F × Equiv.Perm ↥S → Word n :=
    fun u => u.1.val.symm * Equiv.Perm.ofSubtype u.2
  have inj : Function.Injective enc := by
    rintro ⟨p, e⟩ ⟨q, f⟩ h
    change p.val.symm * Equiv.Perm.ofSubtype e = q.val.symm * Equiv.Perm.ofSubtype f at h
    have ef : e = f := by
      refine shuffle_inj (fixed p.val p.property q.val q.property) e f ?_
      intro i
      have hi := congrArg (fun w : Word n => w i.val) h
      change p.val.symm (Equiv.Perm.ofSubtype e i.val) =
        q.val.symm (Equiv.Perm.ofSubtype f i.val) at hi
      rwa [Equiv.Perm.ofSubtype_apply_coe e i, Equiv.Perm.ofSubtype_apply_coe f i] at hi
    subst f
    have hpq : p.val.symm = q.val.symm := mul_right_cancel h
    have pq : p = q := Subtype.ext (congrArg Equiv.symm hpq)
    subst q
    rfl
  simpa only [Fintype.card_prod, Fintype.card_coe, Word, Fintype.card_perm,
    Fintype.card_fin] using Fintype.card_le_of_injective enc inj

lemma merge {n : ℕ} (F : Fam n) (ne : F.Nonempty) (S T : Pool n) (dis : Disjoint S T)
    (good : ∀ a ∈ F, ∀ b ∈ F, Same a b S ∧ Same a b T) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ (S.card + T.card).choose T.card * G.card ∧
      ∀ a ∈ G, ∀ b ∈ G, Same a b (S ∪ T) := by
  let D := S ∪ T
  have td : T ⊆ D := subset_union_right
  let code (a : Word n) := T.image (rk a D)
  have inside (a : Word n) (_ : a ∈ F) : code a ∈ (range D.card).powersetCard T.card := by
    apply mem_powersetCard.mpr
    constructor
    · intro k hk
      obtain ⟨x,xt,rfl⟩ := mem_image.mp hk
      apply mem_range.mpr
      unfold rk
      apply card_lt_card
      exact ⟨filter_subset _ _,fun back => (lt_irrefl _) (mem_filter.mp (back (td xt))).2⟩
    · apply card_image_of_injOn
      intro x hx y hy eq
      rcases lt_trichotomy (pos a x) (pos a y) with lt|e|gt
      · exact (((rk_lt (td hx) (td hy)).mpr lt).ne eq).elim
      · exact pos_inj a e
      · exact (((rk_lt (td hy) (td hx)).mpr gt).ne eq.symm).elim
  have count : ((range D.card).powersetCard T.card).card ≤
      (S.card + T.card).choose T.card := by
    rw [card_powersetCard,card_range,show D.card = S.card + T.card from card_union_of_disjoint dis]
  obtain ⟨_,_,G,gf,gn,bd,fixed⟩ := pin F ne code _ inside count
  refine ⟨G,gf,gn,bd,?_⟩
  have compare (a b : Word n) (same : Same a b T) (inc : code a ⊆ code b) :
      ∀ x ∈ T, rk b D x ≤ rk a D x := by
    intro x hx
    by_contra! bad
    let C := T.filter fun i => rk a D i < rk b D i
    have cn : C.Nonempty := ⟨x,mem_filter.mpr ⟨hx,bad⟩⟩
    obtain ⟨y,hy,least⟩ := C.exists_min_image (rk a D) cn
    obtain ⟨yt,lt⟩ := mem_filter.mp hy
    obtain ⟨z,zt,eq⟩ := mem_image.mp (inc (mem_image_of_mem (rk a D) yt))
    have before : rk b D z < rk b D y := eq.trans_lt lt
    have earlier : rk a D z < rk a D y := (rk_lt (td zt) (td yt)).mpr
      ((same z zt y yt).mpr ((rk_lt (td zt) (td yt)).mp before))
    have zc : z ∈ C := mem_filter.mpr ⟨zt,earlier.trans_eq eq.symm⟩
    exact earlier.not_ge (least z zc)
  intro a ag b bg
  obtain ⟨left,right⟩ := good a (gf ag) b (gf bg)
  have eq : code a = code b := (fixed a ag).trans (fixed b bg).symm
  refine fillRank a b D T (left.mono ?_) ?_
  · intro x hx
    obtain ⟨xd,xt⟩ := mem_sdiff.mp hx
    exact (mem_union.mp xd).resolve_right xt
  intro x hx
  have xt := (mem_inter.mp hx).2
  exact le_antisymm (compare b a right.symm eq.ge x xt) (compare a b right eq.le x xt)

variable {n : ℕ}

def Fixed (F : Fam n) (S : Pool n) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, Same a b S

def Extension (F : Fam n) (S : Pool n) (h D : ℕ) : Prop :=
  ∃ (b : Word n) (R : Pool n) (m : ℕ), m ≤ h ∧ R.card.choose m * D ≤ m.factorial ∧
    ∀ q ∈ F, ∃ T ⊆ R, T.card = m ∧ Disjoint S T ∧ Same q b T

lemma step {F : Fam n} {S : Pool n} {h D : ℕ}
    (ne : F.Nonempty) (fixed : Fixed F S) (grow : Extension F S h D) :
    ∃ G ⊆ F, G.Nonempty ∧ ∃ V : Pool n, V.card ≤ S.card + h ∧ Fixed G V ∧
      F.card * S.card.factorial * D ≤ G.card * V.card.factorial := by
  classical
  obtain ⟨b,R,m,mh,cost,hits⟩ := grow
  have all : ∀ q : Word n, ∃ T : Pool n, q ∈ F →
      T ⊆ R ∧ T.card = m ∧ Disjoint S T ∧ Same q b T := by
    intro q
    by_cases qf : q ∈ F
    · obtain ⟨T,tr,s,d,o⟩ := hits q qf
      exact ⟨T,fun _ => ⟨tr,s,d,o⟩⟩
    exact ⟨∅,fun e => (qf e).elim⟩
  choose pick prop using all
  have valid : ∀ q ∈ F, pick q ∈ R.powersetCard m :=
    fun q qf => mem_powersetCard.mpr ⟨(prop q qf).1,(prop q qf).2.1⟩
  obtain ⟨T,tmem,H,hf,hne,bd,tag⟩ :=
    pin F ne pick (R.powersetCard m) valid (le_of_eq (card_powersetCard _ _))
  obtain ⟨a,ah⟩ := hne
  have ass (q : Word n) (qh : q ∈ H) : T.card = m ∧ Disjoint S T ∧ Same q b T := by
    rw [← tag q qh]
    exact (prop q (hf qh)).2
  obtain ⟨tm,dis,_⟩ := ass a ah
  obtain ⟨G,gh,gne,le,uni⟩ := merge H ⟨a,ah⟩ S T dis (fun q hq p hp =>
    ⟨fixed q (hf hq) p (hf hp), (ass q hq).2.2.trans (ass p hp).2.2.symm⟩)
  refine ⟨G,gh.trans hf,gne,S ∪ T,?_,uni,?_⟩
  · rw [card_union_of_disjoint dis,tm]
    omega
  rw [card_union_of_disjoint dis,tm]
  rw [tm] at le
  calc
    _ ≤ (R.card.choose m * ((S.card+m).choose m * G.card)) * S.card.factorial * D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (bd.trans (Nat.mul_le_mul_left _ le)))
    _ = R.card.choose m * D * ((S.card+m).choose m * G.card * S.card.factorial) := by ring
    _ ≤ m.factorial * ((S.card+m).choose m * G.card * S.card.factorial) :=
      Nat.mul_le_mul_right _ cost
    _ = _ := by rw [← Nat.add_choose_mul_factorial_mul_factorial]; ring

lemma stop {F : Fam n} (h r D : ℕ) (big : n.factorial < F.card * D^r) :
    ∃ G ⊆ F, G.Nonempty ∧ ∃ S : Pool n, S.card ≤ (r-1)*h ∧ Fixed G S ∧ ¬Extension G S h D := by
  have ne : F.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,card_empty,zero_mul] at big
    omega
  by_contra never
  have iter : ∀ s ≤ r, ∃ G ⊆ F, G.Nonempty ∧ ∃ S : Pool n, S.card ≤ s*h ∧
      Fixed G S ∧ F.card * D^s ≤ G.card*S.card.factorial := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨F,Subset.rfl,ne,∅,by simp,by intro a ha b hb x hx; simp at hx,by simp⟩
    | succ s ih =>
      intro sr
      obtain ⟨G,gf,gn,S,sz,uni,lb⟩ := ih (by omega)
      have extn : Extension G S h D := by
        by_contra none
        exact never ⟨G,gf,gn,S,sz.trans (Nat.mul_le_mul_right h (by omega)),uni,none⟩
      obtain ⟨H,hg,hn,V,size,one,val⟩ := step gn uni extn
      refine ⟨H,hg.trans gf,hn,V,?_,one,?_⟩
      · rw [Nat.succ_mul]
        exact size.trans (Nat.add_le_add_right sz h)
      rw [pow_succ,← mul_assoc]
      exact (Nat.mul_le_mul_right D lb).trans val
  obtain ⟨G,_,_,S,_,uni,le⟩ := iter r le_rfl
  exact big.not_ge (le.trans (cap G S uni))

def Core (F : Fam n) (t h : ℕ) (S : Pool n) (a : Word n) : Prop :=
  ∀ b ∈ F, ∃ V ⊆ S, t < V.card + h ∧ Same a b V

lemma core_from {F G : Fam n} {d t h D : ℕ} (size : n = d+t) (ok : Anti F d)
    (gf : G ⊆ F) {S : Pool n} (uni : Fixed G S) {a : Word n} (ag : a ∈ G)
    (cost : n.choose h * D ≤ h.factorial) (halt : ¬Extension G S h D) : Core F t h S a := by
  intro b bf
  by_contra none
  apply halt
  refine ⟨b,univ,h,le_rfl,by simpa using cost,?_⟩
  intro q qg
  obtain ⟨E,sub,eq,same⟩ := deletion q b univ
  have small := eq.le.trans (dist_of_lcs (ok q (gf qg) b bf))
  let U : Pool n := univ \ E
  have sz : t ≤ U.card := by
    unfold U
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]
    omega
  have enough : h ≤ (U \ S).card := by
    by_contra! few
    have tot := card_sdiff_add_card_inter U S
    exact none ⟨U ∩ S,inter_subset_right,by omega,
      ((uni _ ag _ qg).mono inter_subset_right).trans (same.mono inter_subset_left)⟩
  obtain ⟨T,ss,eqT⟩ := Finset.exists_subset_card_eq enough
  refine ⟨T,subset_univ _,eqT,disjoint_left.mpr ?_,same.mono (ss.trans sdiff_subset)⟩
  intro x xs xt
  exact (mem_sdiff.mp (ss xt)).2 xs

lemma core_inter {F G : Fam n} {t h D k : ℕ} (gf : G ⊆ F) {S R : Pool n} {b : Word n}
    (halt : ¬Extension G S h D) (cover : Core F t h R b) (kh : k ≤ h)
    (cost : R.card.choose k * D ≤ k.factorial) :
    t + 1 < h + k + (S ∩ R).card := by
  by_contra! le
  apply halt
  refine ⟨b,R,k,kh,cost,?_⟩
  intro q qg
  obtain ⟨V,vr,large,agree⟩ := cover q (gf qg)
  have enough : k ≤ (V \ S).card := by
    have x := card_sdiff_add_card_inter V S
    have y : (V ∩ S).card ≤ (S ∩ R).card :=
      card_le_card (fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).2,vr (mem_inter.mp hi).1⟩)
    omega
  obtain ⟨T,ss,eqT⟩ := Finset.exists_subset_card_eq enough
  refine ⟨T,(ss.trans sdiff_subset).trans vr,eqT,disjoint_left.mpr ?_,
    agree.symm.mono (ss.trans sdiff_subset)⟩
  intro x xs xt
  exact (mem_sdiff.mp (ss xt)).2 xs

end UGrow
open Finset UBound

theorem ulam_common_order_core {n d t h r D : ℕ} (size : n = d + t)
    (F : Fam n) (ok : Anti F d) (cost : n.choose h * D ≤ h.factorial)
    (big : n.factorial < F.card * D^r) :
    ∃ S : Pool n, S.card ≤ (r-1)*h ∧
      (∃ a ∈ F, ∀ b ∈ F, ∃ V ⊆ S, t < V.card + h ∧ Same a b V) ∧
      ∀ (R : Pool n) (a : Word n) (k : ℕ), k ≤ h → R.card.choose k * D ≤ k.factorial →
        (∀ b ∈ F, ∃ V ⊆ R, t < V.card + h ∧ Same a b V) →
        t + 1 < h + k + (S ∩ R).card := by
  obtain ⟨G,gf,gn,S,sz,uni,halt⟩ := UGrow.stop h r D big
  obtain ⟨a,ag⟩ := gn
  exact ⟨S,sz,⟨a,gf ag,UGrow.core_from size ok gf uni ag cost halt⟩,
    fun _ _ _ kh cst cv => UGrow.core_inter gf halt cv kh cst⟩
