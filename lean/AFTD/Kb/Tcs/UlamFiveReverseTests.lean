import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoFillingAnticode
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamFullLayoutRigidity
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_five_reverse_tests

Topic: combinatorics   Node: ef8a1bd9d9db

Provenance: original. Related work: IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/reverse-3959.md

Let n be natural, S and I be UBound.Pool n with I ⊆ S and 5 ≤ I.card. Let F and G be UBound.Fam n with UBound.Anti F (n − S.card) and G ⊆ F. Assume UReverseMark.Tests I S F G, meaning that for every a in G and each i in I some witness in F reverses the order of a on all letters outside S together with i. The conclusion has three conjuncts. For every p of type UBound.Word n, (UGapSpin.line S G p).card ≤ 2. Also G.card ≤ n.descFactorial (n − S.card). Finally if G.card = n.descFactorial (n − S.card) then there exists w of type UBound.Word n with G = UBound.cylinder w (Finset.univ ∖ S).
-/

set_option maxHeartbeats 850000
namespace UReverseMark
open UBound UGapSpin UPacket Finset
open scoped Classical
variable {n : ℕ} {a b w : Word n} {I S : Pool n} {i : Fin n} {F G : Fam n}

def Opp (S : Pool n) (a b : Word n) : Prop :=
  ∀ x ∉ S, ∀ y ∉ S, pos a x < pos a y → pos b y < pos b x

def Tests (I S : Pool n) (F G : Fam n) : Prop :=
  ∀ a ∈ G, ∀ i ∈ I, ∃ w ∈ F, Opp (S.erase i) a w

lemma most (ha : Anti F (n-S.card)) (af : a ∈ F) (wf : w ∈ F)
    {T : Pool n} (op : Opp T a w) :
    ∃ E ⊆ T, S.card ≤ E.card + 1 ∧ Same a w E := by
  obtain ⟨D,du,dc,h⟩ := deletion a w univ
  let L : Pool n := univ \ D
  have co : Same a w L := h
  have big : S.card ≤ L.card := by
    have sn : S.card ≤ n := by simpa using card_le_univ S
    have lt := ha a af w wf
    unfold L
    rw [card_sdiff_of_subset du,card_univ,Fintype.card_fin,dc,dist_univ]
    omega
  have small : (L \ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xl,xs⟩ := mem_sdiff.mp hx
    obtain ⟨yl,ys⟩ := mem_sdiff.mp hy
    rcases lt_trichotomy (pos a x) (pos a y) with l|e|l
    · exact ((op x xs y ys l).asymm ((co _ xl _ yl).mp l)).elim
    · exact pos_inj a e
    exact ((op y ys x xs l).asymm ((co _ yl _ xl).mp l)).elim
  have := card_sdiff_add_card_inter L T
  exact ⟨L ∩ T,inter_subset_right,by omega,co.mono inter_subset_left⟩

lemma tested (ha : Anti F (n-S.card)) (af : a ∈ F) (wf : w ∈ F)
    (is : i ∈ S) (op : Opp (S.erase i) a w) : Same a w (S.erase i) := by
  obtain ⟨E,es,sz,co⟩ := most ha af wf op
  have card := card_erase_add_one is
  rwa [eq_of_subset_of_card_le es (by omega)] at co

lemma reverse_common (ha : Anti F (n-S.card)) (af : a ∈ F) (bf : b ∈ F)
    (eq : Agree S a b) (is : i ∈ S) (test : ∃ w ∈ F, Opp (S.erase i) a w) :
    UBound.dist a b (S.erase i) ≤ 1 := by
  obtain ⟨w,wf,op⟩ := test
  have bs : Opp S b w := by
    intro x xs y ys lt
    rw [← eq x xs,← eq y ys] at lt
    exact op x (by simp [xs]) y (by simp [ys]) lt
  obtain ⟨E,es,sz,co⟩ := most ha bf wf bs
  have one : UBound.dist b w S ≤ 1 := by
    have e : S \ (S \ E) = E := by
      ext x
      simp only [mem_sdiff]
      have h := @es x
      tauto
    have r := dist_le (a:=b) (b:=w) (S:=S) (U:=S \ E) (by rwa [e])
    rw [card_sdiff_of_subset es] at r
    omega
  have zero := dist_le (a:=a) (b:=w) (S:=S.erase i) (U:=∅)
    (by simpa using tested ha af wf is op)
  have tr := dist_triangle a w b (S.erase i)
  have mo := dist_mono w b (erase_subset i S)
  rw [dist_symm w b S] at mo
  rw [card_empty] at zero
  omega

lemma keep_one (_is : I ⊆ S) (large : 5 ≤ I.card)
    (test : ∀ i ∈ I, UBound.dist a b (S.erase i) ≤ 1) :
    UBound.dist a b S ≤ 1 := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨D,_,dc,co⟩ := deletion a b (S.erase j)
  have two : UBound.dist a b S ≤ 2 := by
    have h : S \ insert j D ⊆ S.erase j \ D := by
      intro x hx
      simp only [mem_sdiff,mem_insert,mem_erase] at hx ⊢
      tauto
    have r := (dist_le (co.mono h)).trans (card_insert_le j D)
    have := test j hj
    omega
  obtain ⟨W,ws,wc,wd,_⟩ := ulam_distance_witness two
  have nsub : ¬ I ⊆ W := fun h => by have := card_le_card h; omega
  obtain ⟨i,hi,iw⟩ := not_subset.mp nsub
  have sub : W ⊆ S.erase i := fun x hx => mem_erase.mpr
    ⟨fun e => iw (e ▸ hx),ws hx⟩
  exact wd ▸ ((dist_mono a b sub).trans (test i hi))

lemma mark_sep (ha : Anti F (n-S.card)) (af : a ∈ F) (bf : b ∈ F) (eq : Agree S a b)
    (is : i ∈ S) (test : ∃ w ∈ F, Opp (S.erase i) a w)
    (ne : a ≠ b) : rk a S i ≠ rk b S i := by
  intro same
  obtain ⟨w,wf,op⟩ := test
  have ext (x : Fin n) (xs : x ∉ S) :
      pos a i < pos a x ↔ pos b i < pos b x := by
    have r := UAllMarks.rank_layout eq x xs
    exact ⟨fun h => pos_of_rk ((same ▸ r ▸ rk_strict is h) : rk b S i < rk b S x),
      fun h => pos_of_rk (by rw [same,r]; exact rk_strict is h : rk a S i < rk a S x)⟩
  have op' : Opp (S.erase i) b w := by
    intro x xs y ys lt
    apply op x xs y ys
    by_cases xi : x = i
    · subst x
      have yi : y ≠ i := fun e => lt.ne (congrArg (pos b) e.symm)
      exact (ext y (fun e => ys (mem_erase.mpr ⟨yi,e⟩))).mpr lt
    have xo : x ∉ S := fun e => xs (mem_erase.mpr ⟨xi,e⟩)
    by_cases yi : y = i
    · subst y
      have ne : pos a x ≠ pos a i := fun e => xi (pos_inj a e)
      exact lt_of_le_of_ne (le_of_not_gt fun h => lt.asymm ((ext x xo).mp h)) ne
    have yo : y ∉ S := fun e => ys (mem_erase.mpr ⟨yi,e⟩)
    rwa [eq x xo,eq y yo]
  apply ne
  apply eq.fill
  apply fillRank a b S {i}
  · have e : S \ {i} = S.erase i := by ext; simp [and_comm]
    rw [e]
    exact (tested ha af wf is op).trans (tested ha bf wf is op').symm
  intro x hx
  rwa [mem_singleton.mp (mem_inter.mp hx).2]

lemma steady (one : UBound.dist a b S ≤ 1) :
    ∃ D : Pool n, D.card ≤ 1 ∧ ∀ i ∈ S, i ∉ D →
      rk a S i ≤ rk b S i + 1 ∧ rk b S i ≤ rk a S i + 1 := by
  obtain ⟨D,ds,dc,co⟩ := deletion a b S
  refine ⟨D,by omega,?_⟩
  intro i is id
  have il := mem_sdiff.mpr ⟨is,id⟩
  have r := match_rank (S:=S) co il
  have s := match_rank (S:=S) co.symm il
  rw [inter_eq_left.mpr sdiff_subset,card_sdiff_of_subset ds] at r s
  omega

end UReverseMark

open UBound UGapSpin UReverseMark Finset

theorem ulam_five_reverse_tests {n : ℕ} (S I : Pool n) (sub : I ⊆ S) (large : 5 ≤ I.card)
    (F G : Fam n) (ha : Anti F (n-S.card)) (gf : G ⊆ F)
    (test : UReverseMark.Tests I S F G) :
    (∀ p : Word n, (UGapSpin.line S G p).card ≤ 2) ∧
    G.card ≤ n.descFactorial (n-S.card) ∧
    (G.card = n.descFactorial (n-S.card) → ∃ w : Word n, G = cylinder w (univ \ S)) := by
  classical
  have cap : ∀ p : Word n, (UGapSpin.line S G p).card ≤ 2 := by
    intro p
    by_contra! bad
    obtain ⟨a,b,c,ap,bp,cp,ab,ac,bc⟩ := two_lt_card_iff.mp bad
    have pair (u v : Word n) (hu : u ∈ UGapSpin.line S G p)
        (hv : v ∈ UGapSpin.line S G p) (ne : u ≠ v) :
        ∃ D : Pool n, D.card ≤ 1 ∧ ∀ i ∈ I, i ∉ D →
          rk u S i ≠ rk v S i ∧ rk u S i ≤ rk v S i + 1 ∧ rk v S i ≤ rk u S i + 1 := by
      obtain ⟨ug,up⟩ := mem_line.mp hu
      obtain ⟨vg,vp⟩ := mem_line.mp hv
      have uv := up.symm.trans vp
      have one : UBound.dist u v S ≤ 1 := UReverseMark.keep_one sub large fun i hi =>
        UReverseMark.reverse_common ha (gf ug) (gf vg) uv (sub hi) (test u ug i hi)
      obtain ⟨D,ds,dh⟩ := UReverseMark.steady one
      exact ⟨D,ds,fun i hi id => ⟨UReverseMark.mark_sep ha (gf ug) (gf vg) uv (sub hi)
        (test u ug i hi) ne,dh i (sub hi) id⟩⟩
    obtain ⟨D,ds,dh⟩ := pair _ _ ap bp ab
    obtain ⟨E,es,eh⟩ := pair _ _ ap cp ac
    obtain ⟨L,ls,lh⟩ := pair _ _ bp cp bc
    have miss : ¬ I ⊆ D ∪ E ∪ L := by
      intro h
      have a := card_le_card h
      have b := card_union_le D E
      have c := card_union_le (D ∪ E) L
      omega
    obtain ⟨i,hi,free⟩ := not_subset.mp miss
    simp only [mem_union,not_or] at free
    have x := dh i hi free.1.1
    have y := eh i hi free.1.2
    have z := lh i hi free.2
    omega
  exact ⟨cap,ulam_two_filling_anticode S (large.trans (card_le_card sub)) G
    (fun a af b bf => ha a (gf af) b (gf bf)) cap⟩
