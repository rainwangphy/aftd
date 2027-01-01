import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSeparateBlocks
import AFTD.Kb.Tcs.UlamSpreadOrdersLoss
import AFTD.Kb.Tcs.UlamSpreadOrdersMeet
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamSqrtConcentration
import AFTD.Kb.Tcs.UlamCommonOrderCore
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_block_orders_meet

Topic: combinatorics   Node: 2409c8d125d9

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Section 3 and the last comparison in Section 5 of the OP-4544 block argument. In particular the zero-loss test against an order on exactly t letters only requires one small exclusive part when the other one is empty.

Let t=n−d. Two nonempty families with all cross matches of length at least t fix orders on A,B with at least t shared labels, agreeing on Q in their intersection. Both have extension parameter w and density at least 2^(−L) in the fixed cylinders. Under the indicated inequalities for the block selection, the distance witness and the two exclusive parts, their fixed orders agree on at least t−4g labels of the intersection. The case g=0 is included.
-/

namespace UCross
open Finset UBound USlice UThick
open scoped Classical
private lemma price {h N w j q : ℕ} (jp : 0 < j) (jq : j ≤ q)
    (cap : 2^14*N*(h+j) ≤ w*j^2) :
    8*2^(q+1)*N.choose q*((18*q).choose q*(h+q).choose q) ≤ w^q := by
  have qp := jp.trans_le jq
  have charge : 15552*N*(h+q) ≤ w*q^2 := by
    apply Nat.le_of_mul_le_mul_right _ jp
    calc
      _ = 15552*N*((h+q)*j) := by ring
      _ ≤ 2^14*N*((h+j)*q) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
        rw [add_mul,add_mul,mul_comm q j]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ jq) le_rfl
      _ = 2^14*N*(h+j)*q := by ring
      _ ≤ w*j^2*q := Nat.mul_le_mul_right _ cap
      _ = w*(j*q)*j := by ring
      _ ≤ w*q^2*j := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul_right _ jq))
  have small : 8*2^(q+1) ≤ 32^q := by
    calc
      _ = 2^(3+(q+1)) := by rw [pow_add 2 3]; rfl
      _ ≤ 2^(5*q) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul]; norm_num
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^q*(q^q*q^q) by positivity)
  calc
    _ = 8*2^(q+1)*(N.choose q*q^q)*(((18*q).choose q*q^q)*((h+q).choose q*q^q)) := by ring
    _ ≤ 32^q*(3*N)^q*((3*(18*q))^q*(3*(h+q))^q) :=
      Nat.mul_le_mul (Nat.mul_le_mul small (quota_choose N q))
        (Nat.mul_le_mul (quota_choose _ _) (quota_choose _ _))
    _ = (15552*N*(h+q)*q)^q := by
      rw [← mul_pow,← mul_pow,← mul_pow,
        show 32*(3*N)*(3*(18*q)*(3*(h+q)))=15552*N*(h+q)*q by ring]
    _ ≤ (w*q^2*q)^q := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ charge) _
    _ = _ := by rw [show w*q^2*q=w*(q*(q*q)) by ring]; simp only [mul_pow]

def Solo {n : ℕ} (R E : Pool n) (b : Word n) (g : ℕ) (a : Word n) : Prop :=
  ∃ T ⊆ E, g < T.card ∧ ∃ Z ⊆ R, Z.card ≤ 4*T.card ∧ Same a b ((R \ Z) ∪ T)

lemma short {n w g h : ℕ} (F : Fam n) (A R E : Pool n) (b : Word n)
    (ra : R ⊆ A) (ar : (A \ R).card ≤ h) (dis : Disjoint A E)
    (cap : 2^14*E.card*(h+(g+1)) ≤ w*(g+1)^2) (fix : Uniform F A) (sp : Spread F A w) :
    8*(F.filter (Solo R E b g)).card ≤ F.card := by
  let P (a : Word n) (T : Pool n) :=
    ∃ Z ⊆ R, Z.card ≤ 4*T.card ∧ Same a b ((R \ Z) ∪ T)
  refine tail (D := E) (k := g+1) sp (fun q => (18*q).choose q*(h+q).choose q)
    P (fun q jq => price (by omega) jq cap) ?_ _ (filter_subset _ _) ?_
  · intro T _ ad _ G gf gn test
    have cheap (a) (ha : a ∈ G) :
        ∑ i ∈ range T.card, UCost.code a b T R i ≤ 17*T.card := by
      obtain ⟨Z,zr,sz,agree⟩ := test a ha
      exact (UCost.gap_bound zr agree).trans (by omega)
    obtain ⟨H,hg,hn,bd,eq⟩ := UCost.bars G gn (fun a => UCost.code a b T R)
      T.card (17*T.card) cheap
    rw [show 17*T.card+T.card=18*T.card by omega] at bd
    have ord (a) (ha : a ∈ H) : Same a b T := by
      obtain ⟨Z,_,_,agree⟩ := test a (hg ha)
      exact agree.mono subset_union_right
    have uni (a) (ha : a ∈ H) (c) (hc : c ∈ H) := fix a (gf (hg ha)) c (gf (hg hc))
    obtain ⟨K,kh,_,bc,ag⟩ := UGrow.merge H hn (A \ R) T (ad.mono_left sdiff_subset)
      (fun a ha c hc => ⟨(uni a ha c hc).mono sdiff_subset,(ord a ha).trans (ord c hc).symm⟩)
    refine ⟨K,kh.trans hg,?_,?_⟩
    · have h := Nat.choose_le_choose T.card (Nat.add_le_add_right ar T.card)
      rw [mul_assoc]
      exact bd.trans (Nat.mul_le_mul_left _ (bc.trans (Nat.mul_le_mul_right _ h)))
    intro a ha c hc
    have base := uni a (kh ha) c (kh hc)
    have out := ag a ha c hc
    have inside := UCost.recover (ad.mono_left ra) (base.mono ra)
      ((ord a (kh ha)).trans (ord c (kh hc)).symm) (UCost.decode (eq a (kh ha) c (kh hc)))
    have hinge (x) (hx : x ∈ A) (y) (hy : y ∈ T) : pos a x < pos a y ↔ pos c x < pos c y := by
      by_cases xr : x ∈ R
      · exact inside x (mem_union_left _ xr) y (mem_union_right _ hy)
      exact out x (mem_union_left _ (mem_sdiff.mpr ⟨hx,xr⟩)) y (mem_union_right _ hy)
    intro x hx y hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact base x hx y hy
    · exact hinge x hx y hy
    · by_cases eq : x = y
      · simp [eq]
      have ax : pos a x ≠ pos a y := fun h => eq (pos_inj a h)
      have cx : pos c x ≠ pos c y := fun h => eq (pos_inj c h)
      have h := hinge y hy x hx
      omega
    exact out x (mem_union_right _ hx) y (mem_union_right _ hy)
  intro a ha
  obtain ⟨T,sub,sz,co⟩ := (mem_filter.mp ha).2
  exact ⟨T,sub,dis.mono_right sub,sz,co⟩
end UCross

open UBound Finset USlice UCross

theorem ulam_block_orders_meet {n t d L w m r k h g : ℕ} (dn : n = d+t)
    (A B Q X : Pool n) (F G : Fam n) (a b : Word n) (ha : a ∈ F) (hb : b ∈ G)
    (meet : t ≤ (A ∩ B).card) (core : 2*((A ∩ B).card-t+4*g+1) ≤ h)
    (free : X = univ \ (A ∪ B)) (qs : Q ⊆ A ∩ B) (co : Same a b Q)
    (aq : A.card+h ≤ Q.card + L) (bq : B.card+h ≤ Q.card + L)
    (ca : 2^14*(B \ A).card*((A \ B).card+h+(g+1)) ≤ w*(g+1)^2)
    (cb : 2^14*(A \ B).card*((B \ A).card+h+(g+1)) ≤ w*(g+1)^2)
    (lp : 0 < L) (wp : 0 < w) (ml : 2*L ≤ m) (room : 12*X.card*L ≤ m*w)
    (log : 8*(Q.card+1) ≤ 2^L) (sm : 6*L*(512*r) ≤ w) (lg : 12*m*(512*r) ≤ X.card)
    (width : X.card < 2^r) (kl : 6*k ≤ L)
    (price : 8*(Q.card+1)*m.choose k*2^L ≤ k.factorial)
    (fa : Uniform F A) (sf : Spread F A w) (fd : n.descFactorial (n-A.card) ≤ 2^L * F.card)
    (gb : Uniform G B) (sg : Spread G B w) (gd : n.descFactorial (n-B.card) ≤ 2^L * G.card)
    (cross : ∀ c ∈ F, ∀ e ∈ G, t ≤ ulam_lcs n c e) :
    ∃ M ⊆ A ∩ B, t ≤ M.card + 4*g ∧ Same a b M := by
  classical
  by_contra bad
  have no : ¬∃ M ⊆ A ∩ B, t-4*g ≤ M.card ∧ Same a b M := by
    rintro ⟨M,sub,sz,co⟩
    exact bad ⟨M,sub,by omega,co⟩
  obtain ⟨R,sub,small,pay⟩ := USlice.core (J := (A ∩ B).card-t+4*g) (A ∩ B) a b
    ⟨by omega,by omega⟩ no
  have ra := sub.trans inter_subset_left
  have rb := sub.trans inter_subset_right
  have ar : (A \ R).card ≤ (A \ B).card+h := by
    have := card_sdiff_add_card_inter A B
    rw [card_sdiff_of_subset ra]
    omega
  have br : (B \ R).card ≤ (B \ A).card+h := by
    have u := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at u
    rw [card_sdiff_of_subset rb]
    omega
  let U := Q ∩ R
  have ur : U ⊆ R := inter_subset_right
  have uq : U ⊆ Q := inter_subset_left
  have bound : Q.card ≤ U.card+h := by
    have hi := card_le_card (union_subset qs sub)
    have eq := card_union_add_card_inter Q R
    unfold U
    omega
  have uc := card_le_card uq
  have log' : 8*(U.card+1) ≤ 2^L := by omega
  have price' : 8*(U.card+1)*m.choose k*2^L ≤ k.factorial :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 8*(U.card+1) ≤ 8*(Q.card+1)
      by omega))).trans price
  let D := F.filter (Solo R (B \ A) b g)
  let E := G.filter (Solo R (A \ B) a g)
  have df : 8*D.card ≤ F.card := UCross.short F A R (B \ A) b ra ar
    (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx) ca fa sf
  have eg : 8*E.card ≤ G.card := UCross.short G B R (A \ B) a rb br
    (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx) cb gb sg
  have ax : Disjoint A X := by
    rw [free]
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_union_left _ hx)
  have bx : Disjoint B X := by
    rw [free]
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_union_right _ hx)
  have caU (c) (hc : c ∈ F) (e) (he : e ∈ G) : Same c e U :=
    ((fa c hc a ha).mono (ur.trans ra)).trans
      ((co.mono uq).trans ((gb b hb e he).mono (ur.trans rb)))
  obtain ⟨c,hc,e,he,sep⟩ := ulam_separate_blocks A B U X F G D E ⟨a,ha⟩ ⟨b,hb⟩
    (by omega) (by omega)
    (ur.trans ra) (by omega) ax (ur.trans rb) (by omega) bx
    lp wp ml room log' sm lg width kl price' fa sf fd gb sg gd caU
  obtain ⟨cf,cd⟩ := mem_sdiff.mp hc
  obtain ⟨eg',ed⟩ := mem_sdiff.mp he
  obtain ⟨V,du,dc,same⟩ := deletion c e univ
  have le : n-d ≤ ulam_lcs n c e := by have := cross c cf e eg'; omega
  have upper := dist_of_lcs le
  let M := univ \ V
  have big : t ≤ M.card := by
    unfold M
    rw [card_sdiff_of_subset du,card_univ,Fintype.card_fin]
    omega
  have align : Same a b (M ∩ (A ∩ B)) := by
    have la : M ∩ (A ∩ B) ⊆ A := inter_subset_right.trans inter_subset_left
    have lb : M ∩ (A ∩ B) ⊆ B := inter_subset_right.trans inter_subset_right
    exact ((fa a ha c cf).mono la).trans
      ((same.mono inter_subset_left).trans ((gb e eg' b hb).mono lb))
  let Y := M \ (A ∩ B)
  have low : 4*g < Y.card := by
    by_contra! few
    have := card_sdiff_add_card_inter M (A ∩ B)
    unfold Y at few
    exact bad ⟨_,inter_subset_right,by omega,align⟩
  have debt : (R \ M).card < Y.card := pay M (by omega) align
  have drop : 2*(M ∩ X).card < Y.card := (sep M same).trans_lt
    ((card_le_card (sdiff_subset_sdiff ur (Subset.refl M))).trans_lt debt)
  have sub' : Y ⊆ (M ∩ X) ∪ (M ∩ (B \ A)) ∪ (M ∩ (A \ B)) := by
    rw [free]
    intro x hx
    simp only [Y,mem_sdiff,mem_union,mem_inter,mem_univ] at hx ⊢
    tauto
  have count := (card_le_card sub').trans (card_union_le _ _)
  have sum := card_union_le (M ∩ X) (M ∩ (B \ A))
  have choice : Y.card ≤ 4*(M ∩ (B \ A)).card ∨ Y.card ≤ 4*(M ∩ (A \ B)).card := by omega
  have keep : R \ (R \ M) ⊆ M := by
    intro x hx
    by_contra h
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  rcases choice with u|v
  · apply cd
    refine mem_filter.mpr ⟨cf,M ∩ (B \ A),inter_subset_right,?_,R \ M,sdiff_subset,?_,?_⟩
    · omega
    · omega
    exact (same.mono (union_subset keep inter_subset_left)).trans
      ((gb e eg' b hb).mono (union_subset (sdiff_subset.trans rb) (inter_subset_right.trans sdiff_subset)))
  apply ed
  refine mem_filter.mpr ⟨eg',M ∩ (A \ B),inter_subset_right,?_,R \ M,sdiff_subset,?_,?_⟩
  · omega
  · omega
  exact (same.symm.mono (union_subset keep inter_subset_left)).trans
    ((fa c cf a ha).mono (union_subset (sdiff_subset.trans ra) (inter_subset_right.trans sdiff_subset)))
