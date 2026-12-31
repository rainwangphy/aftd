import AFTD.Prelude
import AFTD.Kb.Tcs.UlamWeightedPairCharge
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamPartialWordCount
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamRarePositionCharge

/-!
# ulam_small_deletion_encoding

Topic: combinatorics   Node: 204b4d6a7f10

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 of arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to improve it. Helper for ulam_cubic_structure. It replaces the second maximization over partial words by a direct encoding against the first two anchors.

Take positive n,d, a nonempty family F of permutations, fixed anchors a,b, a set J of size at most 4d including their rare sets with agreement outside J, and a heavy pool P of size at most 1024d². Each row i has a valid rare-label split Qi,Hi of sizes q,h with q+2h+k=d. Each label has at most 4096d² fixed position choices in rows where it is nonrare. Minimum deletions Aᵢ,Bᵢ against the anchors that include both rare sets have size at most d. Suppose the following counts are constant over i. There are y labels of Aᵢ∪Bᵢ outside J∪Hi, v labels of Aᵢ∩Bᵢ outside Qi∪Hi, and the smaller deletion set off J∪Qi∪Hi has size p≤d. For w=|J∖Rₐ|+|J∖Rᵦ|, the bound is 2^(7h)|F| ≤ 2^256 n^(q+2h+p) 2^(w+2p) (16384d²)^(y−p) 4^(h+k) (16384d³)^v.
-/

namespace UBound
open Finset

private def nearBand {n : ℕ} (a : Word n) (d : ℕ) (y : Fin n) : Pool n :=
  univ.filter fun x => pos a x ≤ pos a y + 8*d ∧ pos a y ≤ pos a x + 8*d

private lemma nearBand_card {n : ℕ} (a : Word n) (d : ℕ) (y : Fin n) :
    (nearBand a d y).card ≤ 16*d+1 := by
  have sub : (nearBand a d y).image (pos a) ⊆
      Icc (pos a y - 8*d) (pos a y + 8*d) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨hi,lo⟩ := (mem_filter.mp hx).2
    exact mem_Icc.mpr ⟨by omega,hi⟩
  have inj : Function.Injective (pos a) := fun _ _ h => pos_inj a h
  have h := card_le_card sub
  rw [card_image_of_injective _ inj, Nat.card_Icc] at h
  omega

private lemma near_shift {i j d : ℕ} (h : Nat.dist i j ≤ d) : i ≤ j + d ∧ j ≤ i + d := by
  unfold Nat.dist at h
  omega

-- A deleted symbol outside W and R is retained in the comparison with b.
-- Its rank moves by at most 7d, and a retained symbol of W moves by at most d.
lemma nearby {n d : ℕ} (a b : Word n) (W : Pool n) (hd : 0 < d)
    (hw : W.card ≤ 6*d) (ag : Same a b (univ \ W)) :
    ∃ X : Pool n, X.card ≤ 512*d^2 ∧ ∀ (c : Word n) (R A B : Pool n),
      R.card ≤ d → R ⊆ A → A.card ≤ d → B.card ≤ d →
      Same a c (univ \ A) → Same b c (univ \ B) →
      (∀ D : Pool n, R ⊆ D → Same a c (univ \ D) → A.card ≤ D.card) →
      B ⊆ W ∪ R → A ⊆ W ∪ R ∪ X := by
  let X := W.biUnion (nearBand a d)
  have xs : X.card ≤ 512*d^2 := by
    calc
      X.card ≤ ∑ y ∈ W, (nearBand a d y).card := card_biUnion_le
      _ ≤ ∑ _y ∈ W, (16*d+1) := sum_le_sum fun y _ => nearBand_card a d y
      _ = W.card * (16*d+1) := by simp
      _ ≤ (6*d)*(17*d) := Nat.mul_le_mul hw (by omega)
      _ ≤ _ := by nlinarith
  refine ⟨X,xs,?_⟩
  intro c R A B _ ra ha hb ac bc minimal sub x xa
  by_contra outside
  have xw : x ∉ W := fun e => outside (mem_union_left _ (mem_union_left _ e))
  have xr : x ∉ R := fun e => outside (mem_union_left _ (mem_union_right _ e))
  have xb : x ∉ B := fun e => (mem_union.mp (sub e)).elim xw xr
  have sw : x ∈ univ \ W := mem_sdiff.mpr ⟨mem_univ _,xw⟩
  have sb : x ∈ univ \ B := mem_sdiff.mpr ⟨mem_univ _,xb⟩
  have small (T : Pool n) : (univ \ (univ \ T)).card ≤ T.card := by
    apply card_le_card
    intro i hi
    simp at hi
    exact hi
  have pair (y : Fin n) (hy : y ∈ univ \ A) :
      (pos a x < pos a y ↔ pos c x < pos c y) ∧
      (pos a y < pos a x ↔ pos c y < pos c x) := by
    by_cases yw : y ∈ W
    · have far : ¬ (pos a x ≤ pos a y + 8*d ∧ pos a y ≤ pos a x + 8*d) :=
        fun e => outside (mem_union_right _
          (mem_biUnion.mpr ⟨y,yw,mem_filter.mpr ⟨mem_univ _,e⟩⟩))
      have abx := near_shift (forced ag ((small W).trans hw) sw)
      have bcx := near_shift (forced bc ((small B).trans hb) sb)
      have acy := near_shift (forced ac ((small A).trans ha) hy)
      omega
    have yr : y ∉ R := fun e => (mem_sdiff.mp hy).2 (ra e)
    have yb : y ∉ B := fun e => (mem_union.mp (sub e)).elim yw yr
    have tw : y ∈ univ \ W := mem_sdiff.mpr ⟨mem_univ _,yw⟩
    have tb : y ∈ univ \ B := mem_sdiff.mpr ⟨mem_univ _,yb⟩
    exact ⟨(ag x sw y tw).trans (bc x sb y tb), (ag y tw x sw).trans (bc y tb x sb)⟩
  have kept : R ⊆ A.erase x :=
    fun _ hi => mem_erase.mpr ⟨fun e => xr (e ▸ hi), ra hi⟩
  have restore : Same a c (univ \ A.erase x) := by
    have cases' (i : Fin n) (hi : i ∈ univ \ A.erase x) : i = x ∨ i ∈ univ \ A := by
      by_cases e : i = x
      · exact Or.inl e
      exact Or.inr (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hi).2 (mem_erase.mpr ⟨e,h⟩)⟩)
    intro i hi j hj
    rcases cases' i hi with rfl | ia
    · rcases cases' j hj with rfl | ja
      · simp
      exact (pair j ja).1
    rcases cases' j hj with rfl | ja
    · exact (pair i ia).2
    exact ac i ia j ja
  exact (card_erase_lt_of_mem xa).not_ge (minimal _ kept restore)

end UBound

namespace UBound
open Finset

private lemma fix_record_parts {n : ℕ} (L W D U : Pool n)
    (sub : L ⊆ U) (out : U \ W ⊆ D) :
    U = L ∪ (U ∩ ((W \ L) ∪ D)) := by
  ext x
  have h₁ : x ∈ L → x ∈ U := fun h => sub h
  have h₂ : x ∈ U → x ∉ W → x ∈ D := fun hu hw => out (mem_sdiff.mpr ⟨hu, hw⟩)
  simp only [mem_union, mem_inter, mem_sdiff]
  tauto

lemma fix_records {n w r m : ℕ} (F : Fam n) (A B : Word n → Pool n) (L M W X : Pool n)
    (ne : F.Nonempty) (hm : 0 < m) (width : (W \ L).card + (W \ M).card ≤ w)
    (pool : X.card ≤ m)
    (inc : ∀ a ∈ F, L ⊆ A a ∧ M ⊆ B a ∧ (A a ∪ B a) \ W ⊆ X)
    (size : ∀ a ∈ F, ((A a ∪ B a) \ W).card ≤ r) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ (2^w * (8*m)^r) * G.card ∧
      ∀ a ∈ G, ∀ b ∈ G, A a = A b ∧ B a = B b := by
  let outside (a : Word n) := (A a ∪ B a) \ W
  have inside (a : Word n) (ha : a ∈ F) : outside a ∈ atMost X r :=
    atMost_mem (inc a ha).2.2 (size a ha)
  obtain ⟨D, _, K, kf, nk, boundK, eq⟩ :=
    pin F ne outside _ inside (atMost_bound X r m hm pool)
  have ds : D.card ≤ r := by
    obtain ⟨a, ha⟩ := nk
    rw [← eq a ha]
    exact size a (kf ha)
  let P := (W \ L) ∪ D
  let Q := (W \ M) ∪ D
  have total : P.card + Q.card ≤ w + 2*r := by
    have hp := card_union_le (W \ L) D
    have hq := card_union_le (W \ M) D
    unfold P Q
    omega
  let tag (a : Word n) := (A a ∩ P, B a ∩ Q)
  have tags (a : Word n) (_ha : a ∈ K) : tag a ∈ P.powerset ×ˢ Q.powerset :=
    mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  have small : (P.powerset ×ˢ Q.powerset).card ≤ 2^w * 4^r := by
    rw [card_product, card_powerset, card_powerset, ← pow_add]
    calc
      _ ≤ 2^(w + 2*r) := Nat.pow_le_pow_right (by decide) total
      _ = 2^w * 4^r := by rw [pow_add, pow_mul, show (2 : ℕ)^2 = 4 by decide]
  obtain ⟨val, _, G, gk, ng, boundG, same⟩ := pin K nk tag _ tags small
  have gf : G ⊆ F := gk.trans kf
  refine ⟨G, gf, ng, ?_, ?_⟩
  · calc
      F.card ≤ (2*m)^r * K.card := boundK
      _ ≤ (2*m)^r * ((2^w * 4^r) * G.card) := Nat.mul_le_mul_left _ boundG
      _ = (2^w * (8*m)^r) * G.card := by
        rw [show 8*m = 2*m*4 by ring, mul_pow (2*m) 4 r]
        ring
  have partA (a : Word n) (ha : a ∈ G) : A a = L ∪ (A a ∩ P) := by
    refine fix_record_parts L W D _ (inc a (gf ha)).1 ?_
    rw [← eq a (gk ha)]
    exact sdiff_subset_sdiff subset_union_left Subset.rfl
  have partB (a : Word n) (ha : a ∈ G) : B a = M ∪ (B a ∩ Q) := by
    refine fix_record_parts M W D _ (inc a (gf ha)).2.1 ?_
    rw [← eq a (gk ha)]
    exact sdiff_subset_sdiff subset_union_right Subset.rfl
  intro a ha b hb
  have e : A a ∩ P = A b ∩ P ∧ B a ∩ Q = B b ∩ Q :=
    Prod.mk.inj ((same a ha).trans (same b hb).symm)
  exact ⟨(partA a ha).trans (by rw [e.1]; exact (partA b hb).symm),
    (partB a ha).trans (by rw [e.2]; exact (partB b hb).symm)⟩

end UBound

namespace UBound
open Finset

-- When the base doubles, pay for the extra factor of two in each of the
-- first 2^(j+1) steps. After that, the factorial grows at least as fast.
private lemma pinH_dyadic (j h : ℕ) :
    ((2 : ℕ)^j)^h ≤ 2^(2^(j+1) : ℕ) * h.factorial := by
  induction j generalizing h with
  | zero =>
    rw [pow_zero, one_pow]
    exact Nat.mul_pos (by positivity) (Nat.factorial_pos h)
  | succ j ih =>
    have early (s : ℕ) (hs : s ≤ 2^(j+1)) :
        ((2 : ℕ)^(j+1))^s ≤ 2^(2^(j+1+1) : ℕ) * s.factorial := by
      calc
        ((2 : ℕ)^(j+1))^s = 2^s * (2^j)^s := by rw [pow_succ' 2 j, mul_pow]
        _ ≤ 2^(2^(j+1) : ℕ) * (2^(2^(j+1) : ℕ) * s.factorial) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs) (ih s)
        _ = _ := by rw [← mul_assoc, ← pow_add, ← two_mul, ← pow_succ' 2 (j+1)]
    induction h with
    | zero => exact early 0 (Nat.zero_le _)
    | succ h prev =>
      by_cases hs : h+1 ≤ 2^(j+1)
      · exact early (h+1) hs
      calc
        ((2 : ℕ)^(j+1))^(h+1) = (2^(j+1))^h * 2^(j+1) := pow_succ _ _
        _ ≤ (2^(2^(j+1+1) : ℕ) * h.factorial) * (h+1) :=
          Nat.mul_le_mul prev (lt_of_not_ge hs).le
        _ = _ := by rw [Nat.factorial_succ]; ring

lemma pinH_extra {n h : ℕ} (F : Fam n) (hn : F.Nonempty) (H : Word n → Pool n)
    (he : ∀ a ∈ F, (H a).card = h) :
    ∃ L : Pool n, L.card = h ∧ ∃ G ⊆ F,
      G.Nonempty ∧ 2^(7*h)*F.card ≤ 2^256*n^h*G.card ∧ ∀ a ∈ G, H a = L := by
  have size : ((univ : Pool n).powersetCard h).card ≤ n.choose h := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  obtain ⟨L, hl, G, gf, gn, bd, val⟩ := pin F hn H ((univ : Pool n).powersetCard h)
    (fun a ha => mem_powersetCard.mpr ⟨subset_univ _, he a ha⟩) size
  refine ⟨L, (mem_powersetCard.mp hl).2, G, gf, gn, ?_, val⟩
  have fac : 2^(7*h) ≤ 2^256 * h.factorial := by
    rw [pow_mul]
    exact pinH_dyadic 7 h
  have mult : 2^(7*h)*n.choose h ≤ 2^256*n^h := by
    refine (Nat.mul_le_mul_right _ fac).trans ?_
    rw [mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  calc
    2^(7*h)*F.card ≤ 2^(7*h)*(n.choose h*G.card) := Nat.mul_le_mul_left _ bd
    _ = (2^(7*h)*n.choose h)*G.card := (mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ mult

end UBound

namespace UBound
open Finset
variable {n d k h q w y v p : ℕ}

lemma records3 (F : Fam n) (A B Q : Word n → Pool n) (H L M J Z X : Pool n)
    (hd : 0 < d) (ne : F.Nonempty) (js : width3 J L M = w)
    (pool : X.card ≤ 2048*d^2) (zp : Z.card = p)
    (ra : ∀ i ∈ F, L ⊆ A i ∧ M ⊆ B i ∧ Q i ∪ H ⊆ A i ∩ B i)
    (et : ∀ i ∈ F, (extras3 (A i) (B i) J H).card = y)
    (zs : ∀ i ∈ F, smaller (A i) (B i) J (Q i ∪ H) = Z)
    (reg : ∀ i ∈ F, (A i ∪ B i) \ (J ∪ H ∪ Z) ⊆ X) :
    ∃ G ⊆ F, G.Nonempty ∧
      F.card ≤ 2^(w+2*p) * (16384*d^2)^(y-p) * G.card ∧
      ∀ i ∈ G, ∀ j ∈ G, A i = A j ∧ B i = B j := by
  have less (I : Pool n) : ((J ∪ H ∪ Z) \ (I ∪ H)).card ≤ (J \ I).card+p := by
    have inc : (J ∪ H ∪ Z) \ (I ∪ H) ⊆ (J \ I) ∪ Z := by
      intro x hx
      simp at hx ⊢
      tauto
    rw [← zp]
    exact (card_le_card inc).trans (card_union_le _ _)
  have wd : ((J ∪ H ∪ Z) \ (L ∪ H)).card + ((J ∪ H ∪ Z) \ (M ∪ H)).card ≤ w+2*p := by
    have := less L
    have := less M
    unfold width3 at js
    omega
  have bound (i : Word n) (hi : i ∈ F) : ((A i ∪ B i) \ (J ∪ H ∪ Z)).card ≤ y-p := by
    have ze : Z ⊆ extras3 (A i) (B i) J H := by
      rw [← zs i hi]
      exact smaller_sub subset_union_right
    have he : (A i ∪ B i) \ (J ∪ H ∪ Z) = extras3 (A i) (B i) J H \ Z := by
      ext x
      simp [extras3]
      tauto
    rw [he,card_sdiff_of_subset ze,et i hi,zp]
  have incl (i : Word n) (hi : i ∈ F) :
      L ∪ H ⊆ A i ∧ M ∪ H ⊆ B i ∧ (A i ∪ B i) \ (J ∪ H ∪ Z) ⊆ X := by
    obtain ⟨la,mb,sub⟩ := ra i hi
    exact ⟨union_subset la (Subset.trans subset_union_right (sub.trans inter_subset_left)),
      union_subset mb (Subset.trans subset_union_right (sub.trans inter_subset_right)),reg i hi⟩
  rw [show 16384*d^2 = 8*(2048*d^2) by ring]
  exact fix_records F A B (L ∪ H) (M ∪ H) _ _ ne (by positivity) wd pool incl bound

lemma shrink3 (F : Fam n) (a b : Word n) (A B Q : Word n → Pool n) (H J Z P : Pool n)
    (hd : 0 < d) (hj : J.card ≤ 4*d) (hz : Z.card ≤ d) (hp : P.card ≤ 1024*d^2)
    (ag : Same a b (univ \ J))
    (spec : ∀ i ∈ F, Q i ⊆ P ∧
      (A i).card ≤ d ∧ (B i).card ≤ d ∧ Same a i (univ \ A i) ∧ Same b i (univ \ B i) ∧
      (∃ R ⊆ J ∪ (Q i ∪ H), R ⊆ A i ∧ Q i ∪ H ⊆ R ∧
        ∀ D : Pool n, R ⊆ D → Same a i (univ \ D) → (A i).card ≤ D.card) ∧
      (∃ R ⊆ J ∪ (Q i ∪ H), R ⊆ B i ∧ Q i ∪ H ⊆ R ∧
        ∀ D : Pool n, R ⊆ D → Same b i (univ \ D) → (B i).card ≤ D.card))
    (zs : ∀ i ∈ F, smaller (A i) (B i) J (Q i ∪ H) = Z) :
    ∃ X : Pool n, X.card ≤ 2048*d^2 ∧
      ∀ i ∈ F, (A i ∪ B i) \ (J ∪ H ∪ Z) ⊆ X := by
  have sz : (J ∪ Z).card ≤ 6*d := (card_union_le _ _).trans (by omega)
  have ab : Same a b (univ \ (J ∪ Z)) :=
    ag.mono (sdiff_subset_sdiff Subset.rfl subset_union_left)
  obtain ⟨X,sx,ax⟩ := nearby a b _ hd sz ab
  obtain ⟨Y,sy,by'⟩ := nearby b a _ hd sz ab.symm
  refine ⟨P ∪ X ∪ Y,?_,?_⟩
  · have := card_union_le P X
    have := card_union_le (P ∪ X) Y
    omega
  intro i hi
  obtain ⟨ip,al,bl,ac,bc,⟨R,rr,ra,rq,ar⟩,⟨S,ss,sb,sq,bs⟩⟩ := spec i hi
  have key (D : Pool n) (e : outside D J (Q i ∪ H) = Z) : D ⊆ (J ∪ Z) ∪ (Q i ∪ H) := by
    rw [← e]
    intro x hx
    simp [outside]
    tauto
  intro x hx
  have ix : x ∈ Q i → x ∈ P := fun h => ip h
  have rx : x ∈ R → x ∈ J ∪ (Q i ∪ H) := fun h => rr h
  have sx' : x ∈ S → x ∈ J ∪ (Q i ∪ H) := fun h => ss h
  rcases smaller_spec (A i) (B i) J (Q i ∪ H) with e|e
  · have sm := key (A i) (e.symm.trans (zs i hi))
    have big := by' i S (B i) (A i) ((card_le_card sb).trans bl) sb bl al bc ac bs
      (sm.trans (union_subset_union Subset.rfl sq))
    have ca : x ∈ A i → x ∈ (J ∪ Z) ∪ (Q i ∪ H) := fun h => sm h
    have cb : x ∈ B i → x ∈ (J ∪ Z) ∪ S ∪ Y := fun h => big h
    clear * - ca cb sx' hx ix
    simp at ca cb sx' hx ⊢
    tauto
  have sm := key (B i) (e.symm.trans (zs i hi))
  have big := ax i R (A i) (B i) ((card_le_card ra).trans al) ra al bl ac bc ar
    (sm.trans (union_subset_union Subset.rfl rq))
  have cb : x ∈ B i → x ∈ (J ∪ Z) ∪ (Q i ∪ H) := fun h => sm h
  have ca : x ∈ A i → x ∈ (J ∪ Z) ∪ R ∪ X := fun h => big h
  clear * - ca cb rx hx ix
  simp at ca cb rx hx ⊢
  tauto

end UBound

namespace UBound
open Finset
variable {n d k h q w y v p : ℕ}

lemma fiber3 (F : Fam n) (a b : Word n) (A B Q : Word n → Pool n) (H : Pool n)
    (options : Fin n → Finset ℕ)
    (hd : 0 < d) (hn : 0 < n) (ne : F.Nonempty) (hh : H.card = h)
    (eq : q+2*h+k = d)
    (cap : ∀ i ∈ F, (A i).card ≤ d ∧ (B i).card ≤ d ∧ Same a i (univ \ A i) ∧
      Same b i (univ \ B i))
    (vg : ∀ i ∈ F, (Q i).card = q ∧ Disjoint (Q i) H ∧ Q i ∪ H ⊆ A i ∩ B i ∧
      (visible (A i) (B i) (Q i ∪ H)).card = v)
    (const : ∀ i ∈ F, ∀ j ∈ F, A i = A j ∧ B i = B j)
    (osl : ∀ x, (options x).card ≤ 4096*d^2)
    (opt : ∀ i ∈ F, ∀ x ∉ Q i ∪ H, pos i x ∈ options x) :
    F.card ≤ 4^(h+k) * ((16384*d^3)^v * n^(q+h)) := by
  obtain ⟨c,hc⟩ := id ne
  have l := (cap c hc).1
  have r := (cap c hc).2.1
  obtain ⟨qc,dis,sub,vis⟩ := vg c hc
  have isz : (A c ∩ B c).card = q+h+v := by
    have inc := card_le_card sub
    unfold visible at vis
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,qc,hh] at vis
    rw [card_union_of_disjoint dis,qc,hh] at inc
    omega
  have al := card_sdiff_add_card_inter (A c) (B c)
  have bl := card_sdiff_add_card_inter (B c) (A c)
  rw [inter_comm] at bl
  have both (i : Word n) (hi : i ∈ F) :
      Same a i (univ \ A c) ∧ Same b i (univ \ B c) := by
    rw [(const c hc i hi).1,(const c hc i hi).2]
    exact (cap i hi).2.2
  obtain ⟨G,gf,gn,gs,co⟩ := ulam_merge_orders F (A c) (B c) univ (u := h+k) ne
    (by omega) (by omega) (fun i hi j hj =>
      ⟨(both i hi).1.symm.trans (both j hj).1,(both i hi).2.symm.trans (both j hj).2⟩)
  let E := (A c ∩ B c) \ H
  have eh : E.card = q+v := by
    unfold E
    rw [card_sdiff_of_subset (Subset.trans subset_union_right sub),isz,hh]
    omega
  have ea : E.card ≤ 3*d := by
    have := card_le_card (show A c ∩ B c ⊆ A c from inter_subset_left)
    omega
  have info (i : Word n) (hi : i ∈ G) : Q i ⊆ E ∧ (Q i).card = q := by
    obtain ⟨qi,di,si,_⟩ := vg i (gf hi)
    refine ⟨?_,qi⟩
    unfold E
    rw [(const c hc i (gf hi)).1,(const c hc i (gf hi)).2]
    exact fun x hx => mem_sdiff.mpr
      ⟨si (mem_union_left _ hx),disjoint_left.mp di hx⟩
  have same (i : Word n) (hi : i ∈ G) (j : Word n) (hj : j ∈ G) :
      Same i j ((univ \ H) \ E) :=
    (co i hi j hj).mono (by intro x hx; simp [E] at hx ⊢; tauto)
  exact gs.trans (Nat.mul_le_mul_left _ (restored G Q H E options hd hn gn hh ea eh
    info same osl (fun i hi => opt i (gf hi))))

end UBound

namespace UBound
open Finset
variable {n d k h q y v p : ℕ}

end UBound

open Finset UBound

theorem ulam_small_deletion_encoding {n d k h q y v p : ℕ}
    (F : Fam n) (a b : Word n) (A B Q H : Word n → Pool n) (J P : Pool n)
    (options : Fin n → Finset ℕ) (hd : 0 < d) (hn : 0 < n) (ne : F.Nonempty)
    (eq : q+2*h+k = d) (pd : p ≤ d)
    (hj : J.card ≤ 4*d) (hp : P.card ≤ 1024*d^2)
    (aj : rareSet Q H a ⊆ J) (bj : rareSet Q H b ⊆ J) (ag : Same a b (univ \ J))
    (ta : ∀ i ∈ F, Tight Q H a i (A i)) (tb : ∀ i ∈ F, Tight Q H b i (B i))
    (cap : ∀ i ∈ F, (A i).card ≤ d ∧ (B i).card ≤ d)
    (vg : ∀ i ∈ F, valid Q H P d i ∧ (Q i).card = q ∧ (H i).card = h)
    (numbers : ∀ i ∈ F, (extras3 (A i) (B i) J (H i)).card = y ∧
      (visible (A i) (B i) (rareSet Q H i)).card = v ∧
      (smaller (A i) (B i) J (rareSet Q H i)).card = p)
    (osl : ∀ x, (options x).card ≤ 4096*d^2)
    (opt : ∀ i ∈ F, ∀ x ∉ Q i ∪ H i, pos i x ∈ options x) :
    let w := width3 J (rareSet Q H a) (rareSet Q H b)
    2^(7*h) * F.card ≤ 2^256*n^h * (n^p * (2^(w+2*p) * (16384*d^2)^(y-p) *
      (4^(h+k) * ((16384*d^3)^v * n^(q+h))))) := by
  classical
  intro w
  obtain ⟨D,de,I,if',ine,isz,ie⟩ := pinH_extra F ne H (h := h) (fun i hi => (vg i hi).2.2)
  let chooseZ (i : Word n) := smaller (A i) (B i) J (rareSet Q H i)
  have sz : ((univ : Pool n).powersetCard p).card ≤ n^p := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  obtain ⟨Z,hz,K,ki,kn,ks,ke⟩ := pin I ine chooseZ _ (fun i hi =>
    mem_powersetCard.mpr ⟨subset_univ _,(numbers i (if' hi)).2.2⟩) sz
  have kf := ki.trans if'
  have zp := (mem_powersetCard.mp hz).2
  have zs (i : Word n) (hi : i ∈ K) : smaller (A i) (B i) J (Q i ∪ D) = Z := by
    rw [← ie i (ki hi)]
    exact ke i hi
  obtain ⟨X,xs,xg⟩ := shrink3 K a b A B Q D J Z P hd hj (zp.le.trans pd) hp ag (by
    intro i hi
    have fi := kf hi
    have e := ie i (ki hi)
    have ac := ta i fi
    have bc := tb i fi
    rw [← e]
    exact ⟨(vg i fi).1.1,(cap i fi).1,(cap i fi).2,ac.2.1,bc.2.1,
      ⟨coverSet Q H a i,union_subset_union aj Subset.rfl,ac.1,subset_union_right,ac.minimal⟩,
      ⟨coverSet Q H b i,union_subset_union bj Subset.rfl,bc.1,subset_union_right,bc.minimal⟩⟩) zs
  have inc (i : Word n) (hi : i ∈ K) : rareSet Q H a ⊆ A i ∧ rareSet Q H b ⊆ B i ∧
      Q i ∪ D ⊆ A i ∩ B i := by
    have ac := ta i (kf hi)
    have bc := tb i (kf hi)
    rw [← ie i (ki hi)]
    exact ⟨Subset.trans subset_union_left ac.1,Subset.trans subset_union_left bc.1,
      subset_inter (Subset.trans subset_union_right ac.1) (Subset.trans subset_union_right bc.1)⟩
  have extY (i : Word n) (hi : i ∈ K) : (extras3 (A i) (B i) J D).card = y := by
    rw [← ie i (ki hi)]
    exact (numbers i (kf hi)).1
  obtain ⟨G,gk,gn,gs,ge⟩ := records3 K A B Q D _ _ J Z X hd kn (rfl : width3 J
    (rareSet Q H a) (rareSet Q H b) = w) xs zp inc extY zs xg
  have gf := gk.trans kf
  have f := fiber3 G a b A B Q D options hd hn gn de eq
    (fun i hi => ⟨(cap i (gf hi)).1,(cap i (gf hi)).2,(ta i (gf hi)).2.1,(tb i (gf hi)).2.1⟩)
    (v := v) (by
      intro i hi
      have vi := vg i (gf hi)
      refine ⟨vi.2.1,?_,(inc i (gk hi)).2.2,?_⟩
      · rw [← ie i (ki (gk hi))]
        exact (vi.1.2.1.mono_right vi.1.1).symm
      rw [← ie i (ki (gk hi))]
      exact (numbers i (gf hi)).2.1) ge osl (fun i hi => by
        rw [← ie i (ki (gk hi))]
        exact opt i (gf hi))
  exact isz.trans (Nat.mul_le_mul_left _ (ks.trans (Nat.mul_le_mul_left _
    (gs.trans (Nat.mul_le_mul_left _ f)))))
