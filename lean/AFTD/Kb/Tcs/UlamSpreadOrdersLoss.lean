import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSpreadOrdersMeet
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamSqrtConcentration
import AFTD.Kb.Tcs.UlamCommonOrderCore
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_spread_orders_loss

Topic: combinatorics   Node: 59aafbd21757

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Counting in crowded gaps for Section 2 of the OP-4544 local argument. Unlike ulam_spread_orders_meet this allows d much larger than t at a cost in match length.

Let n=d+t and k,w>0. Two nonempty families each fix an order on at most t+J labels, with at least t shared labels. In each family any prescribed extension by m more labels occurs in at most a 1/w^m fraction. Suppose every cross pair agrees in order on t labels. If 2^13 d ≤ wk and 2^12(3J+8k+2)^2(w+16d) ≤ w^2 k^2, then the two fixed orders agree on at least t−4k of their shared labels.
-/

namespace UThick

lemma quota_choose (a q : ℕ) : a.choose q * q^q ≤ (3*a)^q := by
  have power : q^q ≤ 3^q * q.factorial := by
    have e : Real.exp (q : ℝ) ≤ (3:ℝ)^q := by
      rw [← Real.exp_one_pow q]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    have ratio := (Real.pow_div_factorial_le_exp (q : ℝ) (Nat.cast_nonneg q) q).trans e
    have le := (div_le_iff₀ (show (0:ℝ) < q.factorial by positivity)).mp ratio
    exact_mod_cast le
  have choose : a.choose q * q.factorial ≤ a^q := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  calc
    _ ≤ a.choose q * (3^q * q.factorial) := Nat.mul_le_mul_left _ power
    _ = 3^q * (a.choose q * q.factorial) := by ring
    _ ≤ 3^q * a^q := Nat.mul_le_mul_left _ choose
    _ = _ := (mul_pow _ _ _).symm

private lemma quota_pair {a b w q : ℕ} (qp : 0 < q) (cap : 288*a*b ≤ w*q^2) :
    8*2^(q+1)*a.choose q*b.choose q ≤ w^q := by
  have small : 8*2^(q+1) ≤ 32^q := by
    calc
      _ = 2^(3+(q+1)) := by rw [pow_add 2 3]; rfl
      _ ≤ 2^(5*q) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul]; norm_num
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^q*q^q by positivity)
  calc
    _ = 8*2^(q+1)*(a.choose q*q^q)*(b.choose q*q^q) := by ring
    _ ≤ 32^q*(3*a)^q*(3*b)^q :=
      Nat.mul_le_mul (Nat.mul_le_mul small (quota_choose a q)) (quota_choose b q)
    _ = (288*a*b)^q := by
      rw [← mul_pow, ← mul_pow, show 32*(3*a)*(3*b) = 288*a*b by ring]
    _ ≤ (w*q^2)^q := Nat.pow_le_pow_left cap _
    _ = _ := by rw [pow_two, mul_pow, mul_pow]

lemma regular_price {d w k q : ℕ} (kp : 0 < k) (kq : k ≤ q)
    (cap : 2^13*d ≤ w*k) :
    8*2^(q+1)*d.choose q*(18*q).choose q ≤ w^q := by
  refine quota_pair (kp.trans_le kq) ?_
  calc
    288*d*(18*q) = (5184*d)*q := by ring
    _ ≤ (w*k)*q := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right d (show 5184 ≤ 2^13 by decide)).trans cap)
    _ ≤ (w*q)*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ kq)
    _ = _ := by ring

lemma marked_price {d w h k N q : ℕ} (wp : 0 < w) (kp : 0 < k) (kq : k ≤ q)
    (kh : k ≤ h) (count : w*N ≤ h*(w+16*d))
    (cap : 2^12*h^2*(w+16*d) ≤ w^2*k^2) :
    8*2^(q+1)*N.choose q*(2*h+q).choose q ≤ w^q := by
  refine quota_pair (kp.trans_le kq) ?_
  have geom : k^2*(2*h+q) ≤ 3*h*q^2 := by
    calc
      _ = 2*h*k^2 + (k*k)*q := by ring
      _ ≤ 2*h*q^2 + (h*q)*q := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left kq _))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul kh kq))
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < w*k^2 by positivity)
  calc
    _ = 288*(w*N)*(k^2*(2*h+q)) := by ring
    _ ≤ 288*(h*(w+16*d))*(3*h*q^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ count) geom
    _ = (864*h^2*(w+16*d))*q^2 := by ring
    _ ≤ (2^12*h^2*(w+16*d))*q^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (show 864 ≤ 2^12 by decide)))
    _ ≤ (w^2*k^2)*q^2 := Nat.mul_le_mul_right _ cap
    _ = _ := by ring

end UThick

namespace UThick
open Finset UBound USlice

-- Compress the marked gaps to consecutive indices. Adding the rank within T
-- makes the slot sequence strictly increasing, as in UGrow.merge.
lemma marked_order {n h : ℕ} (F : Fam n) (A T : Pool n) (O : Finset ℕ)
    (ne : F.Nonempty) (dis : Disjoint A T) (small : O.card ≤ 2*h)
    (fixA : Uniform F A) (fixT : Uniform F T)
    (marked : ∀ a ∈ F, ∀ x ∈ T, rk a A x ∈ O) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ (2*h+T.card).choose T.card * G.card ∧
      Uniform G (A ∪ T) := by
  classical
  let idx (i : ℕ) := (O.filter fun j => j < i).card
  have mono : Monotone idx := by
    intro i j ij
    exact card_le_card fun _ hu =>
      mem_filter.mpr ⟨(mem_filter.mp hu).1,lt_of_lt_of_le (mem_filter.mp hu).2 ij⟩
  have strict {i j : ℕ} (hi : i ∈ O) (ij : i < j) : idx i < idx j := by
    have sub : (O.filter fun u => u < i) ⊆ (O.filter fun u => u < j) :=
      fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,lt_trans (mem_filter.mp hu).2 ij⟩
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨i,mem_filter.mpr ⟨hi,ij⟩,by simp⟩)
  have unique {i j : ℕ} (hi : i ∈ O) (hj : j ∈ O) (e : idx i = idx j) : i = j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ((strict hi lt).ne e).elim
    · exact eq
    exact ((strict hj gt).ne e.symm).elim
  let slot (a : Word n) (x : Fin n) := idx (rk a A x) + rk a T x
  have ordered (a : Word n) {x y : Fin n} (hx : x ∈ T) (hy : y ∈ T) :
      slot a x < slot a y ↔ pos a x < pos a y := by
    constructor
    · intro lt
      by_contra! ge
      exact lt.not_ge (Nat.add_le_add (mono (UPacket.rk_mono (S := A) ge))
        (UPacket.rk_mono (S := T) ge))
    intro lt
    exact Nat.add_lt_add_of_le_of_lt (mono (UPacket.rk_mono (S := A) lt.le))
      ((rk_lt (a := a) hx hy).mpr lt)
  let code (a : Word n) := T.image (slot a)
  have inside (a : Word n) (_ : a ∈ F) :
      code a ∈ (range (2*h+T.card)).powersetCard T.card := by
    apply mem_powersetCard.mpr
    constructor
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      have left : idx (rk a A x) ≤ O.card := card_le_card (filter_subset _ _)
      have right : rk a T x < T.card := by
        unfold rk
        exact card_lt_card ⟨filter_subset _ _,fun back =>
          (lt_irrefl _) (mem_filter.mp (back hx)).2⟩
      exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt (left.trans small) right)
    · apply card_image_of_injOn
      intro x hx y hy e
      rcases lt_trichotomy (pos a x) (pos a y) with lt|eq|gt
      · exact (((ordered a hx hy).mpr lt).ne e).elim
      · exact pos_inj a eq
      exact (((ordered a hy hx).mpr gt).ne e.symm).elim
  have count : ((range (2*h+T.card)).powersetCard T.card).card ≤
      (2*h+T.card).choose T.card := by rw [card_powersetCard,card_range]
  obtain ⟨_,_,G,gf,gn,bd,fixed⟩ := pin F ne code _ inside count
  refine ⟨G,gf,gn,bd,?_⟩
  have compare (a b : Word n) (same : Same a b T) (inc : code a ⊆ code b) :
      ∀ x ∈ T, slot b x ≤ slot a x := by
    intro x hx
    by_contra! bad
    let C := T.filter fun i => slot a i < slot b i
    have cn : C.Nonempty := ⟨x,mem_filter.mpr ⟨hx,bad⟩⟩
    obtain ⟨y,hy,least⟩ := C.exists_min_image (slot a) cn
    obtain ⟨yt,lt⟩ := mem_filter.mp hy
    obtain ⟨z,zt,eq⟩ := mem_image.mp (inc (mem_image_of_mem (slot a) yt))
    have before : slot b z < slot b y := eq.trans_lt lt
    have earlier : slot a z < slot a y := (ordered a zt yt).mpr
      ((same z zt y yt).mpr ((ordered b zt yt).mp before))
    have zc : z ∈ C := mem_filter.mpr ⟨zt,earlier.trans_eq eq.symm⟩
    exact earlier.not_ge (least z zc)
  intro a ag b bg
  have same := fixT a (gf ag) b (gf bg)
  have eq : code a = code b := (fixed a ag).trans (fixed b bg).symm
  refine fillRank a b (A ∪ T) T ((fixA a (gf ag) b (gf bg)).mono ?_) ?_
  · intro x hx
    obtain ⟨xd,xt⟩ := mem_sdiff.mp hx
    exact (mem_union.mp xd).resolve_right xt
  intro x hx
  have xt := (mem_inter.mp hx).2
  have es : slot a x = slot b x :=
    le_antisymm (compare b a same.symm eq.ge x xt) (compare a b same eq.le x xt)
  have rt : rk a T x = rk b T x := USlice.rank_same same (Subset.refl T) xt
  unfold slot at es
  rw [rt] at es
  have ra : rk a A x = rk b A x :=
    unique (marked a (gf ag) x xt) (marked b (gf bg) x xt) (Nat.add_right_cancel es)
  have splitRank (c : Word n) : rk c (A ∪ T) x = rk c A x + rk c T x := by
    unfold rk
    rw [filter_union]
    exact card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))
  rw [splitRank a,splitRank b,ra,rt]

end UThick

namespace UThick
open UBound Finset USlice

lemma clean_slots {n h : ℕ} (F : Fam n) (A R : Pool n) (ne : F.Nonempty)
    (sub : R ⊆ A) (small : A.card ≤ R.card+h) (fix : Uniform F A) :
    ∃ O : Finset ℕ, O.card ≤ 2*h ∧ ∀ a ∈ F, ∀ x ∉ A,
      rk a A x ∉ O → ∀ y ∈ A \ R, rk a R x ≠ rk a R y := by
  classical
  obtain ⟨b, hb⟩ := ne
  let V (y : Fin n) : Finset ℕ := {rk b A y, rk b A y + 1}
  refine ⟨(A \ R).biUnion V, ?_, ?_⟩
  · have few : (A \ R).card ≤ h := by rw [card_sdiff_of_subset sub]; omega
    calc
      _ ≤ ∑ y ∈ A \ R, (V y).card := card_biUnion_le
      _ ≤ ∑ _y ∈ A \ R, 2 := by
        refine sum_le_sum fun y _ => ?_
        unfold V
        exact (card_insert_le _ _).trans (by simp)
      _ = (A \ R).card * 2 := by simp
      _ ≤ _ := by omega
  intro a ha x xa out y hy eq
  obtain ⟨ya, yr⟩ := mem_sdiff.mp hy
  have bad (z : Fin n) (za : z ∈ A) (zr : z ∉ R)
      (adj : rk a A x = rk a A z ∨ rk a A x = rk a A z + 1) : False := by
    apply out
    refine mem_biUnion.mpr ⟨z, mem_sdiff.mpr ⟨za, zr⟩, ?_⟩
    unfold V
    rw [← rank_same (fix a ha b hb) (Subset.refl A) za, mem_insert, mem_singleton]
    exact adj
  have diff : pos a x ≠ pos a y := fun e => xa ((pos_inj a e).symm ▸ ya)
  rcases lt_or_gt_of_ne diff with xy | yx
  · -- The first A-letter after x lies no later than y.
    let T := A.filter fun z => pos a x < pos a z
    obtain ⟨z, hz, least⟩ := T.exists_min_image (pos a) ⟨y, mem_filter.mpr ⟨ya, xy⟩⟩
    obtain ⟨za, xz⟩ := mem_filter.mp hz
    have zy : pos a z ≤ pos a y := least y (mem_filter.mpr ⟨ya, xy⟩)
    have zr : z ∉ R := by
      intro h
      have lt : pos a z < pos a y := zy.lt_of_ne fun e => yr (pos_inj a e ▸ h)
      exact (UPacket.rk_strict h lt).not_ge
        (eq.symm.le.trans (UPacket.rk_mono xz.le))
    apply bad z za zr
    left
    unfold rk
    apply congrArg Finset.card
    apply filter_congr
    intro i ia
    refine ⟨fun ix => lt_trans ix xz, fun iz => ?_⟩
    have ix : pos a i ≠ pos a x := fun e => xa (pos_inj a e ▸ ia)
    exact lt_of_not_ge fun ge =>
      iz.not_ge (least i (mem_filter.mpr ⟨ia, ge.lt_of_ne ix.symm⟩))
  -- The last A-letter before x accounts for exactly one extra predecessor.
  let T := A.filter fun z => pos a z < pos a x
  obtain ⟨z, hz, last⟩ := T.exists_max_image (pos a) ⟨y, mem_filter.mpr ⟨ya, yx⟩⟩
  obtain ⟨za, zx⟩ := mem_filter.mp hz
  have yz : pos a y ≤ pos a z := last y (mem_filter.mpr ⟨ya, yx⟩)
  have zr : z ∉ R := fun h =>
    (UPacket.rk_strict h zx).not_ge (eq.le.trans (UPacket.rk_mono yz))
  apply bad z za zr
  right
  have pred : T = insert z (A.filter fun i => pos a i < pos a z) := by
    ext i
    constructor
    · intro hi
      rcases (last i hi).eq_or_lt with e | lt
      · exact mem_insert.mpr (Or.inl (pos_inj a e))
      exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hi).1, lt⟩)
    intro hi
    rcases mem_insert.mp hi with rfl | hi
    · exact mem_filter.mpr ⟨za, zx⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, lt_trans (mem_filter.mp hi).2 zx⟩
  change T.card = (A.filter fun i => pos a i < pos a z).card + 1
  have nz : z ∉ A.filter (fun i => pos a i < pos a z) := by simp
  rw [pred, card_insert_of_notMem nz]

end UThick

namespace UThick
open UBound Finset USlice UPacket
variable {n : ℕ}

lemma recover_clean {a b : Word n} {A R T : Pool n} (ra : R ⊆ A)
    (fa : Same a b A) (sub : Same a b (R ∪ T))
    (clearance : ∀ x ∈ T, ∀ y ∈ A \ R, rk a R x ≠ rk a R y) :
    Same a b (A ∪ T) := by
  have touch (x) (xt : x ∈ T) (y) (yu : y ∈ A \ R) :
      pos a x < pos a y ↔ pos b x < pos b y := by
    have xy := clearance x xt y yu
    have eqx := rank_same sub (show R ⊆ R ∪ T from subset_union_left) (mem_union_right R xt)
    have eqy := rank_same fa ra (mem_sdiff.mp yu).1
    rcases lt_or_gt_of_ne xy with h|h
    · have lt := pos_of_rk h
      rw [eqx,eqy] at h
      exact iff_of_true lt (pos_of_rk h)
    have gt := pos_of_rk h
    rw [eqx,eqy] at h
    exact iff_of_false gt.asymm (pos_of_rk h).asymm
  have piece (x) (xt : x ∈ T) (y) (ya : y ∈ A) :
      pos a x < pos a y ↔ pos b x < pos b y := by
    by_cases yr : y ∈ R
    · exact sub _ (mem_union_right _ xt) _ (mem_union_left _ yr)
    exact touch x xt y (mem_sdiff.mpr ⟨ya,yr⟩)
  intro x hx y hy
  rcases mem_union.mp hx with xa|xt <;> rcases mem_union.mp hy with ya|yt
  · exact fa x xa y ya
  · have eq := piece y yt x xa
    by_cases e : x = y
    · subst y; simp
    have ne₁ : pos a x ≠ pos a y := fun h => e (pos_inj a h)
    have ne₂ : pos b x ≠ pos b y := fun h => e (pos_inj b h)
    omega
  · exact piece x xt y ya
  exact sub x (mem_union_right _ xt) y (mem_union_right _ yt)
end UThick

namespace UThick
open UBound Finset USlice
variable {n d k w h : ℕ}

lemma tail {F : Fam n} {A D : Pool n} (sp : Spread F A w)
    (C : ℕ → ℕ) (P : Word n → Pool n → Prop)
    (price : ∀ q ≥ k, 8*2^(q+1)*D.card.choose q*C q ≤ w^q)
    (cover : ∀ T ⊆ D, Disjoint A T → k ≤ T.card → ∀ G ⊆ F, G.Nonempty →
      (∀ a ∈ G, P a T) → ∃ H ⊆ G, G.card ≤ C T.card*H.card ∧ Uniform H (A ∪ T))
    (Y : Fam n) (yf : Y ⊆ F)
    (pick : ∀ a ∈ Y, ∃ T ⊆ D, Disjoint A T ∧ k ≤ T.card ∧ P a T) :
    8*Y.card ≤ F.card := by
  classical
  by_cases yn : Y.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp yn]
  have one (a : Word n) : ∃ T : Pool n, a ∈ Y →
      T ⊆ D ∧ Disjoint A T ∧ k ≤ T.card ∧ P a T := by
    by_cases h : a ∈ Y
    · obtain ⟨T,good⟩ := pick a h
      exact ⟨T,fun _ => good⟩
    exact ⟨∅,fun i => (h i).elim⟩
  choose tag good using one
  obtain ⟨q,L,ly,ln,b₁,sz⟩ := pinNat Y yn (fun a => (tag a).card)
  have into (a) (ha : a ∈ L) : tag a ∈ D.powersetCard q :=
    mem_powersetCard.mpr ⟨(good a (ly ha)).1,sz a ha⟩
  obtain ⟨T,tm,G,gl,gn,b₂,eq⟩ := pin L ln tag _ into (show (D.powersetCard q).card ≤ D.card.choose q by rw [card_powersetCard])
  have cond (a) (ha : a ∈ G) : T ⊆ D ∧ Disjoint A T ∧ k ≤ T.card ∧ P a T := by
    rw [← eq a ha]
    exact good a (ly (gl ha))
  obtain ⟨a,ha⟩ := id gn
  obtain ⟨td,dis,kt,_⟩ := cond a ha
  have gf := gl.trans (ly.trans yf)
  obtain ⟨H,hg,b₃,uni⟩ := cover T td dis kt G gf gn (fun x hx => (cond x hx).2.2.2)
  have bound := sp H (hg.trans gf) T dis uni
  have tq := (mem_powersetCard.mp tm).2
  rw [tq] at kt b₃ bound
  calc
    _ ≤ 8*(2^(q+1)*(D.card.choose q*(C q*H.card))) := Nat.mul_le_mul_left _
      (b₁.trans (Nat.mul_le_mul_left _ (b₂.trans (Nat.mul_le_mul_left _ b₃))))
    _ = 8*2^(q+1)*D.card.choose q*C q*H.card := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (price q kt)).trans bound
end UThick

namespace UThick
open Finset UBound USlice

def Regular {n : ℕ} (A R : Pool n) (O : Finset ℕ) (k : ℕ) (a b : Word n) : Prop :=
  ∃ T : Pool n, Disjoint A T ∧ k ≤ T.card ∧ (∀ x ∈ T, rk a A x ∉ O) ∧
    ∃ Z ⊆ R, Z.card ≤ 4*T.card ∧ Same a b ((R \ Z) ∪ T)

open scoped Classical

lemma regular_bound {n w k d : ℕ} (F : Fam n) (A R : Pool n) (O : Finset ℕ)
    (b : Word n) (ra : R ⊆ A) (room : n ≤ A.card+d)
    (kp : 0 < k) (cap : 2^13*d ≤ w*k) (fix : Uniform F A) (sp : Spread F A w)
    (clean : ∀ a ∈ F, ∀ x ∉ A, rk a A x ∉ O → ∀ y ∈ A \ R, rk a R x ≠ rk a R y) :
    8*(F.filter fun a => Regular A R O k a b).card ≤ F.card := by
  let P (a : Word n) (T : Pool n) := (∀ x ∈ T, rk a A x ∉ O) ∧
    ∃ Z ⊆ R, Z.card ≤ 4*T.card ∧ Same a b ((R \ Z) ∪ T)
  refine tail (D := univ \ A) (k := k) sp (fun q => (18*q).choose q) P ?_ ?_ _
    (filter_subset _ _) ?_
  · intro q kq
    apply regular_price kp kq
    rw [card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (show n-A.card ≤ d by omega)).trans cap
  · intro T _ dis _ G gf gn test
    have cheap (a) (ha : a ∈ G) :
        ∑ i ∈ range T.card, UCost.code a b T R i ≤ 17*T.card := by
      obtain ⟨Z,zr,sz,agree⟩ := (test a ha).2
      exact (UCost.gap_bound zr agree).trans (by omega)
    obtain ⟨H,hg,_,bd,eq⟩ := UCost.bars G gn (fun a => UCost.code a b T R)
      T.card (17*T.card) cheap
    rw [show 17*T.card+T.card=18*T.card by omega] at bd
    have ord (a) (ha : a ∈ H) : Same a b T := by
      obtain ⟨Z,_,_,agree⟩ := (test a (hg ha)).2
      exact agree.mono subset_union_right
    refine ⟨H,hg,bd,?_⟩
    intro u hu v hv
    have same := fix u (gf (hg hu)) v (gf (hg hv))
    have inR := UCost.recover (dis.mono_left ra) (same.mono ra)
      ((ord u hu).trans (ord v hv).symm) (UCost.decode (eq u hu v hv))
    apply recover_clean ra same inR
    intro x hx
    exact clean _ (gf (hg hu)) x (fun h => disjoint_left.mp dis h hx)
      ((test u (hg hu)).1 x hx)
  intro a ha
  obtain ⟨T,dis,kt,more⟩ := (mem_filter.mp ha).2
  exact ⟨T,fun _ hx => mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_left.mp dis h hx⟩,
    dis,kt,more⟩
end UThick

namespace UThick
open Finset UBound USlice
open scoped Classical
variable {n d h k w : ℕ}

noncomputable def hazard (A R : Pool n) (O : Finset ℕ) (a : Word n) : Pool n :=
  (A \ R) ∪ ((univ \ A).filter fun x => rk a A x ∈ O)

lemma rare_hazard (F : Fam n) (A R : Pool n) (O : Finset ℕ)
    (ra : R ⊆ A) (ar : A.card ≤ R.card+h) (room : n ≤ A.card+d) (os : O.card ≤ 2*h)
    (uni : Uniform F A) (sp : Spread F A w) :
    8*(F.filter fun a => h*(w+16*d) < w*(hazard A R O a).card).card ≤ F.card := by
  let X := univ \ A
  have xd : X.card ≤ d := by
    unfold X
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  let E (a : Word n) := X.filter fun x => rk a A x ∈ O
  let G (x : Fin n) := F.filter fun a => rk a A x ∈ O
  have each (x : Fin n) (hx : x ∈ X) : w*(G x).card ≤ 2*h*F.card := by
    by_cases gn : (G x).Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp gn]
    obtain ⟨_,_,H,sub,_,ct,val⟩ := pin (G x) gn (fun a => rk a A x) O
      (fun _ ha => (mem_filter.mp ha).2) os
    have hf : H ⊆ F := sub.trans (filter_subset _ _)
    have co : Uniform H (A ∪ {x}) := by
      intro c hc e he
      apply fillRank c e _ {x}
      · apply (uni c (hf hc) e (hf he)).mono
        exact fun y hy => (mem_union.mp (mem_sdiff.mp hy).1).resolve_right (mem_sdiff.mp hy).2
      intro y hy
      have yx := mem_singleton.mp (mem_inter.mp hy).2
      subst y
      simpa [rk,filter_insert] using (val c hc).trans (val e he).symm
    have bound := sp H hf {x} (by simpa using (mem_sdiff.mp hx).2) co
    rw [card_singleton,pow_one] at bound
    calc
      _ ≤ w*(2*h*H.card) := Nat.mul_le_mul_left _ ct
      _ = 2*h*(w*H.card) := mul_left_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ bound
  have inc : ∑ a ∈ F, (E a).card = ∑ x ∈ X, (G x).card := by
    simp only [E,G,card_filter]
    exact sum_comm
  let Y := F.filter fun a => h*(w+16*d) < w*(hazard A R O a).card
  have low (a) (ha : a ∈ Y) : 16*h*d < w*(E a).card := by
    have hi := (mem_filter.mp ha).2
    have lim : (hazard A R O a).card ≤ h + (E a).card :=
      (card_union_le _ _).trans (Nat.add_le_add (by rw [card_sdiff_of_subset ra]; omega) le_rfl)
    have := hi.trans_le (Nat.mul_le_mul_left w lim)
    rw [show h*(w+16*d)=w*h+16*h*d by ring, mul_add w h] at this
    omega
  by_cases yn : Y.Nonempty
  swap
  · change 8*Y.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp yn]
  have strict : (8*Y.card)*(2*h*d) < F.card*(2*h*d) := by
    calc
      _ = ∑ _a ∈ Y, 16*h*d := by rw [sum_const,smul_eq_mul]; ring
      _ < ∑ a ∈ Y, w*(E a).card := sum_lt_sum_of_nonempty yn low
      _ ≤ ∑ a ∈ F, w*(E a).card := sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ x ∈ X, w*(G x).card := by rw [← mul_sum,inc,mul_sum]
      _ ≤ ∑ _x ∈ X, 2*h*F.card := sum_le_sum each
      _ = X.card*(2*h*F.card) := by simp
      _ ≤ d*(2*h*F.card) := Nat.mul_le_mul_right _ xd
      _ = _ := by ring
  exact (Nat.lt_of_mul_lt_mul_right strict).le

def Marked (A D : Pool n) (O : Finset ℕ) (k : ℕ) (a b : Word n) : Prop :=
  ∃ T ⊆ D, Disjoint A T ∧ k ≤ T.card ∧ Same a b T ∧ ∀ x ∈ T, rk a A x ∈ O

lemma marked_bound (F : Fam n) (A D : Pool n) (O : Finset ℕ) (b : Word n)
    (os : O.card ≤ 2*h) (wp : 0 < w) (kp : 0 < k) (kh : k ≤ h)
    (cost : 2^12*h^2*(w+16*d) ≤ w^2*k^2) (sz : w*D.card ≤ h*(w+16*d))
    (fix : Uniform F A) (sp : Spread F A w) :
    8*(F.filter fun a => Marked A D O k a b).card ≤ F.card := by
  let P (a : Word n) (T : Pool n) := Same a b T ∧ ∀ x ∈ T, rk a A x ∈ O
  refine tail (D := D) (k := k) sp (fun q => (2*h+q).choose q) P
    (fun _ kq => marked_price wp kp kq kh sz cost) ?_ _ (filter_subset _ _)
    (fun _ ha => (mem_filter.mp ha).2)
  intro T _ dis _ G gf gn test
  obtain ⟨H,hg,_,count,uni⟩ := marked_order G A T O gn dis os
    (fun u hu v hv => fix _ (gf hu) _ (gf hv))
    (fun u hu v hv => (test u hu).1.trans (test v hv).1.symm)
    (fun u hu => (test u hu).2)
  exact ⟨H,hg,count,uni⟩
end UThick

namespace UThick
open UBound Finset USlice
open scoped Classical

def Lost {n : ℕ} (A B R : Pool n) (O P : Finset ℕ) (k : ℕ) (a b : Word n) : Prop :=
  Regular A R O k a b ∨ Marked A (hazard B R P b) O k a b

lemma average {n d w k h : ℕ} (F G : Fam n) (A B R : Pool n) (O P : Finset ℕ)
    (ra : R ⊆ A) (rb : R ⊆ B) (br : B.card ≤ R.card+h)
    (ac : n ≤ A.card+d) (bc : n ≤ B.card+d)
    (os : O.card ≤ 2*h) (ps : P.card ≤ 2*h)
    (wp : 0 < w) (kp : 0 < k) (kh : k ≤ h)
    (cap : 2^13*d ≤ w*k) (cost : 2^12*h^2*(w+16*d) ≤ w^2*k^2)
    (fa : Uniform F A) (gb : Uniform G B) (sf : Spread F A w) (sg : Spread G B w)
    (clean : ∀ a ∈ F, ∀ x ∉ A, rk a A x ∉ O → ∀ y ∈ A \ R, rk a R x ≠ rk a R y) :
    8*(∑ b ∈ G, (F.filter fun a => Lost A B R O P k a b).card) ≤ 3*(F.card*G.card) := by
  let S := G.filter fun b => h*(w+16*d) < w*(hazard B R P b).card
  have small : 8*S.card ≤ G.card := rare_hazard G B R P rb br bc ps gb sg
  let E (b : Word n) := F.filter fun a => Lost A B R O P k a b
  have each (b) (hb : b ∈ G) : 8*(E b).card ≤ 2*F.card + if b ∈ S then 8*F.card else 0 := by
    by_cases bs : b ∈ S
    · rw [if_pos bs]
      have := card_le_card (show E b ⊆ F from filter_subset _ _)
      omega
    rw [if_neg bs]
    have size : w*(hazard B R P b).card ≤ h*(w+16*d) :=
      le_of_not_gt fun h => bs (mem_filter.mpr ⟨hb,h⟩)
    have first := regular_bound F A R O b ra ac kp cap fa sf clean
    have last := marked_bound F A (hazard B R P b) O b os wp kp kh cost size fa sf
    have sub : E b ⊆ (F.filter fun a => Regular A R O k a b) ∪
        (F.filter fun a => Marked A (hazard B R P b) O k a b) := by
      intro a ha
      obtain ⟨af,h⟩ := mem_filter.mp ha
      rcases h with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨af,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨af,h⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  calc
    _ = ∑ b ∈ G, 8*(E b).card := by simp only [E,mul_sum]
    _ ≤ ∑ b ∈ G, (2*F.card + if b ∈ S then 8*F.card else 0) := sum_le_sum each
    _ = G.card*(2*F.card) + S.card*(8*F.card) := by
      have eq : G.filter (fun b => b ∈ S) = S := by
        ext b
        rw [mem_filter]
        exact ⟨fun h => h.2,fun hb => ⟨(mem_filter.mp hb).1,hb⟩⟩
      rw [sum_add_distrib,← sum_filter,eq,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
    _ = G.card*(2*F.card) + (8*S.card)*F.card := by ring
    _ ≤ G.card*(2*F.card) + G.card*F.card := Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ small)
    _ = _ := by ring
end UThick

namespace UThick
open UBound Finset USlice
open scoped Classical
variable {n k : ℕ}

lemma unavoidable (A B R L : Pool n) (O P : Finset ℕ) (a b : Word n)
    (ra : R ⊆ A) (rb : R ⊆ B)
    (loss : (R \ L).card < (L \ (A ∩ B)).card)
    (many : 4*k < (L \ (A ∩ B)).card) (co : Same a b L) :
    Lost A B R O P k a b ∨ Lost B A R P O k b a := by
  let X := L \ (A ∩ B)
  let C := X.filter fun x => x ∉ A ∧ rk a A x ∉ O
  let D := X.filter fun x => x ∉ B ∧ rk b B x ∉ P
  let Y := X.filter fun x => x ∉ A ∧ rk a A x ∈ O ∧ x ∈ hazard B R P b
  let Z := X.filter fun x => x ∉ B ∧ rk b B x ∈ P ∧ x ∈ hazard A R O a
  have sub : X ⊆ (C ∪ D) ∪ (Y ∪ Z) := by
    intro x hx
    have miss := (mem_sdiff.mp hx).2
    have xr : x ∉ R := fun h => miss (mem_inter.mpr ⟨ra h,rb h⟩)
    by_cases xa : x ∈ A
    · have xb : x ∉ B := fun h => miss (mem_inter.mpr ⟨xa,h⟩)
      by_cases m : rk b B x ∈ P
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
          ⟨hx,xb,m,mem_union_left _ (mem_sdiff.mpr ⟨xa,xr⟩)⟩))
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,xb,m⟩))
    by_cases m : rk a A x ∈ O
    swap
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,xa,m⟩))
    by_cases h : x ∈ hazard B R P b
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,xa,m,h⟩))
    have xb : x ∉ B := fun e => h (mem_union_left _ (mem_sdiff.mpr ⟨e,xr⟩))
    have u : rk b B x ∉ P := fun e => h (mem_union_right _
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,xb⟩,e⟩))
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,xb,u⟩))
  have num := (card_le_card sub).trans (card_union_le _ _)
  have left := card_union_le C D
  have right := card_union_le Y Z
  have bound : 4*k < X.card := many
  change (R \ L).card < X.card at loss
  have xl : X ⊆ L := sdiff_subset
  have keep : R \ (R \ L) ⊆ L := by
    intro x hx
    by_contra h
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  have choice : X.card ≤ 4*C.card ∨ X.card ≤ 4*D.card ∨
      k ≤ Y.card ∨ k ≤ Z.card := by omega
  rcases choice with c|d|y|z
  · refine Or.inl (Or.inl ⟨C,?_,by omega,fun x hx => (mem_filter.mp hx).2.2,
      R \ L,sdiff_subset,by omega,co.mono (union_subset keep ((filter_subset _ _).trans xl))⟩)
    exact disjoint_left.mpr fun _ ha hx => (mem_filter.mp hx).2.1 ha
  · refine Or.inr (Or.inl ⟨D,?_,by omega,fun x hx => (mem_filter.mp hx).2.2,
      R \ L,sdiff_subset,by omega,co.symm.mono (union_subset keep ((filter_subset _ _).trans xl))⟩)
    exact disjoint_left.mpr fun _ hb hx => (mem_filter.mp hx).2.1 hb
  · refine Or.inl (Or.inr ⟨Y,fun _ hx => (mem_filter.mp hx).2.2.2,?_,y,
      co.mono ((filter_subset _ _).trans xl),fun _ hx => (mem_filter.mp hx).2.2.1⟩)
    exact disjoint_left.mpr fun _ ha hx => (mem_filter.mp hx).2.1 ha
  refine Or.inr (Or.inr ⟨Z,fun _ hx => (mem_filter.mp hx).2.2.2,?_,z,
    co.symm.mono ((filter_subset _ _).trans xl),fun _ hx => (mem_filter.mp hx).2.2.1⟩)
  exact disjoint_left.mpr fun _ hb hx => (mem_filter.mp hx).2.1 hb
end UThick

open UBound Finset USlice UThick

theorem ulam_spread_orders_loss {n d t J k w : ℕ} (dn : n = d+t)
    (A B : Pool n) (F G : Fam n) (a b : Word n) (ha : a ∈ F) (hb : b ∈ G)
    (ac : A.card ≤ t+J) (bc : B.card ≤ t+J) (meet : t ≤ (A ∩ B).card)
    (wp : 0 < w) (kp : 0 < k) (cap : 2^13*d ≤ w*k)
    (cost : 2^12*(3*J+8*k+2)^2*(w+16*d) ≤ w^2*k^2)
    (fa : Uniform F A) (gb : Uniform G B) (sf : Spread F A w) (sg : Spread G B w)
    (cross : ∀ c ∈ F, ∀ e ∈ G, t ≤ ulam_lcs n c e) :
    ∃ L ⊆ A ∩ B, t ≤ L.card + 4*k ∧ Same a b L := by
  classical
  by_contra bad
  have no : ¬∃ L ⊆ A ∩ B, t-4*k ≤ L.card ∧ Same a b L := by
    rintro ⟨L,sub,sz,co⟩
    exact bad ⟨L,sub,by omega,co⟩
  have ca := card_le_card (show A ∩ B ⊆ A from inter_subset_left)
  have cb := card_le_card (show A ∩ B ⊆ B from inter_subset_right)
  obtain ⟨R,sub,small,pay⟩ := USlice.core (J := J+4*k) (A ∩ B) a b
    ⟨by omega,by omega⟩ no
  have ra := sub.trans inter_subset_left
  have rb := sub.trans inter_subset_right
  let h := 3*J+8*k+2
  have kh : k ≤ h := by unfold h; omega
  have ar : A.card ≤ R.card+h := by unfold h; omega
  have br : B.card ≤ R.card+h := by unfold h; omega
  have nr : n ≤ A.card+d := by omega
  have ns : n ≤ B.card+d := by omega
  obtain ⟨O,os,clean⟩ := clean_slots F A R ⟨a,ha⟩ ra ar fa
  obtain ⟨P,ps,clean'⟩ := clean_slots G B R ⟨b,hb⟩ rb br gb
  have x := UThick.average F G A B R O P ra rb br nr ns os ps wp kp kh cap cost fa gb sf sg clean
  have y := UThick.average G F B A R P O rb ra ar ns nr ps os wp kp kh cap cost gb fa sg sf clean'
  have must (c) (hc : c ∈ F) (e) (he : e ∈ G) :
      Lost A B R O P k c e ∨ Lost B A R P O k e c := by
    obtain ⟨D,du,dc,same⟩ := deletion c e univ
    have le : n-d ≤ ulam_lcs n c e := by have := cross c hc e he; omega
    have upper := dist_of_lcs le
    let L := univ \ D
    have big : t ≤ L.card := by
      unfold L
      rw [card_sdiff_of_subset du,card_univ,Fintype.card_fin]
      omega
    have align : Same a b (L ∩ (A ∩ B)) := by
      have la : L ∩ (A ∩ B) ⊆ A := inter_subset_right.trans inter_subset_left
      have lb : L ∩ (A ∩ B) ⊆ B := inter_subset_right.trans inter_subset_right
      exact ((fa a ha c hc).mono la).trans
        ((same.mono inter_subset_left).trans ((gb e he b hb).mono lb))
    have many : 4*k < (L \ (A ∩ B)).card := by
      by_contra! few
      have := card_sdiff_add_card_inter L (A ∩ B)
      exact bad ⟨_,inter_subset_right,by omega,align⟩
    exact unavoidable A B R L O P c e ra rb (pay L (by omega) align) many same
  let X (e : Word n) := F.filter fun c => Lost A B R O P k c e
  let Y (e : Word n) := F.filter fun c => Lost B A R P O k e c
  have tot (e : Word n) (he : e ∈ G) : F.card ≤ (X e).card + (Y e).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro c hc
    rcases must c hc e he with u|v
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,u⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hc,v⟩)
  have all := sum_le_sum tot
  rw [sum_const,smul_eq_mul,sum_add_distrib,mul_comm G.card F.card] at all
  change 8*(∑ e ∈ G, (X e).card) ≤ 3*(F.card*G.card) at x
  have flip : (∑ c ∈ F, (G.filter fun e => Lost B A R P O k e c).card) =
      ∑ e ∈ G, (Y e).card := by
    simp only [Y,card_filter]
    exact sum_comm
  rw [flip,mul_comm G.card F.card] at y
  have pos : 0 < F.card*G.card :=
    Nat.mul_pos (card_pos.mpr ⟨a,ha⟩) (card_pos.mpr ⟨b,hb⟩)
  omega
