import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTransitiveSqrt
import AFTD.Kb.Tcs.UlamCommonOrderCore
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_sqrt_concentration

Topic: combinatorics   Node: af28d8d8082a

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. Counting for arbitrary d via a maximization with an excess factorial. Extends the argument of ulam_common_order_core using rank reconstruction from ulam_merge_orders and the exponential estimate in ulam_transitive_sqrt. Experiment 97996 tests the resulting factor.

Let F be a nonempty family of Ulam diameter at most d, with t=n−d=w+h, h>0, h²≥2592(d+h) and 2^h≥d+h+1. There is a set S of w+j letters with |F| w! 2^j≤n! and one order on S such that every row agrees with it on at least w letters. Every other such set and order has overlap with S of size greater than w−h.
-/

namespace UCost
open UBound Finset
variable {n : ℕ}

noncomputable def gap (q : Word n) (T S : Pool n) (i : ℕ) : ℕ :=
  (S.filter fun y => rk q T y = i).card

noncomputable def code (q b : Word n) (T S : Pool n) (i : ℕ) : ℕ :=
  2 * Nat.dist (gap q T S i) (gap b T S i) +
    (if gap q T S i < gap b T S i then 1 else 0)

private lemma gap_sum (q : Word n) (T Z : Pool n) :
    ∑ i ∈ range T.card, gap q T Z i ≤ Z.card := by
  unfold gap
  rw [sum_card_fiberwise_eq_card_filter Z (range T.card) (rk q T)]
  exact card_le_card (filter_subset _ _)

-- Outside Z every comparison with T, hence the entire predecessor set, is unchanged.
private lemma gap_le {q b : Word n} {S Z T : Pool n}
    (same : Same q b ((S \ Z) ∪ T)) (i : ℕ) :
    gap q T S i ≤ gap b T S i + gap q T Z i := by
  have sub : (S.filter fun y => rk q T y = i) ⊆
      (S.filter fun y => rk b T y = i) ∪ (Z.filter fun y => rk q T y = i) := by
    intro y hy
    obtain ⟨ys,yi⟩ := mem_filter.mp hy
    by_cases yz : y ∈ Z
    · exact mem_union_right _ (mem_filter.mpr ⟨yz,yi⟩)
    have ym : y ∈ (S \ Z) ∪ T := mem_union_left _ (mem_sdiff.mpr ⟨ys,yz⟩)
    have he : rk q T y = rk b T y := by
      unfold rk
      exact congrArg Finset.card (filter_congr fun x hx => same x (mem_union_right _ hx) y ym)
    exact mem_union_left _ (mem_filter.mpr ⟨ys,he.symm.trans yi⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

private lemma dist_formula (u v : ℕ) : Nat.dist u v = (u - v) + (v - u) := by
  rcases le_total u v with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.sub_eq_zero_of_le h,zero_add]
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h,Nat.sub_eq_zero_of_le h,add_zero]

lemma gap_bound {q b : Word n} {S Z T : Pool n} (_zs : Z ⊆ S)
    (same : Same q b ((S \ Z) ∪ T)) :
    ∑ i ∈ range T.card, code q b T S i ≤ 4 * Z.card + T.card := by
  have one (i : ℕ) : code q b T S i ≤ 2 * (gap q T Z i + gap b T Z i) + 1 := by
    have qb := gap_le same i
    have bq := gap_le same.symm i
    rw [code,dist_formula]
    split <;> omega
  calc
    _ ≤ ∑ i ∈ range T.card, (2 * (gap q T Z i + gap b T Z i) + 1) :=
      sum_le_sum fun i _ => one i
    _ = 2 * ((∑ i ∈ range T.card, gap q T Z i) +
             (∑ i ∈ range T.card, gap b T Z i)) + T.card := by
      rw [sum_add_distrib,← mul_sum,sum_add_distrib]
      simp
    _ ≤ _ := by
      have hq := gap_sum q T Z
      have hb := gap_sum b T Z
      omega

lemma decode {q b a : Word n} {S T : Pool n}
    (eq : ∀ i ∈ range T.card, code q b T S i = code a b T S i) :
    ∀ i ∈ range T.card, gap q T S i = gap a T S i := by
  intro i hi
  have e := eq i hi
  rw [code,code,dist_formula,dist_formula] at e
  split_ifs at e <;> omega

end UCost

namespace UCost
open UBound Finset
variable {n : ℕ}

lemma recover {q a : Word n} {S T : Pool n} (dis : Disjoint S T)
    (s : Same q a S) (t : Same q a T)
    (eq : ∀ i ∈ range T.card, gap q T S i = gap a T S i) :
    Same q a (S ∪ T) := by
  refine fillRank q a (S ∪ T) T (s.mono ?_) ?_
  · intro y hy
    obtain ⟨hu, ht⟩ := mem_sdiff.mp hy
    exact (mem_union.mp hu).resolve_right ht
  intro x hx
  have xt : x ∈ T := (mem_inter.mp hx).2
  have sameT : rk q T x = rk a T x := by
    unfold rk
    exact congrArg card (filter_congr fun y hy => t y hy x xt)
  have bound : rk a T x < T.card := by
    have sub := filter_subset (fun z => pos a z < pos a x) T
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨x, xt, by simp⟩)
  have cum (b : Word n) :
      rk b S x = ∑ i ∈ range (rk b T x + 1), gap b T S i := by
    unfold gap
    rw [sum_card_fiberwise_eq_card_filter S _ (rk b T)]
    change (S.filter fun y => pos b y < pos b x).card = _
    apply congrArg card
    refine filter_congr fun y hy => ?_
    rw [mem_range, Nat.lt_succ_iff]
    constructor
    · intro lt
      exact card_le_card fun z hz => mem_filter.mpr
        ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 lt⟩
    intro le
    by_contra! ge
    have lt : pos b x < pos b y := ge.lt_of_ne fun he =>
      disjoint_left.mp dis hy (pos_inj b he ▸ xt)
    have sub : (T.filter fun z => pos b z < pos b x) ⊆
        (T.filter fun z => pos b z < pos b y) :=
      fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 lt⟩
    exact le.not_gt (card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨x, mem_filter.mpr ⟨xt, lt⟩, by simp⟩))
  have splitRank (b : Word n) :
      rk b (S ∪ T) x = rk b S x + rk b T x := by
    unfold rk
    rw [filter_union]
    exact card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))
  rw [splitRank q, splitRank a, cum q, cum a, sameT]
  exact congrArg (fun z => z + rk a T x) (sum_congr rfl fun i hi =>
    eq i (mem_range.mpr (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hi)) bound)))

end UCost

namespace UCost
open UBound Finset

lemma bars {α : Type} (F : Finset α) (ne : F.Nonempty) (f : α → ℕ → ℕ) (k m : ℕ)
    (cost : ∀ q ∈ F, ∑ i ∈ range k, f q i ≤ m) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ (m+k).choose k * G.card ∧
      ∀ q ∈ G, ∀ a ∈ G, ∀ i ∈ range k, f q i = f a i := by
  -- The bar at i comes after the contribution of i, including the last one.
  let p (q : α) (i : ℕ) := (∑ j ∈ range (i+1), f q j) + i
  have mono (q : α) : StrictMono (p q) := by
    intro i j ij
    have le : (∑ u ∈ range (i+1), f q u) ≤ ∑ u ∈ range (j+1), f q u :=
      sum_le_sum_of_subset (range_mono (Nat.succ_le_succ ij.le))
    unfold p
    omega
  let code (q : α) := (range k).image (p q)
  have inside (q : α) (hq : q ∈ F) : code q ∈ (range (m+k)).powersetCard k := by
    apply mem_powersetCard.mpr
    constructor
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have ik := mem_range.mp hi
      have lim : (∑ j ∈ range (i+1), f q j) ≤ m :=
        (sum_le_sum_of_subset (f := f q) (range_mono (show i+1 ≤ k from ik))).trans
          (cost q hq)
      apply mem_range.mpr
      unfold p
      omega
    · unfold code
      rw [card_image_of_injective _ (mono q).injective, card_range]
  have size : ((range (m+k)).powersetCard k).card ≤ (m+k).choose k := by
    rw [card_powersetCard, card_range]
  obtain ⟨_, _, G, gf, gn, bd, fixed⟩ := UBound.pin F ne code _ inside size
  refine ⟨G, gf, gn, bd, ?_⟩
  have compare (q a : α) (inc : code q ⊆ code a) :
      ∀ i ∈ range k, p a i ≤ p q i := by
    intro i hi
    by_contra! bad
    let L := (range k).filter fun j => p q j < p a j
    have ln : L.Nonempty := ⟨i, mem_filter.mpr ⟨hi, bad⟩⟩
    obtain ⟨j, hj, least⟩ := L.exists_min_image (p q) ln
    obtain ⟨jk, lt⟩ := mem_filter.mp hj
    obtain ⟨u, uk, eq⟩ := mem_image.mp (inc (mem_image_of_mem (p q) jk))
    have before : p a u < p a j := eq.trans_lt lt
    have earlier : p q u < p q j := mono q ((mono a).lt_iff_lt.mp before)
    have ul : u ∈ L := mem_filter.mpr ⟨uk, earlier.trans_eq eq.symm⟩
    exact earlier.not_ge (least u ul)
  intro q hq a ha i hi
  have eq : code q = code a := (fixed q hq).trans (fixed a ha).symm
  have read (j : ℕ) (hj : j ∈ range k) :
      (∑ u ∈ range (j+1), f q u) = ∑ u ∈ range (j+1), f a u := by
    have e : p q j = p a j :=
      le_antisymm (compare a q eq.ge j hj) (compare q a eq.le j hj)
    exact Nat.add_right_cancel e
  have prev : (∑ u ∈ range i, f q u) = ∑ u ∈ range i, f a u := by
    cases i with
    | zero => simp
    | succ j => exact read j (mem_range.mpr ((Nat.lt_succ_self j).trans (mem_range.mp hi)))
  have curr := read i hi
  rw [sum_range_succ, sum_range_succ, prev] at curr
  exact Nat.add_left_cancel curr

end UCost

namespace UCost
open UBound Finset

private lemma pow_le (k : ℕ) : k^k ≤ 3^k * k.factorial := by
  have e : Real.exp (k : ℝ) ≤ (3:ℝ)^k := by
    rw [← Real.exp_one_pow k]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have ratio := (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k).trans e
  have le := (div_le_iff₀ (show (0:ℝ) < k.factorial by positivity)).mp ratio
  exact_mod_cast le

private lemma pay (j k : ℕ) : j.factorial * (j+k)^k ≤ 6^k * (j+k).factorial := by
  rcases le_total k j with kj|jk
  · calc
      _ ≤ j.factorial * (6*(j+1))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 6^k * (j.factorial * (j+1)^k) := by rw [mul_pow,mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ Nat.factorial_mul_pow_le_factorial
  have fk : k.factorial*j.factorial ≤ (j+k).factorial := by
    calc
      _ ≤ (j+k).choose k * (k.factorial*j.factorial) :=
        Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))
      _ = _ := by rw [mul_comm k.factorial,← mul_assoc,Nat.add_choose_mul_factorial_mul_factorial]
  calc
    _ ≤ j.factorial * (2*k)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = j.factorial * (2^k * k^k) := by rw [mul_pow]
    _ ≤ j.factorial * (2^k * (3^k * k.factorial)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_le k))
    _ = 6^k * (k.factorial * j.factorial) := by
      rw [show (6:ℕ) = 2*3 by decide,mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ fk

lemma price {n h k : ℕ} (j : ℕ) (cost : 2592*n ≤ h*h) (kh : h ≤ k)
    (cheap : n+1 ≤ 2^h) :
    (n+1) * n.choose k * (4*(j+k)+k+k).choose k * j.factorial * 4^k ≤ (j+k).factorial := by
  have disc : n.choose k * 288^k ≤ k.factorial :=
    UGrow.price (show 9*n*288 ≤ k*k by
      rw [show 9*n*288=2592*n by ring]
      exact cost.trans (Nat.mul_le_mul kh kh))
  have ch : k.factorial * (4*(j+k)+k+k).choose k ≤ (6*(j+k))^k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 36^k by positivity)
  calc
    _ ≤ 36^k * (2^k * n.choose k * (4*(j+k)+k+k).choose k * j.factorial * 4^k) := by
      gcongr
      exact cheap.trans (Nat.pow_le_pow_right (by decide) kh)
    _ = (n.choose k * 288^k) * (4*(j+k)+k+k).choose k * j.factorial := by
      rw [show (288:ℕ) = 36*2*4 by decide,mul_pow,mul_pow]; ring
    _ ≤ k.factorial * (4*(j+k)+k+k).choose k * j.factorial :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ disc)
    _ ≤ (6*(j+k))^k * j.factorial := Nat.mul_le_mul_right _ ch
    _ = 6^k * (j.factorial * (j+k)^k) := by rw [mul_pow]; ring
    _ ≤ 6^k * (6^k * (j+k).factorial) := Nat.mul_le_mul_left _ (pay j k)
    _ = _ := by rw [← mul_assoc,← mul_pow]; norm_num

variable {n : ℕ}

def Extend (G : Fam n) (S : Pool n) (j h : ℕ) : Prop :=
  ∃ b : Word n, ∀ q ∈ G, ∃ T : Pool n, h ≤ T.card ∧ Disjoint S T ∧
    ∃ Z ⊆ S, Z.card ≤ j+T.card ∧ Same q b ((S \ Z) ∪ T)

lemma step {G : Fam n} {S : Pool n} {j h m : ℕ} (room : n ≤ S.card+m)
    (ne : G.Nonempty) (uni : UGrow.Fixed G S) (extn : Extend G S j h)
    (cost : 2592*m ≤ h*h) (cheap : m+1 ≤ 2^h) :
    ∃ H ⊆ G, H.Nonempty ∧ ∃ R : Pool n, ∃ k ≥ h, R.card = S.card + k ∧
      UGrow.Fixed H R ∧ G.card * j.factorial * 4^k ≤ H.card * (j+k).factorial := by
  classical
  obtain ⟨b,prop⟩ := extn
  have pick (q : Word n) : ∃ T : Pool n, q ∈ G → h ≤ T.card ∧ Disjoint S T ∧
      ∃ Z ⊆ S, Z.card ≤ j+T.card ∧ Same q b ((S \ Z) ∪ T) := by
    by_cases qg : q ∈ G
    · obtain ⟨T,m⟩ := prop q qg
      exact ⟨T,fun _ => m⟩
    exact ⟨∅,fun r => (qg r).elim⟩
  choose tag good using pick
  let R : Pool n := univ \ S
  have small : R.card ≤ m := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have inR (q : Word n) (qg : q ∈ G) : tag q ⊆ R := fun x hx =>
    mem_sdiff.mpr ⟨mem_univ _,fun xs => disjoint_left.mp (good q qg).2.1 xs hx⟩
  have inside (q : Word n) (qg : q ∈ G) : (tag q).card ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card (inR q qg)).trans small))
  obtain ⟨k,_,L,lg,ln,bd,ke⟩ := pin G ne (fun q => (tag q).card) _ inside
    (le_of_eq (card_range (m+1)))
  have labels (q : Word n) (ql : q ∈ L) : tag q ∈ R.powersetCard k :=
    mem_powersetCard.mpr ⟨inR q (lg ql),ke q ql⟩
  have cnt : (R.powersetCard k).card ≤ m.choose k := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose k small
  obtain ⟨T,tm,P,pl,pn,bd',te⟩ := pin L ln tag _ labels cnt
  have tk := (mem_powersetCard.mp tm).2
  have hits (q : Word n) (qp : q ∈ P) : h ≤ T.card ∧ Disjoint S T ∧
      ∃ Z ⊆ S, Z.card ≤ j+T.card ∧ Same q b ((S \ Z) ∪ T) := by
    rw [← te q qp]
    exact good q (lg (pl qp))
  obtain ⟨a,ap⟩ := pn
  have hk : h ≤ k := (hits a ap).1.trans_eq tk
  have dis := (hits a ap).2.1
  have cheapCode (q : Word n) (qp : q ∈ P) :
      ∑ i ∈ range T.card, code q b T S i ≤ 4*(j+k)+k := by
    obtain ⟨Z,zs,sz,agree⟩ := (hits q qp).2.2
    exact (gap_bound zs agree).trans (by omega)
  obtain ⟨H,hp,hn,bd'',eq⟩ := bars P ⟨a,ap⟩ (fun q => code q b T S)
    T.card (4*(j+k)+k) cheapCode
  have ord (q : Word n) (qh : q ∈ H) : Same q b T := by
    obtain ⟨Z,_,_,agree⟩ := (hits q (hp qh)).2.2
    exact agree.mono subset_union_right
  have hg := hp.trans (pl.trans lg)
  refine ⟨H,hg,hn,S ∪ T,k,hk,by rw [card_union_of_disjoint dis,tk],?_,?_⟩
  · intro u uh v vh
    exact recover dis (uni _ (hg uh) _ (hg vh)) ((ord u uh).trans (ord v vh).symm)
      (decode (eq u uh v vh))
  rw [tk] at bd''
  have key := bd.trans (Nat.mul_le_mul_left _ (bd'.trans (Nat.mul_le_mul_left _ bd'')))
  calc
    _ ≤ ((m+1) * (m.choose k * ((4*(j+k)+k+k).choose k * H.card))) * j.factorial * 4^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ key)
    _ = H.card * ((m+1) * m.choose k * (4*(j+k)+k+k).choose k * j.factorial * 4^k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (price j cost hk cheap)

def score (G : Fam n) (j : ℕ) : ℕ := G.card * j.factorial * 2^(n-j)

lemma best {F : Fam n} {w h : ℕ} (wn : w ≤ n) (ne : F.Nonempty)
    (cost : 2592*(n-w) ≤ h*h) (cheap : n-w+1 ≤ 2^h) (hp : 0 < h) :
    ∃ G ⊆ F, G.Nonempty ∧ ∃ S : Pool n, ∃ j : ℕ, S.card = w+j ∧ UGrow.Fixed G S ∧
      ¬Extend G S j h ∧
      ∀ L ⊆ F, L.Nonempty → ∀ A : Pool n, A.card = w → UGrow.Fixed L A →
        L.card * 2^n ≤ score G j := by
  classical
  let P := (F.powerset ×ˢ ((univ : Pool n).powerset)).filter fun p =>
    p.1.Nonempty ∧ w ≤ p.2.card ∧ UGrow.Fixed p.1 p.2
  have valid {H : Fam n} {R : Pool n} (hf : H ⊆ F) (hn : H.Nonempty)
      (wr : w ≤ R.card) (uni : UGrow.Fixed H R) : (H,R) ∈ P :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hf,mem_powerset.mpr (subset_univ _)⟩,
      hn,wr,uni⟩
  have pn : P.Nonempty := by
    obtain ⟨q,qf⟩ := ne
    refine ⟨({q},univ),valid (singleton_subset_iff.mpr qf) (singleton_nonempty q)
      (by simpa) ?_⟩
    intro a ha b hb
    rw [mem_singleton.mp ha,mem_singleton.mp hb]
    exact fun _ _ _ _ => Iff.rfl
  obtain ⟨⟨G,S⟩,mem,high⟩ :=
    P.exists_max_image (fun p => score p.1 (p.2.card-w)) pn
  obtain ⟨pair,gn,sw,fixed⟩ := mem_filter.mp mem
  have gf : G ⊆ F := mem_powerset.mp (mem_product.mp pair).1
  let j := S.card-w
  have eq : S.card = w+j := (Nat.add_sub_of_le sw).symm
  have best (H : Fam n) (R : Pool n) (hf : H ⊆ F) (hn : H.Nonempty)
      (wr : w ≤ R.card) (uni : UGrow.Fixed H R) :
      score H (R.card-w) ≤ score G j := high _ (valid hf hn wr uni)
  refine ⟨G,gf,gn,S,j,eq,fixed,?_,?_⟩
  · intro extn
    obtain ⟨H,hg,hn,R,k,kh,sz,uni,more⟩ := step (by omega) gn fixed extn cost cheap
    change R.card = S.card + k at sz
    have rn : R.card ≤ n := by simpa using card_le_univ R
    have le := best H R (hg.trans gf) hn (by omega) uni
    rw [show R.card-w = j+k by omega] at le
    have strict : 2^k < (4:ℕ)^k := Nat.pow_lt_pow_left (by decide) (by omega)
    have pos : 0 < G.card*j.factorial :=
      Nat.mul_pos (card_pos.mpr gn) (Nat.factorial_pos _)
    apply le.not_gt
    unfold score
    calc
      _ = G.card*j.factorial * 2^k * 2^(n-(j+k)) := by
        rw [mul_assoc (G.card*j.factorial) (2^k),← pow_add,show k+(n-(j+k))=n-j by omega]
      _ < G.card*j.factorial * 4^k * 2^(n-(j+k)) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left strict pos) (by positivity)
      _ ≤ _ := Nat.mul_le_mul_right _ more
  intro L lf ln A aw uni
  have le := best L A lf ln aw.ge uni
  simpa only [aw,Nat.sub_self,score,Nat.factorial_zero,mul_one,Nat.sub_zero] using le

def Hit (F : Fam n) (w : ℕ) (S : Pool n) (a : Word n) : Prop :=
  ∀ b ∈ F, ∃ U ⊆ S, w ≤ U.card ∧ Same a b U

lemma halt {F G : Fam n} {w h j : ℕ} {S : Pool n} {a : Word n} (gf : G ⊆ F)
    (sz : S.card = w+j) (none : ¬Extend G S j h) (ag : a ∈ G) (uni : UGrow.Fixed G S)
    {d : ℕ} (size : n = d+(w+h)) (ok : Anti F d) :
    Hit F w S a ∧ ∀ (R : Pool n) (b : Word n), Hit F w R b → w < (S ∩ R).card + h := by
  have some_match (b : Word n) :
      ∃ q ∈ G, ∀ U : Pool n, w ≤ U.card → Same q b U → (U \ S).card < h := by
    by_contra! bad
    apply none
    refine ⟨b,fun q qg => ?_⟩
    obtain ⟨U,uw,same,large⟩ := bad q qg
    refine ⟨U \ S,large,disjoint_left.mpr (fun _ xs xt => (mem_sdiff.mp xt).2 xs),
      S \ U,sdiff_subset,?_,same.mono ?_⟩
    · have p := card_sdiff_add_card_inter S U
      have r := card_sdiff_add_card_inter U S
      rw [inter_comm U S] at r
      omega
    intro x hx
    rcases mem_union.mp hx with first|last
    · by_contra xu
      exact (mem_sdiff.mp first).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp first).1,xu⟩)
    exact (mem_sdiff.mp last).1
  constructor
  · intro b bf
    obtain ⟨q,qg,miss⟩ := some_match b
    obtain ⟨E,sub,eq,same⟩ := deletion q b univ
    have small := eq.le.trans (dist_of_lcs (ok q (gf qg) b bf))
    let U : Pool n := univ \ E
    have sz' : w+h ≤ U.card := by
      unfold U
      rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]
      omega
    have few := miss U (by omega) same
    have := card_sdiff_add_card_inter U S
    exact ⟨U ∩ S,inter_subset_right,by omega,
      ((uni _ ag _ qg).mono inter_subset_right).trans (same.mono inter_subset_left)⟩
  intro R b hit
  obtain ⟨q,qg,miss⟩ := some_match b
  obtain ⟨U,ur,big,same⟩ := hit q (gf qg)
  have few := miss U big same.symm
  have sub : U ∩ S ⊆ S ∩ R := fun _ hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).2,ur (mem_inter.mp hx).1⟩
  have := card_le_card sub
  have split := card_sdiff_add_card_inter U S
  omega

end UCost
open Finset UBound

theorem ulam_sqrt_concentration {n d w h : ℕ} (size : n = d+(w+h))
    (F : Fam n) (ne : F.Nonempty) (ok : Anti F d)
    (cost : 2592*(d+h) ≤ h*h) (cheap : d+h+1 ≤ 2^h) (hp : 0 < h) :
    ∃ j : ℕ, F.card * w.factorial * 2^j ≤ n.factorial ∧
      ∃ S : Pool n, S.card = w+j ∧
      (∃ a ∈ F, ∀ b ∈ F, ∃ U ⊆ S, w ≤ U.card ∧ Same a b U) ∧
      ∀ (R : Pool n) (b : Word n),
        (∀ q ∈ F, ∃ U ⊆ R, w ≤ U.card ∧ Same b q U) → w < (S ∩ R).card + h := by
  classical
  have nw : n-w = d+h := by omega
  obtain ⟨G,gf,gn,S,j,sz,uni,none,high⟩ := UCost.best (show w ≤ n by omega) ne
    (by rwa [nw]) (by rwa [nw]) hp
  obtain ⟨z,zg⟩ := gn
  have zf := gf zg
  obtain ⟨core,all⟩ := UCost.halt gf sz none zg uni size ok
  refine ⟨j,?_,S,sz,⟨z,zf,core⟩,all⟩
  have pick : ∀ q : Word n, ∃ V : Pool n, q ∈ F → V ⊆ S ∧ V.card = w ∧ Same z q V := by
    intro q
    by_cases qf : q ∈ F
    · obtain ⟨T,ts,l,agree⟩ := core q qf
      obtain ⟨V,vt,eq⟩ := Finset.exists_subset_card_eq (show w ≤ T.card by omega)
      exact ⟨V,fun _ => ⟨vt.trans ts,eq,agree.mono vt⟩⟩
    exact ⟨∅,fun hq => (qf hq).elim⟩
  choose tag cond using pick
  have inside (q : Word n) (qf : q ∈ F) : tag q ∈ S.powersetCard w :=
    mem_powersetCard.mpr ⟨(cond _ qf).1,(cond _ qf).2.1⟩
  have howmany : (S.powersetCard w).card ≤ S.card.choose w := by
    rw [card_powersetCard]
  obtain ⟨V,vm,L,lf,ln,bd,eq⟩ :=
    UBound.pin F ⟨z,zf⟩ tag _ inside howmany
  have vw := (mem_powersetCard.mp vm).2
  have fixed : UGrow.Fixed L V := by
    have one (q : Word n) (qg : q ∈ L) : Same z q V := by
      rw [← eq q qg]
      exact (cond q (lf qg)).2.2
    exact fun a ag b bg => (one a ag).symm.trans (one b bg)
  have top := high L lf ln V vw fixed
  have sn : S.card ≤ n := by simpa using card_le_univ S
  have fac : S.card.choose w * w.factorial * j.factorial = S.card.factorial := by
    rw [sz,add_comm w j,mul_assoc,mul_comm w.factorial,← mul_assoc,Nat.add_choose_mul_factorial_mul_factorial]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^n by positivity)
  calc
    _ = F.card * 2^n * (w.factorial * 2^j) := by ring
    _ ≤ (S.card.choose w * L.card) * 2^n * (w.factorial * 2^j) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bd)
    _ = S.card.choose w * (L.card * 2^n) * (w.factorial * 2^j) := by ring
    _ ≤ S.card.choose w * UCost.score G j * (w.factorial * 2^j) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ top)
    _ = G.card * (S.card.choose w * w.factorial * j.factorial) * (2^(n-j) * 2^j) := by
      unfold UCost.score
      ring
    _ = G.card * S.card.factorial * 2^n := by
      rw [fac,← pow_add,Nat.sub_add_cancel (show j ≤ n by omega)]
    _ ≤ _ := Nat.mul_le_mul_right _ (UGrow.cap _ _ uni)
