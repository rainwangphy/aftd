import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_partial_word_count

Topic: combinatorics   Node: 37cedc157847

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 in arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to lower it. Helper for ulam_polynomial_anticode. Local counting of permutations with varying missing labels. Compare the two-ball cover of arXiv:2612.40620 §4. Here the exponent is the residual budget t and each record has only polynomially many choices.

Take n,d positive, t≤2d and q,h≤d. Let F be a nonempty family of permutations, H fixed of size h, J of size at most 5d and P of size at most 1024d². Each i in F has a q-set Qi⊆P. For each label x fix at most 4096d² positions, containing its position in every i where x is outside Qi∪H. On the complement of H∪Qi∪Qj every pair i,j agrees outside J, and its distance there before omitting J plus |Qi∪Qj| is at most q+t. Then |F|≤(2097152 d³)^t n^(q+h).
-/

namespace UBound
open Finset
variable {n : ℕ}

private lemma recover_inj (a : Word n) : Function.Injective (pos a) := by
  intro x y h
  exact a.symm.injective (Fin.ext h)

private def recover_window (a : Word n) (r : ℕ) (z : Fin n) : Pool n :=
  univ.filter fun x => pos a x ≤ pos a z + r ∧ pos a z ≤ pos a x + r

private lemma recover_window_card (a : Word n) (r : ℕ) (z : Fin n) :
    (recover_window a r z).card ≤ 2 * r + 1 := by
  have sub : (recover_window a r z).image (pos a) ⊆ Icc (pos a z - r) (pos a z + r) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨hi, lo⟩ := (mem_filter.mp hx).2
    exact mem_Icc.mpr ⟨by omega, hi⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ (recover_inj a), Nat.card_Icc] at h
  omega

private lemma recover_between (a : Word n) {r : ℕ} {L : Pool n} {x y : Fin n}
    (small : L.card < r) (far : pos a x + r < pos a y) :
    ∃ z ∉ L, pos a x < pos a z ∧ pos a z < pos a y := by
  have lt : (L.image (pos a)).card < (Ioo (pos a x) (pos a y)).card := by
    rw [card_image_of_injective _ (recover_inj a), Nat.card_Ioo]
    omega
  obtain ⟨p, hp, out⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨lo, hi⟩ := mem_Ioo.mp hp
  have pn : p < n := hi.trans (a.symm y).isLt
  let z := a ⟨p, pn⟩
  have eq : pos a z = p := by simp [z, pos]
  refine ⟨z, ?_, ?_⟩
  · exact fun hz => out (mem_image.mpr ⟨z, hz, eq⟩)
  · rw [eq]
    exact ⟨lo, hi⟩

private lemma recover_same {a b : Word n} {S T U B : Pool n} {r : ℕ}
    (sub : T ⊆ S) (big : (((univ \ S) ∪ (S \ T)) ∪ U).card < r)
    (band : ∀ z ∈ S \ T, recover_window a r z ⊆ B)
    (hT : Same a b T) (hU : Same a b (S \ U)) : Same a b (S \ (U ∩ B)) := by
  let R := S \ (U ∩ B)
  have keep (x : Fin n) (hx : x ∈ R) (xb : x ∈ B) : x ∈ S \ U :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun xu =>
      (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨xu, xb⟩)⟩
  have center (z : Fin n) (hz : z ∈ S \ T) : z ∈ B :=
    band z hz (mem_filter.mpr ⟨mem_univ z, by omega, by omega⟩)
  have cover (x : Fin n) (hx : x ∈ R) : x ∈ T ∨ x ∈ S \ U := by
    by_cases h : x ∈ T
    · exact Or.inl h
    · exact Or.inr (keep x hx (center x (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, h⟩)))
  have step (x : Fin n) (hx : x ∈ R) (y : Fin n) (hy : y ∈ R)
      (lt : pos a x < pos a y) : pos b x < pos b y := by
    by_cases near : pos a y ≤ pos a x + r
    · by_cases xt : x ∈ T
      · by_cases yt : y ∈ T
        · exact (hT x xt y yt).mp lt
        have j : y ∈ S \ T := mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, yt⟩
        have xb : x ∈ B := band y j (mem_filter.mpr ⟨mem_univ x, by omega, near⟩)
        exact (hU x (keep x hx xb) y (keep y hy (center y j))).mp lt
      · have j : x ∈ S \ T := mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, xt⟩
        have yb : y ∈ B := band x j (mem_filter.mpr ⟨mem_univ y, near, by omega⟩)
        exact (hU x (keep x hx (center x j)) y (keep y hy yb)).mp lt
    obtain ⟨z, out, xz, zy⟩ := recover_between a big (lt_of_not_ge near)
    have zs : z ∈ S := by
      by_contra h
      exact out (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ z, h⟩)))
    have zt : z ∈ T := by
      by_contra h
      exact out (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨zs, h⟩)))
    have zu : z ∈ S \ U := mem_sdiff.mpr ⟨sub zt, fun h => out (mem_union_right _ h)⟩
    have left : pos b x < pos b z := by
      rcases cover x hx with h | h
      · exact (hT x h z zt).mp xz
      · exact (hU x h z zu).mp xz
    have right : pos b z < pos b y := by
      rcases cover y hy with h | h
      · exact (hT z zt y h).mp zy
      · exact (hU z zu y h).mp zy
    exact left.trans right
  intro x hx y hy
  refine ⟨step x hx y hy, ?_⟩
  intro lt
  rcases lt_trichotomy (pos a x) (pos a y) with h | h | h
  · exact h
  · have eq : x = y := recover_inj a h
    subst y
    exact (lt_irrefl _ lt).elim
  · exact (lt_asymm lt (step y hy x hx h)).elim

end UBound

namespace UBound
open Finset
variable {n d q h u : ℕ} {a b : Word n} {Q : Word n → Pool n} {H J P : Pool n}

def common (Q : Word n → Pool n) (H : Pool n) (a b : Word n) : Pool n :=
  (univ \ H) \ (Q a ∪ Q b)
noncomputable def bill (Q : Word n → Pool n) (H : Pool n) (a b : Word n) : ℕ :=
  (Q a ∪ Q b).card + dist a b (common Q H a b)

lemma pool_for (F : Fam n) (hd : 0 < d) (hu : u ≤ 2*d) (hq : q ≤ d)
    (hh : H.card ≤ d) (hj : J.card ≤ 5*d)
    (validQ : ∀ c ∈ F, Q c ⊆ P ∧ (Q c).card = q)
    (ha : a ∈ F) (le : ∀ c ∈ F, bill Q H a c ≤ q + u)
    (co : ∀ c ∈ F, Same a c (common Q H a c \ J)) :
    ∃ X : Pool n, X.card ≤ 512*d^2 ∧ ∃ A : Word n → Pool n,
      ∀ c ∈ F, Q a ⊆ A c ∧ Q c ⊆ A c ∧ A c ⊆ P ∪ X ∧
        (A c).card ≤ q+u ∧ Same a c ((univ \ H) \ A c) := by
  classical
  let r := 12*d
  let X := J.biUnion (recover_window a r)
  have xs : X.card ≤ 512*d^2 := by
    calc
      X.card ≤ ∑ z ∈ J, (recover_window a r z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ J, (2*r+1) := sum_le_sum fun z _ => recover_window_card a r z
      _ = J.card * (2*r+1) := by simp
      _ ≤ (5*d)*(26*d) := Nat.mul_le_mul hj (by unfold r; omega)
      _ ≤ _ := by nlinarith
  have hA (c : Word n) (hc : c ∈ F) : ∃ D : Pool n, Q a ⊆ D ∧ Q c ⊆ D ∧ D ⊆ P ∪ X ∧
      D.card ≤ q+u ∧ Same a c ((univ \ H) \ D) := by
    let S := common Q H a c
    let T := S \ J
    have low : q ≤ (Q a ∪ Q c).card := (validQ a ha).2.ge.trans (card_le_card subset_union_left)
    have top := le c hc
    unfold bill at top
    obtain ⟨U,_,ue,ag⟩ := deletion a c S
    have ul : U.card ≤ u := by unfold S at ue; omega
    have ss : (univ \ S).card ≤ d+(q+u) := by
      have inc : univ \ S ⊆ H ∪ (Q a ∪ Q c) := by
        intro x hx
        simp [S,common] at hx ⊢
        tauto
      exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add hh (by omega)))
    have sub : S \ T ⊆ J := by intro x hx; simp [T] at hx; tauto
    have lim : (((univ \ S) ∪ (S \ T)) ∪ U).card < r := by
      have e := card_union_le (univ \ S) (S \ T)
      have f := card_union_le ((univ \ S) ∪ (S \ T)) U
      have g := (card_le_card sub).trans hj
      unfold r
      omega
    have band : ∀ z ∈ S \ T, recover_window a r z ⊆ X :=
      fun z hz _ hx => mem_biUnion.mpr ⟨z,sub hz,hx⟩
    have same := recover_same sdiff_subset lim band (co c hc) ag
    refine ⟨Q a ∪ Q c ∪ (U ∩ X), subset_union_left.trans subset_union_left,
      subset_union_right.trans subset_union_left,
      union_subset (Subset.trans (union_subset (validQ a ha).1 (validQ c hc).1) subset_union_left)
        (inter_subset_right.trans subset_union_right), ?_, same.mono ?_⟩
    · refine (card_union_le _ _).trans ?_
      have sm := card_le_card (show U ∩ X ⊆ U from inter_subset_left)
      unfold S at ue
      omega
    intro x hx
    simp [S,common] at hx ⊢
    tauto
  choose! A he using hA
  exact ⟨X,xs,A,he⟩

end UBound

namespace UBound
open Finset
variable {n q u : ℕ} {a b : Word n} {Q : Word n → Pool n} {H : Pool n}

lemma two_hit (ha : (Q a).card = q) (hb : (Q b).card = q)
    (hu : bill Q H a b = q + u) :
    ∃ W : Pool n, (W \ Q a).card ≤ 2*u ∧ (W \ Q b).card ≤ 2*u ∧
      ∀ (A B : Pool n) (c : Word n), Q a ⊆ A → Q b ⊆ B →
      Same a c ((univ \ H) \ A) → Same b c ((univ \ H) \ B) →
      q + u ≤ ((A ∪ B) ∩ W).card := by
  let S := common Q H a b
  obtain ⟨D,ds,dsz,de,_⟩ := ulam_distance_witness (le_refl (dist a b S))
  let W := (Q a ∪ Q b) ∪ D
  have low := ha.ge.trans (card_le_card (show Q a ⊆ Q a ∪ Q b from subset_union_left))
  have sz : W.card ≤ q + 2*u := by
    have le := card_union_le (Q a ∪ Q b) D
    change (Q a ∪ Q b).card + dist a b S = q+u at hu
    unfold W
    omega
  have qa : Q a ⊆ W := Subset.trans subset_union_left subset_union_left
  have qb : Q b ⊆ W := Subset.trans subset_union_right subset_union_left
  refine ⟨W,by rw [card_sdiff_of_subset qa,ha]; omega,
    by rw [card_sdiff_of_subset qb,hb]; omega,?_⟩
  intro A B c h1 h2 h3 h4
  have same : Same a b (D \ (D ∩ (A ∪ B))) := by
    refine Same.trans (b := c) (h3.mono ?_) (h4.symm.mono ?_)
    · intro x hx
      have e := ds (mem_sdiff.mp hx).1
      simp [S,common] at e hx ⊢
      tauto
    intro x hx
    have e := ds (mem_sdiff.mp hx).1
    simp [S,common] at e hx ⊢
    tauto
  have dis : Disjoint (Q a ∪ Q b) (D ∩ (A ∪ B)) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (ds (mem_inter.mp hy).1)).2 hx
  have lhs : Q a ∪ Q b ⊆ A ∪ B := union_subset_union h1 h2
  have sub : (Q a ∪ Q b) ∪ (D ∩ (A ∪ B)) ⊆ (A ∪ B) ∩ W :=
    union_subset (subset_inter lhs subset_union_left)
      (subset_inter inter_subset_right (Subset.trans inter_subset_left subset_union_right))
  rw [← hu]
  change (Q a ∪ Q b).card + dist a b S ≤ _
  rw [← de]
  exact (Nat.add_le_add_left (dist_le same) _).trans
    ((card_union_of_disjoint dis).ge.trans (card_le_card sub))

end UBound

namespace UBound
open Finset

private lemma record_pin {n k : ℕ} (F : Fam n) (A B : Word n → Pool n)
    (L M : Pool n) (ne : F.Nonempty) (hl : L.card ≤ k) (hm : M.card ≤ k) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ 4^k * G.card ∧
      ∀ a ∈ G, ∀ b ∈ G, A a ∩ L = A b ∩ L ∧ B a ∩ M = B b ∩ M := by
  let tag (a : Word n) := (A a ∩ L, B a ∩ M)
  have inside (a : Word n) (_ha : a ∈ F) : tag a ∈ L.powerset ×ˢ M.powerset :=
    mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  have small : (L.powerset ×ˢ M.powerset).card ≤ 4^k := by
    rw [card_product, card_powerset, card_powerset]
    calc
      _ ≤ 2^k * 2^k := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hl)
        (Nat.pow_le_pow_right (by decide) hm)
      _ = 4^k := (mul_pow (2 : ℕ) 2 k).symm
  obtain ⟨val, _, G, gf, ng, bound, eq⟩ := pin F ne tag _ inside small
  refine ⟨G, gf, ng, bound, ?_⟩
  intro a ha b hb
  exact Prod.mk.inj ((eq a ha).trans (eq b hb).symm)

private lemma record_parts {n : ℕ} (L W D U : Pool n) (sub : L ⊆ U) (out : U \ W ⊆ D) :
    U = L ∪ (U ∩ (W \ L)) ∪ (U ∩ D) := by
  ext x
  have h₁ : x ∈ L → x ∈ U := fun h => sub h
  have h₂ : x ∈ U → x ∉ W → x ∈ D := fun hu hw => out (mem_sdiff.mpr ⟨hu, hw⟩)
  simp only [mem_union, mem_inter, mem_sdiff]
  tauto

lemma records {n d q u v : ℕ} (F : Fam n) (A B : Word n → Pool n) (L M W X : Pool n)
    (ne : F.Nonempty) (hd : 0 < d) (hv : v ≤ u)
    (wl : (W \ L).card ≤ 2*u) (wm : (W \ M).card ≤ 2*u)
    (pool : X.card ≤ 2048*d^2)
    (inc : ∀ a ∈ F, L ⊆ A a ∧ M ⊆ B a ∧ A a ∪ B a ⊆ X)
    (size : ∀ a ∈ F, (A a).card ≤ q + u ∧ (B a).card ≤ q + u ∧
      (A a ∩ B a).card = q + v ∧ q + u ≤ ((A a ∪ B a) ∩ W).card) :
    ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ (16^u * (16384*d^3)^(u-v)) * G.card ∧
      ∀ a ∈ G, ∀ b ∈ G, A a = A b ∧ B a = B b := by
  let outside (a : Word n) := (A a ∪ B a) \ W
  have few (a : Word n) (ha : a ∈ F) : (outside a).card ≤ u - v := by
    obtain ⟨asize, bsize, both, hit⟩ := size a ha
    have h₁ := card_union_add_card_inter (A a) (B a)
    have h₂ := card_sdiff_add_card_inter (A a ∪ B a) W
    unfold outside
    omega
  have inside (a : Word n) (ha : a ∈ F) : outside a ∈ atMost X (u-v) :=
    atMost_mem (sdiff_subset.trans (inc a ha).2.2) (few a ha)
  have px : X.card ≤ 2048*d^3 :=
    pool.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by decide : 2 ≤ 3)))
  obtain ⟨D, _, K, kf, nk, boundK, eq⟩ :=
    pin F ne outside _ inside (atMost_bound X (u-v) (2048*d^3) (by positivity) px)
  have ds : D.card ≤ u-v := by
    obtain ⟨a, ha⟩ := nk
    rw [← eq a ha]
    exact few a (kf ha)
  obtain ⟨J, jk, nj, boundJ, eqJ⟩ := record_pin K A B D D nk ds ds
  obtain ⟨G, gj, ng, boundG, eqG⟩ := record_pin J A B (W \ L) (W \ M) nj wl wm
  have gk : G ⊆ K := gj.trans jk
  have gf : G ⊆ F := gk.trans kf
  refine ⟨G, gf, ng, ?_, ?_⟩
  · calc
      F.card ≤ (2 * (2048*d^3))^(u-v) * K.card := boundK
      _ ≤ (2 * (2048*d^3))^(u-v) * (4^(u-v) * (4^(2*u) * G.card)) :=
        Nat.mul_le_mul_left _ (boundJ.trans (Nat.mul_le_mul_left _ boundG))
      _ = (16^u * (16384*d^3)^(u-v)) * G.card := by
        rw [← mul_assoc, ← mul_pow, show 2 * (2048*d^3) * 4 = 16384*d^3 by ring,
          pow_mul, show (4 : ℕ)^2 = 16 by decide]
        ring
  have partA (a : Word n) (ha : a ∈ G) :
      A a = L ∪ (A a ∩ (W \ L)) ∪ (A a ∩ D) := by
    refine record_parts L W D _ (inc a (gf ha)).1 ?_
    rw [← eq a (gk ha)]
    exact sdiff_subset_sdiff subset_union_left Subset.rfl
  have partB (a : Word n) (ha : a ∈ G) :
      B a = M ∪ (B a ∩ (W \ M)) ∪ (B a ∩ D) := by
    refine record_parts M W D _ (inc a (gf ha)).2.1 ?_
    rw [← eq a (gk ha)]
    exact sdiff_subset_sdiff subset_union_right Subset.rfl
  intro a ha b hb
  obtain ⟨ad, bd⟩ := eqJ a (gj ha) b (gj hb)
  obtain ⟨aw, bw⟩ := eqG a ha b hb
  constructor
  · exact (partA a ha).trans (by rw [aw, ad]; exact (partA b hb).symm)
  · exact (partB a ha).trans (by rw [bw, bd]; exact (partB b hb).symm)

end UBound

namespace UBound
open Finset
variable {n q h d u v : ℕ}

lemma restored (F : Fam n) (Q : Word n → Pool n) (H E : Pool n)
    (options : Fin n → Finset ℕ) (hd : 0 < d) (hn : 0 < n) (ne : F.Nonempty)
    (hh : H.card = h) (es : E.card ≤ 3*d) (ev : E.card = q+v)
    (hq : ∀ c ∈ F, Q c ⊆ E ∧ (Q c).card = q)
    (co : ∀ a ∈ F, ∀ b ∈ F, Same a b ((univ \ H) \ E))
    (osl : ∀ x, (options x).card ≤ 4096*d^2)
    (opt : ∀ a ∈ F, ∀ x ∉ Q a ∪ H, pos a x ∈ options x) :
    F.card ≤ (16384*d^3)^v * n^(q+h) := by
  classical
  have vis (a : Word n) (ha : a ∈ F) : (E \ Q a).card = v := by
    rw [card_sdiff_of_subset (hq a ha).1,(hq a ha).2,ev]
    omega
  have sl : (E.powersetCard v).card ≤ (3*d)^v := by
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left es _)
  obtain ⟨L,hl,G,gf,gn,gs,ge⟩ := pin F ne (fun a => E \ Q a) _ (fun a ha =>
    mem_powersetCard.mpr ⟨sdiff_subset,vis a ha⟩) sl
  have lc := (mem_powersetCard.mp hl).2
  have er (a : Word n) (ha : a ∈ G) : Q a = E \ L := by
    rw [← ge a ha]
    ext x
    have s : x ∈ Q a → x ∈ E := fun h => (hq a (gf ha)).1 h
    simp; tauto
  obtain ⟨c,hc⟩ := id gn
  have esz : ((E \ L) ∪ H).card ≤ q+h := by
    refine (card_union_le _ _).trans ?_
    rw [← er c hc,(hq c (gf hc)).2,hh]
  obtain ⟨I,ig,ine,isz,ip⟩ := pinVals G gn ((E \ L) ∪ H) pos (fun _ => range n) n
    (fun a _ x _ => mem_range.mpr (a.symm x).isLt) (fun _ _ => (card_range _).le)
  have mem (a : Word n) (ha : a ∈ I) (x : Fin n) (hx : x ∈ L \ H) :
      pos a x ∈ options x := by
    apply opt a (gf (ig ha)) x
    rw [er a (ig ha)]
    simp at hx ⊢
    tauto
  obtain ⟨K,ki,_,ks,kp⟩ := pinVals I ine (L \ H) pos options (4096*d^2) mem (fun x _ => osl x)
  have uniq : K.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have ia := ki ha
    have ib := ki hb
    apply fill a b (H ∪ E)
    · exact (co a (gf (ig ia)) b (gf (ig ib))).mono (by intro x hx; simp at hx ⊢; tauto)
    intro x hx
    by_cases ht : x ∈ L \ H
    · exact kp a ha b hb x ht
    apply ip a ia b ib x
    simp at hx ht ⊢
    tauto
  have til : I.card ≤ (4096*d^2)^v := by
    have bnd := ks.trans (Nat.mul_le_mul_left _ uniq)
    rw [mul_one] at bnd
    exact bnd.trans (Nat.pow_le_pow_right (by positivity) ((card_le_card sdiff_subset).trans lc.le))
  have tg := isz.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hn esz) til)
  calc
    _ ≤ (3*d)^v * (n^(q+h) * (4096*d^2)^v) := gs.trans (Nat.mul_le_mul_left _ tg)
    _ = (3*d * (4096*d^2))^v * n^(q+h) := by rw [mul_pow (3*d) (4096*d^2)]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by nlinarith) _)
end UBound

namespace UBound
open Finset
variable {n d q h t : ℕ}

def base (d : ℕ) := 2097152*d^3

end UBound

open Finset UBound

theorem ulam_partial_word_count {n d q h t : ℕ}
    (F : Fam n) (Q : Word n → Pool n) (H J P : Pool n)
    (options : Fin n → Finset ℕ) (hd : 0 < d) (hn : 0 < n) (ne : F.Nonempty)
    (ht : t ≤ 2*d) (hq : q ≤ d) (hh : H.card = h) (hs : h ≤ d)
    (hj : J.card ≤ 5*d) (hp : P.card ≤ 1024*d^2)
    (validQ : ∀ c ∈ F, Q c ⊆ P ∧ (Q c).card = q)
    (le : ∀ a ∈ F, ∀ c ∈ F, bill Q H a c ≤ q + t)
    (co : ∀ a ∈ F, ∀ c ∈ F, Same a c (common Q H a c \ J))
    (osl : ∀ x, (options x).card ≤ 4096*d^2)
    (opt : ∀ a ∈ F, ∀ x ∉ Q a ∪ H, pos a x ∈ options x) :
    F.card ≤ (2097152*d^3)^t * n^(q+h) := by
  classical
  change F.card ≤ (UBound.base d)^t * n^(q+h)
  obtain ⟨⟨a,b⟩,hab,mx⟩ := (F ×ˢ F).exists_max_image (fun z => bill Q H z.1 z.2)
    (ne.product ne)
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  let u := bill Q H a b - q
  have bot : q ≤ bill Q H a b :=
    (validQ a ha).2.ge.trans ((card_le_card subset_union_left).trans (Nat.le_add_right _ _))
  have eq : bill Q H a b = q+u := by unfold u; omega
  have ut : u ≤ t := by have := le a ha b hb; omega
  have ux := ut.trans ht
  have max2 (i : Word n) (hi : i ∈ F) (j : Word n) (hj : j ∈ F) :
      bill Q H i j ≤ q + u := (mx (i,j) (mem_product.mpr ⟨hi,hj⟩)).trans eq.le
  obtain ⟨W,wl,wm,hit⟩ := two_hit (validQ a ha).2 (validQ b hb).2 eq
  obtain ⟨X,xs,A,ag⟩ := pool_for F hd ux hq (hh.le.trans hs) hj validQ ha (max2 a ha) (co a ha)
  obtain ⟨Y,ys,B,bg⟩ := pool_for F hd ux hq (hh.le.trans hs) hj validQ hb (max2 b hb) (co b hb)
  have low (i : Word n) (hi : i ∈ F) : q ≤ (A i ∩ B i).card :=
    (validQ i hi).2.ge.trans (card_le_card (subset_inter (ag i hi).2.1 (bg i hi).2.1))
  have up (i : Word n) (hi : i ∈ F) : (A i ∩ B i).card ≤ q+u :=
    (card_le_card inter_subset_left).trans (ag i hi).2.2.2.1
  have num : (range (u+1)).card ≤ 2^u := by
    rw [card_range]
    exact Nat.lt_two_pow_self
  obtain ⟨v,hv,L,lf,ln,ls,lv⟩ := pin F ne (fun i => (A i ∩ B i).card - q) _
    (fun i hi => mem_range.mpr (by have := up i hi; omega)) num
  have vu := Nat.le_of_lt_succ (mem_range.mp hv)
  have ve (i : Word n) (hi : i ∈ L) : (A i ∩ B i).card = q+v := by
    have := lv i hi
    have := low i (lf hi)
    omega
  have ps : (P ∪ X ∪ Y).card ≤ 2048*d^2 := by
    have := card_union_le P X
    have := card_union_le (P ∪ X) Y
    omega
  obtain ⟨G,gl,gn,gs,ge⟩ := records L A B (Q a) (Q b) W _ ln hd vu wl wm ps
    (fun i hi => by
      have aa := ag i (lf hi)
      have bb := bg i (lf hi)
      refine ⟨aa.1,bb.1,union_subset (aa.2.2.1.trans subset_union_left) (bb.2.2.1.trans ?_)⟩
      exact union_subset (Subset.trans subset_union_left subset_union_left) subset_union_right)
    (fun i hi => by
      have aa := ag i (lf hi)
      have bb := bg i (lf hi)
      exact ⟨aa.2.2.2.1,bb.2.2.2.1,ve i hi,hit _ _ i aa.1 bb.1 aa.2.2.2.2 bb.2.2.2.2⟩)
  obtain ⟨c,hc⟩ := id gn
  have gf := gl.trans lf
  have ce := ve c (gl hc)
  have ca := (ag c (gf hc)).2.2.2.1
  have cb := (bg c (gf hc)).2.2.2.1
  have da := card_sdiff_add_card_inter (A c) (B c)
  have db := card_sdiff_add_card_inter (B c) (A c)
  rw [inter_comm] at db
  have both (i : Word n) (hi : i ∈ G) : Same a i ((univ \ H) \ A c) ∧
      Same b i ((univ \ H) \ B c) := by
    rw [(ge c hc i hi).1,(ge c hc i hi).2]
    exact ⟨(ag i (gf hi)).2.2.2.2,(bg i (gf hi)).2.2.2.2⟩
  obtain ⟨K,kg,kn,ks,ke⟩ := ulam_merge_orders G (A c) (B c) (univ \ H) (u := u) gn (by omega) (by omega)
    (fun i hi j hj => ⟨(both i hi).1.symm.trans (both j hj).1,
      (both i hi).2.symm.trans (both j hj).2⟩)
  have final := restored K Q H (A c ∩ B c) options hd hn kn hh (by omega) ce
    (fun i hi => by
      have gi := kg hi
      rw [(ge c hc i gi).1,(ge c hc i gi).2]
      exact ⟨subset_inter (ag i (gf gi)).2.1 (bg i (gf gi)).2.1, (validQ i (gf gi)).2⟩)
    ke osl (fun i hi => opt i (gf (kg hi)))
  calc
    _ ≤ 2^u * (16^u * (16384*d^3)^(u-v) * (4^u * ((16384*d^3)^v * n^(q+h)))) :=
      ls.trans (Nat.mul_le_mul_left _ (gs.trans (Nat.mul_le_mul_left _
        (ks.trans (Nat.mul_le_mul_left _ final)))))
    _ = (UBound.base d)^u * n^(q+h) := by
      have e : UBound.base d = 2*16*4*(16384*d^3) := by unfold UBound.base; ring
      rw [e,mul_pow (2*16*4),mul_pow (2*16),mul_pow 2]
      conv_rhs => rw [← Nat.sub_add_cancel vu, pow_add (16384*d^3)]
      simp only [Nat.sub_add_cancel vu]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold UBound.base; positivity) ut)
