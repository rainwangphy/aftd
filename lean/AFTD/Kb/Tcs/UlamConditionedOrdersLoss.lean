import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoSidedLoss
import AFTD.Kb.Tcs.UlamSpreadOrdersLoss
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDenseOrdersMeet
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_conditioned_orders_loss

Topic: combinatorics   Node: 32c0820aced4

Provenance: helper lemma. IN-3847, OP-4544. Two-sided comparison in state/campaigns/ulam_anticode_conjecture/coupling.md Sections 1–4, for arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2.

Let two families F,G of permutations on Fin n fix orders on A,B respectively, with every pair across the families sharing at least t labels in order. Suppose each support has at most t+J labels, with at least t in the intersection. Each group occupies a fraction at least 2^(-J) of its cylinder. Fixing the extension of its order by any l outside labels costs a factor at least w^l in size. Under the stated numeric tests for k, the two fixed orders agree on a subset L of A ∩ B with t ≤ |L|+10k.
-/

set_option maxHeartbeats 1200000
section

namespace ULoad
open UBound USlice Finset
open scoped Classical

-- A prescribed exterior order can be interleaved with the fixed order on A
-- in at most choose(2h+k,k) ways. Each interleaving has the spread bound.
private lemma trim_order {n k w h : ℕ} {p : ℝ} (A : Pool n) (F : Fam n)
    (ha : A.card+1 ≤ 2*h) (wp : 0 < w) (pp : 0 < p)
    (rate : 2*((2*h+k).choose k : ℝ) ≤ p*w^k)
    (pure : Uniform F A) (sp : Spread F A w)
    (I : Pool n) (dis : Disjoint I A) (ik : I.card = k) (a : Word n) :
    2*((F.filter fun x => Same x a I).card:ℝ) ≤ p * F.card := by
  let E := F.filter fun x => Same x a I
  change 2*(E.card:ℝ) ≤ p * F.card
  by_cases ne : E.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne, card_empty, Nat.cast_zero, mul_zero]
    exact mul_nonneg pp.le (Nat.cast_nonneg _)
  have ef : E ⊆ F := filter_subset _ _
  have fixA : Uniform E A := fun x hx y hy => pure x (ef hx) y (ef hy)
  have fixI : Uniform E I := by
    intro x hx y hy
    have xa : Same x a I := (mem_filter.mp hx).2
    have ya : Same y a I := (mem_filter.mp hy).2
    exact xa.trans ya.symm
  have small : (range (A.card+1)).card ≤ 2*h := by rw [card_range]; exact ha
  obtain ⟨G,ge,_,bound,fixed⟩ := UThick.marked_order E A I (range (A.card+1))
    ne dis.symm small fixA fixI
    (fun x _ i _ => mem_range.mpr (Nat.lt_succ_of_le (UPacket.rk_bound x A i)))
  have cost := sp G (ge.trans ef) I dis.symm fixed
  rw [ik] at bound cost
  have count : 2*E.card*w^k ≤ 2*(2*h+k).choose k*F.card := by
    calc
      _ ≤ 2*((2*h+k).choose k * G.card)*w^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound)
      _ = 2*(2*h+k).choose k*(w^k*G.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cost
  have rate' : 2*((2*h+k).choose k:ℝ) ≤ p*(w:ℝ)^k := by
    simpa only [Nat.cast_pow] using rate
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < (w:ℝ) by exact_mod_cast wp) k)
  calc
    _ ≤ 2*((2*h+k).choose k:ℝ)*F.card := by exact_mod_cast count
    _ ≤ p*(w:ℝ)^k*F.card := mul_le_mul_of_nonneg_right rate' (Nat.cast_nonneg _)
    _ = _ := by ring

lemma trim {n k w J h : ℕ} {p : ℝ} (A B : Pool n) (b : Word n) (F : Fam n)
    (ha : A.card+1 ≤ 2*h) (size : (B \ A).card ≤ J) (wp : 0 < w) (pp : 0 < p)
    (rate : 2*((2*h+k).choose k : ℝ) ≤ p*w^k) (cost : (J.choose k : ℝ)*p ≤ 1)
    (pure : Uniform F A) (sp : Spread F A w) :
    ∃ H ⊆ F, F.card ≤ 2*H.card ∧
      (∀ x ∈ H, ∀ I ⊆ B \ A, Same x b I → I.card < k) ∧
      ∀ I : Pool n, Disjoint I A → I.card = k → ∀ a : Word n,
        ((H.filter fun x => Same x a I).card:ℝ) ≤ p * H.card := by
  let W := (B \ A).powersetCard k
  let bad (I : Pool n) := F.filter fun x => Same x b I
  let R := W.biUnion bad
  let H := F \ R
  have hf : H ⊆ F := sdiff_subset
  have rf : R ⊆ F := by
    intro x hx
    obtain ⟨I,_,xi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp xi).1
  have each (I : Pool n) (hi : I ∈ W) : 2*((bad I).card:ℝ) ≤ p*F.card := by
    obtain ⟨sub,ik⟩ := mem_powersetCard.mp hi
    have dis : Disjoint I A :=
      disjoint_left.mpr fun _ hx => (mem_sdiff.mp (sub hx)).2
    exact trim_order A F ha wp pp rate pure sp I dis ik b
  have price : W.card ≤ J.choose k := by
    unfold W
    rw [card_powersetCard]
    exact Nat.choose_le_choose k size
  have cover : R.card ≤ ∑ I ∈ W, (bad I).card := card_biUnion_le
  have loss : 2*(R.card:ℝ) ≤ (F.card:ℝ) := by
    calc
      _ ≤ 2*∑ I ∈ W, ((bad I).card:ℝ) := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast cover) (by norm_num)
      _ = ∑ I ∈ W, 2*((bad I).card:ℝ) := mul_sum _ _ _
      _ ≤ ∑ _I ∈ W, p*F.card := sum_le_sum each
      _ = (W.card:ℝ)*p*F.card := by rw [sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ (J.choose k:ℝ)*p*F.card :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast price) pp.le) (Nat.cast_nonneg _)
      _ ≤ 1*(F.card:ℝ) := mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _)
      _ = _ := one_mul _
  have half : F.card ≤ 2*H.card := by
    have low : 2*R.card ≤ F.card := by exact_mod_cast loss
    have total : H.card + R.card = F.card := card_sdiff_add_card_eq_card rf
    omega
  refine ⟨H,hf,half,?_,?_⟩
  · intro x hx I sub same
    by_contra! many
    obtain ⟨T,ti,tk⟩ := exists_subset_card_eq many
    apply (mem_sdiff.mp hx).2
    exact mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨ti.trans sub,tk⟩,
      mem_filter.mpr ⟨hf hx,same.mono ti⟩⟩
  intro I dis ik a
  have before := trim_order A F ha wp pp rate pure sp I dis ik a
  have le : (H.filter fun x => Same x a I).card ≤
      (F.filter fun x => Same x a I).card := card_le_card (filter_subset_filter _ hf)
  have le' : ((H.filter fun x => Same x a I).card:ℝ) ≤
      ((F.filter fun x => Same x a I).card:ℝ) := by exact_mod_cast le
  have half' : (F.card:ℝ) ≤ 2*(H.card:ℝ) := by exact_mod_cast half
  linarith only [le',before,mul_le_mul_of_nonneg_left half' pp.le]

end ULoad
end

namespace ULoad
open UBound Finset
open scoped Classical

-- Recover a relabeling from the prescribed order, as in UPacket.disjoint_order.
private lemma relabel_le {α : Type} [Fintype α] (r : α → ℕ) (e f : Equiv.Perm α)
    (ord : ∀ i j, r (e i) < r (e j) → r (f i) < r (f j)) (i : α) :
    r (f i) ≤ r (e i) := by
  classical
  by_contra! bad
  let L := univ.filter fun j => r (e j) < r (f j)
  have ne : L.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  obtain ⟨j,hj,mx⟩ := L.exists_max_image (fun x => r (e x)) ne
  let k := e.symm (f j)
  have ek : e k = f j := e.apply_symm_apply _
  have jk : r (e j) < r (e k) := by
    rw [ek]
    exact (mem_filter.mp hj).2
  have hk : k ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [ek]
    exact ord j k jk
  exact jk.not_ge (mx k hk)

private lemma relabel_recover {n : ℕ} {p q : Word n} {T : Pool n} (same : Same p q T)
    (e f : Equiv.Perm ↥T)
    (eq : ∀ i : ↥T, p.symm (e i).val = q.symm (f i).val) : e = f := by
  let r (i : ↥T) := pos p i.val
  have ord (i j : ↥T) : r (e i) < r (e j) ↔ r (f i) < r (f j) := by
    dsimp only [r]
    rw [same _ (f i).property _ (f j).property]
    unfold pos
    rw [eq i,eq j]
  apply Equiv.ext
  intro i
  have he : r (e i) = r (f i) := le_antisymm
    (relabel_le r f e (fun j k => (ord j k).mpr) i)
    (relabel_le r e f (fun j k => (ord j k).mp) i)
  exact Subtype.ext (p.symm.injective (Fin.ext he))

-- Only the labels of A may move. Every other label keeps its exact position.
private noncomputable def inflate {n : ℕ} (A : Pool n) (F : Fam n) : Fam n :=
  univ.filter fun y : Word n => ∃ x ∈ F, ∀ i ∉ A, x.symm i = y.symm i

private lemma mem_inflate {n : ℕ} {A : Pool n} {F : Fam n} {y : Word n} :
    y ∈ inflate A F ↔ ∃ x ∈ F, ∀ i ∉ A, x.symm i = y.symm i := by
  simp only [inflate, mem_filter, mem_univ, true_and]

private lemma inflate_same {n : ℕ} {A : Pool n} {x y : Word n}
    (fixed : ∀ i ∉ A, x.symm i = y.symm i) : Same x y (univ \ A) := by
  intro i hi j hj
  unfold pos
  rw [fixed i (mem_sdiff.mp hi).2, fixed j (mem_sdiff.mp hj).2]

private lemma card_inflate {n : ℕ} (T : Pool n) (b : Word n) (H : Fam n)
    (hb : ∀ c ∈ H, Same b c T) :
    (inflate T H).card = T.card.factorial * H.card := by
  classical
  let enc : Equiv.Perm ↥T × ↥H → Word n :=
    fun u => (u.2.val.symm * Equiv.Perm.ofSubtype u.1).symm
  have inj : Function.Injective enc := by
    rintro ⟨e,p⟩ ⟨f,q⟩ h
    have eq : p.val.symm * Equiv.Perm.ofSubtype e = q.val.symm * Equiv.Perm.ofSubtype f :=
      congrArg Equiv.symm h
    have ef : e = f := by
      have co := (hb p.val p.property).symm.trans (hb q.val q.property)
      refine relabel_recover co e f ?_
      intro i
      have hi := congrArg (fun w : Word n => w i.val) eq
      change p.val.symm (Equiv.Perm.ofSubtype e i.val) =
        q.val.symm (Equiv.Perm.ofSubtype f i.val) at hi
      rwa [Equiv.Perm.ofSubtype_apply_coe e i,Equiv.Perm.ofSubtype_apply_coe f i] at hi
    subst f
    have hpq : p.val.symm = q.val.symm := mul_right_cancel eq
    have pq : p = q := Subtype.ext (congrArg Equiv.symm hpq)
    subst q
    rfl
  have image_eq : univ.image enc = inflate T H := by
    ext y
    constructor
    · intro hy
      obtain ⟨u, _, rfl⟩ := mem_image.mp hy
      refine mem_inflate.mpr ⟨u.2.val, u.2.property, ?_⟩
      intro i hi
      change u.2.val.symm i = u.2.val.symm (Equiv.Perm.ofSubtype u.1 i)
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem u.1 hi]
    intro hy
    obtain ⟨x, hx, fixed⟩ := mem_inflate.mp hy
    have fix : ∀ i ∉ T, (x * y.symm) i = i := by
      intro i hi
      change x (y.symm i) = i
      rw [← fixed i hi, x.apply_symm_apply]
    obtain ⟨e, he⟩ := (Equiv.Perm.subtypeEquivSubtypePerm
      (fun i : Fin n => i ∈ T)).surjective ⟨x * y.symm, fix⟩
    have eq := congrArg Subtype.val he
    change Equiv.Perm.ofSubtype e = x * y.symm at eq
    refine mem_image.mpr ⟨(e, ⟨x, hx⟩), mem_univ _, ?_⟩
    change (x.symm * Equiv.Perm.ofSubtype e).symm = y
    have cancel : x.symm * (x * y.symm) = y.symm := by
      apply Equiv.ext
      intro i
      exact x.symm_apply_apply (y.symm i)
    rw [eq, cancel]
    rfl
  rw [← image_eq, card_image_of_injOn inj.injOn, card_univ, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_coe, Fintype.card_coe]

lemma lift {n k : ℕ} {p : ℝ} (A : Pool n) (a : Word n) (F : Fam n)
    (pure : ∀ x ∈ F, Same a x A) (price : 1 ≤ p * k.factorial)
    (spread : ∀ I : Pool n, Disjoint I A → I.card = k → ∀ b : Word n,
      ((F.filter fun x => Same x b I).card : ℝ) ≤ p * F.card) :
    ∃ G : Fam n, G.card = A.card.factorial * F.card ∧
      (∀ y ∈ G, ∃ x ∈ F, Same x y (univ \ A)) ∧
      ∀ I : Pool n, I.card = 2*k → ∀ b : Word n,
        ((G.filter fun y => Same y b I).card : ℝ) ≤ p * G.card := by
  have sz := card_inflate A a F pure
  refine ⟨inflate A F, sz, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, fixed⟩ := mem_inflate.mp hy
    exact ⟨x, hx, inflate_same fixed⟩
  intro I hi b
  let H := (inflate A F).filter fun y => Same y b I
  change (H.card : ℝ) ≤ p * (inflate A F).card
  by_cases big : k ≤ (I ∩ A).card
  · -- On k labels of A, the prescribed order selects at most one of k! relabelings.
    obtain ⟨T, sub, tc⟩ := exists_subset_card_eq big
    have ti : T ⊆ I := sub.trans inter_subset_left
    have ta : T ⊆ A := sub.trans inter_subset_right
    have same (y : Word n) (hy : y ∈ H) : Same b y T :=
      ((mem_filter.mp hy).2.symm).mono ti
    have incl : inflate T H ⊆ inflate A F := by
      intro z hz
      obtain ⟨y, hy, yz⟩ := mem_inflate.mp hz
      obtain ⟨x, hx, xy⟩ := mem_inflate.mp (mem_filter.mp hy).1
      refine mem_inflate.mpr ⟨x, hx, ?_⟩
      intro i ia
      exact (xy i ia).trans (yz i fun it => ia (ta it))
    have cap := card_le_card incl
    rw [card_inflate T b H same, tc] at cap
    have bound : (k.factorial : ℝ) * H.card ≤ (inflate A F).card := by
      exact_mod_cast cap
    have kp : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have pp : 0 ≤ p := nonneg_of_mul_nonneg_left (zero_le_one.trans price) kp
    calc
      (H.card : ℝ) = 1 * (H.card : ℝ) := (one_mul _).symm
      _ ≤ p * k.factorial * H.card := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg _)
      _ = p * ((k.factorial : ℝ) * H.card) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left bound pp
  -- Otherwise k exterior labels retain their order under every relabeling.
  have room : k ≤ (I \ A).card := by
    have := card_sdiff_add_card_inter I A
    omega
  obtain ⟨T, sub, tc⟩ := exists_subset_card_eq room
  have ti : T ⊆ I := sub.trans sdiff_subset
  have dis : Disjoint T A := disjoint_left.mpr fun _ ht => (mem_sdiff.mp (sub ht)).2
  have out : T ⊆ univ \ A := fun _ ht =>
    mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (sub ht)).2⟩
  let L := F.filter fun x => Same x b T
  have incl : H ⊆ inflate A L := by
    intro y hy
    obtain ⟨gy, yb⟩ := mem_filter.mp hy
    obtain ⟨x, hx, xy⟩ := mem_inflate.mp gy
    have xb : Same x b T := ((inflate_same xy).mono out).trans (yb.mono ti)
    exact mem_inflate.mpr ⟨x, mem_filter.mpr ⟨hx, xb⟩, xy⟩
  have cap := card_le_card incl
  rw [card_inflate A a L (fun x hx => pure x (mem_filter.mp hx).1)] at cap
  have small : (L.card : ℝ) ≤ p * F.card := spread T dis tc b
  calc
    (H.card : ℝ) ≤ (A.card.factorial : ℝ) * L.card := by exact_mod_cast cap
    _ ≤ (A.card.factorial : ℝ) * (p * F.card) :=
      mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)
    _ = p * (inflate A F).card := by rw [sz, Nat.cast_mul, mul_left_comm]

end ULoad


namespace ULoad
open UBound USlice Finset
open scoped Classical
variable {n k J t : ℕ} {p : ℝ}

lemma inflate_mass (A : Pool n) (F H G : Fam n)
    (mass : n.descFactorial (n-A.card) ≤ 2^J * F.card) (half : F.card ≤ 2*H.card)
    (size : G.card = A.card.factorial * H.card) :
    n.factorial ≤ 2^(J+1)*G.card := by
  have le : A.card ≤ n := by simpa using card_le_univ A
  have eq := Nat.factorial_mul_descFactorial (n := n) (k := n-A.card) (by omega)
  rw [show n-(n-A.card)=A.card by omega] at eq
  rw [← eq,size,pow_succ]
  refine (Nat.mul_le_mul_left _ (mass.trans (Nat.mul_le_mul_left _ half))).trans ?_
  exact le_of_eq (by ring)

lemma map_bound (G : Fam n)
    (s : ∀ I : Pool n, I.card = 2*k → ∀ b : Word n,
        ((G.filter fun y => Same y b I).card : ℝ) ≤ p * G.card) :
    ∀ I : Pool n, I.card = 2*k → ∀ b : Word n,
      ((G.filter fun y => ∀ i ∈ I, ∀ j ∈ I, (pos y i < pos y j ↔ pos b i < pos b j)).card:ℝ)
      ≤ p * G.card := by
  intro I h b
  refine le_trans (le_of_eq ?_) (s I h b)
  congr 2
  ext x
  rw [mem_filter,mem_filter]
  rfl


lemma count (A B : Pool n) (a b x y z e : Word n)
    (ax : Same a x A) (byy : Same b y B) (xz : Same x z (univ \ A)) (ye : Same y e (univ \ B))
    (left : ∀ I ⊆ B \ A, Same x b I → I.card < k)
    (right : ∀ I ⊆ A \ B, Same y a I → I.card < k)
    (long : t ≤ ulam_lcs n x y) (short : ulam_lcs n z e ≤ 2*k+3*(2*k)) :
    ∃ L ⊆ A ∩ B, t ≤ L.card + 10*k ∧ Same a b L := by
  obtain ⟨U,sub,sz,same⟩ := deletion x y univ
  let L : Pool n := univ \ U
  have lm : t ≤ L.card := by
    have lim : ulam_lcs n x y ≤ n := by
      apply Finset.sup_le
      intro T _
      simpa using card_le_univ T
    unfold L
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin,sz,dist_univ]
    omega
  let I := L ∩ A ∩ B
  let X := (L ∩ B) \ A
  let Y := (L ∩ A) \ B
  let O := (L \ A) \ B
  have xy : Same x y L := same
  have xl : X.card < k := by
    refine left X (sdiff_subset_sdiff inter_subset_right (Subset.refl _)) ?_
    exact (xy.mono (sdiff_subset.trans inter_subset_left)).trans
      (byy.symm.mono (sdiff_subset.trans inter_subset_right))
  have yl : Y.card < k := by
    refine right Y (sdiff_subset_sdiff inter_subset_right (Subset.refl _)) ?_
    exact (xy.symm.mono (sdiff_subset.trans inter_subset_left)).trans
      (ax.symm.mono (sdiff_subset.trans inter_subset_right))
  have oz : Same z e O := by
    have oa : O ⊆ univ \ A := sdiff_subset.trans (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    have ob : O ⊆ univ \ B := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    exact (xz.symm.mono oa).trans ((xy.mono (sdiff_subset.trans sdiff_subset)).trans (ye.mono ob))
  have ol : O.card ≤ ulam_lcs n z e := by
    apply Finset.le_sup (f := Finset.card)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact oz
  have u := card_sdiff_add_card_inter L A
  have v := card_sdiff_add_card_inter (L ∩ A) B
  have w := card_sdiff_add_card_inter (L \ A) B
  rw [show (L \ A) ∩ B = X by ext; simp [X]; tauto] at w
  refine ⟨I,subset_inter (inter_subset_left.trans inter_subset_right) inter_subset_right,
    ?_,(ax.mono (inter_subset_left.trans inter_subset_right)).trans
      ((xy.mono (inter_subset_left.trans inter_subset_left)).trans (byy.symm.mono inter_subset_right))⟩
  unfold I
  unfold Y at yl
  unfold O at ol
  omega
end ULoad


open UBound USlice Finset

theorem ulam_conditioned_orders_loss {n N t J k w : ℕ} {p b s : ℝ}
    (np : 0 < n) (nn : N = (n+2)^6) (kp : 0 < k) (wp : 0 < w)
    (pay : 2^20*(J+1+1) ≤ (2*k)^2)
    (bp : 0 < b) (bs : b ≤ 1/20000) (cost : 96*(n:ℝ)*N < Real.exp ((k:ℝ)*b^2/1024))
    (lo : 1 < s) (hi : s < 2) (gain : 800*b ≤ (s-1)*(N:ℝ)^(2*(s-2)))
    (pp : 0 < p) (pu : p ≤ 1)
    (small : 16 * (((256*(J+1+1)).choose (2*k) : ℕ):ℝ) * p^(2/s-1) ≤ 1)
    (price : 1 ≤ p*k.factorial)
    (rate : 2*(((2*(t+J+1)+k).choose k : ℕ):ℝ) ≤ p*(w:ℝ)^k)
    (bill : ((J.choose k:ℕ):ℝ)*p ≤ 1)
    (A B : Pool n) (F G : Fam n) (a c : Word n) (ha : a ∈ F) (hc : c ∈ G)
    (ac : A.card ≤ t+J) (bc : B.card ≤ t+J) (meet : t ≤ (A ∩ B).card)
    (fa : Uniform F A) (gb : Uniform G B) (sf : Spread F A w) (sg : Spread G B w)
    (mf : n.descFactorial (n-A.card) ≤ 2^J * F.card)
    (mg : n.descFactorial (n-B.card) ≤ 2^J * G.card)
    (cross : ∀ x ∈ F, ∀ y ∈ G, t ≤ ulam_lcs n x y) :
    ∃ L ⊆ A ∩ B, t ≤ L.card + 10*k ∧ Same a c L := by
  classical
  have h := card_sdiff_add_card_inter A B
  have h' := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h'
  obtain ⟨H,hf,hsize,hout,hrate⟩ := ULoad.trim A B c F (by omega)
    (by omega) wp pp rate bill fa sf
  obtain ⟨I,ig,isize,iout,irate⟩ := ULoad.trim B A a G (by omega)
    (by omega) wp pp rate bill gb sg
  obtain ⟨X,sx,rx,xp⟩ := ULoad.lift A a H (fun x hx => fa a ha x (hf hx)) price hrate
  obtain ⟨Y,sy,ry,yp⟩ := ULoad.lift B c I (fun y hy => gb c hc y (ig hy)) price irate
  obtain ⟨z,hz,e,he,short⟩ := ulam_two_sided_loss np nn kp rfl pay bp bs cost lo hi gain
    pp pu small X Y (ULoad.inflate_mass A F H X mf hsize sx) (ULoad.inflate_mass B G I Y mg isize sy)
    (ULoad.map_bound X xp) (ULoad.map_bound Y yp)
  obtain ⟨x,hx,xz⟩ := rx z hz
  obtain ⟨y,hy,ye⟩ := ry e he
  exact ULoad.count A B a c x y z e (fa a ha x (hf hx)) (gb c hc y (ig hy)) xz ye
    (hout x hx) (iout y hy) (cross x (hf hx) y (ig hy)) short
