import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileHittingToNested
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileRadiusValues
import AFTD.Kb.Tcs.ColoringProfileRowRecurrence
import AFTD.Kb.Tcs.ColoringProfileShortDeletionBound
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_two_list_reduction

Topic: information   Node: bbf8ee972f25

Provenance: helper lemma. OP-4256, IN-2886. For coloring_profile_one_extra_row on the route to coloring_profile_nested_shared_optimum. Uses the whole-row deletion method of OP-3937 and the signed independence polynomial of arXiv:2612.27023 Theorem IV.13. Reduction of the one-exception case to two aligned lists. See experiments 82531 and 83033.

Let distinct rows A cover the alphabet, and suppose that after omitting row l every intersection of two different remaining rows lies in row h. Let z be the first independence radius, with every row size times z less than one. Write s for the sizes, m for the size of A h intersect A l, and r,u,v for the counts in each row from that intersection, the difference A h minus A l, and the opposite difference. These counts satisfy ColoringDouble.feasible and ColoringDouble.test. In particular align common and left letters separately into prefixes, weighting each by z divided by the product of the private factors of its users. The resulting left, right and common masses U,V,H satisfy V ≤ 1 and (1−U)(1−V) ≤ H plus the sum over rows of the product of that row's left and right masses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ColoringDouble
open Finset
noncomputable section

variable {n t : ℕ} {A : Fin t → Finset (Fin n)}
  {z : ℝ} {W : Finset (Fin n) → ℝ} {h l : Fin t}

def near (A : Fin t → Finset (Fin n)) (x : Fin n) :=
  ((univ.image A).filter (fun J => x ∈ J)).biUnion id

def outside (A : Fin t → Finset (Fin n)) (h l : Fin t) :=
  univ \ (A h ∪ A l)

def fac (A : Fin t → Finset (Fin n)) (h l : Fin t) (z : ℝ) (i : Fin t) :=
  1 - (((outside A h l ∩ A i).card) : ℝ) * z

def bonus (A : Fin t → Finset (Fin n)) (d : Fin t → ℝ) (x : Fin n) :=
  ∏ i, if x ∈ A i then (d i)⁻¹ else 1

def price (A : Fin t → Finset (Fin n)) (d : Fin t → ℝ) (z : ℝ) (x : Fin n) :=
  z * bonus A d x

def isolated (A : Fin t → Finset (Fin n)) (B : Finset (Fin n)) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ B, x ∈ A i → x ∉ A j

lemma near_iff {x y : Fin n} : y ∈ near A x ↔ ∃ i, x ∈ A i ∧ y ∈ A i := by
  constructor
  · intro ha
    obtain ⟨J,hJ,hy⟩ := mem_biUnion.mp ha
    obtain ⟨hJ,hx⟩ := mem_filter.mp hJ
    obtain ⟨i,_,rfl⟩ := mem_image.mp hJ
    exact ⟨i,hx,hy⟩
  · rintro ⟨i,hx,hy⟩
    exact mem_biUnion.mpr ⟨A i,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hx⟩,hy⟩

lemma near_sub {x : Fin n} {i : Fin t} (hx : x ∈ A i) : A i ⊆ near A x :=
  fun _ hy => near_iff.mpr ⟨i,hx,hy⟩

lemma lone (hit : ∀ i j, i ≠ l → j ≠ l → i ≠ j → A i ∩ A j ⊆ A h) :
    isolated A (outside A h l) := by
  intro i j e x hx hi hj
  have hn := (mem_sdiff.mp hx).2
  have ni : i ≠ l := fun eq => hn (mem_union_right _ (eq ▸ hi))
  have nj : j ≠ l := fun eq => hn (mem_union_right _ (eq ▸ hj))
  exact hn (mem_union_left _ (hit i j ni nj e (mem_inter.mpr ⟨hi,hj⟩)))

lemma fac_pos (lim : ∀ i, ((A i).card:ℝ)*z < 1) (hz : 0 < z)
    (i : Fin t) : 0 < fac A h l z i := by
  have cs : ((outside A h l ∩ A i).card:ℝ) ≤ (A i).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_right cs hz.le).trans_lt (lim i))

lemma private_eval (inj : Function.Injective A) (cov : univ.biUnion A = univ)
    (hem : W ∅ = 1)
    (recW : ∀ (U : Finset (Fin n)) (x : Fin n), x ∉ U →
        W (insert x U) = W U - z * W (U \ near A x))
    {B : Finset (Fin n)} (hp : isolated A B) :
    W B = ∏ i, (1 - ((B ∩ A i).card : ℝ) * z) := by
  have uniq : ∀ J ∈ univ.image A, ∀ x ∈ B, x ∈ J →
      (univ.image A).filter (fun K => x ∈ K) = {J} := by
    intro J hJ x hx hxJ
    obtain ⟨i,_,rfl⟩ := mem_image.mp hJ
    ext K
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hK,hxK⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hK
      exact congrArg A (by by_contra ne; exact hp j i ne x hx hxK hxJ)
    · rintro rfl
      exact ⟨mem_image_of_mem _ (mem_univ _),hxJ⟩
  have e : B \ (univ.image A).biUnion id = ∅ := by
    rw [image_biUnion]
    change B \ (univ.biUnion A) = ∅
    rw [cov]
    simp
  rw [ColoringShort.isolated (F := univ.image A) recW B _ uniq, e, hem, mul_one,
      prod_image inj.injOn]

lemma erase_eval (inj : Function.Injective A) (cov : univ.biUnion A = univ)
    (hem : W ∅ = 1)
    (recW : ∀ (U : Finset (Fin n)) (x : Fin n), x ∉ U →
        W (insert x U) = W U - z * W (U \ near A x))
    {B : Finset (Fin n)} (hp : isolated A B) (x : Fin n)
    {d : Fin t → ℝ} (hd : ∀ i, x ∈ A i → d i = 1 - ((B ∩ A i).card : ℝ) * z)
    (hdp : ∀ i, 0 < d i) :
    W (B \ near A x) = W B * bonus A d x := by
  have iso : isolated A (B \ near A x) :=
    fun i j e u hu => hp i j e u (mem_sdiff.mp hu).1
  rw [private_eval inj cov hem recW iso, private_eval inj cov hem recW hp,
      bonus, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hx : x ∈ A i
  · have empty : (B \ near A x) ∩ A i = ∅ := by
      ext y
      simp only [mem_inter,mem_sdiff,notMem_empty,iff_false]
      exact fun ha => ha.1.2 (near_sub hx ha.2)
    rw [empty,card_empty,Nat.cast_zero,zero_mul,sub_zero,if_pos hx,← hd i hx,
        mul_inv_cancel₀ (hdp i).ne']
  · have eq : (B \ near A x) ∩ A i = B ∩ A i := by
      ext y
      simp only [mem_inter,mem_sdiff]
      constructor
      · exact fun ha => ⟨ha.1.1,ha.2⟩
      rintro ⟨hy,hyi⟩
      refine ⟨⟨hy,?_⟩,hyi⟩
      intro hn
      obtain ⟨j,hxj,hyj⟩ := near_iff.mp hn
      exact hp i j (by rintro rfl; contradiction) y hy hyi hyj
    rw [eq,if_neg hx,mul_one]

lemma row_eval (inj : Function.Injective A) (cov : univ.biUnion A = univ)
    (hem : W ∅ = 1)
    (recW : ∀ (U : Finset (Fin n)) (x : Fin n), x ∉ U →
        W (insert x U) = W U - z * W (U \ near A x))
    (U : Finset (Fin n)) (i : Fin t) (hp : isolated A (U \ A i))
    {d : Fin t → ℝ} (hd : ∀ x ∈ U ∩ A i, ∀ j, x ∈ A j →
      d j = 1 - (((U \ A i) ∩ A j).card : ℝ) * z)
    (hdp : ∀ j, 0 < d j) :
    W U = W (U \ A i) * (1 - ∑ x ∈ U ∩ A i, price A d z x) := by
  have one (x) (hx : x ∈ U ∩ A i) : W (U \ near A x) = W (U \ A i) * bonus A d x := by
    have e : U \ near A x = (U \ A i) \ near A x := by
      have sub := near_sub (mem_inter.mp hx).2
      ext y
      simp only [mem_sdiff]
      exact ⟨fun a => ⟨⟨a.1,fun b => a.2 (sub b)⟩,a.2⟩,fun a => ⟨a.1.1,a.2⟩⟩
    rw [e,erase_eval inj cov hem recW hp x (hd x hx) hdp]
  have rr := coloring_profile_row_recurrence (F := univ.image A) recW U (A i)
    (mem_image_of_mem _ (mem_univ _))
  change W U = W (U \ A i) - z * ∑ x ∈ U ∩ A i, W (U \ near A x) at rr
  rw [rr, sum_congr rfl one, ← mul_sum, mul_sub,mul_one]
  simp only [price, ← mul_sum]
  ring

end
end ColoringDouble


namespace ColoringDouble
open Finset
noncomputable section

variable {n t : ℕ} {A : Fin t → Finset (Fin n)}
  {z : ℝ} {W : Finset (Fin n) → ℝ} {h l : Fin t}

lemma side (inj : Function.Injective A) (cov : univ.biUnion A = univ)
    (hem : W ∅ = 1)
    (recW : ∀ (U : Finset (Fin n)) (x : Fin n), x ∉ U →
        W (insert x U) = W U - z * W (U \ near A x))
    (hp : isolated A (outside A h l))
    (hdp : ∀ j, 0 < fac A h l z j) :
    W (univ \ A h) = W (outside A h l) *
        (1 - ∑ x ∈ A l \ A h, price A (fac A h l z) z x) := by
  have e : (univ \ A h) \ A l = outside A h l := by ext; simp [outside]
  have f : (univ \ A h) ∩ A l = A l \ A h := by ext; simp [and_comm]
  have rr := row_eval inj cov hem recW (univ \ A h) l (e.symm ▸ hp)
    (fun _ _ j _ => show fac A h l z j = _ by rw [e]; rfl) hdp
  rwa [e,f] at rr

lemma star_eval (inj : Function.Injective A) (cov : univ.biUnion A = univ)
    (hem : W ∅ = 1)
    (recW : ∀ (U : Finset (Fin n)) (x : Fin n), x ∉ U →
        W (insert x U) = W U - z * W (U \ near A x))
    (hp : isolated A (outside A h l))
    (hdp : ∀ j, 0 < fac A h l z j) (x : Fin n) (hx : x ∈ A h) :
    z * W (univ \ near A x) = W (outside A h l) * price A (fac A h l z) z x *
         (1 - ∑ y ∈ A l \ near A x, price A (fac A h l z) z y) := by
  let B := outside A h l
  have sub := near_sub hx
  have e : (univ \ near A x) \ A l = B \ near A x := by
    ext y
    simp only [B,outside,mem_sdiff,mem_univ,mem_union]
    exact ⟨fun a => ⟨⟨trivial,fun u => u.elim (fun v => a.1.2 (sub v)) a.2⟩,a.1.2⟩,
      fun a => ⟨⟨trivial,a.2⟩,fun v => a.1.2 (Or.inr v)⟩⟩
  have f : (univ \ near A x) ∩ A l = A l \ near A x := by ext; simp [and_comm]
  have iso : isolated A ((univ \ near A x) \ A l) := by
    rw [e]
    exact fun i j ne y hy => hp i j ne y (mem_sdiff.mp hy).1
  have hd (y) (hy : y ∈ (univ \ near A x) ∩ A l) (j) (hyj : y ∈ A j) :
      fac A h l z j = 1 - ((((univ \ near A x) \ A l) ∩ A j).card:ℝ) * z := by
    have ny := (mem_sdiff.mp (mem_inter.mp hy).1).2
    have eq : (B \ near A x) ∩ A j = B ∩ A j := by
      ext w
      simp only [mem_inter,mem_sdiff]
      constructor
      · exact fun h1 => ⟨h1.1.1,h1.2⟩
      rintro ⟨hw,hwj⟩
      refine ⟨⟨hw,?_⟩,hwj⟩
      intro hn
      obtain ⟨i,hxi,hwi⟩ := near_iff.mp hn
      have ij : i = j := by
        by_contra ne
        exact hp i j ne w hw hwi hwj
      exact ny (near_sub (show x ∈ A j from ij ▸ hxi) hyj)
    rw [e,eq]
    rfl
  have rr := row_eval inj cov hem recW (univ \ near A x) l iso hd hdp
  rw [rr,e,f,erase_eval (d := fac A h l z) inj cov hem recW hp x (fun _ _ => rfl) hdp,price]
  ring

def cross (A : Fin t → Finset (Fin n)) (h l : Fin t) (g : Fin n → ℝ) :=
  ∑ x ∈ A h \ A l, g x * ∑ y ∈ (A l \ A h) ∩ near A x, g y

lemma split_sum (A : Fin t → Finset (Fin n)) (h l : Fin t) (g : Fin n → ℝ) :
    (∑ x ∈ A h, g x * (1 - ∑ y ∈ A l \ near A x, g y)) =
      (∑ x ∈ A h ∩ A l, g x) +
      (∑ x ∈ A h \ A l, g x) * (1 - ∑ y ∈ A l \ A h, g y) + cross A h l g := by
  have e (x) (hx : x ∈ A h ∩ A l) :
      g x * (1 - ∑ y ∈ A l \ near A x, g y) = g x := by
    rw [sdiff_eq_empty_iff_subset.mpr (near_sub (mem_inter.mp hx).2),sum_empty,sub_zero,mul_one]
  have f (x) (hx : x ∈ A h \ A l) :
      g x * (1 - ∑ y ∈ A l \ near A x, g y) =
        g x * (1 - ∑ y ∈ A l \ A h, g y) + g x * ∑ y ∈ (A l \ A h) ∩ near A x, g y := by
    have sub := near_sub (mem_sdiff.mp hx).1
    have v : A l \ near A x = (A l \ A h) \ near A x := by
      ext y
      simp only [mem_sdiff]
      exact ⟨fun a => ⟨⟨a.1,fun u => a.2 (sub u)⟩,a.2⟩,fun a => ⟨a.1.1,a.2⟩⟩
    rw [v,← sum_inter_add_sum_sdiff (A l \ A h) (near A x) g]
    ring
  conv_lhs => rw [← sum_inter_add_sum_sdiff (A h) (A l)]
  rw [sum_congr rfl e,sum_congr rfl f,sum_add_distrib,← sum_mul,cross,add_assoc]

lemma evaluate (inj : Function.Injective A) (cov : univ.biUnion A = univ)
    (hem : W ∅ = 1)
    (recW : ∀ (U : Finset (Fin n)) (x : Fin n), x ∉ U →
        W (insert x U) = W U - z * W (U \ near A x))
    (hp : isolated A (outside A h l))
    (hdp : ∀ j, 0 < fac A h l z j) :
    let g := price A (fac A h l z) z
    W univ = W (outside A h l) * ((1 - ∑ x ∈ A h \ A l, g x) *
      (1 - ∑ y ∈ A l \ A h, g y) - (∑ x ∈ A h ∩ A l, g x) - cross A h l g) := by
  dsimp only
  have rr := coloring_profile_row_recurrence (F := univ.image A) recW univ (A h)
    (mem_image_of_mem _ (mem_univ _))
  rw [univ_inter] at rr
  change W univ = W (univ \ A h) - z * ∑ x ∈ A h, W (univ \ near A x) at rr
  rw [rr,side inj cov hem recW hp hdp,mul_sum,sum_congr rfl (star_eval inj cov hem recW hp hdp)]
  simp only [mul_assoc (W (outside A h l)), ← mul_sum]
  rw [split_sum]
  ring

end
end ColoringDouble


namespace ColoringDouble
open Finset
noncomputable section

variable {n t : ℕ} {A : Fin t → Finset (Fin n)} {d : Fin t → ℝ}
  {z : ℝ} {h l : Fin t}

def mass (z : ℝ) (d : Fin t → ℝ) (k : Fin t → ℕ) (b : ℕ) :=
  z * ∑ j : Fin b, ∏ i, if j.val < k i then (d i)⁻¹ else 1

def cnt (A : Fin t → Finset (Fin n)) (B : Finset (Fin n)) (i : Fin t) := (B ∩ A i).card

lemma restrict_mass {S R : Finset (Fin n)} (sub : S ⊆ R) (hz : 0 < z)
    (hd : ∀ i, 0 < d i) (hb : ∀ i, d i ≤ 1) :
    ∑ x ∈ S, price A d z x ≤ mass z d (cnt A R) S.card := by
  obtain ⟨f,fi,im⟩ := ColoringAnchor.indexSet S
  let B (i) := univ.filter fun j => f j ∈ A i
  have count (i) : (B i).card ≤ cnt A R i := by
    have subr : (B i).image f ⊆ R ∩ A i := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      refine mem_inter.mpr ⟨sub ?_,(mem_filter.mp hj).2⟩
      rw [← im]
      exact mem_image_of_mem _ (mem_univ _)
    simpa only [cnt, card_image_of_injective _ fi] using card_le_card subr
  have lift (T : Fin t → Finset (Fin S.card)) :
      (∑ j : Fin S.card, ∏ i, if j ∈ T i then (d i)⁻¹ else 1) * (∏ i, d i) =
        ∑ j : Fin S.card, ∏ i, if j ∈ T i then (1:ℝ) else d i := by
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hj : j ∈ T i
    · rw [if_pos hj,if_pos hj,inv_mul_cancel₀ (hd i).ne']
    · rw [if_neg hj,if_neg hj,one_mul]
  let C (i) : Finset (Fin S.card) := univ.filter fun j => j.val < (B i).card
  have align :
      (∑ j : Fin S.card, ∏ i, if j ∈ B i then (d i)⁻¹ else 1) ≤
        ∑ j : Fin S.card, ∏ i, if j ∈ C i then (d i)⁻¹ else 1 := by
    apply le_of_mul_le_mul_right _ (prod_pos (s := univ) fun i _ => hd i)
    rw [lift,lift]
    simpa only [C,mem_filter,mem_univ,true_and] using
      coloring_profile_anchor_align B d (fun i => (hd i).le) hb
  have e : (∑ x ∈ S, price A d z x) =
      z * ∑ j : Fin S.card, ∏ i, if j ∈ B i then (d i)⁻¹ else 1 := by
    conv_lhs => rw [← im, sum_image fi.injOn]
    simp only [B,mem_filter,mem_univ,true_and,price,bonus,mul_sum]
  rw [e,mass]
  apply mul_le_mul_of_nonneg_left _ hz.le
  refine align.trans (sum_le_sum fun j _ => ?_)
  apply prod_le_prod
  · intro i _
    split
    · exact (inv_pos.mpr (hd i)).le
    · exact zero_le_one
  intro i _
  by_cases hj : j ∈ C i
  · have hj' : j.val < cnt A R i := lt_of_lt_of_le (mem_filter.mp hj).2 (count i)
    rw [if_pos hj,if_pos hj']
  rw [if_neg hj]
  split
  · exact one_le_inv₀ (hd i) |>.mpr (hb i)
  · exact le_rfl

lemma pnn (hz : 0 < z) (hd : ∀ i, 0 < d i) (x : Fin n) : 0 ≤ price A d z x := by
  unfold price bonus
  refine mul_nonneg hz.le (prod_nonneg fun i _ => ?_)
  split
  · exact (inv_pos.mpr (hd i)).le
  · exact zero_le_one

lemma single_right
    (hit : ∀ i j, i ≠ l → j ≠ l → i ≠ j → A i ∩ A j ⊆ A h)
    (dl : d l = 1) {i : Fin t} (hi : i ≠ l)
    {y : Fin n} (hy : y ∈ A l \ A h) (hyi : y ∈ A i) :
    price A d z y = z * (d i)⁻¹ := by
  unfold price bonus
  rw [prod_eq_single i,if_pos hyi]
  · intro j _ ne
    by_cases e : j = l
    · subst j
      simp [dl]
    have no : y ∉ A j := fun hyj =>
      (mem_sdiff.mp hy).2 (hit j i e hi ne (mem_inter.mpr ⟨hyj,hyi⟩))
    rw [if_neg no]
  simp

lemma right_sum
    (hit : ∀ i j, i ≠ l → j ≠ l → i ≠ j → A i ∩ A j ⊆ A h)
    (dl : d l = 1) :
    (∑ y ∈ A l \ A h, price A d z y) =
      ((A l \ A h).card:ℝ)*z + ∑ i, (cnt A (A l \ A h) i:ℝ) * (z * ((d i)⁻¹-1)) := by
  let R := A l \ A h
  have one (y) (hy : y ∈ R) :
      price A d z y = z + ∑ i, if y ∈ A i then z * ((d i)⁻¹ - 1) else 0 := by
    by_cases ex : ∃ i, i ≠ l ∧ y ∈ A i
    · obtain ⟨i,ne,hy'⟩ := ex
      rw [single_right hit dl ne hy hy',sum_eq_single i,if_pos hy']
      · ring
      · intro j _ hji
        by_cases e : j = l
        · subst j
          simp [dl]
        exact if_neg fun hyj =>
          (mem_sdiff.mp hy).2 (hit j i e ne hji (mem_inter.mpr ⟨hyj,hy'⟩))
      simp
    have eq (i) (hi : y ∈ A i) : d i = 1 := by
      have il : i = l := by by_contra ne; exact ex ⟨i,ne,hi⟩
      rw [il,dl]
    have a (i) (_ : i ∈ univ) : (if y ∈ A i then (d i)⁻¹ else 1) = (1:ℝ) := by
      split
      · rename_i hi
        rw [eq i hi,inv_one]
      · rfl
    have b (i) (_ : i ∈ univ) : (if y ∈ A i then z * ((d i)⁻¹-1) else 0) = (0:ℝ) := by
      split
      · rename_i hi
        simp [eq i hi]
      · rfl
    rw [price,bonus,prod_congr rfl a,prod_const_one,sum_congr rfl b,sum_const_zero,add_zero,mul_one]
  rw [sum_congr rfl one,sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have eq : R.filter (fun y => y ∈ A i) = R ∩ A i := by ext; simp
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
  rfl

lemma cross_bound (hit : ∀ i j, i ≠ l → j ≠ l → i ≠ j → A i ∩ A j ⊆ A h)
    (dl : d l = 1) (hz : 0 < z) (hd : ∀ i, 0 < d i) (hb : ∀ i, d i ≤ 1) :
    cross A h l (price A d z) ≤
      ∑ i, ((cnt A (A l \ A h) i:ℝ) * (z * (d i)⁻¹)) *
        mass z d (cnt A (A h \ A l)) (cnt A (A h \ A l) i) := by
  let L := A h \ A l
  let R := A l \ A h
  let w i := z * (d i)⁻¹
  let g := price A d z
  have nn (i) : 0 ≤ w i := mul_nonneg hz.le (inv_pos.mpr (hd i)).le
  have one (x) (hx : x ∈ L) :
      (∑ y ∈ R ∩ near A x, g y) ≤
        ∑ i, if x ∈ A i then (cnt A R i:ℝ) * w i else 0 := by
    calc
      _ = ∑ y ∈ R, if y ∈ near A x then g y else 0 := by
          rw [← sum_filter, show R.filter (fun y => y ∈ near A x) = R ∩ near A x by ext; simp]
      _ ≤ ∑ y ∈ R, ∑ i, if x ∈ A i ∧ y ∈ A i then w i else 0 := by
          refine sum_le_sum fun y hy => ?_
          have hn (i) (_ : i ∈ univ) :
              (0:ℝ) ≤ if x ∈ A i ∧ y ∈ A i then w i else 0 := by
            split
            · exact nn i
            · exact le_rfl
          split
          · rename_i hem
            obtain ⟨i,hxi,hyi⟩ := near_iff.mp hem
            have ne : i ≠ l := by rintro rfl; exact (mem_sdiff.mp hx).2 hxi
            have e : g y = w i := single_right hit dl ne hy hyi
            apply le_trans _ (single_le_sum hn (mem_univ i))
            rw [if_pos (And.intro hxi hyi),e]
          exact sum_nonneg hn
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          by_cases hi : x ∈ A i
          · have e : R.filter (fun y => y ∈ A i) = R ∩ A i := by ext; simp
            simp only [hi,true_and,if_true]
            rw [← sum_filter,e,sum_const,nsmul_eq_mul]
            rfl
          simp [hi]
  let b i := (cnt A R i:ℝ) * w i
  calc
    _ ≤ ∑ x ∈ L, g x * ∑ i, if x ∈ A i then b i else 0 :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (one x hx) (pnn hz hd x)
    _ = ∑ i, b i * ∑ x ∈ L ∩ A i, g x := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        have e : L.filter (fun x => x ∈ A i) = L ∩ A i := by ext; simp
        rw [← e,sum_filter]
        refine sum_congr rfl fun x _ => ?_
        split <;> ring
    _ ≤ _ := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (restrict_mass (S := L ∩ A i) (R := L) inter_subset_left hz hd hb) ?_
        exact mul_nonneg (by positivity) (nn i)

end
end ColoringDouble


namespace ColoringDouble
open Finset
noncomputable section
variable {n t : ℕ}

def factors (s r u v : Fin t → ℕ) (z : ℝ) (i : Fin t) :=
  1 - ((s i - (r i + u i + v i) : ℕ) : ℝ) * z

def right (z : ℝ) (d : Fin t → ℝ) (v : Fin t → ℕ) (b : ℕ) :=
  (b:ℝ)*z + ∑ i, (v i:ℝ) * (z * ((d i)⁻¹-1))

def mixed (z : ℝ) (d : Fin t → ℝ) (u v : Fin t → ℕ) :=
  ∑ i, ((v i:ℝ)*(z*(d i)⁻¹)) * mass z d u (u i)

def test (h l : Fin t) (s : Fin t → ℕ) (m : ℕ) (r u v : Fin t → ℕ) (z : ℝ) : Prop :=
  let d := factors s r u v z
  let V := right z d v (s l - m)
  V ≤ 1 ∧ (1 - mass z d u (s h - m)) * (1 - V) ≤ mass z d r m + mixed z d u v

def feasible (h l : Fin t) (s : Fin t → ℕ) (m : ℕ) (r u v : Fin t → ℕ) : Prop :=
  m ≤ s l ∧ r h = m ∧ r l = m ∧
    u h = s h - m ∧ u l = 0 ∧ v h = 0 ∧ v l = s l - m ∧
    (∀ i, r i ≤ m) ∧ (∀ i, u i ≤ s h - m) ∧
    (∀ i, r i + u i + v i ≤ s i) ∧ (∑ i ∈ univ.erase l, v i) ≤ s l - m

lemma sizes (A : Fin t → Finset (Fin n)) (h l i : Fin t) :
    cnt A (A h ∩ A l) i + cnt A (A h \ A l) i + cnt A (A l \ A h) i +
      (outside A h l ∩ A i).card = (A i).card := by
  let B := A i \ A h
  have e : (A h ∩ A l) ∩ A i = (A i ∩ A h) ∩ A l := by ext; simp; tauto
  have f : (A h \ A l) ∩ A i = (A i ∩ A h) \ A l := by ext; simp; tauto
  have g : (A l \ A h) ∩ A i = B ∩ A l := by ext; simp [B]; tauto
  have j : outside A h l ∩ A i = B \ A l := by ext; simp [outside,B]; tauto
  unfold cnt
  rw [e,f,g,j]
  have h₁ := card_sdiff_add_card_inter (A i ∩ A h) (A l)
  have h₂ := card_sdiff_add_card_inter B (A l)
  have h₃ : B.card + (A i ∩ A h).card = (A i).card := card_sdiff_add_card_inter (A i) (A h)
  omega

lemma shapes {A : Fin t → Finset (Fin n)} {h l : Fin t}
    (hit : ∀ i j, i ≠ l → j ≠ l → i ≠ j → A i ∩ A j ⊆ A h) :
    feasible h l (fun i => (A i).card) (A h ∩ A l).card
      (cnt A (A h ∩ A l)) (cnt A (A h \ A l)) (cnt A (A l \ A h)) := by
  have diff (B C : Finset (Fin n)) : B.card - (B ∩ C).card = (B \ C).card := by
    have := card_sdiff_add_card_inter B C
    omega
  have e := diff (A l) (A h)
  rw [inter_comm] at e
  simp only [feasible,cnt,diff (A h) (A l),e]
  refine ⟨card_le_card inter_subset_right,?_,?_,?_,?_,?_,?_,
      fun i => card_le_card inter_subset_left,fun i => card_le_card inter_subset_left,
      fun i => ?_,?_⟩
  · rw [inter_eq_left.mpr inter_subset_left]
  · rw [inter_eq_left.mpr inter_subset_right]
  · rw [inter_eq_left.mpr sdiff_subset]
  · have a : (A h \ A l) ∩ A l = ∅ := by ext; simp
    rw [a,card_empty]
  · have a : (A l \ A h) ∩ A h = ∅ := by ext; simp
    rw [a,card_empty]
  · rw [inter_eq_left.mpr sdiff_subset]
  · exact (Nat.le_add_right _ _).trans_eq (sizes A h l i)
  let R := A l \ A h
  have dis : (↑(univ.erase l) : Set (Fin t)).PairwiseDisjoint (fun i => R ∩ A i) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro y hy hy'
    exact (mem_sdiff.mp (mem_inter.mp hy).1).2 (hit i j (mem_erase.mp hi).1 (mem_erase.mp hj).1
      ne (mem_inter.mpr ⟨(mem_inter.mp hy).2,(mem_inter.mp hy').2⟩))
  rw [← card_biUnion dis]
  exact card_le_card fun _ hx => by
    obtain ⟨i,_,hy⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hy).1

end
end ColoringDouble

open Finset ColoringDouble in
set_option maxHeartbeats 1100000 in
theorem coloring_profile_two_list_reduction {t n : ℕ} (A : Fin t → Finset (Fin n))
    (h l : Fin t) (inj : Function.Injective A) (cov : univ.biUnion A = univ)
    (hit : ∀ i j, i ≠ l → j ≠ l → i ≠ j → A i ∩ A j ⊆ A h)
    {z : ℝ} (hz : IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z)
    (lim : ∀ i, ((A i).card:ℝ)*z < 1) :
    let s := fun i => (A i).card
    let m := (A h ∩ A l).card
    let r := cnt A (A h ∩ A l)
    let u := cnt A (A h \ A l)
    let v := cnt A (A l \ A h)
    feasible h l s m r u v ∧ test h l s m r u v z := by
  classical
  dsimp only
  refine ⟨shapes hit,?_⟩
  obtain ⟨W,hem,zero,nn,recW,_⟩ := coloring_profile_radius_values _ hz
  let L := A h \ A l
  let R := A l \ A h
  let C := A h ∩ A l
  let d := fac A h l z
  let g := price A d z
  have dp : ∀ i, 0 < d i := fac_pos lim hz.1
  have db : ∀ i, d i ≤ 1 := fun i =>
    sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hz.1.le)
  have dl : d l = 1 := by
    have e : outside A h l ∩ A l = ∅ := by ext; simp [outside]
    simp [d,fac,e]
  have hp := lone hit
  have wp : 0 < W (outside A h l) := by
    rw [private_eval inj cov hem recW hp]
    exact prod_pos fun i _ => dp i
  have nonneg := nn (univ \ A h)
  rw [side inj cov hem recW hp dp] at nonneg
  have rv : 0 ≤ 1 - ∑ y ∈ R, g y := nonneg_of_mul_nonneg_right nonneg wp
  have rr := evaluate inj cov hem recW hp dp
  dsimp only at rr
  rw [zero] at rr
  have val : (1 - ∑ x ∈ L, g x) * (1 - ∑ y ∈ R, g y) - (∑ x ∈ C, g x) -
      cross A h l g = 0 := (mul_eq_zero.mp rr.symm).resolve_left wp.ne'
  have cd : factors (fun i => (A i).card) (cnt A C) (cnt A L) (cnt A R) z = d := by
    funext i
    have e : (A i).card - (cnt A C i + cnt A L i + cnt A R i) =
        (outside A h l ∩ A i).card := by
      have eq : cnt A C i + cnt A L i + cnt A R i + (outside A h l ∩ A i).card =
          (A i).card := sizes A h l i
      omega
    unfold factors
    rw [e]
    rfl
  have eL : (A h).card - C.card = L.card := by
    have e : L.card + C.card = (A h).card := card_sdiff_add_card_inter _ _
    omega
  have eR : (A l).card - C.card = R.card := by
    have e := card_sdiff_add_card_inter (A l) (A h)
    rw [inter_comm] at e
    change R.card + C.card = (A l).card at e
    omega
  have rightEq : right z d (cnt A R) R.card = ∑ y ∈ R, g y :=
    (right_sum hit dl).symm
  unfold test
  dsimp only
  rw [cd,eL,eR,rightEq]
  refine ⟨sub_nonneg.mp rv,?_⟩
  have hu := restrict_mass (A := A) (S := L) (R := L) (Subset.refl _) hz.1 dp db
  have hc := restrict_mass (A := A) (S := C) (R := C) (Subset.refl _) hz.1 dp db
  apply (mul_le_mul_of_nonneg_right (sub_le_sub_left hu 1) rv).trans
  apply le_trans _ (add_le_add hc (cross_bound hit dl hz.1 dp db))
  change (1 - ∑ x ∈ L, g x) * (1 - ∑ y ∈ R, g y) ≤ (∑ x ∈ C, g x) + cross A h l g
  linarith only [val]
