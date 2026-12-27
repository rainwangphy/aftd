import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIndepTradeoffOrdered
import AFTD.Kb.Tcs.ColoringProfileRadiusValues
import AFTD.Kb.Tcs.ColoringProfileRowRecurrence
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileHittingToNested
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.GraphIndepTradeoffRadius
import AFTD.Kb.Tcs.ColoringIsCoveredPair

/-!
# coloring_profile_running_to_nested

Topic: information   Node: bbe10f54fdd2

Provenance: original. Related work: OP-4256, IN-2886. Proposed extension of arXiv:2612.29650 Theorem 11 to arbitrary row sizes via arXiv:2612.27023 Theorem IV.13. Arbitrary sizes and numbers of rows under the running intersection condition, including the ordered deletion inequality using OP-4254 and OP-3937. A common hitting row need not exist. Experiment 82296 tested the related comparisons.

Let t and n be natural numbers and A an indexed family of rows, one subset of Fin n for each i in Fin t. The rows cover Fin n and each has at least two letters. Let h be an index with h ≤ i and |A i| ≤ |A h| for all i. Suppose that for every i other than h there exists an index j < i with the intersection of A i and the union of all A k for k < i contained in A j. Let z be an independence radius of the covered graph of the set of rows of A. Then there exist a natural number q, an injective family D of rows indexed by Fin t on Fin q, and a real r ≤ z such that |D i| = |A i| for every i, the union of the D i is all of Fin q, and r is an independence radius of the covered graph of the set of rows of D. Moreover for every two letters x,y of Fin q each occurring in at least two rows of D, the set of indices i with x in D i is contained in the set of indices i with y in D i, or conversely. The input rows need not be distinct.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ColoringScan
open Finset
noncomputable section
set_option maxHeartbeats 700000
variable {n : ℕ} {F : Finset (Finset (Fin n))} {W : Finset (Fin n) → ℝ}
    {z : ℝ} {Q R : Finset (Fin n)}

def N (F : Finset (Finset (Fin n))) (x : Fin n) := (F.filter (fun J => x ∈ J)).biUnion id

structure Model (F : Finset (Finset (Fin n))) (z : ℝ) (W : Finset (Fin n) → ℝ) : Prop where
  pos : 0 < z
  empty : W ∅ = 1
  zero : W univ = 0
  anti : Antitone W
  sup : ∀ X Y, W X + W Y ≤ W (X ∩ Y) + W (X ∪ Y)
  row : ∀ T R, R ∈ F → W T = W (T \ R) - z * ∑ x ∈ T ∩ R, W (T \ N F x)

lemma ofRadius (hr : IsGraphIndepRadius (coloring_profile_covered_graph F) z) :
    ∃ W, Model F z W := by
  classical
  obtain ⟨W,em,az,nn,recW,_⟩ := coloring_profile_radius_values _ hr
  have recG : ComplementTrade.Rec (coloring_profile_covered_graph F) z W := by
    refine ⟨em,?_⟩
    intro T x hx
    rw [recW T x hx]
    have e : T \ (F.filter (fun J => x ∈ J)).biUnion id =
        T \ ComplementTrade.hood (coloring_profile_covered_graph F) x := by
      ext y
      by_cases h : y = x
      · subst y; simp [hx]
      simp [ComplementTrade.hood,mem_sdiff,mem_biUnion,coloring_profile_covered_graph,
        coloring_is_covered_pair,Ne.symm h]
    rw [e]
  exact ⟨W,hr.1,em,az,fun _ _ h => ComplementTrade.shift_antitone hr.1 recG nn h,
    ComplementTrade.shift_supermodular hr.1 recG nn,
    fun T R e => coloring_profile_row_recurrence recW T R e⟩

def clean (F : Finset (Finset (Fin n))) (Q R : Finset (Fin n)) : Prop :=
  ∀ x ∈ Q \ R, ∀ y ∈ R \ Q,
    y ∉ N F x ∧ ∀ v ∈ univ \ (Q ∪ R), v ∈ N F x → v ∉ N F y

def excess (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ)
    (Q R : Finset (Fin n)) :=
  ∑ y ∈ R \ Q, (W ((univ \ (Q ∪ R)) \ N F y) - W (univ \ (Q ∪ R)))

lemma includeN (r : R ∈ F) {x : Fin n} (hx : x ∈ R) : R ⊆ N F x :=
  fun _ hy => mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨r,hx⟩,hy⟩

lemma inside (r : R ∈ F) {x : Fin n} (hx : x ∈ R) :
    (univ \ Q) \ N F x = (univ \ (Q ∪ R)) \ N F x := by
  ext y
  have b : y ∈ R → y ∈ N F x := fun h => includeN r hx h
  simp only [mem_sdiff,mem_union]
  tauto

lemma nonneg (m : Model F z W) (Q R : Finset (Fin n)) : 0 ≤ excess F W Q R := by
  exact sum_nonneg fun _ _ => sub_nonneg.mpr (m.anti sdiff_subset)

lemma eliminate (m : Model F z W) (r : R ∈ F) (Q : Finset (Fin n)) :
    W (univ \ Q) = (1-((R \ Q).card:ℝ)*z)*W (univ \ (Q ∪ R)) - z * excess F W Q R := by
  have e := m.row (univ \ Q) R r
  rw [show (univ \ Q) \ R = univ \ (Q ∪ R) by ext; simp,
      show (univ \ Q) ∩ R = R \ Q by ext; simp [and_comm]] at e
  rw [sum_congr rfl (fun y hy => congrArg W (inside (Q:=Q) r (mem_sdiff.mp hy).1))] at e
  rw [e]
  unfold excess
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

lemma outside (m : Model F z W) (r : R ∈ F) (ok : clean F Q R)
    {x : Fin n} (hx : x ∈ Q \ R) :
    W ((univ \ Q) \ N F x) ≤
      (1-((R \ Q).card:ℝ)*z)*W ((univ \ (Q ∪ R)) \ N F x) - z * excess F W Q R := by
  let H := univ \ (Q ∪ R)
  have e := m.row ((univ \ Q) \ N F x) R r
  have set1 : ((univ \ Q) \ N F x) \ R = H \ N F x := by
    ext; simp only [H,mem_sdiff,mem_union]; tauto
  have set2 : ((univ \ Q) \ N F x) ∩ R = R \ Q := by
    ext y
    have u : y ∈ R \ Q → y ∉ N F x := fun h => (ok x hx y h).1
    simp only [mem_univ,mem_sdiff,mem_inter] at *
    tauto
  rw [set1,set2] at e
  have sm : (∑ y ∈ R \ Q, (W (H \ N F y) - W H)) + ((R \ Q).card:ℝ) * W (H \ N F x) ≤
      ∑ y ∈ R \ Q, W (((univ \ Q) \ N F x) \ N F y) := by
    rw [← nsmul_eq_mul,← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    have u : (H \ N F x) ∪ (H \ N F y) = H := by
      ext v
      have h : v ∈ H → v ∈ N F x → v ∉ N F y := (ok x hx y hy).2 v
      simp only [mem_union,mem_sdiff] at *
      tauto
    have i : (H \ N F x) ∩ (H \ N F y) = ((univ \ Q) \ N F x) \ N F y := by
      have h := inside (Q:=Q) r (mem_sdiff.mp hy).1
      change (univ \ Q) \ N F y = H \ N F y at h
      rw [←h]
      ext v
      have hy' : v ∈ R → v ∈ N F y := fun a => includeN r (mem_sdiff.mp hy).1 a
      simp only [H,mem_sdiff,mem_union,mem_inter]
      tauto
    have b := m.sup (H \ N F x) (H \ N F y)
    rw [u,i] at b
    linarith only [b]
  change _ ≤ (1-((R \ Q).card:ℝ)*z)*W (H \ N F x) - z * ∑ y ∈ R \ Q, (W (H \ N F y) - W H)
  linarith only [e,mul_le_mul_of_nonneg_left sm m.pos.le]

end
end ColoringScan

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ColoringScan
open Finset
noncomputable section
set_option maxHeartbeats 900000

variable {n : ℕ} {F : Finset (Finset (Fin n))} {W : Finset (Fin n) → ℝ}
    {z P a : ℝ} {Q R : Finset (Fin n)} {w w' : Fin n → ℝ}

def J (F : Finset (Finset (Fin n))) (W : Finset (Fin n) → ℝ) (z a : ℝ)
    (Q : Finset (Fin n)) (P : ℝ) (w : Fin n → ℝ) :=
  P * (1+((Q.card:ℝ)-a)*z) * W (univ \ Q) -
    z * ∑ x ∈ Q, w x * W ((univ \ Q) \ N F x)

lemma scalar {q p o z P a V U D C : ℝ}
    (sz : p+q ≤ o+a) (nn : 0 ≤ z) (pos : 0 ≤ P) (up : 0 ≤ U)
    (sm : C ≤ D-o*(P*z*U)) :
    let d := 1-p*z
    d*P*(1+(q+p-a)*z)*V - z*(D+d*P*(U+p*V)) ≤
      P*(1+(q-a)*z)*(d*V-z*U)-z*C := by
  dsimp
  have e : 0 ≤ (o+a-(p+q))*P*z^2*U :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr sz) pos) (sq_nonneg _)) up
  linarith only [mul_le_mul_of_nonneg_left sm nn,e]

lemma charge (m : Model F z W) (r : R ∈ F) (ok : clean F Q R)
    (sz : (R.card:ℝ) ≤ a) (pos : 0 ≤ P) (wp : ∀ x ∈ Q, P ≤ w x)
    (old : ∀ x ∈ Q ∩ R, w' x = w x)
    (out : ∀ x ∈ Q \ R, w' x = (1-((R \ Q).card:ℝ)*z) * w x)
    (new : ∀ x ∈ R \ Q, w' x = (1-((R \ Q).card:ℝ)*z) * P) :
    J F W z a (Q ∪ R) ((1-((R \ Q).card:ℝ)*z)*P) w' ≤ J F W z a Q P w := by
  let H := univ \ (Q ∪ R)
  let d := 1-((R \ Q).card:ℝ)*z
  let U := excess F W Q R
  let C x := w x * W ((univ \ Q) \ N F x)
  let D x := w' x * W (H \ N F x)
  have up : 0 ≤ U := nonneg m Q R
  have sm : ∑ x ∈ Q, C x ≤ (∑ x ∈ Q, D x) - ((Q \ R).card:ℝ)*(P*z*U) := by
    rw [← sum_inter_add_sum_sdiff Q R C,← sum_inter_add_sum_sdiff Q R D]
    have same : ∑ x ∈ Q ∩ R, C x = ∑ x ∈ Q ∩ R, D x := by
      apply sum_congr rfl
      intro x h
      unfold C D H
      rw [old x h,inside r (mem_inter.mp h).2]
    rw [same,add_sub_assoc,←nsmul_eq_mul,←sum_const,←sum_sub_distrib]
    apply add_le_add_right
    apply sum_le_sum
    intro x h
    have lo := wp x (mem_sdiff.mp h).1
    have e : w x * W ((univ \ Q) \ N F x) ≤ w x * (d * W (H \ N F x) - z * U) :=
      mul_le_mul_of_nonneg_left (outside m r ok h) (pos.trans lo)
    change w x * _ ≤ w' x * _ - _
    rw [out x h]
    change _ ≤ d * w x * W (H \ N F x) - P*z*U
    linarith only [e,mul_le_mul_of_nonneg_right lo (mul_nonneg m.pos.le up)]
  have ss : (∑ x ∈ Q ∪ R, D x) =
      (∑ x ∈ Q, D x) + d*P*(U+((R \ Q).card:ℝ)*W H) := by
    have eq : Q ∪ R = Q ∪ (R \ Q) := by ext; simp
    have dis : Disjoint Q (R \ Q) := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
    rw [eq,sum_union dis]
    have step : U+((R \ Q).card:ℝ)*W H = ∑ y ∈ R \ Q, W (H \ N F y) := by
      unfold U excess
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      exact sub_add_cancel _ _
    rw [step,mul_sum]
    congr 1
    apply sum_congr rfl
    intro x h
    exact congrArg (fun v => v * W (H \ N F x)) (new x h)
  have count : ((Q ∪ R).card:ℝ) = Q.card + ((R \ Q).card:ℝ) := by
    exact_mod_cast (show (Q ∪ R).card = Q.card + (R \ Q).card by
      rw [union_comm]; have := card_union_add_card_inter R Q
      have := card_sdiff_add_card_inter R Q
      omega)
  have off : ((R \ Q).card:ℝ)+Q.card ≤ ((Q \ R).card:ℝ)+a := by
    have e : ((R \ Q).card:ℝ)+Q.card = ((Q \ R).card:ℝ)+R.card := by
      exact_mod_cast (show (R \ Q).card + Q.card = (Q \ R).card + R.card by
        have h := card_sdiff_add_card_inter Q R
        have b := card_sdiff_add_card_inter R Q
        rw [inter_comm] at b
        omega)
    exact e.le.trans (by linarith only [sz])
  change d*P*(1+(((Q ∪ R).card:ℝ)-a)*z)*W H - z*(∑ x ∈ Q ∪ R, D x) ≤
    P*(1+((Q.card:ℝ)-a)*z)*W (univ \ Q) - z*(∑ x ∈ Q, C x)
  rw [ss,count,eliminate m r Q]
  exact scalar off m.pos.le pos up sm

end
end ColoringScan

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ColoringScan
noncomputable section
open Finset
set_option maxHeartbeats 1000000
variable {n t : ℕ} {A : Fin t → Finset (Fin n)} {h : Fin t}
    {z : ℝ} {W : Finset (Fin n) → ℝ}

def prior (A : Fin t → Finset (Fin n)) (i : Fin t) := (Iio i).biUnion A

def reused (A : Fin t → Finset (Fin n)) (h i : Fin t) :=
  if i = h then A i else A i ∩ prior A i

def factor (A : Fin t → Finset (Fin n)) (h : Fin t) (z : ℝ) (i : Fin t) :=
  1 - ((A i \ reused A h i).card:ℝ)*z

def weight (A : Fin t → Finset (Fin n)) (h : Fin t) (z : ℝ)
    (S : Finset (Fin t)) (x : Fin n) :=
  ∏ i ∈ S, if x ∈ reused A h i then (1:ℝ) else factor A h z i

def freeAt (A : Fin t → Finset (Fin n)) (h : Fin t) :=
  ∀ i, i ≠ h → clean (univ.image A) (prior A i) (A i)

lemma grow (hmin : ∀ i, h ≤ i) (hmax : ∀ i, (A i).card ≤ (A h).card)
    (ok : freeAt A h) (m : Model (univ.image A) z W)
    (limit : ∀ i, ((A i).card:ℝ)*z ≤ 1)
    (S : Finset (Fin t)) (start : h ∈ S) (down : ∀ i ∈ S, ∀ j, j < i → j ∈ S) :
    J (univ.image A) W z (A h).card (S.biUnion A)
      (∏ i ∈ S, factor A h z i) (weight A h z S) ≤ 0 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have b : S.Nonempty := ⟨h,start⟩
    let i := S.max' b
    have mem : i ∈ S := max'_mem S b
    have top (j) (hj : j ∈ S) : j ≤ i := le_max' S j hj
    have er : S.erase i = Iio i := by
      ext j
      rw [mem_erase,mem_Iio]
      exact ⟨fun e => lt_of_le_of_ne (top j e.2) e.1,fun l => ⟨l.ne,down i mem j l⟩⟩
    by_cases e : i = h
    · have eq : S = {h} := by
        ext j
        exact ⟨fun u => mem_singleton.mpr (le_antisymm ((top j u).trans_eq e) (hmin j)),
          fun u => (mem_singleton.mp u).symm ▸ start⟩
      have r := m.row univ (A h) (mem_image_of_mem A (mem_univ _))
      rw [m.zero,univ_inter] at r
      rw [eq]
      simp only [J,weight,factor,singleton_biUnion,prod_singleton,reused,if_true,Finset.sdiff_self,
        card_empty,Nat.cast_zero,zero_mul,sub_zero,sub_self,add_zero,one_mul,ite_self]
      have eqn (x) (hx : x ∈ A h) : (univ \ A h) \ N (univ.image A) x = univ \ N (univ.image A) x := by
        have sub := includeN (mem_image_of_mem A (mem_univ h)) hx
        ext v
        have b : v ∈ A h → v ∈ N (univ.image A) x := fun e => sub e
        simp only [mem_sdiff]
        tauto
      rw [sum_congr rfl (fun x hx => congrArg W (eqn x hx))]
      exact r.ge
    have priorStep := ih (S.erase i) (erase_ssubset mem) (mem_erase.mpr ⟨Ne.symm e,start⟩)
      (by rw [er]; intro j hj k kk; exact mem_Iio.mpr (kk.trans (mem_Iio.mp hj)))
    rw [er] at priorStep
    have eS : S = insert i (Iio i) := by rw [←er,insert_erase mem]
    have fresh : A i \ reused A h i = A i \ prior A i := by
      ext x
      simp only [reused,if_neg e,mem_inter,mem_sdiff]
      tauto
    have f (j) : 0 ≤ factor A h z j := by
      apply sub_nonneg.mpr
      exact (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (show A j \ reused A h j ⊆ A j from sdiff_subset)))
        m.pos.le).trans (limit j)
    have lo (x) : (∏ j ∈ Iio i, factor A h z j) ≤ weight A h z (Iio i) x := by
      apply prod_le_prod (fun j _ => f j)
      intro j _
      split
      · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) m.pos.le)
      exact le_rfl
    have eq (x) : weight A h z S x =
        (if x ∈ reused A h i then 1 else factor A h z i) * weight A h z (Iio i) x := by
      simp only [weight,eS,prod_insert (show i ∉ Iio i by simp)]
    have prod : (∏ j ∈ S, factor A h z j) =
        (1 - ((A i \ prior A i).card:ℝ)*z) * ∏ j ∈ Iio i, factor A h z j := by
      rw [eS,prod_insert (by simp)]
      exact congrArg (fun x => x * ∏ j ∈ Iio i, factor A h z j)
        (show factor A h z i = _ by unfold factor; rw [fresh])
    have union : S.biUnion A = prior A i ∪ A i := by
      rw [eS,biUnion_insert,union_comm]; rfl
    rw [prod,union]
    refine le_trans (charge m (mem_image_of_mem A (mem_univ i)) (ok i e)
      (Nat.cast_le.mpr (hmax i)) (prod_nonneg fun j _ => f j) (fun x _ => lo x)
      ?_ ?_ ?_) priorStep
    · intro x hx
      have a : x ∈ reused A h i := by rw [reused,if_neg e,inter_comm]; exact hx
      rw [eq,if_pos a,one_mul]
    · intro x hx
      have a : x ∉ reused A h i := by
        rw [reused,if_neg e]
        exact fun u => (mem_sdiff.mp hx).2 (mem_inter.mp u).1
      rw [eq,if_neg a]
      simp only [factor,fresh]
    intro x hx
    have a : x ∉ reused A h i := by
      rw [reused,if_neg e]
      exact fun u => (mem_sdiff.mp hx).2 (mem_inter.mp u).2
    have we : weight A h z (Iio i) x = ∏ j ∈ Iio i, factor A h z j := by
      apply prod_congr rfl
      intro j hj
      apply if_neg
      intro c
      have sub : reused A h j ⊆ A j := by unfold reused; split <;> simp
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j,hj,sub c⟩)
    rw [eq,if_neg a,we]
    simp only [factor,fresh]
end
end ColoringScan

open ColoringScan Finset in
theorem coloring_profile_ordered_charge {n t : ℕ} (A : Fin t → Finset (Fin n))
    (h : Fin t) (hmin : ∀ i, h ≤ i) (hmax : ∀ i, (A i).card ≤ (A h).card)
    (cov : univ.biUnion A = univ) (ok : ColoringScan.freeAt A h) {z : ℝ}
    (hz : IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z)
    (limit : ∀ i, ((A i).card : ℝ)*z ≤ 1) :
    (∏ i, ColoringScan.factor A h z i) * (1+((n:ℝ)-(A h).card)*z) ≤
      z * ∑ x, ColoringScan.weight A h z univ x := by
  obtain ⟨W,m⟩ := ColoringScan.ofRadius hz
  have e := ColoringScan.grow hmin hmax ok m limit univ (mem_univ _) (fun _ _ _ _ => mem_univ _)
  rw [cov] at e
  simp only [J,Finset.sdiff_self,m.empty,mul_one,card_univ,Fintype.card_fin,empty_sdiff] at e
  exact sub_nonpos.mp e

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ColoringScan
open Finset
set_option maxHeartbeats 750000

variable {n t : ℕ} {A : Fin t → Finset (Fin n)} {h : Fin t}

/-- The old letters of each row are all contained in a single earlier row. -/
def running (A : Fin t → Finset (Fin n)) (h : Fin t) : Prop :=
  ∀ i, i ≠ h → ∃ j, j < i ∧ A i ∩ prior A i ⊆ A j

lemma earlier {x : Fin n} {i j : Fin t} (h : j < i) (m : x ∈ A j) :
    x ∈ prior A i := mem_biUnion.mpr ⟨j,mem_Iio.mpr h,m⟩

lemma firstMeeting (hm : ∀ i, h ≤ i) (p : running A h)
    {x y : Fin n} {i : Fin t} (hx : x ∈ prior A i) (hy : y ∈ A i)
    (new : y ∉ prior A i) (near : y ∈ N (univ.image A) x) :
    x ∈ A i := by
  obtain ⟨U,u,v⟩ := mem_biUnion.mp near
  obtain ⟨row,xu⟩ := mem_filter.mp u
  obtain ⟨j,_,rfl⟩ := mem_image.mp row
  change y ∈ A j at v
  suffices f : ∀ j, x ∈ A j → y ∈ A j → x ∈ A i from f j xu v
  intro k
  induction k using WellFoundedLT.induction with
  | ind j ih =>
    intro xj yj
    rcases lt_trichotomy j i with l|rfl|l
    · exact (new (earlier l yj)).elim
    · exact xj
    obtain ⟨k,kj,f⟩ := p j (ne_of_gt (lt_of_le_of_lt (hm i) l))
    obtain ⟨a,b,c⟩ := mem_biUnion.mp hx
    exact ih k kj (f (mem_inter.mpr ⟨xj,earlier ((mem_Iio.mp b).trans l) c⟩))
      (f (mem_inter.mpr ⟨yj,earlier l hy⟩))

lemma runningFree (hm : ∀ i, h ≤ i) (p : running A h) : freeAt A h := by
  intro i _ x hx y hy
  obtain ⟨old,xout⟩ := mem_sdiff.mp hx
  obtain ⟨yin,new⟩ := mem_sdiff.mp hy
  have non : y ∉ N (univ.image A) x := fun e =>
    xout (firstMeeting hm p old yin new e)
  refine ⟨non,?_⟩
  intro v hv vx vy
  have existsV : ∃ j, v ∈ A j := by
    obtain ⟨U,hu,e⟩ := mem_biUnion.mp vx
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    exact ⟨j,e⟩
  let S := univ.filter fun j => v ∈ A j
  have ne : S.Nonempty := by
    obtain ⟨j,hj⟩ := existsV
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let k := S.min' ne
  have step : v ∈ A k := (mem_filter.mp (min'_mem S ne)).2
  have fresh : v ∉ prior A k := by
    intro h
    obtain ⟨j,b,c⟩ := mem_biUnion.mp h
    exact (mem_Iio.mp b).not_ge (min'_le S j (mem_filter.mpr ⟨mem_univ _,c⟩))
  have ik : i < k := by
    apply lt_of_not_ge
    intro e
    exact (mem_sdiff.mp hv).2 (mem_union.mpr (e.lt_or_eq.imp
      (fun l => earlier l step) (fun eq : k = i => eq ▸ step)))
  obtain ⟨a,b,c⟩ := mem_biUnion.mp old
  have xx := firstMeeting hm p (earlier ((mem_Iio.mp b).trans ik) c) step fresh vx
  have yy := firstMeeting hm p (earlier ik yin) step fresh vy
  exact non (mem_biUnion.mpr ⟨A k,mem_filter.mpr ⟨mem_image_of_mem A (mem_univ _),xx⟩,yy⟩)

end ColoringScan

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ColoringScan
noncomputable section
open Finset ColoringAnchor
set_option maxHeartbeats 850000

variable {n t m : ℕ} {A : Fin t → Finset (Fin n)} {h : Fin t} {z : ℝ}

lemma padded (k : Fin t → ℕ) (d : Fin t → ℝ) (mn : m ≤ n) (le : ∀ i, k i ≤ m) :
    (∑ x : Fin n, ∏ i, if x.val < k i then 1 else d i) =
      (∑ x : Fin m, ∏ i, if x.val < k i then 1 else d i) +
        ((n:ℝ)-m) * ∏ i, d i := by
  let f : Fin m → Fin n := Fin.castLE mn
  let T := univ.image f
  let G (x : Fin n) := ∏ i, if x.val < k i then 1 else d i
  have a : ∑ x ∈ T, G x = ∑ x : Fin m, ∏ i, if x.val < k i then 1 else d i := by
    rw [show T = univ.image f from rfl, sum_image (Fin.castLE_injective mn).injOn]
    rfl
  have b : ∑ x ∈ univ \ T, G x = ((n:ℝ)-m)*∏ i, d i := by
    have eq : (univ \ T).card = n-m := by
      simp only [card_sdiff_of_subset (subset_univ T),T, f,
        card_image_of_injective _ (Fin.castLE_injective mn),card_univ,Fintype.card_fin]
    rw [← Nat.cast_sub mn,←eq,←nsmul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro x hx
    apply prod_congr rfl
    intro i _
    apply if_neg
    intro h
    exact (mem_sdiff.mp hx).2 (mem_image.mpr
      ⟨⟨x.val,h.trans_le (le i)⟩,mem_univ _,rfl⟩)
  rw [← a,← b]
  exact (sum_add_sum_compl T G).symm

lemma test (first : ∀ i, h ≤ i) (top : ∀ i, (A i).card ≤ (A h).card)
    (cover : univ.biUnion A = univ) (good : freeAt A h)
    (hz : IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z) :
    ∃ k, ColoringAnchor.valid (fun i => (A i).card) k h ∧ ColoringAnchor.cost (fun i => (A i).card) k h z ≤ 0 := by
  let B := reused A h
  let k (i) := (B i).card
  let d := factor A h z
  have sub (i) : B i ⊆ A i := by unfold B reused; split <;> simp
  have le (i) : k i ≤ (A i).card := card_le_card (sub i)
  have maxk (i) := (le i).trans (top i)
  refine ⟨k,⟨by simp [k,B,reused],maxk,le⟩,?_⟩
  have sz : (A h).card ≤ n := by simpa using (A h).card_le_univ
  have nn (i) : 0 ≤ d i := by
    apply sub_nonneg.mpr
    have e : A i \ reused A h i ⊆ A i := sdiff_subset
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card e)) hz.1.le).trans
      (ColoringAnchor.rowLimit hz i)
  have ub (i) : d i ≤ 1 := sub_le_self _ (mul_nonneg (by positivity) hz.1.le)
  have ord := coloring_profile_ordered_charge A h first top cover good hz (ColoringAnchor.rowLimit hz)
  have bound := ord.trans (mul_le_mul_of_nonneg_left (coloring_profile_anchor_align B d nn ub) hz.1.le)
  have e (i) : (A i).card - k i = (A i \ reused A h i).card := by
    rw [card_sdiff_of_subset (sub i)]
  have v := padded k d sz maxk
  change (∏ i, d i) * (1+((n:ℝ)-(A h).card)*z) ≤
    z * ∑ x : Fin n, ∏ i, if x.val < k i then 1 else d i at bound
  rw [v] at bound
  simp only [ColoringAnchor.cost,e]
  change (∏ i, d i) - z * (∑ x : Fin (A h).card, ∏ i, if x.val < k i then 1 else d i) ≤ 0
  linarith only [bound]

end
end ColoringScan

open Finset ColoringScan in
theorem coloring_profile_running_to_nested {t n : ℕ} (A : Fin t → Finset (Fin n))
    (h : Fin t) (first : ∀ i, h ≤ i) (top : ∀ i, (A i).card ≤ (A h).card)
    (size : ∀ i, 2 ≤ (A i).card) (cover : univ.biUnion A = univ)
    (parent : ∀ i, i ≠ h → ∃ j, j < i ∧ A i ∩ (Iio i).biUnion A ⊆ A j)
    {z : ℝ} (hz : IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z) :
    ∃ (q : ℕ) (D : Fin t → Finset (Fin q)) (r : ℝ),
      Function.Injective D ∧ (∀ i, (D i).card = (A i).card) ∧ univ.biUnion D = univ ∧
      IsGraphIndepRadius (coloring_profile_covered_graph (univ.image D)) r ∧
      (let B := fun x : Fin q => univ.filter (fun i : Fin t => x ∈ D i)
       ∀ x y, 2 ≤ (B x).card → 2 ≤ (B y).card → B x ⊆ B y ∨ B y ⊆ B x) ∧ r ≤ z := by
  obtain ⟨k,v,b⟩ := ColoringScan.test first top cover (ColoringScan.runningFree first parent) hz
  exact coloring_profile_anchor_cost size hz.1 (ColoringAnchor.rowLimit hz) v b
