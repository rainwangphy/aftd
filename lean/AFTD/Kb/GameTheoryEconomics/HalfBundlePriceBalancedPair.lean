import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_price_balanced_pair

Topic: fair_division   Node: f159971d5dea

Provenance: helper lemma. OP-4146, simultaneous exceptional menus. A step towards half_bundle_price_two_exception_reserve, using the price reduction in universal_half_bundle_rate_iff_allocation_prices and extending the two-agent pivot from half_bundle_lottery_two_exact.

For a finite set of background agents with nonnegative singleton prices, nonnegative fractional matching weights having row sums at most one and column sums at most one half, and two exceptional agents with item budgets b,d nonnegative and b+d at most one half, the combined fractional singleton revenue and expected request prices are at most 7/6 times a common upper bound W on integral joint revenue. Each exceptional agent has a lottery over requests and a monotone allocation price vanishing at the empty set. For each cover of a request by two sets, at least one side reaches the request price. Integral revenue uses a partial matching and disjoint offers to the exceptional agents avoiding all matched goods.
-/

noncomputable section
namespace HalfPair
open Finset HalfMenus
open scoped Classical
set_option maxHeartbeats 1600000
variable {m : ℕ} {p q : Price m} {b d : ℝ}
abbrev Rel (m : ℕ) := Bundle m → Bundle m → Prop

def weight (p q : Price m) (k : Rel m) (S T : Bundle m) := if k S T then p S * q T else 0
def mass (p : Price m) (A : Finset (Bundle m)) := ∑ S ∈ A, p S
def joint (p q : Price m) (k : Rel m) (A B : Finset (Bundle m)) :=
  ∑ S ∈ A, ∑ T ∈ B, weight p q k S T

lemma weight_nn (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (k : Rel m) (S T) : 0 ≤ weight p q k S T := by
  unfold weight
  split; exact mul_nonneg (hp.1 _) (hq.1 _); exact le_rfl

lemma arithmetic (x y z : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) (hz : 0 ≤ z)
    (hr : x*y - x*d ≤ z) (hc : x*y - b*y ≤ z) (hbd : b+d ≤ 1/2) :
    x+y ≤ 7/6 + 4/3*z := by
  rcases le_or_gt (x+y) 1 with h|h
  · linarith
  have hx' : 0 ≤ x := by linarith
  have hy' : 0 ≤ y := by linarith
  have h1 : (x+y-1/2)*(x*y) ≤ (x+y)*z := by
    linarith only [mul_le_mul_of_nonneg_left hr hy',mul_le_mul_of_nonneg_left hc hx',
      mul_le_mul_of_nonneg_left hbd (mul_nonneg hx' hy')]
  have h2 : x+y-1 ≤ x*y := by nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  apply le_of_mul_le_mul_left _ (show 0 < x+y by linarith)
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ x+y-1/2 by linarith),
    sq_nonneg (x+y-5/4)]

lemma rect (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    {k : Rel m} (hbd : b+d ≤ 1/2)
    (hr : ∀ S, (∑ T, if ¬ k S T then q T else 0) ≤ d)
    (hc : ∀ T, (∑ S, if ¬ k S T then p S else 0) ≤ b)
    (A B : Finset (Bundle m)) :
    mass p A + mass q B ≤ 7/6 + 4/3*joint p q k A B := by
  have hm (r : Price m) (h : r ∈ Lottery ℝ (Bundle m)) (U : Finset (Bundle m)) :
      mass r U ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun i _ _ => h.1 i)).trans h.2.le
  apply arithmetic (b:=b) (d:=d) _ _ _ (hm p hp A) (hm q hq B)
    (sum_nonneg fun S _ => sum_nonneg fun T _ => weight_nn hp hq k S T) _ _ hbd
  · unfold mass
    rw [sum_mul,sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun S _ => ?_
    have hu : (∑ T ∈ B, if ¬ k S T then q T else 0) ≤ d :=
      le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ B)
        (fun T _ _ => by split; exact hq.1 T; exact le_rfl)) (hr S)
    apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hu (hp.1 S)) _)
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun T _ => by by_cases h : k S T <;> simp [weight,h]
  unfold mass
  rw [sum_comm,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun T _ => ?_
  have hu : (∑ S ∈ A, if ¬ k S T then p S else 0) ≤ b :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun S _ _ => by split; exact hp.1 S; exact le_rfl)) (hc T)
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hu (hq.1 T)) _)
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  exact sum_le_sum fun S _ => by by_cases h : k S T <;> simp [weight,h]

end HalfPair
end

noncomputable section
namespace HalfPair
open Finset HalfMenus
open scoped Classical
set_option maxHeartbeats 1800000
variable {m : ℕ} {p q u v : Price m} {b d E : ℝ} {k : Rel m}

def upper (u : Price m) (a : ℝ) := univ.filter fun S => a ≤ u S
def part (p u : Price m) (x : ℝ) := ∑ S, min (u S) x * p S
def charge (p q u v : Price m) (k : Rel m) (E t : ℝ) :=
  ∑ S, ∑ T, max 0 (min (u S) t + v T - E) * weight p q k S T

lemma part_le (hp : p ∈ Lottery ℝ (Bundle m)) {x y : ℝ} (hxy : x ≤ y)
    (ht : ∀ S, x < u S → y ≤ u S) :
    part p u y - part p u x ≤ (y-x)*mass p (upper u y) := by
  rw [part,part,mass,upper,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [← sub_mul]
  rcases le_or_gt (u S) x with hs|hs
  · rw [min_eq_left hs,min_eq_left (hs.trans hxy),sub_self,zero_mul]
    apply mul_nonneg (sub_nonneg.mpr hxy)
    split; exact hp.1 S; exact le_rfl
  rw [if_pos (ht S hs),min_eq_right hs.le,min_eq_right (ht S hs)]

lemma charge_le (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    {l r : ℝ} (hlr : l ≤ r) :
    (r-l)*joint p q k (upper u r) (upper v (E-l)) ≤
      charge p q u v k E r - charge p q u v k E l := by
  rw [joint,upper,sum_filter,mul_sum,charge,charge,← sum_sub_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [← sum_sub_distrib]
  have hpos (T) : 0 ≤ max 0 (min (u S) r + v T - E)*weight p q k S T -
      max 0 (min (u S) l + v T - E)*weight p q k S T :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (sub_le_sub (add_le_add (min_le_min le_rfl hlr) le_rfl) le_rfl))
        (weight_nn hp hq k S T))
  split
  · rename_i hu
    rw [upper,sum_filter,mul_sum]
    refine sum_le_sum fun T _ => ?_
    split
    · rename_i hv
      rw [min_eq_right hu,min_eq_right (hlr.trans hu),max_eq_right (by linarith : 0 ≤ r + v T - E),
        max_eq_right (by linarith : 0 ≤ l + v T - E)]
      exact le_of_eq (by ring)
    rw [mul_zero]
    exact hpos T
  rw [mul_zero]
  exact sum_nonneg fun T _ => hpos T

lemma integrate (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (u v : Price m) (hbd : b+d ≤ 1/2)
    (hr : ∀ S, (∑ T, if ¬ k S T then q T else 0) ≤ d)
    (hc : ∀ T, (∑ S, if ¬ k S T then p S else 0) ≤ b) (he : 0 ≤ E) :
    part p u E - part p u 0 + (part q v E - part q v 0) ≤
      7/6*E + 4/3*(charge p q u v k E E - charge p q u v k E 0) := by
  suffices aux : ∀ (D : Finset ℝ) (l r : ℝ), l ≤ r →
      (∀ z, l < z → z < r → (∃ S, u S = z ∨ E-v S = z) → z ∈ D) →
      part p u r - part p u l + (part q v (E-l) - part q v (E-r)) ≤
        7/6*(r-l) + 4/3*(charge p q u v k E r - charge p q u v k E l) by
    have h := aux (univ.image u ∪ univ.image fun S => E-v S) 0 E he (by
      rintro z _ _ ⟨S,he'|he'⟩
      · exact mem_union_left _ (mem_image.mpr ⟨S,mem_univ _,he'⟩)
      exact mem_union_right _ (mem_image.mpr ⟨S,mem_univ _,he'⟩))
    simpa only [sub_zero,sub_self] using h
  intro D
  refine Finset.strongInductionOn D ?_
  intro D ih l r hlr hd
  by_cases hx : ∃ z, l < z ∧ z < r ∧ ∃ S, u S = z ∨ E-v S = z
  · obtain ⟨z,h1,h2,hz⟩ := hx
    have hh := ih (D.erase z) (erase_ssubset (hd z h1 h2 hz))
    have hl' := hh l z h1.le (fun A hA hA' h =>
      mem_erase.mpr ⟨hA'.ne,hd A hA (hA'.trans h2) h⟩)
    have hr' := hh z r h2.le (fun A hA hA' h =>
      mem_erase.mpr ⟨hA.ne',hd A (h1.trans hA) hA' h⟩)
    linarith only [hl',hr']
  have hp' := part_le hp hlr (u:=u) (fun S hS => le_of_not_gt fun hS' =>
    hx ⟨u S,hS,hS',S,Or.inl rfl⟩)
  have hq' := part_le hq (show E-r ≤ E-l by linarith) (u:=v) (fun T hT => le_of_not_gt fun hT' =>
    hx ⟨E-v T,by linarith,by linarith,T,Or.inr rfl⟩)
  have ht := rect hp hq hbd hr hc (upper u r) (upper v (E-l))
  linarith only [hp',hq',charge_le (k:=k) (u:=u) (v:=v) (E:=E) hp hq hlr,
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hlr)]

lemma product (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hbd : b+d ≤ 1/2) (hr : ∀ S, (∑ T, if ¬ k S T then q T else 0) ≤ d)
    (hc : ∀ T, (∑ S, if ¬ k S T then p S else 0) ≤ b) (he : 0 ≤ E)
    (hu : ∀ S, u S ≤ E) (hv : ∀ T, v T ≤ E) (cost : Bundle m → Bundle m → ℝ)
    (hn : ∀ S T, 0 ≤ cost S T) (h : ∀ S T, k S T → u S + v T ≤ E + cost S T) :
    (∑ S, u S * p S) + (∑ T, v T * q T) ≤
      7/6*E + 4/3*(∑ S, ∑ T, cost S T * (p S * q T)) := by
  have hp0 : part p u 0 ≤ 0 := sum_nonpos fun S _ =>
    mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (hp.1 S)
  have hq0 : part q v 0 ≤ 0 := sum_nonpos fun T _ =>
    mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (hq.1 T)
  have hc0 : 0 ≤ charge p q u v k E 0 := sum_nonneg fun S _ => sum_nonneg fun T _ =>
    mul_nonneg (le_max_left _ _) (weight_nn hp hq k S T)
  have hb : charge p q u v k E E ≤ ∑ S, ∑ T, cost S T * (p S * q T) := by
    refine sum_le_sum fun S _ => sum_le_sum fun T _ => ?_
    unfold weight
    split
    · rename_i hk
      rw [min_eq_left (hu S)]
      exact mul_le_mul_of_nonneg_right (max_le (hn S T) (by linarith only [h S T hk]))
        (mul_nonneg (hp.1 S) (hq.1 T))
    rw [mul_zero]
    exact mul_nonneg (hn S T) (mul_nonneg (hp.1 S) (hq.1 T))
  have hh := integrate hp hq u v hbd hr hc he
  have hpE : part p u E = ∑ S, u S * p S := sum_congr rfl fun S _ => by rw [min_eq_left (hu S)]
  have hqE : part q v E = ∑ S, v S * q S := sum_congr rfl fun S _ => by rw [min_eq_left (hv S)]
  linarith only [hp0,hq0,hc0,hb,hh,hpE,hqE]

end HalfPair
end

noncomputable section
namespace HalfPair
open Finset HalfMenus HalfReserve
set_option maxHeartbeats 2000000
variable {I : Type} {m : ℕ} {g h u v : Price m} {a d : I → Option (Fin m)}

def splitOk (a d : I → Option (Fin m)) (X : Bundle m) :=
  ∀ i x y, a i = some x → d i = some y → (x ∈ X ↔ y ∉ X)

def fit (a d : I → Option (Fin m)) (g h u v : Price m) (S T : Bundle m) :=
  ∃ X, splitOk a d X ∧ u S ≤ g (S ∩ X) ∧ v T ≤ h (T ∩ (univ \ X))

def linked (a d : I → Option (Fin m)) (x y : Fin m) : Prop :=
  ∃ i, a i = some x ∧ d i = some y

open scoped Classical in
def colour (a d : I → Option (Fin m)) (U : Bundle m) : Bundle m :=
  univ.filter fun y => (∃ x, linked a d x y ∧ x ∉ U) ∨
    (¬ ∃ x, linked a d x y) ∧ y ∈ U

lemma mem_colour {U : Bundle m} {y : Fin m} :
    y ∈ colour a d U ↔ (∃ x, linked a d x y ∧ x ∉ U) ∨
      (¬ ∃ x, linked a d x y) ∧ y ∈ U := by
  classical
  simp only [colour,mem_filter,mem_univ,true_and]

lemma colour_split (hd : valid d) (hap : apart a d) (U : Bundle m) :
    splitOk a d (colour a d U) := by
  intro i x y hx hy
  have left : x ∈ colour a d U ↔ x ∈ U := by
    have none : ¬ ∃ z, linked a d z x := by
      rintro ⟨z,j,_,hj⟩
      exact hap i j x hx hj
    rw [mem_colour]
    refine ⟨?_,fun h => .inr ⟨none,h⟩⟩
    rintro (⟨z,hz,_⟩|⟨_,h⟩)
    · exact (none ⟨z,hz⟩).elim
    · exact h
  have right : y ∈ colour a d U ↔ x ∉ U := by
    have rel : linked a d x y := ⟨i,hx,hy⟩
    rw [mem_colour]
    refine ⟨?_,fun h => .inl ⟨x,rel,h⟩⟩
    rintro (⟨z,⟨j,hz,hj⟩,hn⟩|⟨none,_⟩)
    · have ji := hd j i y hj hy
      subst j
      have zx := Option.some.inj (hz.symm.trans hx)
      rwa [← zx]
    · exact (none ⟨x,rel⟩).elim
  simp only [left,right,not_not]

lemma split_exists (_ha : valid a) (hd : valid d) (hap : apart a d) : ∃ X, splitOk a d X := by
  exact ⟨colour a d ∅,colour_split hd hap ∅⟩

lemma split_compl {X : Bundle m} (hx : splitOk a d X) : splitOk a d (univ \ X) := by
  intro i x y hi hj
  simp only [mem_sdiff,mem_univ,true_and,hx i x y hi hj]

lemma double_compl (X : Bundle m) : univ \ (univ \ X) = X := by
  ext e
  simp

lemma fit_flip {S T : Bundle m} (hf : fit a d g h u v S T) : fit a d h g v u T S := by
  obtain ⟨X,hx,hs,ht⟩ := hf
  exact ⟨univ \ X,split_compl hx,ht,by rwa [double_compl]⟩

lemma colour_total (a d : I → Option (Fin m)) :
    colour a d univ = univ \ colour a d ∅ := by
  ext y
  simp [mem_colour]

lemma colour_gain {U : Bundle m} {e x : Fin m}
    (hx : x ∈ colour a d (insert e U)) (hn : x ∉ colour a d U) : x = e := by
  rcases mem_colour.mp hx with ⟨z,hz,h⟩|⟨none,h⟩
  · exact (hn (mem_colour.mpr (.inl ⟨z,hz,fun he => h (mem_insert_of_mem he)⟩))).elim
  · exact (mem_insert.mp h).resolve_right (fun he => hn (mem_colour.mpr (.inr ⟨none,he⟩)))

lemma colour_loss {U : Bundle m} {e x : Fin m}
    (hx : x ∈ colour a d U) (hn : x ∉ colour a d (insert e U)) : linked a d e x := by
  rcases mem_colour.mp hx with ⟨z,hz,h⟩|⟨none,h⟩
  · have ze : z = e := by
      by_contra ne
      exact hn (mem_colour.mpr (.inl ⟨z,hz,fun he => h ((mem_insert.mp he).resolve_left ne)⟩))
    exact ze ▸ hz
  · exact (hn (mem_colour.mpr (.inr ⟨none,mem_insert_of_mem h⟩))).elim

lemma bit_change (P : Bundle m → Prop) (hne : ¬ (P ∅ ↔ P univ)) :
    ∃ (e : Fin m) (U : Bundle m),
      (¬ P U ∧ P (insert e U)) ∨ (P U ∧ ¬ P (insert e U)) := by
  classical
  by_contra hn
  apply hne
  suffices h : ∀ U, P ∅ ↔ P U from h univ
  intro U
  induction U using Finset.induction_on with
  | empty => exact Iff.rfl
  | @insert e U _ ih =>
    refine ih.trans ⟨fun h => ?_,fun h => ?_⟩
    · by_contra no
      exact hn ⟨e,U,.inr ⟨h,no⟩⟩
    · by_contra no
      exact hn ⟨e,U,.inl ⟨no,h⟩⟩

lemma win_or (g u : Price m) (hu : ∀ S, under g (u S) S) (S X : Bundle m) :
    u S ≤ g (S ∩ X) ∨ u S ≤ g (S ∩ (univ \ X)) := by
  refine hu S (S ∩ X) (S ∩ (univ \ X)) ?_
  intro e he
  by_cases he' : e ∈ X <;> simp [he,he']

lemma forced (ha : valid a) (hd : valid d) (hap : apart a d)
    (hu : ∀ S, under g (u S) S) (hv : ∀ T, under h (v T) T) (hh : Monotone h)
    (S : Bundle m) (hex : ∃ T, ¬ fit a d g h u v S T) :
    ∃ e : Fin m, ∀ T, ¬ fit a d g h u v S T → e ∈ T := by
  classical
  obtain ⟨T₀,hbad⟩ := hex
  have same {T X : Bundle m} (bad : ¬ fit a d g h u v S T) (ok : splitOk a d X) :
      u S ≤ g (S ∩ X) ↔ v T ≤ h (T ∩ X) := by
    constructor
    · intro hs
      exact (win_or h v hv T X).resolve_right (fun ht => bad ⟨X,ok,hs,ht⟩)
    · intro ht
      exact (win_or g u hu S X).resolve_right (fun hs =>
        bad ⟨univ \ X,split_compl ok,hs,by rwa [double_compl]⟩)
  have hit {X Y : Bundle m} (ox : splitOk a d X) (oy : splitOk a d Y)
      (hx : ¬ u S ≤ g (S ∩ X)) (hy : u S ≤ g (S ∩ Y))
      (T : Bundle m) (bad : ¬ fit a d g h u v S T) :
      ∃ e ∈ T, e ∈ Y ∧ e ∉ X := by
    by_contra hn
    apply hx
    apply (same bad ox).mpr
    refine ((same bad oy).mp hy).trans (hh ?_)
    intro e he
    obtain ⟨het,hey⟩ := mem_inter.mp he
    refine mem_inter.mpr ⟨het,?_⟩
    by_contra hnot
    exact hn ⟨e,het,hey,hnot⟩
  let P (U : Bundle m) := u S ≤ g (S ∩ colour a d U)
  have ends : ¬ (P ∅ ↔ P univ) := by
    intro he
    unfold P at he
    rw [colour_total] at he
    have ok := colour_split hd hap (∅ : Bundle m)
    have hs := (win_or g u hu S (colour a d ∅)).elim id he.mpr
    exact hbad ⟨colour a d ∅,ok,hs,(same hbad (split_compl ok)).mp (he.mp hs)⟩
  obtain ⟨e,U,changeBit⟩ := bit_change P ends
  have ox := colour_split hd hap U
  have oy := colour_split hd hap (insert e U)
  rcases changeBit with ⟨hn,hy⟩|⟨hx,hn⟩
  · refine ⟨e,fun T bad => ?_⟩
    obtain ⟨x,hx,h1,h2⟩ := hit ox oy hn hy T bad
    exact (colour_gain h1 h2) ▸ hx
  obtain ⟨x,_,hx₁,hx₂⟩ := hit oy ox hn hx T₀ hbad
  obtain ⟨i,hi,hi'⟩ := colour_loss hx₁ hx₂
  refine ⟨x,fun T bad => ?_⟩
  obtain ⟨y,hy,hy₁,hy₂⟩ := hit oy ox hn hx T bad
  obtain ⟨j,hj,hj'⟩ := colour_loss hy₁ hy₂
  have ji := ha j i e hj hi
  subst j
  have yx := Option.some.inj (hj'.symm.trans hi')
  exact yx ▸ hy

end HalfPair
end

noncomputable section
namespace HalfPair
open Finset HalfMenus HalfReserve
open scoped Classical
set_option maxHeartbeats 1600000
variable {I : Type} {m : ℕ} {g h u v p q : Price m}
variable {a c : I → Option (Fin m)} {b d W : ℝ}

def blocked (o : Option (Fin m)) (S : Bundle m) := ∃ z ∈ S, o = some z
def tag (o : Option (Fin m)) (S : Bundle m) : ℝ := if blocked o S then 1 else 0

lemma tag_nn (o : Option (Fin m)) (S : Bundle m) : 0 ≤ tag o S := by
  unfold tag; split <;> norm_num

lemma tag_cost (_hp : p ∈ Lottery ℝ (Bundle m)) (hb : 0 ≤ b)
    (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) (o : Option (Fin m)) :
    ∑ S, tag o S * p S ≤ b := by
  cases o with
  | none => simpa [tag,blocked] using hb
  | some e =>
    refine le_trans (sum_le_sum fun S _ => ?_) (hl e)
    by_cases he : e ∈ S <;> simp [tag,blocked,he]

lemma tag_sub {Z S T : Bundle m} (hz : Z ⊆ S ∪ T) (o : Option (Fin m)) :
    tag o Z ≤ tag o S + tag o T := by
  by_cases h : blocked o Z
  · rw [tag,if_pos h]
    obtain ⟨z,hz',ho⟩ := h
    rcases mem_union.mp (hz hz') with hs|ht
    · have hh : tag o S = 1 := if_pos ⟨z,hs,ho⟩
      linarith only [hh,tag_nn o T]
    have hh : tag o T = 1 := if_pos ⟨z,ht,ho⟩
    linarith only [hh,tag_nn o S]
  rw [tag,if_neg h]
  exact add_nonneg (tag_nn o S) (tag_nn o T)

def cross (o w : Option (Fin m)) (S T : Bundle m) : ℝ :=
  tag o S * tag w T + tag w S * tag o T

lemma cross_nn (o w : Option (Fin m)) (S T : Bundle m) : 0 ≤ cross o w S T :=
  add_nonneg (mul_nonneg (tag_nn _ _) (tag_nn _ _)) (mul_nonneg (tag_nn _ _) (tag_nn _ _))

lemma cross_cost (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hr : ∀ e, (∑ T, if e ∈ T then q T else 0) ≤ d) (o w : Option (Fin m)) :
    (∑ S, ∑ T, cross o w S T * (p S*q T)) ≤ 2*b*d := by
  have pair (x y : Option (Fin m)) :
      (∑ S, ∑ T, tag x S * tag y T * (p S*q T)) ≤ b*d := by
    have hh := mul_le_mul (tag_cost hp hb hl x) (tag_cost hq hd hr y)
      (sum_nonneg fun T _ => mul_nonneg (tag_nn _ _) (hq.1 T)) hb
    rw [sum_mul] at hh
    refine le_trans ?_ hh
    refine sum_le_sum fun S _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun T _ => le_of_eq (by ring)
  simp only [cross,add_mul,sum_add_distrib]
  linarith only [pair o w,pair w o]

lemma cross_bound {X : Bundle m} (hx : splitOk a c X)
    (i : I) (S T : Bundle m) :
    let Z := (S ∩ X) ∪ (T ∩ (univ \ X))
    tag (a i) Z * tag (c i) Z ≤ cross (a i) (c i) S T := by
  intro Z
  unfold tag
  split
  · rename_i ha
    split
    · rename_i hc
      obtain ⟨x,hx',ex⟩ := ha
      obtain ⟨y,hy',ey⟩ := hc
      simp only [Z,mem_union,mem_inter,mem_sdiff,mem_univ,true_and] at hx' hy'
      have ht := hx i x y ex ey
      by_cases h : x ∈ X
      · have hs : x ∈ S := by tauto
        have hu : y ∈ T := by tauto
        have h1 : tag (a i) S = 1 := if_pos ⟨x,hs,ex⟩
        have h2 : tag (c i) T = 1 := if_pos ⟨y,hu,ey⟩
        rw [cross,h1,h2]
        exact le_add_of_nonneg_right (mul_nonneg (tag_nn _ _) (tag_nn _ _))
      have hs : y ∈ S := by tauto
      have hu : x ∈ T := by tauto
      have h1 : tag (a i) T = 1 := if_pos ⟨x,hu,ex⟩
      have h2 : tag (c i) S = 1 := if_pos ⟨y,hs,ey⟩
      rw [cross,h1,h2]
      exact le_add_of_nonneg_left (mul_nonneg (tag_nn _ _) (tag_nn _ _))
    rw [mul_zero]; exact cross_nn _ _ _ _
  rw [zero_mul]; exact cross_nn _ _ _ _

def choose (f : I → Fin m → ℝ) (a c : I → Option (Fin m)) (Z : Bundle m) (i : I) :=
  if blocked (a i) Z then (if blocked (c i) Z then none else c i)
  else if blocked (c i) Z then a i
  else if worth f i (a i) ≤ worth f i (c i) then c i else a i

lemma choose_ok (f : I → Fin m → ℝ) (ha : valid a) (hc : valid c) (hap : apart a c)
    (Z : Bundle m) : valid (choose f a c Z) ∧ avoids (choose f a c Z) Z := by
  have aux (i : I) (e : Fin m) (h : choose f a c Z i = some e) :
      (a i = some e ∨ c i = some e) ∧ e ∉ Z := by
    unfold choose at h
    have aa (hn : ¬blocked (a i) Z) (he : a i = some e) : e ∉ Z := fun hz => hn ⟨e,hz,he⟩
    have cc (hn : ¬blocked (c i) Z) (he : c i = some e) : e ∉ Z := fun hz => hn ⟨e,hz,he⟩
    split_ifs at h <;> first | contradiction | exact ⟨Or.inl h,aa (by assumption) h⟩ | exact ⟨Or.inr h,cc (by assumption) h⟩
  refine ⟨?_,fun i e he h => (aux i e h).2 he⟩
  intro i j e hi hj
  rcases (aux i e hi).1 with h1|h1 <;> rcases (aux j e hj).1 with h2|h2
  · exact ha i j e h1 h2
  · exact (hap i j e h1 h2).elim
  · exact (hap j i e h2 h1).elim
  exact hc i j e h1 h2

end HalfPair
end

noncomputable section
namespace HalfPair
open Finset HalfMenus HalfReserve
open scoped Classical
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] {m : ℕ} {p q g h : Price m}
variable {f : I → Fin m → ℝ} {a c : I → Option (Fin m)} {b d W : ℝ}

def price (f : I → Fin m → ℝ) (a c : I → Option (Fin m)) (i : I) :=
  max (worth f i (a i)) (worth f i (c i))
def low (f : I → Fin m → ℝ) (a c : I → Option (Fin m)) (i : I) :=
  min (worth f i (a i)) (worth f i (c i))
def bill (f : I → Fin m → ℝ) (a c : I → Option (Fin m)) (i : I) (Z : Bundle m) :=
  (worth f i (a i) - low f a c i) * tag (a i) Z + (worth f i (c i) - low f a c i) * tag (c i) Z
def fee (f : I → Fin m → ℝ) (a c : I → Option (Fin m)) (Z : Bundle m) :=
  ∑ i, bill f a c i Z
def cost (f : I → Fin m → ℝ) (a c : I → Option (Fin m)) (S T : Bundle m) :=
  ∑ i, low f a c i * cross (a i) (c i) S T

omit [Fintype I] in
lemma low_nn (hf : ∀ i e, 0 ≤ f i e) (a c : I → Option (Fin m)) (i) :
    0 ≤ low f a c i := by
  have aux (o : Option (Fin m)) : 0 ≤ worth f i o := by
    cases o with
    | none => exact le_rfl
    | some e => exact hf i e
  exact le_min (aux _) (aux _)

lemma cost_nn (hf : ∀ i e, 0 ≤ f i e) (a c : I → Option (Fin m)) (S T) :
    0 ≤ cost f a c S T :=
  sum_nonneg fun i _ => mul_nonneg (low_nn hf a c i) (cross_nn _ _ _ _)

omit [Fintype I] in
lemma bill_sum (i : I) (Z : Bundle m) :
    price f a c i = worth f i (choose f a c Z i) + bill f a c i Z +
      low f a c i * (tag (a i) Z * tag (c i) Z) := by
  have he : price f a c i + low f a c i = worth f i (a i) + worth f i (c i) :=
    max_add_min _ _
  by_cases ha : blocked (a i) Z
  · by_cases hc : blocked (c i) Z
    · simp only [bill,tag,choose,if_pos ha,if_pos hc,show worth f i none = 0 from rfl,mul_one]; linarith
    simp only [bill,tag,choose,if_pos ha,if_neg hc,mul_one,mul_zero]; linarith
  by_cases hc : blocked (c i) Z
  · simp only [bill,tag,choose,if_neg ha,if_pos hc,mul_one,mul_zero]; linarith
  simp only [price,bill,tag,choose,if_neg ha,if_neg hc,mul_zero,add_zero,max_def]
  split <;> rfl

lemma bill_bound (hf : ∀ i e, 0 ≤ f i e) {X : Bundle m} (hx : splitOk a c X)
    (S T : Bundle m) :
    let Z := S ∩ X ∪ T ∩ (univ \ X)
    (∑ i, price f a c i) ≤ score f (choose f a c Z) + fee f a c S + fee f a c T + cost f a c S T := by
  intro Z
  rw [score,fee,fee,cost,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hz : Z ⊆ S ∪ T := union_subset_union inter_subset_left inter_subset_left
  have h1 := mul_le_mul_of_nonneg_left (tag_sub hz (a i))
    (show 0 ≤ worth f i (a i) - low f a c i from sub_nonneg.mpr (min_le_left _ _))
  have h2 := mul_le_mul_of_nonneg_left (tag_sub hz (c i))
    (show 0 ≤ worth f i (c i) - low f a c i from sub_nonneg.mpr (min_le_right _ _))
  have h3 := mul_le_mul_of_nonneg_left (cross_bound hx i S T) (low_nn hf a c i)
  change low f a c i * (tag (a i) Z * tag (c i) Z) ≤ _ at h3
  rw [bill_sum i Z]; simp only [bill]
  linarith only [h1,h2,h3]

lemma identities (f : I → Fin m → ℝ) (a c : I → Option (Fin m)) :
    (∑ i, price f a c i) + (∑ i, low f a c i) = score f a + score f c := by
  simp only [score,← sum_add_distrib]
  exact sum_congr rfl fun i _ => max_add_min _ _

lemma fee_bound (f : I → Fin m → ℝ) (a c : I → Option (Fin m))
    (hp : p ∈ Lottery ℝ (Bundle m)) (hb : 0 ≤ b)
    (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) :
    (∑ S, fee f a c S * p S) ≤ b*((∑ i, price f a c i)-(∑ i, low f a c i)) := by
  simp only [fee,sum_mul,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have h1 := mul_le_mul_of_nonneg_left (tag_cost hp hb hl (a i))
    (show 0 ≤ worth f i (a i) - low f a c i from sub_nonneg.mpr (min_le_left _ _))
  have h2 := mul_le_mul_of_nonneg_left (tag_cost hp hb hl (c i))
    (show 0 ≤ worth f i (c i) - low f a c i from sub_nonneg.mpr (min_le_right _ _))
  have h3 : price f a c i + low f a c i = worth f i (a i) + worth f i (c i) :=
    max_add_min _ _
  simp only [bill,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  linarith only [h1,h2,congrArg (fun x : ℝ => b*x) h3]

lemma cost_bound (hf : ∀ i e, 0 ≤ f i e) (a c : I → Option (Fin m))
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hr : ∀ e, (∑ T, if e ∈ T then q T else 0) ≤ d) :
    (∑ S, ∑ T, cost f a c S T * (p S * q T)) ≤ 2*b*d*(∑ i, low f a c i) := by
  simp only [cost,sum_mul]
  conv_lhs =>
    arg 2; ext S; rw [sum_comm]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have ht := mul_le_mul_of_nonneg_left (cross_cost hp hq hb hd hl hr (a i) (c i)) (low_nn hf a c i)
  simp only [mul_assoc,← mul_sum]
  exact ht.trans_eq (by ring)

end HalfPair
end

noncomputable section
namespace HalfPair
open Finset HalfMenus HalfReserve
open scoped Classical
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] {m : ℕ} {p q g h u v : Price m}
variable {f : I → Fin m → ℝ} {a c : I → Option (Fin m)} {b d W : ℝ}

lemma joint_bound (hf : ∀ i e, 0 ≤ f i e)
    (ha : valid a) (hc : valid c) (hap : apart a c)
    (hw : ∀ t A B, Disjoint A B → valid t → avoids t (A ∪ B) →
      score f t + g A + h B ≤ W)
    {X : Bundle m} (hx : splitOk a c X) (S T : Bundle m) :
    g (S ∩ X) + h (T ∩ (univ \ X)) ≤ W - (∑ i, price f a c i) +
      fee f a c S + fee f a c T + cost f a c S T := by
  obtain ⟨hv,ht⟩ := choose_ok f ha hc hap (S ∩ X ∪ T ∩ (univ \ X))
  have hh : Disjoint (S ∩ X) (T ∩ (univ \ X)) :=
    disjoint_sdiff.mono inter_subset_right inter_subset_right
  have h1 := bill_bound hf hx S T
  dsimp only at h1
  linarith only [h1,hw _ _ _ hh hv ht]

lemma cap_alone (hf : ∀ i e, 0 ≤ f i e)
    (ha : valid a) (hc : valid c) (hap : apart a c)
    (hw : ∀ t A B, Disjoint A B → valid t → avoids t (A ∪ B) →
      score f t + g A + h B ≤ W) (hh0 : h ∅ = 0) (hs : ∀ S, under g (u S) S)
    (S : Bundle m) :
    u S - fee f a c S ≤ W - (∑ i, price f a c i) := by
  obtain ⟨Y,hY⟩ := split_exists ha hc hap
  have hy : ∃ X, splitOk a c X ∧ u S ≤ g (S ∩ X) := by
    rcases win_or g u hs S Y with hl|hl
    · exact ⟨_,hY,hl⟩
    exact ⟨_,split_compl hY,hl⟩
  obtain ⟨X,hx,hh⟩ := hy
  have hfee : fee f a c ∅ = 0 := by simp [fee,bill,tag,blocked]
  have hcost : cost f a c S ∅ = 0 := by simp [cost,cross,tag,blocked]
  have h1 := joint_bound hf ha hc hap hw hx S ∅
  rw [empty_inter,hh0,hfee,hcost] at h1
  linarith only [h1,hh]

omit [Fintype I] in
lemma bad_bound (ha : valid a) (hc : valid c) (hap : apart a c)
    (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T) (hh : Monotone h)
    (hq : q ∈ Lottery ℝ (Bundle m)) (hd : 0 ≤ d)
    (hl : ∀ e, (∑ T, if e ∈ T then q T else 0) ≤ d) (S : Bundle m) :
    (∑ T, if ¬ fit a c g h u v S T then q T else 0) ≤ d := by
  by_cases hb : ∃ T, ¬ fit a c g h u v S T
  · obtain ⟨e,he⟩ := forced ha hc hap hs ht hh S hb
    refine le_trans (sum_le_sum fun T _ => ?_) (hl e)
    split
    · rename_i hx
      rw [if_pos (he T hx)]
    split; exact hq.1 _; exact le_rfl
  push Not at hb
  simpa [hb] using hd

lemma priced (hf : ∀ i e, 0 ≤ f i e)
    (ha : valid a) (hc : valid c) (hap : apart a c)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 1/2)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg : Monotone g) (hh : Monotone h) (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S, under g (u S) S) (ht : ∀ S, under h (v S) S)
    (hw : ∀ t A B, Disjoint A B → valid t → avoids t (A ∪ B) →
      score f t + g A + h B ≤ W) :
    6/7 * ((score f a + score f c)/2 + (∑ S, u S*p S) + (∑ S, v S*q S)) ≤ W := by
  let M := ∑ i, price f a c i
  let L := ∑ i, low f a c i
  have hw' : ∀ t A B, Disjoint A B → valid t → avoids t (A ∪ B) →
      score f t + h A + g B ≤ W := by
    intro t A B hd hv ho
    rw [union_comm] at ho
    linarith only [hw t B A hd.symm hv ho]
  have h0 : 0 ≤ W-M := by
    obtain ⟨X,hX⟩ := split_exists ha hc hap
    have h1 := joint_bound hf ha hc hap hw hX ∅ ∅
    simpa [fee,bill,tag,blocked,cost,cross,hg0,hh0,M] using h1
  have hc' (T) : (∑ S, if ¬ fit a c g h u v S T then p S else 0) ≤ b := by
    have he (S) : fit a c g h u v S T ↔ fit a c h g v u T S := ⟨fit_flip,fit_flip⟩
    simp_rw [he]
    exact bad_bound ha hc hap ht hs hg hp hb hp' T
  have h1 := product hp hq hbd (bad_bound ha hc hap hs ht hh hq hd hq') hc' h0
    (u:=fun S => u S - fee f a c S) (v:=fun T => v T - fee f a c T)
    (cap_alone hf ha hc hap hw hh0 hs) (cap_alone hf ha hc hap hw' hg0 ht)
    (cost f a c) (cost_nn hf a c) (by
      rintro S T ⟨X,hX,hS,hT⟩
      unfold M
      linarith only [joint_bound hf ha hc hap hw hX S T,hS,hT])
  simp only [sub_mul,sum_sub_distrib] at h1
  have hl : 0 ≤ L := sum_nonneg fun i _ => low_nn hf _ _ i
  have hm : 0 ≤ M-L := sub_nonneg.mpr (sum_le_sum fun i _ => min_le_max)
  have h2 : 2*b*d ≤ 1/8 := by
    nlinarith only [sq_nonneg (b-d),mul_self_le_mul_self (add_nonneg hb hd) hbd]
  have h3 := identities f a c
  have h4 := cost_bound hf a c hp hq hb hd hp' hq'
  have h5 := fee_bound f a c hp hb hp'
  have h6 := fee_bound f a c hq hd hq'
  have h7 := mul_le_mul_of_nonneg_right h2 hl
  have h8 := mul_le_mul_of_nonneg_right hbd hm
  unfold M L at *
  linarith only [h1,h3,h4,h5,h6,h7,h8,hm]

end HalfPair
end

open Finset HalfMenus HalfReserve

theorem half_bundle_price_balanced_pair
    {I : Type} [Fintype I] {m : ℕ}
    (b d W : ℝ) (f x : I → Fin m → ℝ) (p q g h u v : Finset (Fin m) → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 1/2)
    (hf : ∀ i e, 0 ≤ f i e) (hx : ∀ i e, 0 ≤ x i e)
    (hr : ∀ i, (∑ e, x i e) ≤ 1)
    (hc : ∀ e, (∑ i, x i e) ≤ 1/2)
    (hp : p ∈ Lottery ℝ (Finset (Fin m))) (hq : q ∈ Lottery ℝ (Finset (Fin m)))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg : Monotone g) (hh : Monotone h) (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S A B, S ⊆ A ∪ B → u S ≤ g A ∨ u S ≤ g B)
    (ht : ∀ S A B, S ⊆ A ∪ B → v S ≤ h A ∨ v S ≤ h B)
    (hw : ∀ a A B, Disjoint A B → valid a → avoids a (A ∪ B) →
      score f a + g A + h B ≤ W) :
    6/7 * (revenue f x + (∑ S, u S * p S) + (∑ S, v S * q S)) ≤ W := by
  have hzero : valid (fun _ : I => (none : Option (Fin m))) := by simp [valid]
  obtain ⟨a,c,ha,hc',hap,he⟩ := paired f x (b:=1/2) (t:=1) (u:=0) hx hr
    (fun e => by linarith only [hc e]) hzero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := HalfPair.priced hf ha hc' hap hb hd hbd hp hq hp' hq' hg hh hg0 hh0
    (u:=u) (v:=v) hs ht hw
  linarith only [he,h]
