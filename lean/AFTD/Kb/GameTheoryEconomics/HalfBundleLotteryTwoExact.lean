import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleConfig
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.Tcs.V

/-!
# half_bundle_lottery_two_exact

Topic: fair_division   Node: bb9ae6fe77d8

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1 and Appendix A, and arXiv:2502.05141, Lemma 2. Here conditional on each prescribed request. The cell covers for three agents are from experiments 73034–73036 and the price inequalities from 73037.

For two agents with nonnegative monotone subadditive valuations and prescribed bundle distributions, if each good has total request probability at most one across both agents, there is a lottery with the given marginal requests and pairwise disjoint suballocations achieving at least half the requested value with probability one. Overlap among one agent’s requests is allowed.
-/

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
abbrev Bundle (m : ℕ) := Finset (Fin m)
abbrev Price (m : ℕ) := Bundle m → ℝ

variable {m : ℕ}
def under (f : Price m) (x : ℝ) (S : Bundle m) :=
  ∀ A B : Bundle m, S ⊆ A ∪ B → x ≤ f A ∨ x ≤ f B


end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000

variable {n m : ℕ}
abbrev State (n m : ℕ) := HalfBundleConfig n m × (Fin n → Bool)
abbrev Coord (n m : ℕ) := Fin n × Bundle m × Bool
abbrev vec (n m : ℕ) := Coord n m → ℝ

def good (v : Fin n → Price m) (s : State n m) :=
  ∀ i, s.2 i = true → v i (s.1.val.1 i) ≤ 2*v i (s.1.val.2 i)
def atom (i : Fin n) (S : Bundle m) (b : Bool) : vec n m :=
  Pi.single (i,S,b) 1
def point (s : State n m) : vec n m :=
  ∑ i, atom i (s.1.val.1 i) (s.2 i)
def target (p : Fin n → Price m) (c : ℝ) : vec n m :=
  ∑ i, ∑ S, p i S • ((1-c) • atom i S false + c • atom i S true)
def price (p : Fin n → Price m) (c : ℝ) (w : Fin n → Bundle m → Bool → ℝ) :=
  ∑ i, ∑ S, p i S * ((1-c) * w i S false + c * w i S true)

lemma point_apply (s : State n m) (i : Fin n) (S : Bundle m) (b : Bool) :
    point s (i,S,b) = if s.1.val.1 i = S ∧ s.2 i = b then 1 else 0 := by
  unfold point
  rw [Finset.sum_apply,sum_eq_single i]
  · simp [atom,Pi.single_apply,eq_comm]
  · intro j _ h
    simp [atom,Pi.single_apply,h,h.symm]
  simp

lemma target_apply (p : Fin n → Price m) (c : ℝ) (i : Fin n) (S : Bundle m) (b : Bool) :
    target p c (i,S,b) = if b then p i S * c else p i S * (1-c) := by
  unfold target
  rw [Finset.sum_apply,sum_eq_single i]
  · rw [Finset.sum_apply,sum_eq_single S]
    · cases b <;> simp [atom,Pi.single_apply]
    · intro T _ h
      simp [atom,Pi.single_apply,h,h.symm]
    simp
  · intro j _ h
    simp [Finset.sum_apply,atom,Pi.single_apply,h,h.symm]
  simp

lemma lottery_of_price (v p : Fin n → Price m) (c : ℝ)
    (H : ∀ w : Fin n → Bundle m → Bool → ℝ, ∃ s : State n m,
      good v s ∧ price p c w ≤ ∑ i, w i (s.1.val.1 i) (s.2 i)) :
    half_bundle_lottery v p c := by
  classical
  let K : Set (vec n m) := point '' {s | good v s}
  have ht : target p c ∈ convexHull ℝ K := by
    by_contra hn
    have hK : K.Finite := (Set.toFinite _).image _
    obtain ⟨f,t,hf,hlt⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ K) (hK.isClosed_convexHull ℝ) hn
    obtain ⟨s,hs,h⟩ := H (fun i S b => f (atom i S b))
    have h1 := hf (point s) (subset_convexHull ℝ K ⟨s,hs,rfl⟩)
    have h2 : f (target p c) ≤ f (point s) := by
      simpa only [target,point,map_sum,map_smul,map_add,smul_eq_mul,price] using h
    exact (h2.trans_lt h1).not_ge hlt.le
  obtain ⟨ι,fi,q,z,hq,hm,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp ht
  change ∀ i, ∃ s : State n m, good v s ∧ point s = z i at hz
  choose s hs hs' using hz
  refine ⟨ι,fi,q,fun a => (s a).1.val.1,fun a => (s a).1.val.2,⟨hq,hm⟩,
    fun a => (s a).1.property.1,fun a => (s a).1.property.2,?_⟩
  intro i S
  have HH (b : Bool) :
      (∑ a, if (s a).1.val.1 i = S ∧ (s a).2 i = b then q a else 0) =
      if b then p i S * c else p i S * (1-c) := by
    have h := congrFun he (i,S,b)
    simpa only [Finset.sum_apply,Pi.smul_apply,← hs',point_apply,target_apply,
      smul_eq_mul,mul_ite,mul_one,mul_zero] using h
  constructor
  · calc
      _ = (∑ a, if (s a).1.val.1 i = S ∧ (s a).2 i = false then q a else 0) +
          ∑ a, if (s a).1.val.1 i = S ∧ (s a).2 i = true then q a else 0 := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun a _ => by cases e : (s a).2 i <;> simp [e]
      _ = _ := by rw [HH,HH]; simp; ring
  rw [mul_comm,show p i S*c = _ from (HH true).symm]
  apply sum_le_sum
  intro a _
  by_cases h : (s a).1.val.1 i = S ∧ (s a).2 i = true
  · simp [h.1,h.2,show v i S ≤ 2*v i ((s a).1.val.2 i) by rw [← h.1]; exact hs a i h.2]
  rw [if_neg h]
  split
  · exact hq _
  exact le_rfl
end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
variable {m : ℕ}

def val (v : Price m) (w : Bundle m → Bool → ℝ) (X S : Bundle m) :=
  if v S ≤ 2*v (S ∩ X) then max (w S false) (w S true) else w S false

def reward (v : Price m) (w : Bundle m → Bool → ℝ) (X : Bundle m) :=
  univ.sup' univ_nonempty (val v w X)

def gain (v : Price m) (w : Bundle m → Bool → ℝ) (X : Bundle m) :=
  reward v w X - reward v w ∅

lemma at_most (v : Price m) (w : Bundle m → Bool → ℝ) (X S : Bundle m) :
    val v w X S ≤ reward v w X :=
  le_sup' (val v w X) (mem_univ S)

lemma base (v : Price m) (w : Bundle m → Bool → ℝ) (S : Bundle m) :
    w S false ≤ reward v w ∅ := by
  refine le_trans ?_ (at_most v w ∅ S)
  unfold val
  split
  · exact le_max_left _ _
  exact le_rfl

lemma paid (v : Price m) (w : Bundle m → Bool → ℝ) (X S : Bundle m)
    (h : v S ≤ 2*v (S ∩ X)) : w S true ≤ reward v w X := by
  refine le_trans ?_ (at_most v w X S)
  rw [val,if_pos h]
  exact le_max_right _ _

lemma attain (v : Price m) (w : Bundle m → Bool → ℝ) (X : Bundle m) :
    ∃ S b, (b = true → v S ≤ 2*v (S ∩ X)) ∧ w S b = reward v w X := by
  obtain ⟨S,_,hs⟩ := exists_mem_eq_sup' univ_nonempty (val v w X)
  unfold reward
  rw [hs,val]
  split
  · rename_i h
    rcases le_total (w S false) (w S true) with he|he
    · exact ⟨S,true,fun _ => h,(max_eq_right he).symm⟩
    exact ⟨S,false,by simp,(max_eq_left he).symm⟩
  exact ⟨S,false,by simp,rfl⟩

lemma gain_nn {v : Price m} (hv : is_monotone_valuation v)
    (w : Bundle m → Bool → ℝ) (X : Bundle m) : 0 ≤ gain v w X := by
  apply sub_nonneg.mpr
  obtain ⟨S,b,hb,h⟩ := attain v w ∅
  rw [← h]
  cases b
  · refine le_trans ?_ (at_most v w X S)
    unfold val
    split
    · exact le_max_left _ _
    exact le_rfl
  exact paid v w X S ((hb rfl).trans (by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact hv.2 _ _ (by simp)))

def uplift (v p : Price m) (w : Bundle m → Bool → ℝ) (S : Bundle m) :=
  if 0 < p S then max (w S true - reward v w ∅) 0 else 0

lemma uplift_zero {v : Price m} (hv : is_monotone_valuation v)
    (p : Price m) (w : Bundle m → Bool → ℝ) : uplift v p w ∅ = 0 := by
  have h := paid v w ∅ ∅ (by simp; linarith [hv.1])
  simp [uplift,max_eq_right (sub_nonpos.mpr h)]

lemma uplift_cover {v : Price m} (hv : is_monotone_valuation v)
    (hsub : ∀ A B, v (A ∪ B) ≤ v A + v B)
    (p : Price m) (w : Bundle m → Bool → ℝ) (S : Bundle m) :
    under (gain v w) (uplift v p w S) S := by
  intro A B hab
  have h (X) (hx : v S ≤ 2*v (S ∩ X)) : uplift v p w S ≤ gain v w X := by
    have ht := gain_nn hv w X
    unfold uplift
    split
    · exact max_le (sub_le_sub (paid v w X S hx) (le_refl (reward v w ∅))) ht
    exact ht
  have he : S ∩ A ∪ S ∩ B = S := by rw [← inter_union_distrib_left]; exact inter_eq_left.mpr hab
  have h' := hsub (S ∩ A) (S ∩ B)
  rw [he] at h'
  rcases le_total (v (S ∩ A)) (v (S ∩ B)) with hle|hle
  · exact Or.inr (h B (by linarith))
  exact Or.inl (h A (by linarith))

lemma weighted {v p : Price m} (hp : p ∈ Lottery ℝ (Bundle m))
    (w : Bundle m → Bool → ℝ) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (∑ S, p S * ((1-c)*w S false + c*w S true)) ≤
      reward v w ∅ + c * ∑ S, uplift v p w S * p S := by
  have hb : reward v w ∅ = ∑ S, p S * reward v w ∅ :=
    by rw [← sum_mul,hp.2,one_mul]
  conv_rhs => lhs; rw [hb]
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  rcases (hp.1 S).eq_or_lt with hs|hs
  · simp [← hs]
  have h1 := mul_le_mul_of_nonneg_left (base v w S) (sub_nonneg.mpr hc')
  have h2 : w S true - reward v w ∅ ≤ uplift v p w S := by
    rw [uplift,if_pos hs]
    exact le_max_left _ _
  have h3 : (1-c)*w S false + c*w S true ≤ reward v w ∅ + c*uplift v p w S :=
    by linarith [mul_le_mul_of_nonneg_left h2 hc]
  linarith [mul_le_mul_of_nonneg_left h3 hs.le]
end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000

variable {n m : ℕ}
lemma access (v p : Fin n → Price m)
    (hv : ∀ i, is_monotone_valuation (v i))
    (hp : ∀ i, p i ∈ Lottery ℝ (Bundle m))
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h : ∀ w : Fin n → Bundle m → Bool → ℝ, ∃ X : Fin n → Bundle m,
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      c * (∑ i, ∑ S, uplift (v i) (p i) (w i) S * p i S) ≤
        ∑ i, gain (v i) (w i) (X i)) :
    half_bundle_lottery v p c := by
  refine lottery_of_price v p c ?_
  intro w
  obtain ⟨X,hX,hg⟩ := h w
  choose S b hb he using (fun i => attain (v i) (w i) (X i))
  let a : HalfBundleConfig n m :=
    ⟨(S,fun i => S i ∩ X i),fun _ => inter_subset_left,
      fun i j hij => (hX i j hij).mono inter_subset_right inter_subset_right⟩
  refine ⟨(a,b),hb,?_⟩
  change price p c w ≤ ∑ i, w i (S i) (b i)
  simp only [he]
  have aux := sum_le_sum (s:=univ) (fun i _ =>
    weighted (v:=v i) (hp i) (w i) hc hc')
  rw [sum_add_distrib,← mul_sum] at aux
  simp only [gain,sum_sub_distrib] at hg
  unfold price
  linarith


end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000

variable {m : ℕ} {f g : Price m} {a b W : ℝ}

lemma splits {R : Bundle m} (h : under f a R) (X : Bundle m) :
    a ≤ f X ∨ a ≤ f (univ \ X) := by
  apply h
  intro e _
  simp

lemma pivot (f : Price m) (a : ℝ) (h0 : f ∅ < a) (ht : a ≤ f univ) :
    ∃ (e : Fin m) (X : Bundle m), f X < a ∧ a ≤ f (insert e X) := by
  have aux (S : Bundle m) : a ≤ f S →
      ∃ (e : Fin m) (X : Bundle m), f X < a ∧ a ≤ f (insert e X) := by
    induction S using Finset.induction_on with
    | empty => exact fun h => (h0.not_ge h).elim
    | @insert e X _ ih =>
      intro h
      rcases lt_or_ge (f X) a with hl|hl
      · exact ⟨e,X,hl,h⟩
      exact ih hl
  exact aux univ ht

lemma shared_good {R T : Bundle m} (hf : under f a R) (hg : under g b T)
    (h : ∀ X Y, Disjoint X Y → f X + g Y ≤ W) (hx : W < a+b)
    (h0 : f ∅ = 0) :
    ∃ e : Fin m, ∀ S : Bundle m, e ∉ S →
      (∀ x, under f x S → x ≤ W-b) ∧ (∀ y, under g y S → y ≤ W-a) := by
  have hb := (hg univ univ (by simp)).elim id id
  have ha := (hf univ univ (by simp)).elim id id
  obtain ⟨e,X,hx1,hx2⟩ := pivot f a (by linarith [h ∅ univ (by simp)]) ha
  let Y : Bundle m := univ \ insert e X
  have hf' : a ≤ f (univ \ X) := (splits hf X).resolve_left hx1.not_ge
  have hg' : b ≤ g (univ \ X) := (splits hg X).resolve_left
    (by intro ht; linarith [h (univ \ X) X sdiff_disjoint])
  have hg'' : b ≤ g (insert e X) := (splits hg _).resolve_right
    (by intro ht; linarith [h (insert e X) (univ \ insert e X) disjoint_sdiff])
  refine ⟨e,fun S hs => ?_⟩
  have hc : S ⊆ X ∪ Y := by
    intro w hw
    have hwe : w ≠ e := by rintro rfl; contradiction
    simp [Y,hwe]; tauto
  constructor
  · intro x hu
    rcases hu X Y hc with he|he
    · linarith [h X (univ \ X) disjoint_sdiff]
    · linarith [h Y (insert e X) sdiff_disjoint]
  · intro y hu
    rcases hu X Y hc with he|he
    · linarith [h (univ \ X) X sdiff_disjoint]
    · linarith [h (insert e X) Y disjoint_sdiff]

lemma band (p u : Price m) (hp : p ∈ Lottery ℝ (Bundle m)) (e : Fin m)
    (a d : ℝ) (hu : ∀ S, u S ≤ a+d) (hs : ∀ S, e ∉ S → u S ≤ a) :
    (∑ S, u S*p S) ≤ a + d * ∑ S, if e ∈ S then p S else 0 := by
  have h : a = ∑ S, a*p S := by rw [← mul_sum,hp.2,mul_one]
  conv_rhs => lhs; rw [h]
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro S _
  split
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hu S) (hp.1 S)
  · rename_i h
    rw [mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (hs S h) (hp.1 S)

lemma two_price (p q u v : Price m)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hu : ∀ S, under f (u S) S) (hv : ∀ S, under g (v S) S) (hf : f ∅ = 0)
    (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) + (∑ S, if e ∈ S then q S else 0) ≤ 1) :
    ∃ X Y, Disjoint X Y ∧ (∑ S, u S*p S) + (∑ S, v S*q S) ≤ f X + g Y := by
  let D : Finset (Bundle m × Bundle m) := univ.filter fun t => Disjoint t.1 t.2
  have hd : D.Nonempty := ⟨(∅,∅),by simp [D]⟩
  obtain ⟨⟨X,Y⟩,hm,hmax⟩ := exists_max_image D (fun t => f t.1 + g t.2) hd
  let W := f X + g Y
  have hw : ∀ U V, Disjoint U V → f U+g V ≤ W := fun U V h => hmax (U,V) (by simp [D,h])
  refine ⟨X,Y,(mem_filter.mp hm).2,?_⟩
  obtain ⟨A,_,ha⟩ := exists_max_image univ u univ_nonempty
  obtain ⟨B,_,hb⟩ := exists_max_image univ v univ_nonempty
  rcases le_or_gt (u A + v B) W with he|he
  · have h1 := sum_le_sum (s:=univ) fun S h => mul_le_mul_of_nonneg_right (ha S h) (hp.1 S)
    have h2 := sum_le_sum (s:=univ) fun S h => mul_le_mul_of_nonneg_right (hb S h) (hq.1 S)
    rw [← mul_sum,hp.2,mul_one] at h1
    rw [← mul_sum,hq.2,mul_one] at h2
    exact (add_le_add h1 h2).trans he
  obtain ⟨e,h⟩ := shared_good (hu A) (hv B) hw he hf
  let d := u A + v B - W
  have h1 := band p u hp e (W-v B) d (fun S => by unfold d; linarith [ha S (mem_univ _)])
    (fun S ht => (h S ht).1 _ (hu S))
  have h2 := band q v hq e (W-u A) d (fun S => by unfold d; linarith [hb S (mem_univ _)])
    (fun S ht => (h S ht).2 _ (hv S))
  have h3 := mul_le_mul_of_nonneg_left (hl e) (show 0 ≤ d from sub_nonneg.mpr he.le)
  change _ ≤ W
  linarith [show d = u A + v B - W from rfl]
end HalfMenus
end

set_option maxHeartbeats 2000000
open HalfMenus

theorem half_bundle_lottery_two_exact
    {m : ℕ} (v p : Fin 2 → Finset (Fin m) → ℝ)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hs : ∀ e, (∑ i, ∑ S : Finset (Fin m), if e ∈ S then p i S else 0) ≤ 1) :
    half_bundle_lottery v p 1 := by
  refine HalfMenus.access v p (fun i => (hv i).1) hp 1 zero_le_one le_rfl ?_
  intro w
  obtain ⟨X,Y,hxy,h⟩ := two_price (p 0) (p 1) _ _ (hp 0) (hp 1)
    (uplift_cover (hv 0).1 (hv 0).2 (p 0) (w 0))
    (uplift_cover (hv 1).1 (hv 1).2 (p 1) (w 1))
    (by simp [gain]) (by simpa only [Fin.sum_univ_two] using hs)
  refine ⟨![X,Y],?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact hxy | exact hxy.symm | exact (hij rfl).elim
  rw [one_mul,Fin.sum_univ_two,Fin.sum_univ_two]
  exact h
