import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneExceptionSharp
import AFTD.Kb.GameTheoryEconomics.UniversalHalfBundleRateIffAllocationPrices
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceSparseProfile
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# half_bundle_lottery_four_goods

Topic: fair_division   Node: 4d09ffa74986

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1, and arXiv:2502.05141, Theorem 1. Motivated by the four-good vertex search in experiments 73503, 73504, 73506, 73512 and 73556.

For any positive number of agents with nonnegative entitlements summing to one on four goods, suppose that valuations are nonnegative, monotone and subadditive, and each prescribed request distribution includes any given item with probability at most the agent’s entitlement. Then a lottery preserves all the request distributions, assigns disjoint subsets of the requests and attains at least half of each request’s value with conditional probability at least 6/7 on every positive-mass request.
-/

noncomputable section
namespace HalfFour
open HalfMenus Finset
set_option maxHeartbeats 2000000
abbrev G := Fin 4
abbrev B := Bundle 4
abbrev P := Price 4

def robust (f u : P) (S : B) : Prop :=
  2 ≤ S.card → 3 ≤ S.card ∧ ∀ e : G, u S ≤ f (S.erase e)

lemma shrink (f u p : P) (b : ℝ) (hf : Monotone f) (hf0 : f ∅ = 0)
    (hu : ∀ S, under f (u S) S) (hn : ∀ S, 0 ≤ u S)
    (hp : p ∈ Lottery ℝ B) (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) :
    ∃ q v : P, q ∈ Lottery ℝ B ∧ (∀ e, (∑ S, if e ∈ S then q S else 0) ≤ b) ∧
      (∀ S, 0 ≤ v S) ∧ (∀ S, under f (v S) S) ∧ (∀ e, v {e} = f {e}) ∧
      (∀ S, 0 < q S → robust f v S) ∧ (∑ S, u S*p S) ≤ ∑ S, v S*q S := by
  classical
  let v : P := fun S => if S.card = 1 then f S else u S
  have hav (S : B) : u S ≤ f S := (hu S S S (by simp)).elim id id
  have hv (S) : u S ≤ v S := by unfold v; split; exact hav S; exact le_rfl
  have he (e : G) : v {e} = f {e} := by simp [v]
  have hc (S : B) : ∃ T, T ⊆ S ∧ u S ≤ v T ∧ robust f v T := by
    by_cases ha : ∃ e ∈ S, u S ≤ f {e}
    · obtain ⟨e,hem,hle⟩ := ha
      exact ⟨{e},singleton_subset_iff.mpr hem,hle.trans (he e).ge,by simp [robust]⟩
    refine ⟨S,Subset.rfl,hv S,?_⟩
    intro hcard
    have hw (e : G) : u S ≤ f (S.erase e) := by
      by_cases h : e ∈ S
      · exact (hu S {e} (S.erase e) (by simp [singleton_union,h])).resolve_left
          (fun h' => ha ⟨e,h,h'⟩)
      rw [erase_eq_of_notMem h]
      exact hav _
    refine ⟨?_,fun e => by simpa [v,show S.card ≠ 1 by omega] using hw e⟩
    by_contra! h
    obtain ⟨e,d,_,heq⟩ := card_eq_two.mp (show S.card = 2 by omega)
    rcases hu S {e} {d} (by simp [heq]) with h'|h'
    · exact ha ⟨e,by simp [heq],h'⟩
    exact ha ⟨d,by simp [heq],h'⟩
  choose a ha hval hrob using hc
  let q : P := fun T => ∑ S, if a S = T then p S else 0
  have push (g : P) : ∑ T, g T*q T = ∑ S, g (a S)*p S := by
    unfold q
    simp_rw [mul_sum]
    rw [sum_comm]
    simp [mul_ite]
  refine ⟨q,v,⟨fun T => sum_nonneg fun S _ => ?_,?_⟩,?_,fun S => (hn S).trans (hv S),?_,he,?_,?_⟩
  · split
    · exact hp.1 _
    exact le_rfl
  · simpa [hp.2] using push (fun _ => 1)
  · intro e
    have h := push (fun T => if e ∈ T then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at h
    rw [h]
    refine le_trans (sum_le_sum fun S _ => ?_) (hl e)
    by_cases h : e ∈ a S
    · simp [h,ha S h]
    rw [if_neg h]
    split
    · exact hp.1 _
    exact le_rfl
  · intro S X Y h
    unfold v
    split
    · next hS =>
        obtain ⟨e,rfl⟩ := card_eq_one.mp hS
        rcases mem_union.mp (singleton_subset_iff.mp h) with h|h
        · exact Or.inl (hf (singleton_subset_iff.mpr h))
        exact Or.inr (hf (singleton_subset_iff.mpr h))
    exact hu S X Y h
  · intro S h
    by_contra h'
    exact h.ne' (sum_eq_zero fun T _ => if_neg (show a T ≠ S by
      intro he'; subst S; exact h' (hrob _)))
  rw [push]
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hval S) (hp.1 S)
end HalfFour
end

noncomputable section
namespace HalfFour
open HalfMenus Finset
set_option maxHeartbeats 2000000
variable {n : ℕ}

structure Profile (n : ℕ) where
  b : Fin n → ℝ
  f : Fin n → P
  p : Fin n → P
  u : Fin n → P
  j : Fin n
  hb : ∀ i, 0 ≤ b i
  sum : (∑ i, b i) = 1
  hf : ∀ i, Monotone (f i)
  hf0 : ∀ i, f i ∅ = 0
  hp : ∀ i, p i ∈ Lottery ℝ B
  hl : ∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i
  hn : ∀ i S, 0 ≤ u i S
  hu : ∀ i S, under (f i) (u i S) S
  hs : ∀ i e, u i {e} = f i {e}
  hr : ∀ i S, 0 < p i S → robust (f i) (u i) S
  tight : ∀ i, i ≠ j → 0 < b i → p i ∅ = 0 ∧
    ∀ S : B, 2 ≤ S.card → 0 < p i S → b i ≤ ∑ T : B, if 2 ≤ T.card then p i T else 0

namespace Profile
variable (D : Profile n)
def single (i : Fin n) := ∑ S : B, if S.card = 1 then D.p i S else 0
def large (i : Fin n) := ∑ S : B, if 2 ≤ S.card then D.p i S else 0
def soft (i : Fin n) := ∑ S : B, if S.card = 1 then D.u i S * D.p i S else 0
def bulk (i : Fin n) := ∑ S : B, if 2 ≤ S.card then D.u i S * D.p i S else 0
def due (i : Fin n) := ∑ S, D.u i S * D.p i S

lemma nn (i : Fin n) (S) : 0 ≤ D.f i S := (D.hf0 i).ge.trans (D.hf i (empty_subset _))

lemma u0 (i : Fin n) : D.u i ∅ = 0 := by
  have h := D.hu i ∅ ∅ ∅ (by simp)
  rw [D.hf0] at h
  exact le_antisymm (h.elim id id) (D.hn _ _)

lemma split (i : Fin n) : D.due i = D.soft i + D.bulk i := by
  unfold due soft bulk
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h,D.u0]
  have := card_pos.mpr h
  split_ifs <;> first | omega | simp

lemma count (i : Fin n) :
    D.single i + D.large i + D.p i ∅ = 1 ∧ D.single i + 3*D.large i ≤ 4*D.b i := by
  unfold single large
  constructor
  · rw [← (D.hp i).2,← sum_add_distrib,show D.p i ∅ =
      ∑ S : B, if S = ∅ then D.p i S else 0 by simp,← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    have hp := card_pos.mpr h
    rw [if_neg (nonempty_iff_ne_empty.mp h)]
    split_ifs <;> first | omega | simp
  calc
    _ ≤ ∑ S : B, ∑ e : G, if e ∈ S then D.p i S else 0 := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_le_sum fun S _ => ?_
      rw [← sum_filter]
      simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      rcases (D.hp i).1 S |>.eq_or_lt with h|h
      · simp [← h]
      by_cases hc : 2 ≤ S.card
      · rw [if_pos hc,if_neg (show S.card ≠ 1 by omega),zero_add]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (D.hr i S h hc).1) h.le
      rw [if_neg hc]
      split
      · next h' => simp [h']
      simp [mul_nonneg (Nat.cast_nonneg S.card) h.le]
    _ ≤ ∑ _e : G, D.b i := by rw [sum_comm]; exact sum_le_sum fun e _ => D.hl i e
    _ = _ := by simp [G]
lemma sn (i) : 0 ≤ D.single i := sum_nonneg fun S _ => by
  split; exact (D.hp i).1 _; exact le_rfl

lemma zn (i) : 0 ≤ D.large i := sum_nonneg fun S _ => by
  split; exact (D.hp i).1 _; exact le_rfl

lemma full (i) (hi : i ≠ D.j) (hb : 0 < D.b i) :
    D.single i + D.large i = 1 ∧ 1/4 ≤ D.b i := by
  have h := (D.count i).1
  rw [(D.tight i hi hb).1,add_zero] at h
  exact ⟨h,by linarith only [h,(D.count i).2,D.zn i]⟩

lemma heavy (i) (hi : i ≠ D.j) (h : 0 < D.large i) :
    1/2 ≤ D.b i ∧ 1/2 ≤ D.large i ∧ 1 + 2*D.large i ≤ 4*D.b i := by
  have hb : 0 < D.b i := by linarith only [(D.count i).2,D.sn i,h]
  have h' := (D.full i hi hb).1
  have ht : D.b i ≤ D.large i := by
    by_contra! hl
    have he : D.large i = 0 := by
      refine sum_eq_zero fun S _ => ?_
      split
      · next hc =>
          exact le_antisymm (le_of_not_gt fun hh =>
            hl.not_ge ((D.tight i hi hb).2 S hc hh)) ((D.hp i).1 S)
      exact rfl
    exact h.ne' he
  constructor
  · linarith only [h',ht,(D.count i).2]
  constructor <;> linarith only [h',ht,(D.count i).2]

lemma zero (i) (hb : D.b i = 0) : D.due i = 0 := by
  refine sum_eq_zero fun S _ => ?_
  rcases S.eq_empty_or_nonempty with h|⟨e,he⟩
  · simp [h,D.u0]
  have ht := single_le_sum (s:=univ) (f:=fun T => if e ∈ T then D.p i T else 0)
    (fun T _ => by split; exact (D.hp i).1 _; exact le_rfl) (mem_univ S)
  have h' := ht.trans (D.hl i e)
  rw [if_pos he,hb] at h'
  rw [le_antisymm h' ((D.hp i).1 S),mul_zero]

lemma ordinary (i) (h : D.large i ≤ 0) : D.due i = D.soft i := by
  rw [D.split,add_eq_left]
  refine sum_eq_zero fun S _ => ?_
  split
  · next hs =>
      have hh := single_le_sum (s:=univ) (f:=fun T : B => if 2 ≤ T.card then D.p i T else 0)
        (fun T _ => by split; exact (D.hp i).1 _; exact le_rfl) (mem_univ S)
      have hh' := hh.trans h
      rw [if_pos hs] at hh'
      rw [le_antisymm hh' ((D.hp i).1 S),mul_zero]
  exact rfl
end Profile
end HalfFour
end

noncomputable section
namespace HalfFour.Profile
open Finset HalfMenus HalfReserve
set_option maxHeartbeats 2100000
variable {n : ℕ} (D : Profile n) {W : ℝ}

def cap (W : ℝ) := ∀ X : Fin n → B,
  (∀ i j, i ≠ j → Disjoint (X i) (X j)) → (∑ i, D.f i (X i)) ≤ W

lemma capped (h : D.cap W) (i k) (hne : i ≠ k) (U V : B) (hd : Disjoint U V) :
    D.f i U + D.f k V ≤ W := by
  let X := fun j : Fin n => if j = i then U else if j = k then V else ∅
  have hx : ∀ a b, a ≠ b → Disjoint (X a) (X b) := by
    intro a b h
    unfold X
    split_ifs <;> first | exact hd | exact hd.symm | exact disjoint_empty_left |
      exact disjoint_empty_right | solve_by_elim | grind
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun j => D.f j (X j))
    (subset_univ ({i,k} : Finset (Fin n))) (fun j _ _ => D.nn j _)
  rw [sum_pair hne] at hh
  simpa [X,hne.symm] using hh.trans (h X hx)

lemma singles (i) : (∑ e : G, D.p i {e}) = D.single i ∧
    (∑ e : G, D.p i {e}*D.f i {e}) = D.soft i := by
  have h (v : P) : (∑ e : G, v {e}) = ∑ S : B, if S.card = 1 then v S else 0 := by
    rw [← sum_filter]
    refine sum_bij (fun e _ => {e}) (fun e _ => by simp) ?_ ?_ (fun _ _ => rfl)
    · exact fun _ _ _ _ he => singleton_injective he
    intro S hS
    obtain ⟨e,rfl⟩ := card_eq_one.mp (mem_filter.mp hS).2
    exact ⟨e,mem_univ _,rfl⟩
  refine ⟨h _,?_⟩
  simpa only [soft,D.hs,mul_comm] using h (fun S => D.u i S * D.p i S)

lemma baseline (hw : D.cap W) (i) (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h : c = 6/7 ∨ 1/2 ≤ D.b i) :
    c * ((∑ k : {k // k ≠ i}, D.soft k.val) + D.due i) ≤ W := by
  classical
  let x := fun (k : {k // k ≠ i}) (e : G) => D.p k.val {e}
  let f := fun (k : {k // k ≠ i}) (e : G) => D.f k.val {e}
  have hr (k) : ∑ e, x k e ≤ 1 := by
    unfold x
    rw [(D.singles k.val).1]
    linarith only [(D.count k.val).1,D.zn k.val,(D.hp k.val).1 ∅]
  have hx (k e) : 0 ≤ x k e := (D.hp _).1 _
  have hl (e : G) : ∑ k, x k e ≤ 1 - D.b i := by
    refine le_trans (b:=∑ k : {k // k ≠ i}, D.b k.val) (sum_le_sum ?_) ?_
    · intro k _
      refine le_trans ?_ (D.hl k.val e)
      have hh := single_le_sum (s:=univ)
        (f:=fun T => if e ∈ T then D.p k.val T else 0)
        (fun T _ => by split; exact (D.hp _).1 _; exact le_rfl) (mem_univ {e})
      simpa using hh
    have he := Fintype.sum_eq_add_sum_subtype_ne D.b i
    linarith only [he,D.sum]
  have bound : ceiling f (D.f i) W := by
    intro a ha T hT
    obtain ⟨Y,hY,he⟩ := realize D.f i D.hf0 a ha T hT
    exact he.le.trans (hw Y hY)
  have he : (∑ k : {k // k ≠ i}, D.soft k.val) = revenue f x :=
    sum_congr rfl fun k _ => (D.singles k.val).2.symm
  rw [he]
  rcases le_or_gt (1/3) (D.b i) with h'|h'
  · apply pack f x (D.f i) (D.u i) (D.p i) hx hr hl (D.nn i ∅) (D.hu i) (D.hp i)
      (D.hl i) (D.hb i) hc hc' _ bound
    rcases h with h|h
    · left
      rw [h]
      nlinarith [mul_nonneg (show 0 ≤ 4*D.b i-1 by linarith)
        (show 0 ≤ 3*D.b i-1 by linarith)]
    exact Or.inr h
  have heq := h.resolve_right (by linarith)
  exact pivot_pack f x (D.f i) (D.u i) (D.p i) hx hr hl (D.nn i ∅) (D.hu i) (D.hp i)
    (D.hl i) (D.hb i) hc (by rw [heq]; linarith) bound

lemma without (hw : D.cap W) (i) (hi : 1/2 ≤ D.b i) (j k) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : D.due i + D.soft k + D.soft j ≤ W := by
  have hh := D.baseline hw i 1 zero_le_one le_rfl (Or.inr hi)
  let J : {l // l ≠ i} := ⟨j,hij.symm⟩
  let K : {l // l ≠ i} := ⟨k,hik.symm⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f:=fun l : {l // l ≠ i} => D.soft l.val)
    (subset_univ {K,J}) (fun l _ _ => show 0 ≤ D.soft l.val from sum_nonneg fun S _ => by
      split; exact mul_nonneg (D.hn _ _) ((D.hp _).1 _); exact le_rfl)
  rw [sum_pair (show K ≠ J from fun h => hjk (congrArg Subtype.val h.symm))] at hle
  change D.soft k + D.soft j ≤ _ at hle
  linarith only [hh,hle]

lemma two (hw : D.cap W) (i j) (hne : i ≠ j) : D.due i + D.due j ≤ W := by
  have hh := sum_le_sum_of_subset_of_nonneg (f:=D.b)
    (subset_univ ({i,j} : Finset (Fin n))) (fun k _ _ => D.hb k)
  rw [sum_pair hne,D.sum] at hh
  obtain ⟨U,V,hUV,h⟩ := two_price (D.p i) (D.p j) (D.u i) (D.u j) (D.hp i) (D.hp j)
    (D.hu i) (D.hu j) (D.hf0 i)
    (fun e => (add_le_add (D.hl i e) (D.hl j e)).trans hh)
  exact h.trans (D.capped hw i j hne U V hUV)
end HalfFour.Profile
end

noncomputable section
namespace HalfFour.Profile
open Finset HalfMenus
set_option maxHeartbeats 2100000
variable {n : ℕ} (D : Profile n) {W : ℝ}

lemma peaks (hw : D.cap W) :
    ∃ H L : Fin n → ℝ, (∀ i, 0 ≤ H i) ∧ (∀ i, 0 ≤ L i) ∧
      (∀ i k, i ≠ k → H i + L k ≤ W) ∧
      (∀ i, D.soft i ≤ D.single i * L i) ∧
      ∀ i, D.bulk i ≤ D.large i * H i := by
  classical
  have hh (i) : ∃ S : B, (S = ∅ ∨ 2 ≤ S.card ∧ 0 < D.p i S) ∧
      ∀ T : B, 2 ≤ T.card → 0 < D.p i T → D.u i T ≤ D.u i S := by
    let R := univ.filter fun S : B => S = ∅ ∨ 2 ≤ S.card ∧ 0 < D.p i S
    obtain ⟨S,hs,he⟩ := exists_max_image R (D.u i) (show R.Nonempty from ⟨∅,by simp [R]⟩)
    exact ⟨S,(mem_filter.mp hs).2,fun T hT hp =>
      he T (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨hT,hp⟩⟩)⟩
  choose S hs ht using hh
  choose e _he he using fun i => exists_max_image univ (fun e : G => D.f i {e}) univ_nonempty
  refine ⟨fun i => D.u i (S i),fun i => D.f i {e i},fun i => D.hn _ _,
    fun i => D.nn _ _,?_,?_,?_⟩
  · intro i k h
    have hx : D.u i (S i) ≤ D.f i ((S i).erase (e k)) := by
      rcases hs i with hz|⟨hc,hp⟩
      · rw [hz,D.u0]
        exact D.nn _ _
      exact (D.hr _ _ hp hc).2 _
    exact (add_le_add hx le_rfl).trans (D.capped hw i k h _ _ (by simp))
  · intro i
    unfold soft single
    rw [sum_mul]
    refine sum_le_sum fun T _ => ?_
    by_cases h : T.card = 1
    · obtain ⟨t,rfl⟩ := card_eq_one.mp h
      simp only [card_singleton,ite_true,D.hs]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (he i t (mem_univ _)) ((D.hp i).1 _)
    simp [h]
  intro i
  unfold bulk large
  rw [sum_mul]
  refine sum_le_sum fun T _ => ?_
  by_cases h : 2 ≤ T.card
  · rw [if_pos h,if_pos h,mul_comm]
    rcases ((D.hp i).1 T).eq_or_lt with hp|hp
    · simp [← hp]
    exact mul_le_mul_of_nonneg_left (ht i T h hp) hp.le
  simp [h]

lemma scalar {r s z a d t l v A B C W : ℝ}
    (hr : 1/2 ≤ r) (hs : 0 ≤ s) (hz : 0 ≤ z) (hw : 0 ≤ W)
    (hvol : s + 3*z ≤ 1) (hzr : 2*r + 3*z ≤ 2)
    (ha : 0 ≤ a) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (h₁ : d + l ≤ W) (h₂ : d + v ≤ W) (h₃ : t + a ≤ W) (h₄ : t + l ≤ W)
    (hA : A ≤ (1-r)*a + r*d) (hB : B ≤ l) (hC : C ≤ s*v)
    (base : A + B + C ≤ W) : 6/7 * (A + (C + z*t) + B) ≤ W := by
  by_cases h : z*t ≤ W/6
  · linarith only [h,base]
  have hz' : 1/6 < z := by
    by_contra! h'
    linarith only [h,h₃,ha,mul_le_mul_of_nonneg_right h' ht]
  have ht' : W/2 < t := by
    by_contra! h'
    linarith only [h,mul_le_mul_of_nonneg_right h' hz,
      mul_le_mul_of_nonneg_right (show z ≤ 1/3 by linarith only [hs,hvol]) hw]
  have hb : A + B + C ≤ r*W + (2*(1-r)+s)*(W-t) := by
    linarith only [hA,hB,hC,
      mul_le_mul_of_nonneg_left h₂ hs,
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ r-s by linarith only [hr,hz',hvol]),
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1-r by linarith only [hzr,hz]),
      mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1-r+s by linarith only [hs,hzr,hz])]
  have hq : A + B + C ≤ 2*W - 3/2*z*W - t := by
    linarith only [hb,mul_le_mul_of_nonneg_right hzr (show 0 ≤ 2*t-W by linarith only [ht']),
      mul_le_mul_of_nonneg_right hvol (show 0 ≤ W-t by linarith only [ha,h₃])]
  apply le_of_mul_le_mul_left _ (show 0 < z by linarith only [hz'])
  linarith only [mul_le_mul_of_nonneg_left hq hz,
    mul_le_mul_of_nonneg_left (not_le.mp h).le (show 0 ≤ 1-z by linarith only [hs,hvol]),
    mul_nonneg (sq_nonneg (3*z-1)) hw]

lemma three (hw : D.cap W) (hw0 : 0 ≤ W) (i j k) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : i ≠ D.j) (h : 0 < D.large i)
    (hk : D.large k ≤ 0) (hc : D.b i + D.b j ≤ 3/4) :
    6/7 * (D.due i + D.due j + D.due k) ≤ W := by
  obtain ⟨H,L,hn,hl,hpair,hs,hb⟩ := D.peaks hw
  obtain ⟨ha,hr,hv⟩ := D.heavy i hi h
  have hvol : D.single j + 3*D.large j ≤ 1 := by linarith only [ha,hc,(D.count j).2]
  have hzr : 2*D.large i + 3*D.large j ≤ 2 := by
    linarith only [hv,hc,(D.count j).2,D.sn j]
  have hx : D.due i ≤ (1-D.large i)*L i + D.large i*H i := by
    have he := (D.full i hi (show 0 < D.b i by linarith only [ha])).1
    rw [show 1-D.large i = D.single i by linarith only [he],D.split]
    exact add_le_add (hs _) (hb _)
  have hy : D.due k ≤ L k := by
    rw [D.ordinary k hk]
    exact (hs k).trans (mul_le_of_le_one_left (hl k)
      (by linarith only [(D.count k).1,D.zn k,(D.hp k).1 ∅]))
  have he := D.without hw i ha j k hij hik hjk
  rw [← D.ordinary k hk] at he
  have hg := scalar hr (D.sn j) (D.zn j) hw0 hvol hzr (hl i) (hl k) (hn j)
    (hpair i k hik) (hpair i j hij) (hpair j i hij.symm) (hpair j k hjk) hx hy (hs j) he
  rw [D.split j]
  linarith only [hg,hb j]
end HalfFour.Profile
end

noncomputable section
namespace HalfFour.Profile
open Finset HalfMenus
set_option maxHeartbeats 2200000
variable {n : ℕ} (D : Profile n) {W : ℝ}

lemma three_cost (i j k) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    D.b i + D.b j + D.b k ≤ 1 := by
  have h := sum_le_sum_of_subset_of_nonneg (f:=D.b)
    (subset_univ ({i,j,k} : Finset (Fin n))) (fun l _ _ => D.hb l)
  rw [sum_insert (by simp [hij,hik]),sum_pair hjk,D.sum] at h
  linarith only [h]

lemma few (hw : D.cap W) (hw0 : 0 ≤ W) (i j) (hij : i ≠ j) (hi : i ≠ D.j)
    (h : 0 < D.large i) (h' : 0 < D.large j) :
    6/7 * (∑ l, D.due l) ≤ W := by
  obtain ⟨ha,_,_⟩ := D.heavy i hi h
  have hj : 0 < D.b j := by linarith only [D.sn j,(D.count j).2,h']
  by_cases hex : ∃ k, i ≠ k ∧ j ≠ k ∧ 0 < D.b k
  · obtain ⟨k,hik,hjk,hk⟩ := hex
    have hh := D.three_cost i j k hij hik hjk
    have he : j = D.j := by
      by_contra hj'
      linarith only [ha,hh,hk,(D.heavy j hj' h').1]
    have hk' : k ≠ D.j := by rw [← he]; exact hjk.symm
    have hc := (D.full k hk' hk).2
    have hko : D.large k ≤ 0 := by
      by_contra! ht
      linarith only [ha,hh,hj,(D.heavy k hk' ht).1]
    have hsum : ∑ l ∈ ({i,j,k} : Finset (Fin n)), D.due l = ∑ l, D.due l := by
      refine sum_subset (subset_univ _) ?_
      intro l _ hl
      simp only [mem_insert,mem_singleton,not_or] at hl
      apply D.zero
      refine le_antisymm (le_of_not_gt fun hpos => ?_) (D.hb _)
      have hl' := (D.full l (by rw [← he]; exact hl.2.1) hpos).2
      have hs := sum_le_sum_of_subset_of_nonneg (f:=D.b)
        (subset_univ ({l,i,j,k} : Finset (Fin n))) (fun r _ _ => D.hb r)
      rw [sum_insert (by simp [hl.1,hl.2.1,hl.2.2]),
        sum_insert (by simp [hij,hik]),sum_pair hjk,D.sum] at hs
      linarith only [ha,hj,hc,hl',hs]
    rw [← hsum,sum_insert (by simp [hij,hik]),sum_pair hjk,← add_assoc]
    exact D.three hw hw0 i j k hij hik hjk hi h hko (by linarith only [hh,hc])
  have hsum : ∑ l ∈ ({i,j} : Finset (Fin n)), D.due l = ∑ l, D.due l := by
    refine sum_subset (subset_univ _) ?_
    intro l _ hl
    simp only [mem_insert,mem_singleton,not_or] at hl
    exact D.zero l (le_antisymm (le_of_not_gt (fun ht =>
      hex ⟨l,Ne.symm hl.1,Ne.symm hl.2,ht⟩)) (D.hb _))
  rw [← hsum,sum_pair hij]
  linarith only [D.two hw i j hij,hw0]

lemma enough (hw : D.cap W) (hw0 : 0 ≤ W) : 6/7 * (∑ l, D.due l) ≤ W := by
  have single_case (i) (h : ∀ k, k ≠ i → D.large k ≤ 0) : 6/7 * (∑ l, D.due l) ≤ W := by
    rw [Fintype.sum_eq_add_sum_subtype_ne D.due i,add_comm]
    rw [show (∑ k : {k // k ≠ i}, D.due k.val) = ∑ k : {k // k ≠ i}, D.soft k.val from
      sum_congr rfl fun k _ => D.ordinary k.val (h _ k.property)]
    exact D.baseline hw i (6/7) (by norm_num) (by norm_num) (Or.inl rfl)
  by_cases h : ∀ i, i ≠ D.j → D.large i ≤ 0
  · exact single_case D.j h
  push Not at h
  obtain ⟨i,hi,h⟩ := h
  by_cases h' : ∀ k, k ≠ i → D.large k ≤ 0
  · exact single_case i h'
  push Not at h'
  obtain ⟨k,hik,hk⟩ := h'
  exact D.few hw hw0 i k hik.symm hi h hk
end HalfFour.Profile
end

open Finset
set_option maxHeartbeats 2600000

theorem half_bundle_lottery_four_goods
    {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ)
    (v p : Fin n → Finset (Fin 4) → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hs : (∑ i, b i) = 1)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin 4)))
    (hl : ∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i) :
    half_bundle_lottery v p (6/7) := by
  classical
  apply HalfMenus.access v p (fun i => (hv i).1) hp (6/7) (by norm_num) (by norm_num)
  intro w
  let f i := HalfMenus.gain (v i) (w i)
  let u i := HalfMenus.uplift (v i) (p i) (w i)
  have hf (i) : Monotone (f i) := HalfTags.mono_gain (hv i).1 (w i)
  have hf0 (i) : f i ∅ = 0 := by simp [f,HalfMenus.gain]
  have hu (i S) : 0 ≤ u i S := by
    unfold u HalfMenus.uplift
    split
    · exact le_max_right _ _
    exact le_rfl
  choose q z hq hload hnz hz hze hrob hval using fun i =>
    HalfFour.shrink (f i) (u i) (p i) (b i) (hf i) (hf0 i)
      (HalfMenus.uplift_cover (hv i).1 (hv i).2 _ _) (hu i) (hp i) (hl i)
  obtain ⟨d,r,j,hd,hs',hr,hl',hsupp,hprice,_,ht,_⟩ :=
    half_bundle_price_sparse_profile hn (by decide) b q z hb hs hq hload
  have rob (i S) (h : 0 < r i S) : HalfFour.robust (f i) (z i) S :=
    hrob i S (lt_of_le_of_ne ((hq i).1 S) (fun he => h.ne' (hsupp i S he.symm)))
  let D : HalfFour.Profile n :=
    ⟨d,f,r,z,j,hd,hs',hf,hf0,hr,hl',hnz,hz,hze,rob,ht⟩
  let R := univ.filter fun X : Fin n → HalfFour.B =>
    ∀ i k, i ≠ k → Disjoint (X i) (X k)
  have hR : R.Nonempty := ⟨fun _ => ∅,by simp [R]⟩
  obtain ⟨X,hX,hmax⟩ := exists_max_image R (fun X => ∑ i, f i (X i)) hR
  have hw : D.cap (∑ i, f i (X i)) :=
    fun Y hY => hmax Y (mem_filter.mpr ⟨mem_univ _,hY⟩)
  have hW : 0 ≤ ∑ i, f i (X i) := sum_nonneg fun i _ => D.nn i _
  refine ⟨X,(mem_filter.mp hX).2,le_trans ?_ (D.enough hw hW)⟩
  exact mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => hval i).trans hprice) (by norm_num)
