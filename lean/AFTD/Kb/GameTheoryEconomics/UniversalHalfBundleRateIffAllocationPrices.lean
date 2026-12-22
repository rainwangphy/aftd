import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UniversalHalfBundleRate
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.HalfBundleConfig
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# universal_half_bundle_rate_iff_allocation_prices

Topic: fair_division   Node: 0bd960331c3f

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1, for the share benchmark. The fixed-valuation packing condition of OP-4146 is replaced here by a two-set covering condition without valuations.

For every real c in the closed unit interval, universal_half_bundle_rate c holds if and only if the following price inequality always holds. Take any n ≥ 2 agents and m goods, positive entitlements b summing to one, probability distributions p on bundles for each agent with each item inclusion probability at most that agent’s entitlement, monotone real allocation prices f for each agent with price zero on the empty set, and nonnegative real request prices u. For every agent i and sets S, A, B with S contained in the union of A and B, at least one of f(i,A) and f(i,B) must be at least u(i,S). Under these assumptions there are pairwise disjoint sets X(i) with total allocation price at least c times the sum over all agents and requests of p(i,S) times u(i,S).
-/

noncomputable section
namespace HalfTags
open Finset HalfMenus
set_option maxHeartbeats 2400000
variable {n m : ℕ}

abbrev size (m : ℕ) := Fintype.card (Fin m ⊕ Bundle m)

def encode (m : ℕ) : (Fin m ⊕ Bundle m) ≃ Fin (size m) := Fintype.equivFin _

def tag (S : Bundle m) := encode m (.inr S)
def realItem (e : Fin m) := encode m (.inl e)

def proj (X : Bundle (size m)) : Bundle m := univ.filter fun e => realItem e ∈ X

def mark (S : Bundle m) : Bundle (size m) :=
  if S = ∅ then ∅ else insert (tag S) (S.image realItem)

lemma mem_proj {e : Fin m} {X : Bundle (size m)} : e ∈ proj X ↔ realItem e ∈ X := by
  simp [proj]

lemma proj_mono {X Y : Bundle (size m)} (h : X ⊆ Y) : proj X ⊆ proj Y :=
  fun _ he => mem_proj.mpr (h (mem_proj.mp he))

lemma proj_union (X Y : Bundle (size m)) : proj (X ∪ Y) = proj X ∪ proj Y := by
  ext e
  simp [mem_proj]

lemma real_mem (S : Bundle m) (e : Fin m) : realItem e ∈ mark S ↔ e ∈ S := by
  unfold mark
  split
  · subst S; simp
  · simp [realItem,tag]

lemma tag_mem (S T : Bundle m) : tag T ∈ mark S ↔ S ≠ ∅ ∧ T = S := by
  unfold mark
  split
  · subst S; simp
  · rename_i h
    simp [realItem,tag,h]

lemma proj_mark (S : Bundle m) : proj (mark S) = S := by
  ext e
  simp [mem_proj,real_mem]

lemma inj_mark : Function.Injective (@mark m) :=
  fun S T h => by simpa [proj_mark] using congrArg proj h

def extend (p : Price m) (T : Bundle (size m)) :=
  ∑ S, if mark S = T then p S else 0

lemma at_mark (p : Price m) (S : Bundle m) : extend p (mark S) = p S := by
  simp [extend,inj_mark.eq_iff]

lemma extend_prob {p : Price m} (hp : p ∈ Lottery ℝ (Bundle m)) :
    extend p ∈ Lottery ℝ (Bundle (size m)) := by
  constructor
  · intro S
    exact sum_nonneg fun T _ => by split; exact hp.1 T; exact le_rfl
  · change (∑ T, extend p T) = 1
    unfold extend
    rw [sum_comm]
    simpa using hp.2

lemma extend_load {p : Price m} {b : ℝ} (hp : p ∈ Lottery ℝ (Bundle m))
    (hb : 0 ≤ b) (hc : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (z : Fin (size m)) : (∑ T, if z ∈ T then extend p T else 0) ≤ b := by
  have h : (∑ T, if z ∈ T then extend p T else 0) =
      ∑ S, if z ∈ mark S then p S else 0 := by
    simp only [extend,ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_eq_single_of_mem (mark S) (mem_univ _)]
    · simp
    · intro T _ hT
      simp [Ne.symm hT]
  rw [h]
  obtain ⟨e,rfl⟩ := (encode m).surjective z
  rcases e with e|S
  · change (∑ T, if realItem e ∈ mark T then p T else 0) ≤ b
    simpa only [real_mem] using hc e
  · change (∑ T, if tag S ∈ mark T then p T else 0) ≤ b
    by_cases hs : S = ∅
    · subst S
      have hz (T : Bundle m) : tag ∅ ∉ mark T := by simp [tag_mem]; tauto
      simpa [hz] using hb
    obtain ⟨d,hd⟩ := nonempty_iff_ne_empty.mpr hs
    refine le_trans (sum_le_sum ?_) (hc d)
    intro T _
    split
    · rename_i h
      have ht := (tag_mem T S).mp h
      rw [← ht.2,if_pos hd]
    split
    · exact hp.1 _
    exact le_rfl
end HalfTags
end

noncomputable section
namespace HalfTags
open Finset HalfMenus
set_option maxHeartbeats 2200000
variable {m : ℕ}

def K (m : ℕ) : ℝ := 2 * (Fintype.card (Bundle m) : ℝ) + 2

def lo (u : Price m) (t : ℝ) : ℝ := K m + (univ.filter fun S => u S < t).card
def hi (u : Price m) (t : ℝ) : ℝ := K m + (univ.filter fun S => u S ≤ t).card

lemma bounds (u : Price m) (t : ℝ) :
    0 ≤ K m ∧ K m ≤ lo u t ∧ lo u t ≤ 3*K m/2-1 ∧ K m ≤ hi u t ∧ hi u t ≤ 2*K m := by
  have hl : ((univ.filter fun S => u S < t).card : ℝ) ≤ Fintype.card (Bundle m) :=
    by exact_mod_cast card_le_univ _
  have hh : ((univ.filter fun S => u S ≤ t).card : ℝ) ≤ Fintype.card (Bundle m) :=
    by exact_mod_cast card_le_univ _
  unfold lo hi K
  refine ⟨by positivity,by simp,by linarith,by simp,by linarith⟩

lemma hi_mono (u : Price m) {a b : ℝ} (h : a ≤ b) : hi u a ≤ hi u b := by
  apply add_le_add_right
  apply Nat.cast_le.mpr
  apply card_le_card
  intro T ht
  exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp ht).2 h⟩

lemma cheap (u : Price m) {a b : ℝ} (h : a < b) : hi u a ≤ lo u b := by
  apply add_le_add_right
  apply Nat.cast_le.mpr
  apply card_le_card
  intro T ht
  exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp ht).2 h⟩

lemma dear (u : Price m) (S : Bundle m) {a : ℝ} (h : u S ≤ a) :
    lo u (u S) + 1 ≤ hi u a := by
  have hs : (univ.filter fun T => u T < u S) ⊂ (univ.filter fun T => u T ≤ a) := by
    refine ⟨?_,?_⟩
    · intro T ht
      exact mem_filter.mpr ⟨mem_univ _,le_trans (le_of_lt (mem_filter.mp ht).2) h⟩
    intro hu
    have hf := hu (show S ∈ (univ.filter fun T => u T ≤ a) by simp [h])
    simp at hf
  have hn : ((univ.filter fun T => u T < u S).card : ℝ) + 1 ≤
      (univ.filter fun T => u T ≤ a).card := by exact_mod_cast card_lt_card hs
  unfold lo hi
  linarith

def level (f u : Price m) (X : Bundle (size m)) (S : Bundle m) : ℝ :=
  if tag S ∈ X then
    if S ⊆ proj X then 2 * lo u (u S) + 1
    else if u S ≤ f (proj X) then 2*K m else lo u (u S)
  else 0

def base (f u : Price m) (X : Bundle (size m)) : ℝ :=
  if X = ∅ then 0 else hi u (f (proj X))

def value (f u : Price m) (X : Bundle (size m)) : ℝ :=
  max (base f u X) (univ.sup' univ_nonempty (level f u X))

lemma vle {f u : Price m} {X : Bundle (size m)} {r : ℝ} (h : base f u X ≤ r)
    (ht : ∀ S, level f u X S ≤ r) : value f u X ≤ r :=
  max_le h (sup'_le _ _ (fun S _ => ht S))

lemma base_le (f u : Price m) (X : Bundle (size m)) : base f u X ≤ value f u X :=
  le_max_left _ _

lemma level_le (f u : Price m) (X : Bundle (size m)) (S : Bundle m) :
    level f u X S ≤ value f u X :=
  le_trans (le_sup' (level f u X) (mem_univ S)) (le_max_right _ _)

lemma value_empty (f u : Price m) : value f u ∅ = 0 := by
  apply le_antisymm
  · apply vle <;> simp [base,level]
  simpa [base] using base_le f u ∅

lemma value_nn (f u : Price m) (X : Bundle (size m)) : 0 ≤ value f u X := by
  have b := bounds u (f (proj X))
  apply le_trans _ (base_le f u X)
  unfold base
  split
  · exact le_rfl
  exact b.1.trans b.2.2.2.1

lemma floor_le (f u : Price m) {X : Bundle (size m)} (hx : X ≠ ∅) :
    K m ≤ value f u X :=
  le_trans (by rw [base,if_neg hx]; exact (bounds u _).2.2.2.1) (base_le f u X)

lemma value_monotone {f : Price m} (hf : Monotone f) (u : Price m) :
    is_monotone_valuation (value f u) := by
  refine ⟨(value_empty _ _).ge,?_⟩
  intro X Y h
  have hxy := hf (show proj X ≤ proj Y from proj_mono h)
  apply vle
  · apply le_trans _ (base_le f u Y)
    by_cases hx : X = ∅
    · simp only [base,if_pos hx]
      split
      · exact le_rfl
      have b := bounds u (f (proj Y))
      exact b.1.trans b.2.2.2.1
    have hy : Y ≠ ∅ := fun he => hx (by simpa [he] using h)
    rw [base,base,if_neg hx,if_neg hy]
    exact hi_mono _ hxy
  intro S
  have hl := bounds u (u S)
  by_cases he : tag S ∈ X
  · apply le_trans _ (level_le f u Y S)
    simp only [level,if_pos he,if_pos (h he)]
    by_cases hs : S ⊆ proj X
    · rw [if_pos hs,if_pos (hs.trans (proj_mono h))]
    rw [if_neg hs]
    split_ifs <;> linarith [hl.1,hl.2.1,hl.2.2.1]
  simpa [level,he] using value_nn f u Y
end HalfTags
end

noncomputable section
namespace HalfTags
open Finset HalfMenus
set_option maxHeartbeats 1800000
variable {m : ℕ}

lemma full_split {f u : Price m} (hu : ∀ S, under f (u S) S)
    (S : Bundle m) (X Y : Bundle (size m)) (hy : Y ≠ ∅)
    (he : tag S ∈ X) (hs : S ⊆ proj X ∪ proj Y) :
    2 * lo u (u S) + 1 ≤ value f u X + value f u Y := by
  have h := level_le f u X S
  rw [level,if_pos he] at h
  have b := bounds u (u S)
  by_cases ht : S ⊆ proj X
  · rw [if_pos ht] at h
    linarith [value_nn f u Y]
  rw [if_neg ht] at h
  by_cases hx : u S ≤ f (proj X)
  · rw [if_pos hx] at h
    linarith [floor_le f u hy,b.2.2.1]
  rw [if_neg hx] at h
  have hh := base_le f u Y
  rw [base,if_neg hy] at hh
  linarith [dear u S ((hu S _ _ hs).resolve_left hx)]

lemma value_sub {f u : Price m} (hu : ∀ S, under f (u S) S) (X Y : Bundle (size m)) :
    value f u (X ∪ Y) ≤ value f u X + value f u Y := by
  by_cases hx : X = ∅
  · simp [hx,value_empty]
  by_cases hy : Y = ∅
  · simp [hy,value_empty]
  have h : 2*K m ≤ value f u X + value f u Y := by
    linarith only [floor_le f u hx,floor_le f u hy]
  apply vle
  · apply le_trans _ h
    unfold base
    split
    · linarith [(bounds u 0).1]
    exact (bounds u _).2.2.2.2
  intro S
  have hb := bounds u (u S)
  unfold level
  split
  · rename_i he
    split
    · rename_i hs
      rw [proj_union] at hs
      rcases mem_union.mp he with e|e
      · exact full_split hu S X Y hy e hs
      rw [add_comm (value f u X)]
      rw [union_comm] at hs
      exact full_split hu S Y X hx e hs
    split <;> linarith [hb.1,hb.2.2.1]
  exact add_nonneg (value_nn _ _ _) (value_nn _ _ _)

lemma force {f u : Price m} (hu : ∀ S, under f (u S) S)
    (S : Bundle m) (A : Bundle (size m)) (ha : A ⊆ mark S)
    (hv : value f u (mark S) ≤ 2 * value f u A) : u S ≤ f (proj A) := by
  have ht (X : Bundle m) (h : S ⊆ X) : u S ≤ f X :=
    (hu S X X (by simpa using h)).elim id id
  by_contra! hn
  have hs : S ≠ ∅ := fun h => hn.not_ge (ht _ (by simp [h]))
  have h := level_le f u (mark S) S
  rw [level,if_pos ((tag_mem _ _).mpr ⟨hs,rfl⟩),proj_mark,if_pos (Subset.refl S)] at h
  have ha' : value f u A ≤ lo u (u S) := by
    have hb : 0 ≤ lo u (u S) := (bounds u (u S)).1.trans (bounds u (u S)).2.1
    apply vle
    · unfold base
      split
      · exact hb
      exact cheap _ hn
    intro T
    unfold level
    split
    · rename_i he
      have heq := ((tag_mem S T).mp (ha he)).2
      subst T
      rw [if_neg (fun h => hn.not_ge (ht _ h)),if_neg hn.not_ge]
    exact hb
  linarith only [h,hv,ha']
end HalfTags
end

noncomputable section
namespace HalfTags
open Finset HalfMenus
set_option maxHeartbeats 2000000
variable {n m : ℕ}

lemma necessary {c : ℝ} (hc : universal_half_bundle_rate c) (hn : 2 ≤ n)
    (b : Fin n → ℝ) (p f u : Fin n → Price m)
    (hb : ∀ i, 0 < b i) (hs : ∑ i, b i = 1)
    (hp : ∀ i, p i ∈ Lottery ℝ (Bundle m))
    (hl : ∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i)
    (hf : ∀ i, Monotone (f i)) (hz : ∀ i, f i ∅ = 0)
    (hu : ∀ i S, 0 ≤ u i S) (hcov : ∀ i S, under (f i) (u i S) S) :
    ∃ X : Fin n → Bundle m, (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      c * (∑ i, ∑ S, u i S * p i S) ≤ ∑ i, f i (X i) := by
  classical
  let V := fun i => value (f i) (u i)
  obtain ⟨Ω,inst,q,B,A,hq,ha,hd,hm⟩ := hc n (size m) hn b V (fun i => extend (p i)) hb hs
    (fun i => ⟨value_empty _ _,value_monotone (hf i) _,value_sub (hcov i)⟩)
    (fun i => extend_prob (hp i)) (fun i => extend_load (hp i) (hb i).le (hl i))
  let X := fun ω i => proj (A ω i)
  let Z := fun i S ω =>
    if B ω i = mark S ∧ V i (mark S) ≤ 2 * V i (A ω i) then q ω else 0
  have hZ (i : Fin n) (S : Bundle m) :
      c * (u i S * p i S) ≤ ∑ ω, u i S * Z i S ω := by
    have h := (hm i (mark S)).2
    simp only [at_mark] at h
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (hu i S)
  have hw (i : Fin n) (ω : Ω) :
      (∑ S, u i S * Z i S ω) ≤ q ω * f i (X ω i) := by
    have hn' : 0 ≤ f i (X ω i) := by
      rw [← hz i]
      exact hf i (empty_subset _)
    by_cases h : ∃ S, B ω i = mark S
    · obtain ⟨S,hS⟩ := h
      rw [sum_eq_single_of_mem S (mem_univ _)]
      · unfold Z
        split
        · rename_i ht
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (force (hcov i) S (A ω i)
            (by rw [← hS]; exact ha ω i) ht.2) (hq.1 ω)
        rw [mul_zero]
        exact mul_nonneg (hq.1 ω) hn'
      intro T _ hT
      have hne : B ω i ≠ mark T := fun g => hT (inj_mark (g.symm.trans hS))
      simp [Z,hne]
    push Not at h
    simpa [Z,h] using mul_nonneg (hq.1 ω) hn'
  have hbound : c * (∑ i, ∑ S, u i S * p i S) ≤ ∑ ω, q ω * (∑ i, f i (X ω i)) := by
    simp only [mul_sum]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun ω i => q ω * f i (X ω i))]
    refine sum_le_sum fun i _ => ?_
    apply le_trans (sum_le_sum fun S _ => hZ i S)
    rw [sum_comm]
    exact sum_le_sum fun ω _ => hw i ω
  have hΩ : (univ : Finset Ω).Nonempty := by
    by_contra h
    have h' := hq.2
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at h'
    norm_num at h'
  obtain ⟨ω,_,hmax⟩ := exists_max_image univ (fun ω => ∑ i, f i (X ω i)) hΩ
  refine ⟨X ω,?_,hbound.trans ?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ h1 h2 => disjoint_left.mp (hd ω i j hij)
      (mem_proj.mp h1) (mem_proj.mp h2)
  have hr := sum_le_sum (s:=univ) (fun t ht => mul_le_mul_of_nonneg_left (hmax t ht) (hq.1 t))
  simpa [← sum_mul,hq.2] using hr

lemma mono_gain {v : Price m} (hv : is_monotone_valuation v)
    (w : Bundle m → Bool → ℝ) : Monotone (gain v w) := by
  intro A B h
  unfold gain
  refine sub_le_sub ?_ (le_refl _)
  obtain ⟨S,b,hb,he⟩ := attain v w A
  rw [← he]
  cases b
  · refine le_trans ?_ (at_most v w B S)
    unfold HalfMenus.val
    split
    · exact le_max_left _ _
    exact le_rfl
  exact paid v w B S (le_trans (hb rfl) (mul_le_mul_of_nonneg_left
    (hv.2 _ _ (inter_subset_inter (Subset.refl _) h)) (by norm_num)))
end HalfTags
end

open Finset
set_option maxHeartbeats 2000000

theorem universal_half_bundle_rate_iff_allocation_prices (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    universal_half_bundle_rate c ↔
      ∀ (n m : ℕ), 2 ≤ n → ∀ (b : Fin n → ℝ) (p f u : Fin n → Finset (Fin m) → ℝ),
        (∀ i, 0 < b i) → (∑ i, b i) = 1 →
        (∀ i, p i ∈ Lottery ℝ (Finset (Fin m))) →
        (∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i) →
        (∀ i, Monotone (f i)) → (∀ i, f i ∅ = 0) →
        (∀ i S, 0 ≤ u i S) →
        (∀ i S A B, S ⊆ A ∪ B → u i S ≤ f i A ∨ u i S ≤ f i B) →
        ∃ X : Fin n → Finset (Fin m),
          (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
          c * (∑ i, ∑ S, u i S * p i S) ≤ ∑ i, f i (X i) := by
  constructor
  · intro h n m hn b p f u hb hs hp hl hf hz hu hcov
    exact HalfTags.necessary h hn b p f u hb hs hp hl hf hz hu hcov
  intro h n m hn b v p hb hs hv hp hl
  apply HalfMenus.access v p (fun i => (hv i).2.1) hp c hc hc'
  intro w
  exact h n m hn b p (fun i => HalfMenus.gain (v i) (w i))
    (fun i => HalfMenus.uplift (v i) (p i) (w i)) hb hs hp hl
    (fun i => HalfTags.mono_gain (hv i).2.1 (w i))
    (by simp [HalfMenus.gain])
    (by intro i S; unfold HalfMenus.uplift; split; exact le_max_right _ _; exact le_rfl)
    (fun i => HalfMenus.uplift_cover (hv i).2.1 (hv i).2.2 (p i) (w i))
