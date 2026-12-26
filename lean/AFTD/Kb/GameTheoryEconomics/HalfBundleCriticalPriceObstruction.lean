import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UniversalHalfBundleRateIffAllocationPrices
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceSparseProfile
import AFTD.Kb.GameTheoryEconomics.UniversalHalfBundleRate
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_critical_price_obstruction

Topic: fair_division   Node: 685f575bbb85

Provenance: original. Related work: OP-4146, conditional service of prescribed bundles. Compare arXiv:2612.31277 Lemma 3.1 and Appendix A for the unconditional share benchmark and universal_half_bundle_rate_iff_allocation_prices for the packing formulation. Motivated by the tight profile in experiments 80193 and 80876.

If a rate c in [0,1] fails universally for conditional half-bundle lotteries, there is a finite price obstruction with at least two agents and at least one good. Entitlements are nonnegative and sum to one. Each request distribution has each good's load bounded by the owner's entitlement. Allocation prices f are monotone and zero on the empty set. Nonnegative request prices u are met on at least one side of every cover by two sets. All disjoint allocations pay at most W, strictly less than c times total expected request price. The sparse profile conditions hold. There are at most as many positive entitlements as goods. Except in one row, each positive-entitlement row has no empty mass and, if present, requests of size at least two have combined mass at least the entitlement. In each row the only perturbation supported on the support and preserving tight loads is zero, where the exceptional row and zero-entitlement rows must also preserve total mass. Every two different goods have combined probability of touching at least one of them above some row's entitlement. Every allocation price can be retained by intersecting with some supported request of the same owner. For every good x in every positive-mass request S of agent i there are two disjoint allocations (each internally disjoint) each worth strictly more than W minus u(i,S) to the other agents. Among the goods of S, the other agents use exactly x in common across the two allocations.
-/

noncomputable section
namespace HalfCritical
open Finset HalfMenus
set_option maxHeartbeats 1800000
variable {n m k : ℕ} {c : ℝ}

def apart (X : Fin n → Bundle m) := ∀ i j, i ≠ j → Disjoint (X i) (X j)

structure Gap (n m : ℕ) (c : ℝ) where
  b : Fin n → ℝ
  p : Fin n → Price m
  f : Fin n → Price m
  u : Fin n → Price m
  W : ℝ
  budget : ∀ i, 0 ≤ b i
  total : ∑ i, b i = 1
  prob : ∀ i, p i ∈ Lottery ℝ (Bundle m)
  load : ∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i
  mono : ∀ i, Monotone (f i)
  base : ∀ i, 0 ≤ f i ∅
  nn : ∀ i S, 0 ≤ u i S
  cover : ∀ i S, under (f i) (u i S) S
  cap : ∀ X, apart X → (∑ i, f i (X i)) ≤ W
  strict : W < c * (∑ i, ∑ S, u i S * p i S)

def length (p : Fin n → Price m) : ℕ :=
  ∑ i, ∑ S, if p i S = 0 then 0 else S.card

def send (p : Price m) (a : Bundle m → Bundle k) : Price k :=
  fun T => ∑ S, if a S = T then p S else 0

lemma send_sum (p : Price m) (a : Bundle m → Bundle k) (g : Price k) :
    ∑ T, g T * send p a T = ∑ S, g (a S) * p S := by
  unfold send
  simp_rw [mul_sum]
  rw [sum_comm]
  simp [mul_ite]

lemma pay (p u : Price m) (f : Price k) (a : Bundle m → Bundle k)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hf : Monotone f) (hz : 0 ≤ f ∅)
    (h : ∀ S, under f (u S) (a S)) :
    ∃ v : Price k, (∀ T, 0 ≤ v T) ∧ (∀ T, under f (v T) T) ∧
        (∑ S, u S * p S) ≤ ∑ T, v T * send p a T := by
  classical
  let cost (T : Bundle k) (S : Bundle m) := if a S = T then max (u S) 0 else 0
  choose w _ hw using fun T => exists_max_image univ (cost T) univ_nonempty
  refine ⟨fun T => cost T (w T),?_,?_,?_⟩
  · intro T
    simp only [cost]
    split
    · exact le_max_right _ _
    exact le_rfl
  · intro T A B hs
    have ha : 0 ≤ f A := hz.trans (hf (empty_subset _))
    have hb : 0 ≤ f B := hz.trans (hf (empty_subset _))
    simp only [cost]
    split
    · next he =>
        exact (h _ A B (he.symm ▸ hs)).imp (fun t => max_le t ha) (fun t => max_le t hb)
    exact .inl ha
  · rw [send_sum]
    refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (hp.1 S)
    exact le_trans (by simp [cost]) (hw (a S) S (mem_univ _))

namespace Gap
variable (D : Gap n m c)
lemma move (hc : 0 ≤ c) (a : Fin n → Bundle m → Bundle k) (g : Fin n → Price k)
    (hl : ∀ i e, (∑ S, if e ∈ a i S then D.p i S else 0) ≤ D.b i)
    (hg : ∀ i, Monotone (g i)) (hz : ∀ i, 0 ≤ g i ∅)
    (hr : ∀ i S, under (g i) (D.u i S) (a i S))
    (hw : ∀ X, apart X → (∑ i, g i (X i)) ≤ D.W) :
    ∃ E : Gap n k c, E.p = fun i => send (D.p i) (a i) := by
  choose v hv hv' hrev using fun i => pay (D.p i) (D.u i) (g i) (a i) (D.prob i)
    (hg i) (hz i) (hr i)
  refine ⟨⟨D.b,fun i => send (D.p i) (a i),g,v,D.W,D.budget,D.total,?_,?_,hg,hz,hv,hv',hw,
    D.strict.trans_le (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hrev i) hc)⟩,rfl⟩
  · intro i
    constructor
    · intro T
      refine sum_nonneg fun S _ => ?_
      split
      · exact (D.prob i).1 S
      exact le_rfl
    simpa [(D.prob i).2] using send_sum (D.p i) (a i) (fun _ => 1)
  · intro i e
    have h := send_sum (D.p i) (a i) (fun T => if e ∈ T then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at h
    exact h.le.trans (hl i e)

lemma combine (hc : 0 ≤ c) (π : Fin m → Fin k)
    (hl : ∀ i e, (∑ S, if e ∈ S.image π then D.p i S else 0) ≤ D.b i) :
    Nonempty (Gap n k c) := by
  let lift (A : Bundle k) : Bundle m := univ.filter fun e => π e ∈ A
  let g (i : Fin n) (A : Bundle k) := D.f i (lift A)
  have hg (i) : Monotone (g i) := by
    intro A B h
    apply D.mono
    exact fun e he => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp he).2⟩
  have hz (i) : 0 ≤ g i ∅ := by simpa [g,lift] using D.base i
  have hu (i) (S : Bundle m) : under (g i) (D.u i S) (S.image π) := by
    intro A B h
    apply D.cover i S (lift A) (lift B)
    intro e he
    have := h (mem_image_of_mem π he)
    simpa [lift] using this
  have hw (X : Fin n → Bundle k) (hx : apart X) : (∑ i, g i (X i)) ≤ D.W := by
    apply D.cap (fun i => lift (X i))
    intro i j hij
    exact disjoint_left.mpr fun e hi hj => disjoint_left.mp (hx i j hij)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  exact (D.move hc (fun _ S => S.image π) g hl hg hz hu hw).nonempty

end Gap
end HalfCritical
end

noncomputable section
namespace HalfCritical
open Finset HalfMenus
set_option maxHeartbeats 2000000
variable {n m k : ℕ} {c : ℝ}
namespace Gap
variable (D : Gap n m c)

lemma separate (hc : 0 ≤ c) (hm : ∀ k, Nonempty (Gap n k c) → m ≤ k)
    (x y : Fin m) (h : x ≠ y) :
    ∃ i, D.b i < ∑ S, if x ∈ S ∨ y ∈ S then D.p i S else 0 := by
  by_contra! hxy
  let T := (univ : Finset (Fin m)).erase x
  let z : T := ⟨y,mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩⟩
  let a : Fin m → T := fun w => if hw : w = x then z else
    ⟨w,mem_erase.mpr ⟨hw,mem_univ _⟩⟩
  let e := Fintype.equivFin T
  have ht : Fintype.card T < m := by
    rw [Fintype.card_coe]
    simpa [T] using (card_erase_lt_of_mem (mem_univ x))
  apply ht.not_ge
  apply hm
  apply D.combine hc (e ∘ a)
  intro i d
  obtain ⟨t,rfl⟩ := e.surjective d
  by_cases hz : t = z
  · subst t
    refine le_trans (sum_le_sum fun S _ => ?_) (hxy i)
    by_cases hx : x ∈ S ∨ y ∈ S
    · rw [if_pos hx]
      split
      · exact le_rfl
      exact (D.prob i).1 S
    have hn : e z ∉ S.image (e ∘ a) := by
      intro hin
      obtain ⟨w,hw,he⟩ := mem_image.mp hin
      have hwx : w ≠ x := by rintro rfl; exact hx (.inl hw)
      have hw' := congrArg Subtype.val (e.injective he : a w = z)
      have hwy : w = y := by simpa [a,hwx,z] using hw'
      exact hx (.inr (hwy ▸ hw))
    simp [hn,hx]
  refine le_trans (sum_le_sum fun S _ => ?_) (D.load i t.val)
  by_cases hx : t.val ∈ S
  · rw [if_pos hx]
    split
    · exact le_rfl
    exact (D.prob i).1 S
  have hn : e t ∉ S.image (e ∘ a) := by
    intro hin
    obtain ⟨w,hw,he⟩ := mem_image.mp hin
    have hw' : a w = t := e.injective he
    by_cases hwx : w = x
    · exact hz (by simpa [a,hwx] using hw'.symm)
    have hwt : w = t.val := by simpa [a,hwx] using congrArg Subtype.val hw'
    exact hx (hwt ▸ hw)
  simp [hn,hx]

def cut (i : Fin n) (S : Bundle m) (x : Fin m) (j : Fin n) (T : Bundle m) :=
  if j = i ∧ T = S then S.erase x else T

lemma shorter (i : Fin n) (S : Bundle m) (x : Fin m) (hp : 0 < D.p i S) (hx : x ∈ S) :
    length (fun j => send (D.p j) (cut i S x j)) < length D.p := by
  let a := cut i S x
  let g (j : Fin n) (T : Bundle m) := if D.p j T = 0 then 0 else (a j T).card
  have h1 : length (fun j => send (D.p j) (a j)) ≤ ∑ j, ∑ T, g j T := by
    refine sum_le_sum fun j _ => ?_
    calc
      _ ≤ ∑ R : Bundle m, ∑ T : Bundle m, if a j T = R then g j T else 0 := by
        refine sum_le_sum fun R _ => ?_
        split
        · exact Nat.zero_le _
        next hr =>
          have ex : ∃ T, a j T = R ∧ D.p j T ≠ 0 := by
            by_contra! hn
            apply hr
            refine sum_eq_zero fun T _ => ?_
            split
            · next h => exact hn T h
            exact rfl
          obtain ⟨T,ht,hn⟩ := ex
          refine le_trans ?_ (single_le_sum (f:=fun U => if a j U = R then g j U else 0)
            (fun U _ => Nat.zero_le _) (mem_univ T))
          simp [g,ht,hn]
      _ = _ := by rw [sum_comm]; simp
  apply h1.trans_lt
  have ht (j : Fin n) (T : Bundle m) :
      g j T ≤ if D.p j T = 0 then 0 else T.card := by
    simp only [g,a,cut]
    split
    · exact le_rfl
    split
    · next h => rw [h.2]; exact card_le_card (erase_subset _ _)
    exact le_rfl
  refine sum_lt_sum (fun j _ => sum_le_sum fun T _ => ht j T) ⟨i,mem_univ _,?_⟩
  exact sum_lt_sum (fun T _ => ht i T) ⟨S,mem_univ _,
    by simpa [g,a,cut,hp.ne'] using card_erase_lt_of_mem hx⟩

end Gap
end HalfCritical
end

noncomputable section
namespace HalfCritical
open Finset HalfMenus
set_option maxHeartbeats 2000000
variable {n m k : ℕ} {c : ℝ}
namespace Gap
variable (D : Gap n m c)

def safe (i : Fin n) (z : ℝ) (A : Bundle m) :=
  ∀ X, apart X → (∀ j, j ≠ i → Disjoint A (X j)) →
    z + ∑ j ∈ univ.erase i, D.f j (X j) ≤ D.W

lemma safe_mono (i : Fin n) (z : ℝ) {A B : Bundle m}
    (h : D.safe i z A) (hs : A ⊆ B) : D.safe i z B :=
  fun X hx ha => h X hx fun j hj => (ha j hj).mono_left hs

lemma safe_f (i : Fin n) (A : Bundle m) : D.safe i (D.f i A) A := by
  intro X hx ha
  let Y j := if j = i then A else X j
  have hy : apart Y := by
    intro j k hjk
    by_cases h : j = i
    · subst j
      simpa [Y,Ne.symm hjk] using ha k (Ne.symm hjk)
    by_cases h' : k = i
    · subst k
      simpa [Y,h] using (ha j h).symm
    simpa [Y,h,h'] using hx j k hjk
  have hc := D.cap Y hy
  rw [← add_sum_erase _ _ (mem_univ i)] at hc
  have hsum : ∑ j ∈ univ.erase i, D.f j (Y j) = ∑ j ∈ univ.erase i, D.f j (X j) := by
    refine sum_congr rfl fun j hj => ?_
    simp [Y,(mem_erase.mp hj).1]
  rw [hsum] at hc
  simpa [Y] using hc

lemma no_cut (hc : 0 ≤ c) (hmin : ∀ E : Gap n m c, length D.p ≤ length E.p)
    (i : Fin n) (S : Bundle m) (x : Fin m) (hp : 0 < D.p i S) (hx : x ∈ S) :
    ∃ A B, S.erase x ⊆ A ∪ B ∧ ¬D.safe i (D.u i S) A ∧ ¬D.safe i (D.u i S) B := by
  classical
  by_contra! hs
  let z := D.u i S
  let g (j : Fin n) (A : Bundle m) :=
    if j = i ∧ D.safe i z A then max (D.f j A) z else D.f j A
  have le (j A) : D.f j A ≤ g j A := by
    unfold g
    split
    · exact le_max_left _ _
    exact le_rfl
  have good (A) (h : D.safe i z A) : z ≤ g i A := by
    simp [g,h]
  have mono (j) : Monotone (g j) := by
    intro A B h
    have h' := (D.mono j h).trans (le j B)
    change g j A ≤ g j B
    conv_lhs => unfold g
    split
    · next he =>
        obtain ⟨rfl,hh⟩ := he
        exact max_le h' (good _ (D.safe_mono _ _ hh h))
    exact h'
  have cap (X) (h : apart X) : (∑ j, g j (X j)) ≤ D.W := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have hsum : ∑ j ∈ univ.erase i, g j (X j) = ∑ j ∈ univ.erase i, D.f j (X j) := by
      refine sum_congr rfl fun j hj => ?_
      simp [g,(mem_erase.mp hj).1]
    rw [hsum]
    have hf := D.safe_f i (X i) X h (fun j hj => h i j hj.symm)
    by_cases hu : D.safe i z (X i)
    · have ht := hu X h (fun j hj => h i j hj.symm)
      simp only [g,hu,and_self,ite_true]
      rcases le_total (D.f i (X i)) z with he|he
      · rwa [max_eq_right he]
      rwa [max_eq_left he]
    simpa [g,hu] using hf
  have cover (j T) : under (g j) (D.u j T) (cut i S x j T) := by
    intro A B h
    by_cases he : j = i ∧ T = S
    · obtain ⟨hji,hTS⟩ := he
      subst j T
      by_cases ha : D.safe i z A
      · exact .inl (good _ ha)
      exact .inr (good _ (hs A B (by simpa [cut] using h) ha))
    rw [cut,if_neg he] at h
    exact (D.cover j T A B h).imp (fun t => t.trans (le _ _)) (fun t => t.trans (le _ _))
  have load (j e) : (∑ T, if e ∈ cut i S x j T then D.p j T else 0) ≤ D.b j := by
    refine le_trans (sum_le_sum fun T _ => ?_) (D.load j e)
    have sub : cut i S x j T ⊆ T := by
      unfold cut
      split
      · next h => rw [h.2]; exact erase_subset _ _
      exact Subset.rfl
    by_cases h : e ∈ cut i S x j T
    · simp [h,sub h]
    rw [if_neg h]
    split
    · exact (D.prob j).1 _
    exact le_rfl
  obtain ⟨E,he⟩ := D.move hc (cut i S x) g load mono
    (fun j => (D.base j).trans (le _ _)) cover cap
  have h := hmin E
  rw [he] at h
  exact (D.shorter i S x hp hx).not_ge h

end Gap
end HalfCritical
end

noncomputable section
namespace HalfCritical
open Finset HalfMenus
set_option maxHeartbeats 2000000
variable {n m k : ℕ} {c : ℝ}
namespace Gap
variable (D : Gap n m c)

def busy (i : Fin n) (X : Fin n → Bundle m) (x : Fin m) :=
  ∃ j, j ≠ i ∧ x ∈ X j

def blocks (i : Fin n) (S : Bundle m) (X : Fin n → Bundle m) :=
  apart X ∧ D.W < D.u i S + ∑ j ∈ univ.erase i, D.f j (X j)

lemma hit (i : Fin n) (S : Bundle m) (X Y : Fin n → Bundle m)
    (hx : D.blocks i S X) (hy : D.blocks i S Y) :
    ∃ t ∈ S, busy i X t ∧ busy i Y t := by
  classical
  by_contra! hn
  let free (Z : Fin n → Bundle m) := univ.filter fun t => ¬busy i Z t
  have free_lt (Z) (hz : D.blocks i S Z) : D.f i (free Z) < D.u i S := by
    have hdis (j) (hj : j ≠ i) : Disjoint (free Z) (Z j) :=
      disjoint_left.mpr fun t ht ht' => (mem_filter.mp ht).2 ⟨j,hj,ht'⟩
    exact lt_of_add_lt_add_right ((D.safe_f _ _ Z hz.1 hdis).trans_lt hz.2)
  have hs : S ⊆ free X ∪ free Y := by
    intro t ht
    by_cases h : busy i X t
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hn t ht h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (D.cover i S _ _ hs).elim (free_lt _ hx).not_ge (free_lt _ hy).not_ge

lemma double (hc : 0 ≤ c) (hmin : ∀ E : Gap n m c, length D.p ≤ length E.p)
    (i : Fin n) (S : Bundle m) (x : Fin m) (hp : 0 < D.p i S) (hx : x ∈ S) :
    ∃ X Y, D.blocks i S X ∧ D.blocks i S Y ∧
      ∀ t ∈ S, (busy i X t ∧ busy i Y t) ↔ t = x := by
  obtain ⟨A,B,hsub,ha,hb⟩ := D.no_cut hc hmin i S x hp hx
  unfold safe at ha hb
  push Not at ha hb
  obtain ⟨X,hX,hA,hwX⟩ := ha
  obtain ⟨Y,hY,hB,hwY⟩ := hb
  have uniq (t) (ht : t ∈ S) (h : busy i X t ∧ busy i Y t) : t = x := by
    by_contra hn
    obtain ⟨⟨j,hj,hj'⟩,⟨k,hk,hk'⟩⟩ := h
    rcases mem_union.mp (hsub (mem_erase.mpr ⟨hn,ht⟩)) with h|h
    · exact disjoint_left.mp (hA j hj) h hj'
    exact disjoint_left.mp (hB k hk) h hk'
  obtain ⟨t,ht,hh⟩ := D.hit i S X Y ⟨hX,hwX⟩ ⟨hY,hwY⟩
  exact ⟨X,Y,⟨hX,hwX⟩,⟨hY,hwY⟩,fun s hs =>
    ⟨uniq s hs,fun he => (he.trans (uniq t ht hh).symm) ▸ hh⟩⟩

lemma normal (hc : c ≤ 1) : ∃ E : Gap n m c, E.p = D.p ∧ E.b = D.b ∧ ∀ i, E.f i ∅ = 0 := by
  let f (i) (A) := D.f i A - D.f i ∅
  let u (i) (S) := max (D.u i S - D.f i ∅) 0
  let w := ∑ i, D.f i ∅
  have hn (i A) : 0 ≤ f i A := sub_nonneg.mpr (D.mono i (empty_subset A))
  refine ⟨⟨D.b,D.p,f,u,D.W-w,D.budget,D.total,D.prob,D.load,fun i _ _ h =>
    sub_le_sub (D.mono i h) le_rfl,fun i => hn _ _,fun _ _ => le_max_right _ _,?_,?_,?_⟩,rfl,rfl,
    fun i => sub_self _⟩
  · intro i S A B h
    exact (D.cover i S A B h).imp
      (fun t => max_le (sub_le_sub t le_rfl) (hn i A))
      (fun t => max_le (sub_le_sub t le_rfl) (hn i B))
  · intro X hX
    simp only [f,sum_sub_distrib]
    exact sub_le_sub (D.cap X hX) le_rfl
  · have he : (∑ i, ∑ S, D.u i S * D.p i S) - w ≤ ∑ i, ∑ S, u i S * D.p i S := by
      unfold w
      rw [← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      calc
        _ = ∑ S, (D.u i S - D.f i ∅) * D.p i S := by
          simp_rw [sub_mul,sum_sub_distrib,← mul_sum,(D.prob i).2,mul_one]
        _ ≤ _ := sum_le_sum fun S _ => mul_le_mul_of_nonneg_right
          (le_max_left _ _) ((D.prob i).1 S)
    have hw : 0 ≤ w := sum_nonneg fun i _ => D.base i
    have hpos : 0 < c := by
      have ht : 0 ≤ (∑ i, ∑ S, D.u i S * D.p i S) := sum_nonneg fun i _ =>
        sum_nonneg fun S _ => mul_nonneg (D.nn i S) ((D.prob i).1 S)
      exact pos_of_mul_pos_left ((hw.trans (D.cap (fun _ => ∅)
        (fun _ _ _ => by simp))).trans_lt D.strict) ht
    linarith only [D.strict,mul_le_mul_of_nonneg_left he hpos.le,
      mul_le_mul_of_nonneg_right hc hw]

end Gap
end HalfCritical
end

noncomputable section
namespace HalfCritical
open Finset HalfMenus
set_option maxHeartbeats 2000000
variable {n m k : ℕ} {c : ℝ}
namespace Gap
variable (D : Gap n m c)

lemma restrict (hz : ∀ i, D.f i ∅ = 0) :
    ∃ E : Gap n m c, E.p = D.p ∧ E.b = D.b ∧ (∀ i, E.f i ∅ = 0) ∧
      ∀ i A, ∃ T, 0 < E.p i T ∧ E.f i A = E.f i (A ∩ T) := by
  classical
  let R (i : Fin n) := univ.filter fun S => 0 < D.p i S
  have hn (i : Fin n) : (R i).Nonempty := by
    by_contra h
    have he : (∑ S, D.p i S) = 0 := sum_eq_zero fun S _ =>
      le_antisymm (not_lt.mp (fun ht => h ⟨S,mem_filter.mpr ⟨mem_univ _,ht⟩⟩)) ((D.prob i).1 _)
    rw [(D.prob i).2] at he
    exact one_ne_zero he
  choose t ht hm using fun (i : Fin n) (A : Bundle m) =>
    exists_max_image (R i) (fun T => D.f i (A ∩ T)) (hn i)
  let f (i : Fin n) (A : Bundle m) := D.f i (A ∩ t i A)
  let u (i : Fin n) (S : Bundle m) := if 0 < D.p i S then D.u i S else 0
  have mono (i) : Monotone (f i) := by
    intro A B h
    exact (D.mono i (inter_subset_inter h (Subset.refl (t i A)))).trans (hm i B _ (ht i A))
  have zero (i) : f i ∅ = 0 := by simp [f,hz]
  refine ⟨⟨D.b,D.p,f,u,D.W,D.budget,D.total,D.prob,D.load,mono,fun i => (zero i).ge,
    ?_,?_,?_,?_⟩,rfl,rfl,zero,?_⟩
  · intro i S
    simp only [u]
    split
    · exact D.nn _ _
    exact le_rfl
  · intro i S A B h
    simp only [u]
    split
    · next hp =>
        have hs : S ∈ R i := mem_filter.mpr ⟨mem_univ _,hp⟩
        have hsub : S ⊆ A ∩ S ∪ B ∩ S := by
          intro x hx
          rcases mem_union.mp (h hx) with h|h
          · exact mem_union_left _ (mem_inter.mpr ⟨h,hx⟩)
          exact mem_union_right _ (mem_inter.mpr ⟨h,hx⟩)
        exact (D.cover i S _ _ hsub).imp (fun h => h.trans (hm i A _ hs))
          (fun h => h.trans (hm i B _ hs))
    exact .inl ((zero i).ge.trans (mono i (empty_subset _)))
  · intro X hX
    exact le_trans (sum_le_sum fun i _ => D.mono i inter_subset_left) (D.cap X hX)
  · have he (i S) : u i S * D.p i S = D.u i S * D.p i S := by
      rcases ((D.prob i).1 S).eq_or_lt with hh|hh
      · simp [← hh]
      simp [u,hh]
    simp only [he]
    exact D.strict
  · intro i A
    refine ⟨t i A,(mem_filter.mp (ht i A)).2,le_antisymm ?_ (mono i inter_subset_left)⟩
    simpa only [f,inter_assoc,inter_self] using hm i (A ∩ t i A) _ (ht i A)

lemma positive (hz : ∀ i, D.f i ∅ = 0) : 0 < m := by
  by_contra! h
  have hempty (S : Bundle m) : S = ∅ := by
    ext e
    have := e.isLt
    omega
  have hu (i S) : D.u i S = 0 := by
    have ht := D.cover i S ∅ ∅ (by simp [hempty S])
    rw [hz] at ht
    exact le_antisymm (ht.elim id id) (D.nn i S)
  have ht := D.strict
  simp only [hu,zero_mul,sum_const_zero,mul_zero] at ht
  have hw := D.cap (fun _ => ∅) (fun _ _ _ => by simp)
  simp [hz] at hw
  exact ht.not_ge hw

end Gap
end HalfCritical
end

open Finset

set_option maxHeartbeats 2600000 in
theorem half_bundle_critical_price_obstruction
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (h : ¬ universal_half_bundle_rate c) :
    ∃ (n m : ℕ) (b : Fin n → ℝ) (p f u : Fin n → Finset (Fin m) → ℝ) (W : ℝ) (j : Fin n),
      2 ≤ n ∧ 0 < m ∧ (∀ i, 0 ≤ b i) ∧ (∑ i, b i) = 1 ∧
      (∀ i, p i ∈ Lottery ℝ (Finset (Fin m))) ∧
      (∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i) ∧
      (∀ i, Monotone (f i)) ∧ (∀ i, f i ∅ = 0) ∧ (∀ i S, 0 ≤ u i S) ∧
      (∀ i S A B, S ⊆ A ∪ B → u i S ≤ f i A ∨ u i S ≤ f i B) ∧
      (∀ X : Fin n → Finset (Fin m), (∀ i k, i ≠ k → Disjoint (X i) (X k)) →
        (∑ i, f i (X i)) ≤ W) ∧ W < c * (∑ i, ∑ S, u i S * p i S) ∧
      (univ.filter fun i => 0 < b i).card ≤ m ∧
      (∀ i, i ≠ j → 0 < b i → p i ∅ = 0 ∧
        ∀ S : Finset (Fin m), 2 ≤ S.card → 0 < p i S →
          b i ≤ ∑ T : Finset (Fin m), if 2 ≤ T.card then p i T else 0) ∧
      (∀ i (a : Finset (Fin m) → ℝ), (∀ S, p i S = 0 → a S = 0) →
        (∀ e, (∑ S, if e ∈ S then p i S else 0) = b i →
          (∑ S, if e ∈ S then a S else 0) = 0) →
        (i = j ∨ b i = 0 → (∑ S, a S) = 0) → a = 0) ∧
      (∀ x y : Fin m, x ≠ y → ∃ i, b i < ∑ S, if x ∈ S ∨ y ∈ S then p i S else 0) ∧
      (∀ i A, ∃ T, 0 < p i T ∧ f i A = f i (A ∩ T)) ∧
      ∀ i S, 0 < p i S → ∀ x ∈ S, ∃ X Y : Fin n → Finset (Fin m),
        (∀ a d, a ≠ d → Disjoint (X a) (X d)) ∧
        (∀ a d, a ≠ d → Disjoint (Y a) (Y d)) ∧
        W < u i S + ∑ k ∈ univ.erase i, f k (X k) ∧
        W < u i S + ∑ k ∈ univ.erase i, f k (Y k) ∧
        ∀ t ∈ S, ((∃ k, k ≠ i ∧ t ∈ X k) ∧ (∃ k, k ≠ i ∧ t ∈ Y k)) ↔ t = x := by
  classical
  rw [universal_half_bundle_rate_iff_allocation_prices c hc hc'] at h
  push Not at h
  obtain ⟨n,r,hn,b,p,f,u,hb,hs,hp,hl,hf,hz,hu,hcov,hgap⟩ := h
  let R := univ.filter fun X : Fin n → Finset (Fin r) => HalfCritical.apart X
  have hR : R.Nonempty := ⟨fun _ => ∅,mem_filter.mpr ⟨mem_univ _,fun _ _ _ => by simp⟩⟩
  obtain ⟨X,hX,hmax⟩ := exists_max_image R (fun X => ∑ i, f i (X i)) hR
  have hex : ∃ m, Nonempty (HalfCritical.Gap n m c) :=
    ⟨r,⟨⟨b,p,f,u,(∑ i, f i (X i)),fun i => (hb i).le,hs,hp,hl,hf,fun i => (hz i).ge,hu,hcov,
      fun Y hy => hmax Y (mem_filter.mpr ⟨mem_univ _,hy⟩),hgap X (mem_filter.mp hX).2⟩⟩⟩
  let m := Nat.find hex
  have hm : ∀ k, Nonempty (HalfCritical.Gap n k c) → m ≤ k :=
    fun _ h => Nat.find_min' hex h
  obtain ⟨G⟩ : Nonempty (HalfCritical.Gap n m c) := Nat.find_spec hex
  have hex' : ∃ l, ∃ D : HalfCritical.Gap n m c, HalfCritical.length D.p = l :=
    ⟨_,G,rfl⟩
  obtain ⟨D,hD⟩ := Nat.find_spec hex'
  have hmin (E : HalfCritical.Gap n m c) : HalfCritical.length D.p ≤ HalfCritical.length E.p :=
    hD.le.trans (Nat.find_min' hex' ⟨E,rfl⟩)
  obtain ⟨F,hpF,_,hzF⟩ := D.normal hc'
  have hpos := F.positive hzF
  obtain ⟨d,q,j,hd,hs',hq,hl',hsub,hprice,hcard,hfull,hind⟩ :=
    half_bundle_price_sparse_profile (show 0 < n by omega) hpos F.b F.p F.u F.budget F.total F.prob F.load
  let H : HalfCritical.Gap n m c :=
    ⟨d,q,F.f,F.u,F.W,hd,hs',hq,hl',F.mono,F.base,F.nn,F.cover,F.cap,
      F.strict.trans_le (mul_le_mul_of_nonneg_left hprice hc)⟩
  obtain ⟨E,hpE,hbE,hzE,he⟩ := H.restrict hzF
  change E.p = q at hpE
  change E.b = d at hbE
  have hlen : HalfCritical.length E.p ≤ HalfCritical.length D.p := by
    rw [hpE,← hpF]
    refine sum_le_sum fun i _ => sum_le_sum fun S _ => ?_
    by_cases h : F.p i S = 0
    · simp [h,hsub i S h]
    simp only [h,if_false]
    split
    · exact Nat.zero_le _
    exact le_rfl
  refine ⟨n,m,E.b,E.p,E.f,E.u,E.W,j,hn,hpos,E.budget,E.total,E.prob,E.load,E.mono,hzE,
    E.nn,E.cover,E.cap,E.strict,?_,?_,?_,E.separate hc hm,he,?_⟩
  · rwa [hbE]
  · rwa [hbE,hpE]
  · rwa [hbE,hpE]
  intro i S hS x hx
  obtain ⟨U,V,⟨hU,hu⟩,⟨hV,hv⟩,hcrit⟩ :=
    E.double hc (fun T => hlen.trans (hmin T)) i S x hS hx
  exact ⟨U,V,hU,hV,hu,hv,hcrit⟩
