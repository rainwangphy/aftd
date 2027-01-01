import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrGlobalOrderSuffices
import AFTD.Kb.GameTheoryEconomics.EjrPairWaveBridge
import AFTD.Kb.GameTheoryEconomics.EjrSharedSuffices
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.V

/-!
# not_ejr_global_order

Topic: social_choice   Node: 1c720d68ff5b

Provenance: original. Related work: OP-22, IN-3737. Full-information pair case of arXiv:2007.01795, Section 7.1 Question 2. Compare ejr_pair_wave_bridge and the local restriction in ejr_live_pair_overrun. See experiments 97828, 97830, 97836 and 97837, tool ejr_global_order, and state/campaigns/ejr_committee_monotone_chain_exists/order.md.

For a profile with n voters and m candidates write w for the number of voters of each distinct ballot and C for the multiplicities of candidates approved by exactly a given pair of ballots. Use EJRDeadline.program w C n. It asks for shared count vectors X starting at zero at size zero, satisfying EJRWave.fits at every natural size k. Counts stay within capacities, every pair has at least one endpoint with enough shared hits for the lesser of its capacity and the floor of k times its mass divided by n, and total shared purchases plus singleton lower quota deficits without caps fit k. Go from size k−1 to k by zero or more steps. A step targets an unfilled mixed level already due at k with earliest exact deadline, level divided by pair mass. Buy one copy of any pair that raises this level. Admit only purchases after which the same count vector fits the cost and singleton test at every j≥k and can separately be increased at each j to some vector satisfying EJRWave.fits there. Among admitted purchases maximize the number of newly achieved levels at the first exact deadline where the counts differ, including pair levels up to capacity and all new singleton hits at their own deadlines. Exact ties are free. The following universal claim is false. For all natural n and m and every approval profile A with n positive and at most two distinct approving ballots per candidate, this EJRDeadline.program for EJRWave.counts A, EJRWave.caps A and n exists.
-/

namespace EJRPaths
open Finset EJRWave EJRDeadline
abbrev Row := Fin 5
abbrev V := Row × Fin 4
abbrev Slot := Row × Fin 3
abbrev Y := Slot → ℕ
def wt (b : V) : ℕ := if b.1 = 4 then ![26,14,14,26] b.2 else ![28,14,1,28] b.2
def ends (a : Slot) : Finset V := {(a.1,a.2.castSucc),(a.1,a.2.succ)}
def M (a : Slot) := wt (a.1,a.2.castSucc) + wt (a.1,a.2.succ)
def H (y : Y) (b : V) := ![y (b.1,0), y (b.1,0) + y (b.1,1),
  y (b.1,1) + y (b.1,2), y (b.1,2)] b.2
def L (y : Y) (a : Slot) := max (H y (a.1,a.2.castSucc)) (H y (a.1,a.2.succ))
def cost (y : Y) (k : ℕ) := ∑ b : V, (H y b + 2 * (k * wt b / 364 - H y b))
def OK (y : Y) (k : ℕ) := (∀ a, y a ≤ 1) ∧
  (∀ a, 364 ≤ k * M a → 0 < L y a) ∧ cost y k ≤ 2*k+1
def prefixY (s : Finset Row) : Y := fun a => if a.1 ∈ s ∧ a.2 = 1 then 1 else 0
def Safe (y : Y) (k : ℕ) : Prop := ∀ j ≥ k,
  cost y j ≤ 2*j + 1 ∧ ∃ z : Y, y ≤ z ∧ OK z j
def link {α : Type} [DecidableEq α] (v : V ≃ α) (a : Slot) : Finset α :=
  {(v (a.1,a.2.castSucc)), (v (a.1,a.2.succ))}
def Model {α : Type} [DecidableEq α] (v : V ≃ α) (w : α → ℕ) (C : Load α) : Prop :=
  (∀ b, w (v b) = wt b) ∧
  (∀ a, C (link v a) = 1) ∧ ∀ e, 0 < C e → ∃ a, e = link v a

variable {α : Type} [Fintype α] [DecidableEq α] {v : V ≃ α} {w : α → ℕ} {C x : Load α}
def readY (v : V ≃ α) (x : Load α) : Y := fun a => x (link v a)
omit [Fintype α] in
lemma link_mem (v : V ≃ α) (a : Slot) (b : V) :
    v b ∈ link v a ↔ b ∈ ends a := by simp [link,ends]
lemma link_inj (v : V ≃ α) : Function.Injective (link v) := by
  have aux : ∀ a b : Slot, ends a = ends b → a = b := by decide +kernel
  intro a b eq
  apply aux
  ext c
  rw [← link_mem v, ← link_mem v, eq]
omit [Fintype α] [DecidableEq α] in
lemma link_distinct (v : V ≃ α) (a : Slot) :
    v (a.1,a.2.castSucc) ≠ v (a.1,a.2.succ) := by
  have aux : ∀ j : Fin 3, j.castSucc ≠ j.succ := by decide
  exact fun h => aux a.2 (congrArg Prod.snd (v.injective h))
lemma link_mass (G : Model v w C) (a : Slot) : mass w (link v a) = M a := by
  unfold link mass
  rw [sum_insert (by simpa using link_distinct v a), sum_singleton, G.1, G.1]
  rfl
lemma link_hits (G : Model v w C) (hx : x ≤ C) (b : V) :
    hits x (v b) = H (readY v x) b := by
  have red : hits x (v b) = ∑ a : Slot, if b ∈ ends a then readY v x a else 0 := by
    unfold hits
    rw [← sum_subset (subset_univ (univ.image (link v))) (by
      intro e he he'
      have hz : x e = 0 := by
        by_contra! ne
        obtain ⟨a, rfl⟩ := G.2.2 e ((Nat.pos_of_ne_zero ne).trans_le (hx e))
        exact he' (mem_image_of_mem _ (mem_univ _))
      simp [hz]), sum_image (link_inj v).injOn]
    simp only [link_mem,readY]
  rw [red,Fintype.sum_prod_type,sum_eq_single b.1]
  · rcases b with ⟨i,j⟩
    fin_cases j <;> simp [Fin.sum_univ_three,ends,H]
  · intro i _ hi
    apply sum_eq_zero
    intro j _
    simp [ends,show b ≠ (i,j.castSucc) from fun h => hi (congrArg Prod.fst h.symm),
      show b ≠ (i,j.succ) from fun h => hi (congrArg Prod.fst h.symm)]
  · simp
lemma link_level (G : Model v w C) (hx : x ≤ C) (a : Slot) :
    level x (link v a) = L (readY v x) a := by
  simp [level,link,Finset.sup_insert,link_hits G hx,L]
lemma link_cost (G : Model v w C) (hx : x ≤ C) (j : ℕ) :
    (∑ u : α, (hits x u + 2 * (j * w u / 364 - hits x u))) = cost (readY v x) j := by
  unfold cost
  rw [← Equiv.sum_comp v]
  simp only [link_hits G hx,G.1]

lemma extractOK (G : Model v w C) {j : ℕ} (f : fits w C 364 j x) :
    OK (readY v x) j := by
  have bd : x ≤ C := f.1
  refine ⟨fun a => (bd _).trans (G.2.1 a).le, ?_, (link_cost G bd j).symm.le.trans f.2.2⟩
  intro a h
  obtain ⟨u,hu,need⟩ := f.2.1 (link v a) (by rw [G.2.1]; decide)
  rw [G.2.1, link_mass G] at need
  rw [← link_level G bd]
  exact lt_of_lt_of_le (lt_of_lt_of_le (lt_min (by decide) (Nat.div_pos h (by decide))) need)
    (Finset.le_sup (f := hits x) hu)
omit [Fintype α] in
lemma readLE (G : Model v w C) {z : Load α} (hx : x ≤ C) (h : readY v x ≤ readY v z) :
    x ≤ z := by
  intro e
  by_cases he : 0 < C e
  · obtain ⟨a,rfl⟩ := G.2.2 e he
    exact h a
  · exact (hx e).trans ((le_of_not_gt he).trans (Nat.zero_le _))
lemma toFits (G : Model v w C) (hx : x ≤ C) {j : ℕ} (f : OK (readY v x) j) :
    fits w C 364 j x := by
  refine ⟨hx, ?_, (link_cost G hx j).le.trans f.2.2⟩
  intro e he
  obtain ⟨a,rfl⟩ := G.2.2 e he
  rw [G.2.1, link_mass G]
  have bm : min 1 (j * M a / 364) ≤ L (readY v x) a := by
    by_cases h : 364 ≤ j * M a
    · exact (min_le_left _ _).trans (f.2.1 a h)
    · simp [Nat.div_eq_of_lt (lt_of_not_ge h)]
  unfold L at bm
  rcases le_max_iff.mp bm with h|h
  · refine ⟨v (a.1,a.2.castSucc),mem_insert_self _ _,?_⟩
    rwa [link_hits G hx]
  · refine ⟨v (a.1,a.2.succ),by simp [link],?_⟩
    rwa [link_hits G hx]
lemma toReserve (G : Model v w C) (hx : x ≤ C) (f : Safe (readY v x) 9) :
    reserve w C 364 9 x := by
  intro j hj
  obtain ⟨c, y, h, ok⟩ := f j hj
  let z : Load α := fun e => ∑ a : Slot, if link v a = e then y a else 0
  have hz : readY v z = y := by
    funext b
    simp [z,readY,(link_inj v).eq_iff]
  have hb : z ≤ C := by
    intro e
    by_cases he : 0 < C e
    · obtain ⟨a,rfl⟩ := G.2.2 e he
      change readY v z a ≤ _
      rw [hz,G.2.1]
      exact ok.1 a
    · have hn : ∀ a, link v a ≠ e := by
        rintro a rfl
        rw [G.2.1] at he
        exact he (by decide)
      simp [z, hn]
  exact ⟨(link_cost G hx j).le.trans c,z, readLE G hx (by rwa [hz]),
    toFits G hb (by rwa [hz])⟩
omit [Fintype α] in
lemma buy_le (hx : x ≤ C) {p : EJRWave.Edge α} (h : x p < C p) : buy x p ≤ C := by
  intro e
  by_cases he : e = p
  · subst e; simpa [buy] using h
  · simpa [buy,he] using hx e
lemma read_buy (v : V ≃ α) (x : Load α) (a b : Slot) :
    readY v (buy x (link v a)) b = if b = a then readY v x b + 1 else readY v x b := by
  simp [readY,buy,(link_inj v).eq_iff]

def touches (a b : Slot) : Prop := ∃ u ∈ ends a, u ∈ ends b
instance (a b : Slot) : Decidable (touches a b) := by unfold touches; infer_instance
lemma hitBuy (p : EJRWave.Edge α) (u : α) :
    hits (buy x p) u = hits x u + if u ∈ p then 1 else 0 := by
  have h : (∑ e : EJRWave.Edge α, if e = p ∧ u ∈ p then 1 else 0) =
      (if u ∈ p then 1 else 0 : ℕ) := by by_cases hh : u ∈ p <;> simp [hh]
  rw [← h, hits, hits, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases he : e = p
  · subst e; by_cases hh : u ∈ p <;> simp [buy,hh]
  · simp [buy,he]
lemma raise_iff (G : Model v w C) {a b : Slot} (small : level x (link v a) < C (link v a)) :
    level x (link v a) < level (buy x (link v b)) (link v a) ↔ touches a b := by
  rw [G.2.1] at small
  have z : level x (link v a) = 0 := by omega
  have zero (u : α) (h : u ∈ link v a) : hits x u = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.le_sup (f := hits x) h).trans z.le)
  rw [z]
  constructor
  · intro h
    obtain ⟨u,hu,gt⟩ := Finset.lt_sup_iff.mp h
    obtain ⟨c,rfl⟩ := v.surjective u
    rw [hitBuy,zero _ hu] at gt
    exact ⟨c,(link_mem v a c).mp hu,(link_mem v b c).mp (by by_contra hn; simp [hn] at gt)⟩
  · rintro ⟨u,hu,hb⟩
    apply Finset.lt_sup_iff.mpr
    refine ⟨v u,(link_mem v a u).mpr hu,?_⟩
    rw [hitBuy,if_pos ((link_mem v b u).mpr hb)]
    omega
def unlocked (w : α → ℕ) (C x : Load α) (p : EJRWave.Edge α) (t : ℚ) :=
  (univ.filter (fun e : EJRWave.Edge α =>
    level x e < C e ∧ level x e < level (buy x p) e ∧ later w x e = t))
lemma tinyGain (G : Model v w C) (x : Load α) (p : EJRWave.Edge α) {t : ℚ}
    (ht : t ≤ 1/29) : gain w C x p t = (unlocked w C x p t).card := by
  have empty : (p.filter fun u => ((hits x u : ℚ)+1) / (w u : ℚ) = t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨b,rfl⟩ := v.surjective u
    have bounds : ∀ c, 0 < wt c ∧ wt c ≤ 28 := by decide
    have h := (mem_filter.mp hu).2.le.trans ht
    rw [G.1] at h
    have hl : (0:ℚ) < wt b := by exact_mod_cast (bounds b).1
    have hh : (wt b : ℚ) ≤ 28 := by exact_mod_cast (bounds b).2
    rw [div_le_iff₀ hl] at h
    linarith [Nat.cast_nonneg (α := ℚ) (hits x (v b))]
  unfold gain
  rw [empty,card_empty,add_zero]
  rfl

lemma touchesLeft (i : Row) (a : Slot) :
    touches a (i,0) ↔ a = (i,0) ∨ a = (i,1) := by
  have h : ∀ j : Row, ∀ b : Slot, touches b (j,0) ↔ b = (j,0) ∨ b = (j,1) := by decide +kernel
  exact h i a
lemma touchesMid (i : Row) (a : Slot) :
    touches a (i,1) ↔ a = (i,0) ∨ a = (i,1) ∨ a = (i,2) := by
  have h : ∀ j : Row, ∀ b : Slot,
      touches b (j,1) ↔ b = (j,0) ∨ b = (j,1) ∨ b = (j,2) := by decide +kernel
  exact h i a
lemma middleWins (G : Model v w C) (i : Row) (hi : i ≠ 4)
    (z : level x (link v (i,2)) = 0) :
    better w C x (link v (i,1)) (link v (i,0)) := by
  have at29 : later w x (link v (i,2)) = 1 / 29 := by
    have m29 : M (i,2) = 29 := by simp only [M, wt, if_neg hi]; rfl
    rw [later,z,link_mass G,m29]
    norm_num
  have mono (u : ℚ) :
      unlocked w C x (link v (i,0)) u ⊆ unlocked w C x (link v (i,1)) u := by
    intro e he
    obtain ⟨h,r,t⟩ := (mem_filter.mp he).2
    obtain ⟨a,rfl⟩ := G.2.2 e (Nat.zero_le _ |>.trans_lt h)
    refine mem_filter.mpr ⟨mem_univ _,h,(raise_iff G h).mpr ?_,t⟩
    exact (touchesMid i a).mpr (((touchesLeft i a).mp ((raise_iff G h).mp r)).imp_right Or.inl)
  refine ⟨1/29, ?_, ?_⟩
  · rw [tinyGain G x _ le_rfl, tinyGain G x _ le_rfl]
    apply card_lt_card
    refine ⟨mono _,?_⟩
    intro sub
    have small : level x (link v (i,2)) < C (link v (i,2)) := by rw [z,G.2.1]; decide
    have got : link v (i,2) ∈ unlocked w C x (link v (i,1)) (1/29) :=
      mem_filter.mpr ⟨mem_univ _,small,(raise_iff G small).mpr
        ((touchesMid i _).mpr (Or.inr (Or.inr rfl))), at29⟩
    have bad := (touchesLeft i (i,2)).mp ((raise_iff G small).mp (mem_filter.mp (sub got)).2.2.1)
    simp at bad
  · intro u hu
    rw [tinyGain G x _ hu.le, tinyGain G x _ hu.le]
    apply congrArg Finset.card
    refine Subset.antisymm ?_ (mono u)
    intro e he
    obtain ⟨h,r,t⟩ := (mem_filter.mp he).2
    obtain ⟨a,rfl⟩ := G.2.2 e (Nat.zero_le _ |>.trans_lt h)
    refine mem_filter.mpr ⟨mem_univ _,h,(raise_iff G h).mpr ((touchesLeft i a).mpr ?_),t⟩
    rcases (touchesMid i a).mp ((raise_iff G h).mp r) with q | q | q
    · exact Or.inl q
    · exact Or.inr q
    · subst a
      exact (hu.ne (t.symm.trans at29)).elim


def padRowCost (y : Y) (k : ℕ) (i : Row) :=
  ∑ j : Fin 4, (H y (i,j) + 2 * (k * wt (i,j) / 364 - H y (i,j)))

def padRegular (k : ℕ) :=
  if k < 26 then 2 + 4 * (k * 28 / 364)
  else 2 * (2 * (k * 28 / 364) + k * 14 / 364 + k / 364)

def padLast (k : ℕ) :=
  if k < 14 then 2 else if k < 26 then 4
  else 2 * (2 * (k * 26 / 364) + 2 * (k * 14 / 364))

lemma padRegularCost (y : Y) (k : ℕ) (i : Row) (hi : i ≠ 4)
    (h0 : y (i,0) = 0) (h1 : y (i,1) ≤ 1) (h2 : y (i,2) = 0) :
    padRowCost y k i ≤ padRegular k := by
  have hm : y (i,1) = 0 ∨ y (i,1) = 1 := by omega
  rcases hm with hm | hm <;> by_cases hk : k < 26 <;>
    simp [padRowCost, Fin.sum_univ_four, wt, H, hi, h0, h2, hm, padRegular, hk] <;>
    omega

lemma padLastCost (y : Y) (k : ℕ)
    (hs : (y (4,0) = 0 ∧ y (4,1) = 0 ∧ y (4,2) = 0) ∨
      (k < 14 ∧ y (4,0) = 0 ∧ y (4,1) = 1 ∧ y (4,2) = 0) ∨
      (14 ≤ k ∧ y (4,0) = 1 ∧ y (4,1) = 0 ∧ y (4,2) = 1)) :
    padRowCost y k 4 ≤ padLast k := by
  rcases hs with ⟨h0,h1,h2⟩ | ⟨ht,h0,h1,h2⟩ | ⟨ht,h0,h1,h2⟩ <;>
    simp [padRowCost, Fin.sum_univ_four, wt, H, h0, h1, h2, padLast] <;>
    split_ifs <;> omega

lemma padTotalBound (k : ℕ) (hk : 9 ≤ k) :
    4 * padRegular k + padLast k ≤ 2*k+1 := by
  by_cases h : k < 26
  · simp [padRegular, padLast, h]
    split_ifs <;> omega
  · have h' : ¬ k < 14 := by omega
    simp only [padRegular, padLast, if_neg h, if_neg h']
    linarith only [Nat.div_mul_le_self (k*28) 364, Nat.div_mul_le_self (k*14) 364,
      Nat.div_mul_le_self (k*26) 364, Nat.div_mul_le_self k 364]

lemma padCostBound (y : Y) (k : ℕ) (hk : 9 ≤ k)
    (hr : ∀ i : Row, i ≠ 4 → y (i,0) = 0 ∧ y (i,1) ≤ 1 ∧ y (i,2) = 0)
    (hl : padRowCost y k 4 ≤ padLast k) : cost y k ≤ 2*k+1 := by
  have h (i : Row) (hi : i ≠ 4) : padRowCost y k i ≤ padRegular k :=
    padRegularCost y k i hi (hr i hi).1 (hr i hi).2.1 (hr i hi).2.2
  rw [cost, Fintype.sum_prod_type]
  change (∑ i : Fin 5, padRowCost y k i) ≤ 2*k+1
  rw [Fin.sum_univ_five]
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have ht := padTotalBound k hk
  omega

def padMiddle : Y := fun a => if a.2 = 1 then 1 else 0

def padOuter : Y := fun a =>
  if a.1 = 4 then (if a.2 = 1 then 0 else 1) else padMiddle a

lemma safePrefix (s : Finset Row) (hs : 4 ∉ s) : Safe (prefixY s) 9 := by
  intro k hk
  constructor
  · apply padCostBound _ _ hk
    · intro i _
      simp [prefixY]; split_ifs <;> omega
    · apply padLastCost
      left
      simp [prefixY, hs]
  · by_cases ht : k < 14
    · refine ⟨padMiddle, ?_, ?_, ?_, ?_⟩
      · intro a
        unfold prefixY padMiddle
        split_ifs <;> simp_all
      · decide
      · have hall : ∀ a, 0 < L padMiddle a := by decide
        exact fun a _ => hall a
      · apply padCostBound _ _ hk
        · intro i _
          simp [padMiddle]
        · exact padLastCost _ _ (Or.inr (Or.inl ⟨ht,rfl,rfl,rfl⟩))
    · refine ⟨padOuter, ?_, ?_, ?_, ?_⟩
      · rintro ⟨i,j⟩
        by_cases hi : i = 4
        · subst i
          simp [prefixY, padOuter, hs]
        · simp only [prefixY, padOuter, hi, if_false, padMiddle]
          split_ifs <;> simp_all
      · decide
      · have hall : ∀ a, 0 < L padOuter a := by decide
        exact fun a _ => hall a
      · apply padCostBound _ _ hk
        · intro i hi
          simp [padOuter, padMiddle, hi]
        · exact padLastCost _ _ (Or.inr (Or.inr ⟨Nat.le_of_not_lt ht,rfl,rfl,rfl⟩))

lemma incompatible (y z : Y) (hy : OK y 13) (hz : OK z 14) (hm : y ≤ z)
    (hp : ∀ i : Row, i ≠ 4 → 1 ≤ y (i,1)) : False := by
  let R (x : Y) (k : ℕ) (i : Row) :=
    ∑ j : Fin 4, (H x (i,j) + 2 * (k * wt (i,j) / 364 - H x (i,j)))
  have bill (x : Y) (k : ℕ) (i : Row) :
      2 * (x (i,0) + x (i,1) + x (i,2)) +
        2 * (k * wt (i,0) / 364 - x (i,0)) +
        2 * (k * wt (i,3) / 364 - x (i,2)) ≤ R x k i := by
    dsimp only [R]
    rw [Fin.sum_univ_four]
    change _ ≤
      (x (i,0) + 2 * (k * wt (i,0) / 364 - x (i,0))) +
      (x (i,0) + x (i,1) + 2 * (k * wt (i,1) / 364 - (x (i,0) + x (i,1)))) +
      (x (i,1) + x (i,2) + 2 * (k * wt (i,2) / 364 - (x (i,1) + x (i,2)))) +
      (x (i,2) + 2 * (k * wt (i,3) / 364 - x (i,2)))
    omega
  have leaf (x : Y) (k : ℕ) (i : Row)
      (hl : 364 ≤ k * wt (i,0)) (hr : 364 ≤ k * wt (i,3)) :
      4 + 2 * x (i,1) ≤ R x k i := by
    have hb := bill x k i
    omega
  have first (x : Y) (k : ℕ) (hk : 13 ≤ k) (hx : y ≤ x) :
      24 + R x k 4 ≤ cost x k := by
    have six (i : Row) (hi : i ≠ 4) : 6 ≤ R x k i := by
      have h₀ : wt (i,0) = 28 := by simp only [wt, if_neg hi]; rfl
      have h₃ : wt (i,3) = 28 := by simp only [wt, if_neg hi]; rfl
      have hs := leaf x k i (by rw [h₀]; omega) (by rw [h₃]; omega)
      have hmid := (hp i hi).trans (hx (i,1))
      omega
    have h₀ := six 0 (by decide)
    have h₁ := six 1 (by decide)
    have h₂ := six 2 (by decide)
    have h₃ := six 3 (by decide)
    unfold cost
    rw [Fintype.sum_prod_type]
    change _ ≤ ∑ i : Row, R x k i
    rw [Fin.sum_univ_five]
    omega
  have h13 := (first y 13 le_rfl le_rfl).trans hy.2.2
  have h14 := (first z 14 (by decide) hm).trans hz.2.2
  have early := bill y 13 4
  have late := leaf z 14 4 (by decide) (by decide)
  have left := hy.2.1 (4,0) (by decide)
  have right := hy.2.1 (4,2) (by decide)
  change 0 < max (y (4,0)) (y (4,0) + y (4,1)) at left
  change 0 < max (y (4,1) + y (4,2)) (y (4,2)) at right
  rw [max_eq_right (Nat.le_add_right _ _)] at left
  rw [max_eq_left (Nat.le_add_left _ _)] at right
  have mid : y (4,1) ≤ z (4,1) := hm (4,1)
  omega


lemma realization :
    ∃ (A : Fin 364 → Finset (Fin 15)) (v : V ≃ Atom A),
      Model v (counts A) (caps A) ∧
      ∀ c : Fin 15, ((Finset.univ.filter fun i => c ∈ A i).image A).card ≤ 2 := by
  classical
  have pos : ∀ b : V, 0 < wt b := by decide
  have total : (∑ b : V, wt b) = 364 := by
    rw [Fintype.sum_prod_type]
    decide
  let p : Fin 364 ≃ (Σ b : V, Fin (wt b)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin, total])
  let q : Fin 15 ≃ Slot := Fintype.equivOfCardEq (by
    simp [Slot, Row, Fintype.card_prod])
  let S (b : V) := univ.filter fun c : Fin 15 => b ∈ ends (q c)
  have sinj : Function.Injective S := by
    rintro ⟨i,u⟩ ⟨j,z⟩ h
    have test (a : Slot) : (i,u) ∈ ends a ↔ (j,z) ∈ ends a := by
      have eq : q.symm a ∈ S (i,u) ↔ q.symm a ∈ S (j,z) := by rw [h]
      simpa only [S, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] using eq
    have inc : ∀ t : Fin 4, ∃ r : Fin 3, t = r.castSucc ∨ t = r.succ := by decide
    obtain ⟨r,hr⟩ := inc u
    have mem : (j,z) ∈ ends (i,r) := (test (i,r)).mp (by
      simpa only [ends,mem_insert,mem_singleton,Prod.mk.injEq,eq_self_iff_true,true_and] using hr)
    have ji : j = i := by
      simp only [ends,mem_insert,mem_singleton,Prod.mk.injEq] at mem
      exact mem.elim And.left And.left
    subst j
    have sep : ∀ a b : Fin 4, (∀ k : Fin 3,
        (a = k.castSucc ∨ a = k.succ) ↔ (b = k.castSucc ∨ b = k.succ)) → a = b := by
      decide
    have uz : u = z := sep u z fun k => by
      simpa only [ends,mem_insert,mem_singleton,Prod.mk.injEq,eq_self_iff_true,true_and] using test (i,k)
    rw [uz]
  let A := fun i : Fin 364 => S (p i).1
  let rep := fun b : V => p.symm ⟨b,⟨0,pos b⟩⟩
  have arep (b : V) : A (rep b) = S b := by
    simp only [A, rep, Equiv.apply_symm_apply]
  let f : V → Atom A := fun b => ⟨S b, mem_image.mpr ⟨rep b, mem_univ _, arep b⟩⟩
  have onto : Function.Surjective f := by
    rintro ⟨s,hs⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp hs
    exact ⟨(p i).1, Subtype.ext hi⟩
  let v : V ≃ Atom A := Equiv.ofBijective f
    ⟨fun _ _ eq => sinj (congrArg (fun u : Atom A => u.val) eq), onto⟩
  have atEq (i : Fin 364) : ballotAt A i = v (p i).1 := Subtype.ext rfl
  have count (b : V) : counts A (v b) = wt b := by
    let g : Fin (wt b) ↪ Fin 364 :=
      ⟨fun k => p.symm ⟨b,k⟩, fun k l h => by
        have he : (⟨b,k⟩ : Σ a : V, Fin (wt a)) = ⟨b,l⟩ := p.symm.injective h
        exact eq_of_heq (Sigma.mk.inj he).2⟩
    have eq : EJRShared.voters A (v b).val = univ.map g := by
      ext i
      simp only [EJRShared.voters,mem_filter,mem_univ,true_and,mem_map]
      change S (p i).1 = S b ↔ ∃ k : Fin (wt b), p.symm ⟨b,k⟩ = i
      constructor
      · intro h
        have he := sinj h
        obtain ⟨a,k,hp⟩ : ∃ a : V, ∃ k : Fin (wt a), p i = ⟨a,k⟩ :=
          ⟨(p i).1,(p i).2,rfl⟩
        rw [hp] at he
        change a = b at he
        subst a
        exact ⟨k,(congrArg p.symm hp.symm).trans (p.symm_apply_apply i)⟩
      · rintro ⟨k,rfl⟩
        rw [p.apply_symm_apply]
    rw [counts, eq, card_map, card_univ, Fintype.card_fin]
  have back (c : Fin 15) : backing A c = link v (q c) := by
    ext t
    obtain ⟨b,rfl⟩ := v.surjective t
    have h : v b ∈ backing A c ↔ b ∈ ends (q c) := by
      constructor
      · intro hb
        obtain ⟨i, hi, he⟩ := mem_image.mp hb
        rw [atEq] at he
        rw [← v.injective he]
        exact (mem_filter.mp (mem_filter.mp hi).2).2
      · intro hb
        refine mem_image.mpr ⟨rep b, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [arep]
          exact mem_filter.mpr ⟨mem_univ _, hb⟩
        · rw [atEq]
          simp only [rep,Equiv.apply_symm_apply]
    rw [h]
    exact (link_mem v _ _).symm
  have lc (a : Slot) : (link v a).card = 2 := by
    apply Finset.card_pair
    intro h
    have he : a.2.castSucc = a.2.succ := congrArg Prod.snd (v.injective h)
    have hn : ∀ r : Fin 3, r.castSucc ≠ r.succ := by decide
    exact hn _ he
  have raw (c : Fin 15) : ((univ.filter fun i => c ∈ A i).image A).card = 2 := by
    rw [← backing_card, back, lc]
  have pub (c : Fin 15) : c ∈ EJRShared.publicSet A := by
    have h : 1 < ((univ.filter fun i => c ∈ A i).image A).card := by rw [raw]; decide
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,i,j,hne,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
  refine ⟨A,v,⟨count,?_,?_⟩, fun c => (raw c).le⟩
  · intro a
    have eq : pool A (link v a) = {q.symm a} := by
      ext c
      simp only [pool,mem_filter,pub,lc,back,mem_singleton,true_and]
      exact (link_inj v).eq_iff.trans (q.eq_symm_apply.symm)
    rw [caps, eq, card_singleton]
  · intro e he
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (pool A e).card from he)
    exact ⟨q c,(mem_filter.mp hc).2.2.symm.trans (back c)⟩

def stage (v : V ≃ α) (C x : Load α) : Prop :=
  x ≤ C ∧ ∃ s : Finset Row, 4 ∉ s ∧ readY v x = prefixY s
lemma advance (G : Model v w C) {k : ℕ} (hk : k ≤ 9)
    {z : Load α} (st : stage v C x) (h : step w C 364 k x z) : stage v C z := by
  obtain ⟨hx,s,hs,hread⟩ := st
  obtain ⟨e,p,small,due,_,ha,best,rfl⟩ := h
  obtain ⟨⟨i,j⟩,rfl⟩ := G.2.2 e ((Nat.zero_le _).trans_lt small)
  have early : 364 ≤ k * M (i,j) := by
    rw [link_mass G] at due
    omega
  have first : ∀ a : Slot, 364 ≤ 9 * M a → a.1 ≠ 4 ∧ a.2 = 0 := by decide
  obtain ⟨hi,hj⟩ := first (i,j) (early.trans (Nat.mul_le_mul_right _ hk))
  change i ≠ 4 at hi
  change j = 0 at hj
  subst j
  have m42 : M (i,0) = 42 := by simp only [M,wt,if_neg hi]; rfl
  rw [m42] at early
  have h9 : k = 9 := by omega
  subst k
  have fresh : i ∉ s := by
    intro hin
    have h0 : 1 ≤ L (prefixY s) (i,0) := by
      change 1 ≤ max (prefixY s (i,0)) (prefixY s (i,0) + prefixY s (i,1))
      simp [prefixY,hin]
    rw [link_level G hx,hread,G.2.1] at small
    exact (not_lt_of_ge h0) small
  have may : x (link v (i,1)) < C (link v (i,1)) := by
    change readY v x (i,1) < _
    rw [hread,G.2.1]
    simp [prefixY,fresh]
  have bd := buy_le hx may
  have upd : readY v (buy x (link v (i,1))) = prefixY (insert i s) := by
    funext a
    rw [read_buy,hread]
    rcases a with ⟨r,d⟩
    by_cases hr : r = i
    · subst r; simp [prefixY,fresh]
    · simp [prefixY,hr]
  have ns : 4 ∉ insert i s := by simp [Ne.symm hi,hs]
  have alt : allowed w C 364 9 x (link v (i,0)) (link v (i,1)) := by
    refine ⟨may, (raise_iff G small).mpr ((touchesMid i _).mpr (Or.inl rfl)), toReserve G bd ?_⟩
    rw [upd]
    exact safePrefix _ ns
  obtain ⟨a,rfl⟩ := G.2.2 p ((Nat.zero_le _).trans_lt ha.1)
  have touch : touches a (i,0) := by
    obtain ⟨t,h₁,h₂⟩ := (raise_iff G small).mp ha.2.1
    exact ⟨t,h₂,h₁⟩
  rcases (touchesLeft i a).mp touch with rfl|rfl
  · exfalso
    apply best _ alt
    apply middleWins G i hi
    rw [link_level G hx,hread]
    change max (prefixY s (i,1) + prefixY s (i,2)) (prefixY s (i,2)) = 0
    simp [prefixY,fresh]
  · exact ⟨bd,_,ns,upd⟩

lemma failure (G : Model v w C) (h : program w C 364) : False := by
  obtain ⟨X,start,run,good⟩ := h
  have mono : Monotone X := by
    apply monotone_nat_of_le_succ
    intro k
    have r := run k
    generalize X (k+1) = b at r ⊢
    induction r with
    | refl => exact le_rfl
    | tail _ ha ih =>
      obtain ⟨_,p,_,_,_,_,_,rfl⟩ := ha
      apply ih.trans
      intro e
      unfold buy
      split
      · exact Nat.le_succ _
      · exact le_rfl
  have before (k : ℕ) (hk : k ≤ 9) : stage v C (X k) := by
    induction k with
    | zero =>
      rw [start]
      exact ⟨fun e => Nat.zero_le _,∅,by simp,by funext a; simp [readY,prefixY]⟩
    | succ k ih =>
      have prev := ih (by omega)
      have r := run k
      generalize X (k+1) = b at r ⊢
      induction r with
      | refl => exact prev
      | tail _ ha ih' => exact advance G hk ih' ha
  obtain ⟨_,s,_,hs⟩ := before 9 le_rfl
  have ninth := extractOK G (good 9)
  rw [hs] at ninth
  refine incompatible _ _ (extractOK G (good 13)) (extractOK G (good 14))
    (fun a => mono (by decide : 13 ≤ 14) (link v a)) ?_
  intro i hi
  have m42 : M (i,0) = 42 := by simp only [M,wt,if_neg hi]; rfl
  have need := ninth.2.1 (i,0) (by rw [m42]; decide)
  change 0 < max (prefixY s (i,0)) (prefixY s (i,0) + prefixY s (i,1)) at need
  refine le_trans ?_ (mono (by decide : 9 ≤ 13) (link v (i,1)))
  change 1 ≤ readY v (X 9) (i,1)
  rw [hs]
  have hz : prefixY s (i,0) = 0 := by simp [prefixY]
  omega
end EJRPaths

theorem not_ejr_global_order :
    ¬ (∀ {n m : ℕ} (A : Fin n → Finset (Fin m)), 0 < n →
    (∀ c : Fin m, ((Finset.univ.filter fun i => c ∈ A i).image A).card ≤ 2) →
    EJRDeadline.program (EJRWave.counts A) (EJRWave.caps A) n) := by
  intro h
  obtain ⟨A,v,G,two⟩ := EJRPaths.realization
  exact EJRPaths.failure G (h A (by decide) two)
