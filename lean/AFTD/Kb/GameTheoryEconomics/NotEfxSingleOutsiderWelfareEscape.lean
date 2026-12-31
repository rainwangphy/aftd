import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# not_efx_single_outsider_welfare_escape

Topic: fair_division   Node: d2fe625b3347

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. Open test of N24 against N29–30 with one outsider. The first line of the stage 2 brief, reserved for review before stage 3. The condition best controls coordinatewise improvements alone. No conclusion of complete EFX is assumed.

Negation of the following assertion. For n≥5, positive additive values with every row normalized to total one and distinct subset sums, zero floors, and a legal regular table X satisfying EfxReach.best, suppose that some good is unused and there is exactly one agent outside the reachable group. Then some legal table has a larger sum of regular utilities, or the same sum and a larger vacant slot in cardinality.
-/

namespace EfxPay

open Finset

def seed (r : Fin 11 → ℕ) (g : Fin 11) : ℕ := 2048 * r g + 2 ^ g.val

def seedSum (r : Fin 11 → ℕ) (S : Finset (Fin 11)) : ℕ := ∑ g ∈ S, seed r g

noncomputable def seedUnit (r : Fin 11 → ℕ) (g : Fin 11) : ℝ :=
  (seed r g : ℝ) / (seedSum r univ : ℝ)

lemma seedDenPos (r : Fin 11 → ℕ) : 0 < (seedSum r univ : ℝ) := by
  have h : 0 < seedSum r univ := by
    apply Finset.sum_pos _ univ_nonempty
    intro g _
    unfold seed
    positivity
  exact_mod_cast h

lemma seedPos (r : Fin 11 → ℕ) (g : Fin 11) : 0 < seedUnit r g := by
  apply div_pos _ (seedDenPos r)
  unfold seed
  positivity

lemma seedVal (r : Fin 11 → ℕ) (S : Finset (Fin 11)) :
    additive_valuation (seedUnit r) S = (seedSum r S : ℝ) / (seedSum r univ : ℝ) := by
  simp only [additive_valuation, seedUnit, seedSum, Nat.cast_sum, Finset.sum_div]

lemma seedNorm (r : Fin 11 → ℕ) : additive_valuation (seedUnit r) univ = 1 := by
  rw [seedVal, div_self (seedDenPos r).ne']

lemma seedLE (r : Fin 11 → ℕ) (S T : Finset (Fin 11)) :
    additive_valuation (seedUnit r) S ≤ additive_valuation (seedUnit r) T ↔
      seedSum r S ≤ seedSum r T := by
  rw [seedVal, seedVal, div_le_div_iff_of_pos_right (seedDenPos r), Nat.cast_le]

def seedCode (S : Finset (Fin 11)) : ℕ := ∑ g ∈ S, (2 : ℕ) ^ g.val

lemma seedForm (r : Fin 11 → ℕ) (S : Finset (Fin 11)) :
    seedSum r S = 2048 * (∑ g ∈ S, r g) + seedCode S := by
  simp only [seedSum, seed, seedCode, sum_add_distrib, mul_sum]

lemma seedCodeBound (S : Finset (Fin 11)) : seedCode S < 2048 :=
  lt_of_le_of_lt (show seedCode S ≤ seedCode univ from
    sum_le_sum_of_subset (subset_univ S)) (by decide)

lemma seedInj (r : Fin 11 → ℕ) : Function.Injective (additive_valuation (seedUnit r)) := by
  intro S T h
  have h' := Nat.le_antisymm ((seedLE r S T).mp h.le) ((seedLE r T S).mp h.ge)
  rw [seedForm, seedForm] at h'
  have hs := seedCodeBound S
  have ht := seedCodeBound T
  have he : seedCode S = seedCode T := by omega
  apply Finset.image_injective (show Function.Injective (fun x : Fin 11 => x.val)
    from Fin.val_injective)
  apply Finset.geomSum_injective (n := 2) (by norm_num)
  change (∑ g ∈ S.image Fin.val, (2 : ℕ) ^ g) = ∑ g ∈ T.image Fin.val, (2 : ℕ) ^ g
  rw [sum_image (fun _ _ _ _ h => Fin.ext h), sum_image (fun _ _ _ _ h => Fin.ext h)]
  exact he

end EfxPay

namespace EfxPay
open Finset
variable {n m : ℕ}

noncomputable def W (u : Fin n → Fin m → ℝ) (e : Fin n) (Y : EfxReach.Table n m) : ℝ :=
  ∑ i ∈ univ.erase e, additive_valuation (u i) (Y i)

def optimal (u : Fin n → Fin m → ℝ) (e : Fin n) (X : EfxReach.Table n m) : Prop :=
  ∀ Y : EfxReach.Table n m, EfxReach.legal u (fun _ => 0) e Y →
    W u e X ≤ W u e Y → W u e Y ≤ W u e X ∧ (Y e).card ≤ (X e).card

variable {u : Fin n → Fin m → ℝ} {e : Fin n} {X : EfxReach.Table n m}

lemma best_of_optimal (h : optimal u e X) : EfxReach.best u (fun _ => 0) e X := by
  intro Y hy gain
  have ge (i) (hi : i ∈ univ.erase e) := gain i (mem_erase.mp hi).1
  have ge' : W u e X ≤ W u e Y := sum_le_sum ge
  obtain ⟨le, card⟩ := h Y hy ge'
  refine ⟨fun i hi => ?_, card⟩
  by_contra! hh
  have lt : W u e X < W u e Y := sum_lt_sum ge ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩, hh⟩
  exact (not_lt_of_ge le) lt

lemma no_escape (h : optimal u e X) :
    ¬ (∃ Y : EfxReach.Table n m, EfxReach.legal u (fun _ => 0) e Y ∧
      (W u e X < W u e Y ∨ (W u e X = W u e Y ∧ (X e).card < (Y e).card))) := by
  rintro ⟨Y, hy, lt | ⟨eq, bigger⟩⟩
  · exact (not_lt_of_ge (h Y hy lt.le).1) lt
  · exact (not_lt_of_ge (h Y hy eq.le).2) bigger

end EfxPay

namespace EfxPay
open Finset

abbrev G := Fin 11
abbrev I := Fin 5
abbrev T := EfxReach.Table 5 11

-- The four regular rows are numbered 1,2,3,4. Slot zero is the vacancy.
def row : I → G → ℕ :=
  ![![847,800,56,800,56,8,604,376,376,80,8],
    ![616,610,604,610,604,311,281,32,32,0,311],
    ![0,2005,2006,0,0,0,0,0,0,0,0],
    ![0,0,0,2005,2006,0,0,0,0,0,0],
    ![1,1,1,1,1,996,1004,673,673,3,657]]
noncomputable def u (i : I) := seedUnit (row i)
def old : T := ![{7,8,9},{0},{1,2},{3,4},{5,6}]

def denom : ℕ := 8216575
def rate (i : I) : ℕ := if i = 0 then 0 else 1
def price (i : I) (g : G) : ℕ := seed (row i) g * rate i
def worth (Y : T) : ℕ := ∑ i, ∑ g ∈ Y i, price i g
def pay (Y : T) (g : G) : ℕ := ∑ i, if g ∈ Y i then price i g else 0
def top : G → I := ![1,2,2,3,3,4,4,4,4,4,4]
def cap (g : G) : ℕ := price (top g) g
def stock : List G := [1,2,3,4,0,6,5,10,7,8,9]
def budget : ℕ := (∑ g, cap g) - worth old

end EfxPay

namespace EfxPay
open Finset

lemma hall (Y : T) (hY : EfxReach.legal u (fun _ => 0) 0 Y)
    (S : Finset I) (h0 : 0 ∈ S) :
    ∃ i ∈ S, ∃ j : I, (j = 0 ∨ j ∉ S) ∧ efx_slot_accepts u (fun _ => 0) Y univ i (Y j) := by
  obtain ⟨p, hp⟩ := hY.2.2
  by_cases sub : S.image p ⊆ S
  · have eq : S.image p = S :=
      eq_of_subset_of_card_le sub (card_image_of_injective S p.injective).ge
    have mem : (0 : I) ∈ S.image p := by rw [eq]; exact h0
    obtain ⟨i, hi, he⟩ := mem_image.mp mem
    exact ⟨i, hi, p i, Or.inl he, hp i⟩
  · obtain ⟨j, hj, outside⟩ := not_subset.mp sub
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact ⟨i, hi, p i, Or.inr outside, hp i⟩

end EfxPay

namespace EfxPay
open Finset

lemma startDiag (i : I) :
    efx_slot_accepts u (fun _ => 0) old univ i (old i) := by
  have test : ∀ a j : I, ∀ g ∈ old j,
      seedSum (row a) ((old j).erase g) ≤ seedSum (row a) (old a) := by decide
  constructor
  · unfold additive_valuation
    exact sum_nonneg fun g _ => (seedPos (row i) g).le
  · intro j _ g hg
    exact (seedLE (row i) _ _).mpr (test i j g hg)

lemma startLegal : EfxReach.legal u (fun _ => 0) 0 old := by
  refine ⟨?_, fun i _ => startDiag i, Equiv.refl I, fun i => startDiag i⟩
  unfold is_partial_allocation
  decide

lemma startSpare : (EfxReach.spare old).Nonempty := ⟨10, by decide⟩

lemma startInside (j : I) (hj : j ≠ 4) :
    j ∈ EfxReach.group u (fun _ => 0) old 0 := by
  have h0 := EfxReach.inside u (fun _ => 0) old 0
  by_cases h : j = 0
  · subst j
    exact h0
  have test : ∀ a : I, a ≠ 4 → seedSum (row 0) (old 0) ≤ seedSum (row 0) (old a) :=
    by decide
  have hx : efx_slot_accepts u (fun _ => 0) old univ 0 (old j) :=
    EfxReach.transfer u (fun _ => 0) old (startDiag 0)
      ((seedLE (row 0) _ _).mpr (test j hj))
  exact EfxReach.stable u (fun _ => 0) old 0 0 h0 j h
    (EfxReach.restrict u (fun _ => 0) old 0 hx)

lemma startOutside : (4 : I) ∉ EfxReach.group u (fun _ => 0) old 0 := by
  have test : ∀ i : I, i ≠ 4 →
      seedSum (row i) (old 4) < seedSum (row i) ((old 2).erase 2) ∨
      seedSum (row i) (old 4) < seedSum (row i) ((old 3).erase 4) := by decide
  have hc : EfxReach.closed u (fun _ => 0) old 0 (univ.erase 4) := by
    intro i hi j _ h
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro he
    subst j
    rcases test i (mem_erase.mp hi).1 with h2 | h3
    · exact (not_le_of_gt h2) ((seedLE (row i) _ _).mp
        (h.2 2 (by decide) 2 (by decide)))
    · exact (not_le_of_gt h3) ((seedLE (row i) _ _).mp
        (h.2 3 (by decide) 4 (by decide)))
  classical
  intro h
  unfold EfxReach.group at h
  exact (notMem_erase (4 : I) univ) ((mem_filter.mp h).2 (univ.erase 4) (by decide) hc)

lemma startGroup : univ \ EfxReach.group u (fun _ => 0) old 0 = {4} := by
  ext j
  constructor
  · intro h
    apply mem_singleton.mpr
    by_contra hj
    exact (mem_sdiff.mp h).2 (startInside j hj)
  · intro h
    obtain rfl := mem_singleton.mp h
    exact mem_sdiff.mpr ⟨mem_univ _, startOutside⟩

end EfxPay

namespace EfxPay
open Finset

-- A prefix supplies a lower bound on deletion tests. Even giving all remaining
-- goods U to a proposed seat must cover the bound for an agent to sit there.
def bar (Y : T) (i : I) : ℕ :=
  univ.sup fun k => (Y k).sup fun g => seedSum (row i) ((Y k).erase g)
def canSit (Y : T) (U : Finset G) (i j : I) : Prop :=
  bar Y i ≤ seedSum (row i) (Y j) + seedSum (row i) U
instance (Y : T) (U : Finset G) (i j : I) : Decidable (canSit Y U i j) := by
  unfold canSit
  infer_instance

def cross (Y : T) (U : Finset G) (S : Finset I) : Prop :=
  ∃ i ∈ S, ∃ j : I, (j = 0 ∨ j ∉ S) ∧ canSit Y U i j
instance (Y : T) (U : Finset G) (S : Finset I) : Decidable (cross Y U S) := by
  unfold cross
  infer_instance

def possible (Y : T) (U : Finset G) : Prop :=
  canSit Y U 1 1 ∧ canSit Y U 4 4 ∧ canSit Y U 2 2 ∧ canSit Y U 3 3 ∧
    cross Y U univ ∧ cross Y U {0,1,2,3} ∧ cross Y U {0,4}
instance (Y : T) (U : Finset G) : Decidable (possible Y U) := by
  unfold possible
  infer_instance

def put (Y : T) (i : I) (g : G) : T :=
  fun j => if i = j then insert g (Y j) else Y j

-- n is the remaining affordable loss from the per-good upper bound.
-- The first child leaves g unused. The other five assign g, including to slot zero.
def search : List G → T → ℕ → Bool
  | [], Y, _ => decide (¬ possible Y ∅ ∨ ∀ i, Y i = old i)
  | g :: gs, Y, n =>
    decide (¬ possible Y (g :: gs).toFinset) ||
      ((decide (n < cap g) || search gs Y (n - cap g)) &&
        decide (∀ i : I, n + price i g < cap g ∨
          search gs (put Y i g) (n + price i g - cap g) = true))
end EfxPay

namespace EfxPay
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma exhausted : search stock (fun _ => ∅) budget = true := by decide +kernel
end EfxPay

namespace EfxPay
open Finset

lemma row_value (i : I) (hi : i ≠ 0) (S : Finset G) :
    (↑(∑ g ∈ S, price i g) : ℝ) =
      additive_valuation (u i) S * (denom : ℝ) := by
  have tab : ∀ j : I, j ≠ 0 → seedSum (row j) univ * rate j = denom := by decide
  have hD : (denom : ℝ) = (seedSum (row i) univ : ℝ) * (rate i : ℝ) := by
    exact_mod_cast (tab i hi).symm
  unfold u price
  rw [← sum_mul, seedVal, Nat.cast_mul, hD, ← mul_assoc,
    div_mul_cancel₀ _ (seedDenPos _).ne']
  rfl

lemma scaled (Y : T) : (worth Y : ℝ) = W u 0 Y * (denom : ℝ) := by
  unfold W worth
  rw [← add_sum_erase _ _ (mem_univ (0 : I))]
  have h : ∑ g ∈ Y 0, price 0 g = 0 := by simp [price, rate]
  rw [h, zero_add, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun i hi => row_value i (mem_erase.mp hi).1 _

lemma as_pay (Y : T) : ∑ g, pay Y g = worth Y := by
  unfold pay worth
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  simp

lemma pay_at (Y : T) (dis : is_partial_allocation Y)
    (g : G) (i : I) (hi : g ∈ Y i) : pay Y g = price i g := by
  unfold pay
  rw [sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    exact if_neg (show g ∉ Y j from fun hj => disjoint_left.mp (dis j i hji) hj hi)
  · simp

lemma pay_none (Y : T) (g : G) (h : ¬ ∃ i, g ∈ Y i) : pay Y g = 0 := by
  push Not at h
  simp [pay, h]

lemma within_cap (Y : T) (dis : is_partial_allocation Y) (g : G) :
    pay Y g ≤ cap g := by
  have tab : ∀ a : I, ∀ b : G, price a b ≤ cap b := by decide
  by_cases h : ∃ i, g ∈ Y i
  · obtain ⟨i, hi⟩ := h
    rw [pay_at Y dis g i hi]
    exact tab _ _
  · rw [pay_none Y g h]
    exact Nat.zero_le _

end EfxPay

namespace EfxPay
open Finset

def cut (Y : T) (U : Finset G) : T := fun i => Y i \ U

lemma cut_value (Y : T) (U : Finset G) (i j : I) :
    seedSum (row i) (Y j) ≤ seedSum (row i) (cut Y U j) + seedSum (row i) U := by
  have sub : Y j ⊆ cut Y U j ∪ U := by
    intro g h
    by_cases h' : g ∈ U
    · exact mem_union_right _ h'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,h'⟩)
  unfold seedSum
  rw [← sum_union (show Disjoint (cut Y U j) U from sdiff_disjoint)]
  exact sum_le_sum_of_subset sub

lemma possible_of_legal (Y : T) (ok : EfxReach.legal u (fun _ => 0) 0 Y)
    (U : Finset G) : possible (cut Y U) U := by
  have test (i j : I) (h : efx_slot_accepts u (fun _ => 0) Y univ i (Y j)) :
      canSit (cut Y U) U i j := by
    unfold canSit bar
    apply Finset.sup_le_iff.mpr
    intro k _
    apply Finset.sup_le_iff.mpr
    intro g hg
    have hg' := (mem_sdiff.mp hg).1
    have h₁ := (seedLE (row i) _ _).mp (h.2 k (mem_univ _) g hg')
    refine le_trans ?_ (h₁.trans (cut_value Y U i j))
    apply sum_le_sum_of_subset
    intro a ha
    obtain ⟨ne, ha⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨ne, (mem_sdiff.mp ha).1⟩
  have reg (i : I) (hi : i ≠ 0) := test i i (ok.2.1 i hi)
  have gate (S : Finset I) (hs : 0 ∈ S) : cross (cut Y U) U S := by
    obtain ⟨i, hi, j, hj, ha⟩ := hall Y ok S hs
    exact ⟨i, hi, j, hj, test i j ha⟩
  exact ⟨reg 1 (by decide), reg 4 (by decide), reg 2 (by decide), reg 3 (by decide),
    gate _ (by decide), gate _ (by decide), gate _ (by decide)⟩

lemma cut_put (Y : T) (dis : is_partial_allocation Y)
    (g : G) (U : Finset G) (hg : g ∉ U) (i : I) (hi : g ∈ Y i) :
    put (cut Y (insert g U)) i g = cut Y U := by
  funext j
  by_cases eq : i = j
  · subst j
    ext a
    by_cases e : a = g <;> simp [put, cut, e, hg, hi]
  · have hj : g ∉ Y j := fun h => disjoint_left.mp (dis i j eq) hi h
    ext a
    by_cases e : a = g <;> simp [put, cut, eq, e, hj]

lemma cut_skip (Y : T) (g : G) (U : Finset G) (h : ¬ ∃ i, g ∈ Y i) :
    cut Y (insert g U) = cut Y U := by
  push Not at h
  funext j
  ext a
  by_cases e : a = g <;> simp [cut, e, h]
end EfxPay

namespace EfxPay
open Finset

-- Follow the branch of a putative competitor Y. The charges for the remaining
-- goods plus its final surplus must fit the residual budget n.
lemma follow (Y : T) (ok : EfxReach.legal u (fun _ => 0) 0 Y)
    (good : worth old ≤ worth Y) (L : List G) (nd : L.Nodup) (n : ℕ)
    (bal : worth old + n + ∑ g ∈ L.toFinset, pay Y g =
      worth Y + ∑ g ∈ L.toFinset, cap g)
    (cert : search L (cut Y L.toFinset) n = true) : Y = old := by
  induction L generalizing n with
  | nil =>
    have possible' := possible_of_legal Y ok ∅
    simp only [List.toFinset_nil, search] at cert
    have eq := (of_decide_eq_true cert).resolve_left (not_not.mpr possible')
    exact funext (fun i => by simpa [cut] using eq i)
  | cons g L ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nd
    have hg : g ∉ L.toFinset := by simpa using fresh
    have safe := possible_of_legal Y ok (g :: L).toFinset
    rw [search, Bool.or_eq_true, decide_eq_true_eq] at cert
    have edges := cert.resolve_left (not_not.mpr safe)
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      List.toFinset_cons] at edges
    rw [List.toFinset_cons, sum_insert hg, sum_insert hg] at bal
    have bound : ∑ a ∈ L.toFinset, pay Y a ≤ ∑ a ∈ L.toFinset, cap a :=
      sum_le_sum fun a _ => within_cap Y ok.1 a
    by_cases own : ∃ i, g ∈ Y i
    · obtain ⟨i, hi⟩ := own
      rw [pay_at Y ok.1 g i hi] at bal
      have nxt := (edges.2 i).resolve_left (by omega)
      rw [cut_put Y ok.1 g _ hg i hi] at nxt
      exact ih nodup _ (by omega) nxt
    · rw [pay_none Y g own] at bal
      have nxt := edges.1.resolve_left (by omega)
      rw [cut_skip Y g _ own] at nxt
      exact ih nodup _ (by omega) nxt
end EfxPay

namespace EfxPay
open Finset

lemma unique (Y : T) (ok : EfxReach.legal u (fun _ => 0) 0 Y)
    (h : W u 0 old ≤ W u 0 Y) : Y = old := by
  have good : worth old ≤ worth Y := by
    rw [← Nat.cast_le (α := ℝ), scaled, scaled]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have stock_all : stock.toFinset = univ := by decide
  apply follow Y ok good stock (by decide) budget
  · rw [stock_all, as_pay]
    have bd : worth old ≤ ∑ g, cap g := by
      rw [← as_pay]
      exact sum_le_sum fun g _ => within_cap old startLegal.1 g
    unfold budget
    omega
  · rw [stock_all, show cut Y univ = (fun _ => ∅) from by funext i; simp [cut]]
    exact exhausted

lemma optimum : optimal u 0 old := by
  intro Y ok h
  rw [unique Y ok h]
  exact ⟨le_rfl, le_rfl⟩
end EfxPay

namespace EfxPay
open Finset

-- This particular profile also admits a complete EFX allocation.
def full : T := ![{3,8,9,10},{0,1},{2,7},{4},{5,6}]

lemma complete : ∃ σ : G → I, is_efx_goods u σ := by
  have diag (i : I) : efx_slot_accepts u (fun _ => 0) full univ i (full i) := by
    have test : ∀ a j : I, ∀ g ∈ full j,
        seedSum (row a) ((full j).erase g) ≤ seedSum (row a) (full a) := by decide
    exact ⟨sum_nonneg fun g _ => (seedPos (row i) g).le,
      fun j _ g hg => (seedLE (row i) _ _).mpr (test i j g hg)⟩
  have ok : EfxReach.legal u (fun _ => 0) 0 full :=
    ⟨by unfold is_partial_allocation; decide, fun i _ => diag i, Equiv.refl I, diag⟩
  obtain ⟨σ,h,_⟩ := EfxReach.covers u (fun _ => 0) 0 ok (by decide)
  exact ⟨σ,h⟩
end EfxPay

theorem not_efx_single_outsider_welfare_escape :
    ¬ (∀ (n m : ℕ) (u : Fin n → Fin m → ℝ) (e o : Fin n) (X : EfxReach.Table n m),
      5 ≤ n → (∀ i g, 0 < u i g) → (∀ i, additive_valuation (u i) Finset.univ = 1) →
      (∀ i, Function.Injective (additive_valuation (u i))) →
      EfxReach.legal u (fun _ => 0) e X → EfxReach.best u (fun _ => 0) e X →
      (EfxReach.spare X).Nonempty → Finset.univ \ EfxReach.group u (fun _ => 0) X e = {o} →
      let W := fun Y : EfxReach.Table n m =>
        ∑ i ∈ Finset.univ.erase e, additive_valuation (u i) (Y i)
      ∃ Y : EfxReach.Table n m, EfxReach.legal u (fun _ => 0) e Y ∧
        (W X < W Y ∨ (W X = W Y ∧ (X e).card < (Y e).card))) := by
  intro escape
  exact EfxPay.no_escape EfxPay.optimum
    (escape 5 11 EfxPay.u 0 4 EfxPay.old (by decide)
      (fun i => EfxPay.seedPos (EfxPay.row i))
      (fun i => EfxPay.seedNorm (EfxPay.row i))
      (fun i => EfxPay.seedInj (EfxPay.row i))
      EfxPay.startLegal (EfxPay.best_of_optimal EfxPay.optimum)
      EfxPay.startSpare EfxPay.startGroup)
