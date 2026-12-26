import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ordinal_ef1_online_policy_upper

Topic: fair_division   Node: 8970cca858ba

Provenance: helper lemma. step towards ordinal_ef1_batch_recourse_tight

There exists an online causal policy mapping order embeddings to round word allocations with at most C * h * sqrt(T) recourse per step.
-/

open Finset
namespace OrdinalArrivalSweep

variable {n m q h r T : ℕ}

-- A raw word is locally injective over each interval avoiding the marks.
structure Frame (n m : ℕ) where
  word : Fin m → Fin n
  marks : Finset (Fin m)
  clean : ∀ i j : Fin m, i < j → j.val < i.val + n →
    (∀ k ∈ marks, i ≤ k → k ≤ j → False) → word i ≠ word j

def base (hn : 0 < n) (i : Fin m) : Fin n := ⟨i.val % n, Nat.mod_lt _ hn⟩

lemma base_ne (hn : 0 < n) {i j : Fin m} (ij : i < j) (near : j.val < i.val + n) :
    base hn i ≠ base hn j := by
  intro he
  have e : i.val ≡ j.val [MOD n] := Fin.mk.inj he
  exact near.not_ge (e.add_le_of_lt ij)

-- At output, repaint each round containing a mark.
def dirty (z : Frame n m) : Finset (Fin m) :=
  univ.filter fun i => i.val / n ∈ z.marks.image (fun j => j.val / n)

lemma dirty_card (hn : 0 < n) (z : Frame n m) :
    (dirty z).card ≤ z.marks.card * n := by
  calc
    _ ≤ ((z.marks.image (fun j => j.val / n)) ×ˢ range n).card := by
      apply card_le_card_of_injOn (fun i => (i.val / n, i.val % n))
      · intro i hi
        exact mem_product.mpr ⟨(mem_filter.mp hi).2, mem_range.mpr (Nat.mod_lt _ hn)⟩
      · intro i _ j _ e
        obtain ⟨hd, hm⟩ := Prod.mk.inj e
        apply Fin.ext
        rw [← Nat.div_add_mod i.val n, hd, hm, Nat.div_add_mod]
    _ ≤ _ := by rw [card_product, card_range]; exact Nat.mul_le_mul_right _ card_image_le

def repair (hn : 0 < n) (z : Frame n m) (i : Fin m) : Fin n :=
  if i ∈ dirty z then base hn i else z.word i

lemma repair_ne (hn : 0 < n) (z : Frame n m) {i j : Fin m}
    (ij : i < j) (hd : i.val / n = j.val / n) :
    repair hn z i ≠ repair hn z j := by
  have near : j.val < i.val + n := by
    have hi := Nat.div_add_mod i.val n
    have hj := Nat.div_add_mod j.val n
    have hj' := Nat.mod_lt j.val hn
    rw [hd] at hi
    omega
  have iffdirty : i ∈ dirty z ↔ j ∈ dirty z := by simp [dirty, hd]
  unfold repair
  by_cases h : i ∈ dirty z
  · rw [if_pos h, if_pos (iffdirty.mp h)]
    exact base_ne hn ij near
  rw [if_neg h, if_neg (mt iffdirty.mpr h)]
  apply z.clean i j ij near
  intro k hk ik kj
  apply h
  have he : k.val / n = i.val / n :=
    le_antisymm ((Nat.div_le_div_right kj).trans_eq hd.symm) (Nat.div_le_div_right ik)
  exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨k, hk, he⟩⟩

lemma valid (hn : 0 < n) (z : Frame n m) (i j : Fin m)
    (hd : i.val / n = j.val / n) (e : repair hn z i = repair hn z j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (repair_ne hn z h hd e)
  · exact h
  · exact False.elim (repair_ne hn z h hd.symm e.symm)

lemma forward (f : Fin m ↪o Fin q) (i : Fin m) : i.val ≤ (f i).val := by
  rw [← Fin.card_Iio, ← Fin.card_Iio]
  apply card_le_card_of_injOn f _ f.injective.injOn
  intro a ha
  exact mem_Iio.mpr (f.strictMono (mem_Iio.mp ha))

lemma spaced (f : Fin m ↪o Fin q) (i j : Fin m) :
    j.val - i.val ≤ (f j).val - (f i).val := by
  rw [← Fin.card_Ico, ← Fin.card_Ico]
  apply card_le_card_of_injOn f _ f.injective.injOn
  intro a ha
  obtain ⟨l,u⟩ := mem_Ico.mp ha
  exact mem_Ico.mpr ⟨f.monotone l, f.strictMono u⟩

-- Sweep the half-open interval [l,u), marking the two cuts and all arrivals.
def extra (f : Fin m ↪o Fin q) (l u : ℕ) : Finset (Fin q) :=
  (univ \ univ.image f) ∪ (univ.filter fun i => i.val = l ∨ i.val = u)

lemma extra_card (f : Fin m ↪o Fin q) (l u : ℕ) :
    (extra f l u).card ≤ q - m + 2 := by
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add
  · rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ f.injective]
    simp
  · calc
      _ ≤ (insert l ({u} : Finset ℕ)).card := by
        apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
        intro i hi
        simpa using (mem_filter.mp hi).2
      _ ≤ _ := card_le_two

def update (z : Frame n m) (f : Fin m ↪o Fin q) (l u : ℕ) : Finset (Fin q) :=
  ((z.marks.image f).filter fun j => j.val < l ∨ u ≤ j.val) ∪ extra f l u

noncomputable def paint (hn : 0 < n) (z : Frame n m) (f : Fin m ↪o Fin q)
    (l u : ℕ) (i : Fin q) : Fin n :=
  if l ≤ i.val ∧ i.val < u then base hn i
  else if h : ∃ a, f a = i then z.word h.choose else base hn i

lemma paint_old (hn : 0 < n) (z : Frame n m) (f : Fin m ↪o Fin q)
    (l u : ℕ) (i : Fin m) (outside : ¬(l ≤ (f i).val ∧ (f i).val < u)) :
    paint hn z f l u (f i) = z.word i := by
  have h : ∃ a, f a = f i := ⟨i,rfl⟩
  rw [paint, if_neg outside, dif_pos h, f.injective h.choose_spec]

noncomputable def advance (hn : 0 < n) (z : Frame n m) (f : Fin m ↪o Fin q)
    (l u : ℕ) : Frame n q where
  word := paint hn z f l u
  marks := update z f l u
  clean := by
    intro i j ij near safe
    have clear : ∀ k : Fin q, i ≤ k → k ≤ j → k ∉ extra f l u :=
      fun k ik kj hk => safe k (mem_union.mpr (.inr hk)) ik kj
    have noCut : ∀ c : ℕ, c = l ∨ c = u → i.val ≤ c → c ≤ j.val → False := by
      intro c hc low high
      let k : Fin q := ⟨c, lt_of_le_of_lt high j.isLt⟩
      exact clear k low high (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ k, hc⟩)))
    have sepL : l ≤ i.val ∨ j.val < l := by
      by_cases h : l ≤ i.val
      · exact .inl h
      · exact .inr (lt_of_not_ge (noCut l (.inl rfl) (le_of_not_ge h)))
    have sepU : u ≤ i.val ∨ j.val < u := by
      by_cases h : u ≤ i.val
      · exact .inl h
      · exact .inr (lt_of_not_ge (noCut u (.inr rfl) (le_of_not_ge h)))
    by_cases inside : l ≤ i.val ∧ j.val < u
    · have hi : l ≤ i.val ∧ i.val < u := by omega
      have hj : l ≤ j.val ∧ j.val < u := by omega
      rw [paint, if_pos hi, paint, if_pos hj]
      exact base_ne hn ij near
    have out : j.val < l ∨ u ≤ i.val := by
      rcases sepL with hl | hl
      · exact .inr (sepU.resolve_right (fun hu => inside ⟨hl, hu⟩))
      · exact .inl hl
    have old : ∀ k : Fin q, i ≤ k → k ≤ j → ∃ a, f a = k := by
      intro k ik kj
      by_contra hh
      apply clear k ik kj
      apply mem_union.mpr
      left
      exact mem_sdiff.mpr ⟨mem_univ k, fun hc =>
        let ⟨a,_,e⟩ := mem_image.mp hc
        hh ⟨a,e⟩⟩
    obtain ⟨a,rfl⟩ := old i le_rfl ij.le
    obtain ⟨b,rfl⟩ := old j ij.le le_rfl
    rw [paint_old hn z f l u a (by omega), paint_old hn z f l u b (by omega)]
    have ab : a < b := f.lt_iff_lt.mp ij
    have gap := spaced f a b
    apply z.clean a b ab (by omega)
    intro k hk ak kb
    have ha := f.monotone ak
    have hb := f.monotone kb
    apply safe (f k) _ ha hb
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_image_of_mem f hk, by omega⟩))

-- The sweep may add at most h+2 marks. Before the new front, surviving
-- old marks must come from before the old front, since ranks never decrease.
def before (s : Finset (Fin m)) (l : ℕ) := s.filter fun i => i.val < l

lemma update_card (z : Frame n m) (f : Fin m ↪o Fin q) (l u : ℕ) :
    (update z f l u).card ≤ z.marks.card + (q-m+2) := by
  unfold update
  exact (card_union_le _ _).trans
    (Nat.add_le_add ((card_filter_le _ _).trans card_image_le) (extra_card f l u))

lemma before_update (z : Frame n m) (f : Fin m ↪o Fin q) (l u : ℕ) :
    (before (update z f l u) u).card ≤ (before z.marks l).card + (q-m+2) := by
  have sub : before (update z f l u) u ⊆ (before z.marks l).image f ∪ extra f l u := by
    intro i hi
    obtain ⟨hm,hu⟩ := mem_filter.mp hi
    rcases mem_union.mp hm with h | h
    · obtain ⟨hp,ho⟩ := mem_filter.mp h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      have hl := ho.resolve_right hu.not_ge
      exact mem_union.mpr (.inl (mem_image_of_mem f
        (mem_filter.mpr ⟨ha, lt_of_le_of_lt (forward f a) hl⟩)))
    · exact mem_union.mpr (.inr h)
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le (extra_card f l u)))

noncomputable def sweep (hn : 0 < n) (z : Frame n m) (f : Fin m ↪o Fin q) (h r k : ℕ) :=
  advance hn z f (k * (r*h)) ((k+1) * (r*h))

def Good (z : Frame n m) (h r k : ℕ) : Prop :=
  z.marks.card ≤ (r+k) * (h+2) ∧
  (before z.marks (k * (r*h))).card ≤ k * (h+2)

lemma sweep_good (hn : 0 < n) {z : Frame n m} {k : ℕ}
    (ok : Good z h r k) (f : Fin m ↪o Fin q) (grow : q - m = h) :
    Good (sweep hn z f h r k) h r (k+1) := by
  have a := update_card z f (k*(r*h)) ((k+1)*(r*h))
  have b := before_update z f (k*(r*h)) ((k+1)*(r*h))
  rw [grow] at a b
  constructor
  · rw [← Nat.add_assoc, Nat.succ_mul]
    exact a.trans (Nat.add_le_add ok.1 le_rfl)
  · rw [show (k+1)*(h+2) = k*(h+2)+(h+2) by rw [Nat.succ_mul]]
    exact b.trans (Nat.add_le_add ok.2 le_rfl)

lemma reset {z : Frame n m} (ok : Good z h r r) (covered : m ≤ r*(r*h)) :
    Good z h r 0 := by
  have all : before z.marks (r*(r*h)) = z.marks :=
    filter_true_of_mem (fun i _ => lt_of_lt_of_le i.isLt covered)
  have small := ok.2
  rw [all] at small
  exact ⟨by simpa using small, by simp [before]⟩

def start (hn : 0 < n) (h : ℕ) : Frame n (0*h) where
  word := base hn
  marks := ∅
  clean := fun _ _ ij near _ => base_ne hn ij near

abbrev History (T h : ℕ) := (t : Fin T) → (Fin (t.val * h) ↪o Fin ((t.val + 1) * h))

noncomputable def state (hn : 0 < n) (r : ℕ) (f : History T h) :
    (t : ℕ) → t ≤ T → Frame n (t*h) :=
  Nat.rec (motive := fun t => t ≤ T → Frame n (t*h))
    (fun _ => start hn h)
    (fun t prior ht => sweep hn (prior (Nat.le_of_succ_le ht)) (f ⟨t,ht⟩) h r (t % r))

lemma state_succ (hn : 0 < n) (r : ℕ) (f : History T h) (t : ℕ) (ht : t+1 ≤ T) :
    state hn r f (t+1) ht =
      sweep hn (state hn r f t (Nat.le_of_succ_le ht)) (f ⟨t,ht⟩) h r (t % r) := rfl

lemma causal (hn : 0 < n) (r : ℕ) (f g : History T h) (t : ℕ) (ht : t ≤ T)
    (agree : ∀ s : Fin T, s.val < t → f s = g s) :
    state hn r f t ht = state hn r g t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (Nat.le_of_succ_le ht) (fun s hs => agree s (Nat.lt_succ_of_lt hs))
    rw [state_succ, state_succ, prev, agree ⟨t,ht⟩ (Nat.lt_succ_self _)]

lemma state_good (hn : 0 < n) (hr : 0 < r) (size : T ≤ r*r)
    (f : History T h) (t : ℕ) (ht : t ≤ T) : Good (state hn r f t ht) h r (t % r) := by
  induction t with
  | zero =>
    change Good (start hn h) h r (0 % r)
    simp [Good, start, before]
  | succ t ih =>
    rw [state_succ, ← Nat.mod_add_mod t r 1]
    have grow : (t+1)*h - t*h = h := by rw [Nat.succ_mul]; omega
    have next := sweep_good hn (ih (Nat.le_of_succ_le ht)) (f ⟨t,ht⟩) grow
    rcases (Nat.succ_le_of_lt (Nat.mod_lt t hr)).eq_or_lt with endSweep | more
    · change t % r + 1 = r at endSweep
      rw [endSweep, Nat.mod_self]
      refine reset ?_ (show (t+1)*h ≤ r*(r*h) by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (ht.trans size))
      rw [endSweep] at next
      exact next
    · rw [Nat.mod_eq_of_lt more]
      exact next

lemma state_card (hn : 0 < n) (hr : 0 < r) (size : T ≤ r*r)
    (f : History T h) (t : ℕ) (ht : t ≤ T) :
    (state hn r f t ht).marks.card ≤ (2*r)*(h+2) := by
  have modlt := Nat.mod_lt t hr
  exact (state_good hn hr size f t ht).1.trans (Nat.mul_le_mul_right _ (by omega))

-- Only the sweep and the two output repairs can change old colors.
lemma charge (hn : 0 < n) (z : Frame n m) (f : Fin m ↪o Fin q) (l u : ℕ) :
    (univ.filter fun i : Fin m =>
      repair hn (advance hn z f l u) (f i) ≠ repair hn z i).card ≤
      z.marks.card * n + ((advance hn z f l u).marks.card * n + (u-l)) := by
  let w := advance hn z f l u
  let band := univ.filter (fun i : Fin q => l ≤ i.val ∧ i.val < u)
  let hit := univ.filter (fun i : Fin m => f i ∈ dirty w ∪ band)
  have small : band.card ≤ u-l := by
    rw [← Nat.card_Ico]
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro i hi
    exact mem_Ico.mpr (mem_filter.mp hi).2
  have cost : hit.card ≤ (dirty w ∪ band).card := by
    apply card_le_card_of_injOn f _ f.injective.injOn
    exact fun _ hi => (mem_filter.mp hi).2
  refine le_trans (b := (dirty z ∪ hit).card) (card_le_card ?_)
    ((card_union_le _ _).trans (Nat.add_le_add (dirty_card hn z)
      (cost.trans ((card_union_le _ _).trans (Nat.add_le_add (dirty_card hn w) small)))))
  intro i hi
  by_cases bad : i ∈ dirty z
  · exact mem_union.mpr (.inl bad)
  apply mem_union.mpr
  right
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  by_contra avoid
  have clean : f i ∉ dirty w := fun h' => avoid (mem_union.mpr (.inl h'))
  have outside : ¬(l ≤ (f i).val ∧ (f i).val < u) :=
    fun h' => avoid (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, h'⟩)))
  apply (mem_filter.mp hi).2
  change repair hn w (f i) = repair hn z i
  rw [repair, if_neg clean, repair, if_neg bad]
  exact paint_old hn z f l u i outside

lemma per_step (hn : 0 < n) (hr : 0 < r) (size : T ≤ r*r) (hh : 1 ≤ h)
    (f : History T h) (t : Fin T) :
    (univ.filter fun i : Fin (t.val*h) =>
      repair hn (state hn r f (t.val+1) t.isLt) (f t i) ≠
      repair hn (state hn r f t.val t.isLt.le) i).card ≤ (12*n+1)*h*r := by
  let k := t.val % r
  let z := state hn r f t.val t.isLt.le
  let w := state hn r f (t.val+1) t.isLt
  have a : z.marks.card ≤ (2*r)*(3*h) :=
    (state_card hn hr size f _ _).trans (Nat.mul_le_mul_left _ (by omega))
  have b : w.marks.card ≤ (2*r)*(3*h) :=
    (state_card hn hr size f _ _).trans (Nat.mul_le_mul_left _ (by omega))
  calc
    _ ≤ z.marks.card*n + (w.marks.card*n + ((k+1)*(r*h) - k*(r*h))) :=
      charge hn z (f t) (k*(r*h)) ((k+1)*(r*h))
    _ ≤ (2*r)*(3*h)*n + ((2*r)*(3*h)*n + r*h) :=
      Nat.add_le_add (Nat.mul_le_mul_right n a)
        (Nat.add_le_add (Nat.mul_le_mul_right n b) (by rw [Nat.succ_mul]; omega))
    _ = _ := by ring

end OrdinalArrivalSweep
open OrdinalArrivalSweep

/-- Online causal policy maintaining an ordinal EF1 round word with O(h * sqrt(T)) recourse per step. -/
theorem ordinal_ef1_online_policy_upper :
    ∀ n : ℕ, 2 ≤ n →
      ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ,
        ∀ T : ℕ, T₀ ≤ T → ∀ h : ℕ, 1 ≤ h →
          ∃ π : ((t : Fin T) → (Fin (t.val * h) ↪o Fin ((t.val + 1) * h))) →
                 ((t : Fin (T + 1)) → (Fin (t.val * h) → Fin n)),
            (∀ (f g : (t : Fin T) → (Fin (t.val * h) ↪o Fin ((t.val + 1) * h))) (t : Fin (T + 1)),
              (∀ s : Fin T, s.val < t.val → f s = g s) → π f t = π g t) ∧
            (∀ f (t : Fin (T + 1)) (i j : Fin (t.val * h)),
              i.val / n = j.val / n → π f t i = π f t j → i = j) ∧
            ∀ (f : (t : Fin T) → (Fin (t.val * h) ↪o Fin ((t.val + 1) * h))) (t : Fin T),
              ((Finset.univ.filter (fun i : Fin (t.val * h) =>
                π f ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ (f t i) ≠
                π f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i)).card : ℝ) ≤
                C * (h : ℝ) * Real.sqrt (T : ℝ) := by
  intro n hn
  have pos : 0 < n := by omega
  refine ⟨(12*(n:ℝ)+1)*2, by positivity, 1, ?_⟩
  intro T hT h hh
  let r := Nat.sqrt T + 1
  have hr : 0 < r := Nat.succ_pos _
  have size : T ≤ r*r := (Nat.lt_succ_sqrt T).le
  have bound : (r:ℝ) ≤ 2 * Real.sqrt (T:ℝ) := by
    have one : (1:ℝ) ≤ Real.sqrt (T:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hT)
    unfold r
    push_cast
    linarith [Real.nat_sqrt_le_real_sqrt (a := T)]
  refine ⟨fun f t => repair pos (state pos r f t.val (Nat.le_of_lt_succ t.isLt)), ?_, ?_, ?_⟩
  · intro f g t eq
    exact congrArg (repair pos) (causal pos r f g t.val (Nat.le_of_lt_succ t.isLt) eq)
  · intro f t i j
    exact valid pos _ i j
  · intro f t
    apply le_trans (b := (((12*n+1)*h*r : ℕ) : ℝ))
    · exact Nat.cast_le.mpr (per_step pos hr size hh f t)
    · push_cast
      calc
        _ ≤ (12*(n:ℝ)+1) * h * (2 * Real.sqrt (T:ℝ)) :=
          mul_le_mul_of_nonneg_left bound (by positivity)
        _ = _ := by ring
