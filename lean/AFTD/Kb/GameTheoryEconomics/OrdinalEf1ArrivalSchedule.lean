import AFTD.Prelude

/-!
# ordinal_ef1_arrival_schedule

Topic: fair_division   Node: 2c59b8a66d89

Provenance: helper lemma. Step towards ordinal_ef1_adversary_lower for OP-4470. Adapted from the disjoint comparison method and arrival construction in the OP-4259 technique note.

For n at least two and positive r and h, there are strictly increasing rank maps adding at most h to each old rank. After 2nr² steps they realize r epochs of 2nr+r steps, each with hr ordered disjoint bins fitting the current size. In epoch k each bin has width 2nr+k before its middle insertion and gains one position at local rank nr. Its origin advances by one in each of the first and last nr steps of the epoch.
-/

namespace OrdinalEF1Schedule
open Finset

set_option maxHeartbeats 800000

-- In the middle part of an epoch, groups of h consecutive bins are processed in order.
private def groups (a r s : ℕ) : ℕ := min r (s-a)

private def frontCount (a r k s : ℕ) : ℕ := k*(2*a) + (s - groups a r s)

private def origin (a r h k s b : ℕ) : ℕ :=
  frontCount a r k s + b*(2*a+k) + min b (groups a r s*h)

private theorem day {r h b : ℕ} (a : ℕ) (hh : 1 ≤ h) (hb : b < h*r) :
    a ≤ a+b/h ∧ a+b/h < a+r := by
  rw [Nat.mul_comm] at hb
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ((Nat.div_lt_iff_lt_mul hh).mpr hb) a⟩

private theorem consecutive {r h b : ℕ} (a k s : ℕ) (hh : 1 ≤ h) (hb : b < h*r) :
    origin a r h k s b + (2*a+k+(if a+b/h < s then 1 else 0)) =
      origin a r h k s (b+1) := by
  have hd := day a hh hb
  have he : b < groups a r s*h ↔ a+b/h < s := by
    rw [← Nat.div_lt_iff_lt_mul hh]
    unfold groups
    omega
  unfold origin
  rw [Nat.succ_mul b]
  split <;> omega

private theorem origin_mono (a r h k s : ℕ) : Monotone (origin a r h k s) := by
  intro b b' hb
  have := Nat.mul_le_mul_right (2*a+k) hb
  unfold origin
  omega

private theorem fits (a r h k s : ℕ) (hh : 1 ≤ h) :
    origin a r h k s (h*r) ≤ (2*a*r+k*(a+r+a)+s)*h := by
  let u := groups a r s
  have hu : u ≤ s := by unfold u groups; omega
  have hc : frontCount a r k s ≤ (k*(2*a)+(s-u))*h :=
    Nat.le_mul_of_pos_right _ hh
  calc
    _ ≤ (k*(2*a)+(s-u))*h + h*r*(2*a+k) + u*h :=
      Nat.add_le_add (Nat.add_le_add_right hc _) (min_le_right _ _)
    _ = (2*a*r+k*(a+r+a)+((s-u)+u))*h := by ring
    _ = _ := by rw [Nat.sub_add_cancel hu]

private theorem shift {a r s : ℕ} (h k b : ℕ) (hf : s < a ∨ a+r ≤ s) :
    origin a r h k (s+1) b = origin a r h k s b + 1 := by
  have he : groups a r (s+1) = groups a r s := by unfold groups; omega
  have hg : groups a r s ≤ s := by unfold groups; omega
  unfold origin frontCount
  rw [he]
  omega

-- Rank maps count the cuts at or before the old rank.
private def insertions (P w a x h : ℕ) (i : ℕ) : ℕ :=
  i + ((range h).filter fun j => P+(x+j)*w+x+a ≤ i).card

private theorem inserts_ok (P w a x h : ℕ) :
    StrictMono (insertions P w a x h) ∧ (∀ i, insertions P w a x h i ≤ i+h) := by
  constructor
  · intro i j hij
    apply Nat.add_lt_add_of_lt_of_le hij
    apply card_le_card
    intro u hu
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.trans hij.le⟩
  · intro i
    unfold insertions
    exact Nat.add_le_add_left ((card_filter_le _ _).trans (card_range h).le) i

private theorem inserted (P w a x h b i : ℕ) (ha : 1 ≤ a) (hw : a ≤ w) (hi : i ≤ w) :
    insertions P w a x h (P+b*w+min b x+i) =
      P+b*w+min b (x+h) + (i + if (x ≤ b ∧ b < x+h) ∧ a ≤ i then 1 else 0) := by
  have he : ((range h).filter fun j => P+(x+j)*w+x+a ≤ P+b*w+min b x+i) =
      range (min h (b+(if a ≤ i then 1 else 0)-x)) := by
    ext j
    simp only [mem_filter, mem_range]
    rcases lt_trichotomy b (x+j) with hlt | heq | hgt
    · have hm := Nat.mul_le_mul_right w (show b+1 ≤ x+j from hlt)
      rw [Nat.succ_mul] at hm
      split <;> omega
    · rw [heq]
      split <;> omega
    · have hm := Nat.mul_le_mul_right w (show x+j+1 ≤ b from hgt)
      rw [Nat.succ_mul] at hm
      split <;> omega
  unfold insertions
  rw [he, card_range]
  split_ifs <;> omega

private def step (a r h k s : ℕ) : ℕ → ℕ :=
  if s < a ∨ a+r ≤ s then fun i => i+1
  else insertions (frontCount a r k s) (2*a+k) a (groups a r s*h) h

private theorem step_ok (a r h k s : ℕ) (hh : 1 ≤ h) :
    StrictMono (step a r h k s) ∧ (∀ i, step a r h k s i ≤ i+h) := by
  unfold step
  split
  · exact ⟨fun _ _ hlt => Nat.succ_lt_succ hlt, fun i => Nat.add_le_add_left hh i⟩
  · exact inserts_ok _ _ _ _ _

private theorem transport {a r h b : ℕ} (k s i : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hb : b < h*r) (hi : i < 2*a+k+(if a+b/h < s then 1 else 0)) :
    step a r h k s (origin a r h k s b+i) =
      origin a r h k (s+1) b + (i + if s = a+b/h ∧ a ≤ i then 1 else 0) := by
  unfold step
  split
  · next hf =>
      have hd := day a hh hb
      rw [shift h k b hf, if_neg (show ¬ (s = a+b/h ∧ a ≤ i) by omega)]
      simp only [Nat.add_zero]
      omega
  · next hf =>
      have hq : groups a r (s+1) = groups a r s + 1 := by unfold groups; omega
      have hP : frontCount a r k (s+1) = frontCount a r k s := by unfold frontCount; rw [hq]; omega
      have he : s = a+b/h ↔ groups a r s*h ≤ b ∧ b < groups a r s*h+h := by
        have h₁ : groups a r s ≤ b/h ↔ groups a r s*h ≤ b := Nat.le_div_iff_mul_le hh
        have h₂ : b/h < groups a r s+1 ↔ b < groups a r s*h+h := by
          rw [Nat.div_lt_iff_lt_mul hh, Nat.succ_mul]
        have hx : groups a r s = s-a := by unfold groups; omega
        omega
      unfold origin
      rw [hP, hq, Nat.succ_mul (groups a r s)]
      simp only [he]
      apply inserted (frontCount a r k s) (2*a+k) a (groups a r s*h) h b i ha (by omega)
      split at hi <;> omega

private def stream (a r h t : ℕ) : ℕ → ℕ :=
  if t < 2*a*r then id
  else step a r h ((t-2*a*r)/(a+r+a)) ((t-2*a*r)%(a+r+a))

private theorem stream_ok (a r h t : ℕ) (hh : 1 ≤ h) :
    StrictMono (stream a r h t) ∧ (∀ i, stream a r h t i ≤ i+h) := by
  unfold stream
  split
  · exact ⟨strictMono_id, fun i => Nat.le_add_right i h⟩
  · exact step_ok _ _ _ _ _ hh

private theorem stream_at (a r h k s : ℕ) (hs : s < a+r+a) :
    stream a r h (2*a*r+k*(a+r+a)+s) = step a r h k s := by
  let D := a+r+a
  have ht : 2*a*r+k*D+s-2*a*r = D*k+s := by rw [Nat.mul_comm D]; omega
  unfold stream
  rw [if_neg (by omega), ht, Nat.mul_add_div (show 0 < D from Nat.zero_lt_of_lt hs),
    Nat.div_eq_of_lt hs, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

end OrdinalEF1Schedule

open OrdinalEF1Schedule in

theorem ordinal_ef1_arrival_schedule (n r h : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) (hh : 1 ≤ h) :
    let a := n*r
    let D := a+r+a
    let B := (2*a)*r
    ∃ (F : ℕ → ℕ → ℕ) (O : ℕ → ℕ → ℕ → ℕ) (p : ℕ → ℕ),
      (∀ t, StrictMono (F t)) ∧ (∀ t i, F t i ≤ i + h) ∧
      (∀ b < h*r, a ≤ p b ∧ p b < a+r) ∧
      ∀ k < r, ∀ s ≤ D, ∀ b < h*r,
        let w := 2*a+k+(if p b < s then 1 else 0)
        O k s b + w ≤ (B+k*D+s)*h ∧
        (∀ b' < h*r, b < b' → O k s b + w ≤ O k s b') ∧
        (s < a ∨ a+r ≤ s ∧ s < D → O k (s+1) b = O k s b + 1) ∧
        (s < D → ∀ i < w, F (B+k*D+s) (O k s b+i) =
           O k (s+1) b + (i + if s = p b ∧ a ≤ i then 1 else 0)) := by
  intro a D B
  have ha : 1 ≤ a := Nat.mul_pos (by omega) hr
  refine ⟨stream a r h, origin a r h, fun b => a+b/h,
    fun t => (stream_ok a r h t hh).1, fun t => (stream_ok a r h t hh).2,
    fun b hb => day a hh hb, ?_⟩
  intro k _ s _ b hb w
  have hw : origin a r h k s b + w = origin a r h k s (b+1) := consecutive a k s hh hb
  refine ⟨hw.le.trans ((origin_mono a r h k s hb).trans (fits a r h k s hh)),
    fun b' _ hlt => hw.le.trans (origin_mono a r h k s hlt), ?_, ?_⟩
  · intro hf
    exact shift h k b (hf.imp_right And.left)
  · intro hs i hi
    rw [stream_at a r h k s hs]
    exact transport k s i ha hh hb hi
