import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440BinaryCutBudget
import AFTD.Kb.Tcs.Op3440CrossingCycleCost
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Bit

/-!
# op3440_multicomponent_cut_budget

Topic: graphs   Node: f2a8a6666956

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Extend op3440_binary_cut_budget to comparisons through disjoint components by matching switches.

Let P be a path longest between its ends, c an upper bound on cycle lengths no greater than one plus the length of P, and Y at least two marks in cyclic path order with successor j. Color the marks and the coordinates E. Give each mark two binary words. Each coordinate takes both values somewhere at marks of its color. Between any distinct marks of the same color any choice of one word at each admits a simple path of length at least two plus their Hamming distance on coordinates of that color. Its interior lies outside P in the region of that color, and different colors have disjoint regions. Suppose there is a permutation σ of the marks preserving the ordered color pair of each step x to j x, fixing precisely the monochromatic steps. For a fixed step draw both directions between x and j x. For every other step draw x to σ x and j(σ x) to j x. Assume these arcs are strongly connected within each color. Then |E|+2|Y| ≤ c.
-/

namespace OP3440.Forest
variable {V κ : Type*} [DecidableEq κ]

def switchTarget (col : V → κ) (j σ : V → V) (x : V) :=
  if col x = col (j x) then j x else σ x

def reverseTarget (col : V → κ) (j σ : V → V) (x : V) :=
  if col x = col (j x) then σ x else j x

end OP3440.Forest

namespace OP3440.Forest
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong
variable {V ι κ : Type*} [DecidableEq V] [DecidableEq κ] {G : SimpleGraph V} {a b x y z w : V}
    {P : G.Walk a b} {Y : Finset V} {j σ : V → V} {c : ℕ} {col : V → κ}

def tax (P : G.Walk a b) (c : ℕ) (x y : V) :=
    if pos P x < pos P y then 0 else P.length+1-c

lemma turnTax (r : Long P) (hcap : c ≤ P.length+1)
    (hm : ∀ i, ∀ D : G.Walk i i, D.IsCycle → D.length ≤ c)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hz : z ∈ P.support) (hw : w ∈ P.support)
    (hxy : span P x y ≤ span P x z) (hzw : span P z w ≤ span P z x)
    (hxz : pos P x < pos P z)
    {L : G.Walk x z} {M : G.Walk y w}
    (hL : Shortcut P L) (hM : Shortcut P M) (hd : L.support.Disjoint M.support) :
    L.length + M.length + tax P c x y + tax P c z w ≤ span P x y + span P z w := by
  have h1 : pos P y ≠ pos P z := fun e =>
    hd L.end_mem_support (idx hy hz e ▸ M.start_mem_support)
  have h2 : pos P w ≠ pos P x := fun e =>
    hd L.start_mem_support (idx hw hx e ▸ M.end_mem_support)
  have ltZ := pos_lt _ hz
  have ltX := pos_lt _ hx
  have hs : pos P x < pos P y ∧ pos P y < pos P z := by
    unfold span at hxy
    split_ifs at hxy <;> omega
  unfold tax span
  rw [if_pos hs.1,if_pos hs.1]
  by_cases h : pos P z < pos P w
  · have hh := turn r.1 r.2 hx hy hz hw hs.1 hs.2 h hL hM hd
    rw [if_pos h,if_pos h]
    omega
  · have hwx : pos P w < pos P x := by
      unfold span at hzw
      rw [if_neg h,if_neg hxz.not_gt] at hzw
      omega
    have hh := op3440_crossing_cycle_cost P r.1 c hm hw hx hy hz hwx hs.1 hs.2
      hM.rev hL (by simpa using hd.symm)
    rw [length_reverse] at hh
    rw [if_neg h,if_neg h]
    omega

lemma oneTax (r : Long P) (hcap : c ≤ P.length+1)
    (hm : ∀ i, ∀ D : G.Walk i i, D.IsCycle → D.length ≤ c)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hne : x ≠ y)
    {n : ℕ} (h : Jump P x y n) :
    n+2+tax P c x y ≤ span P x y := by
  unfold tax
  split
  next =>
    rw [add_zero]
    exact span_jump r (fun i D hD => (hm i D hD).trans hcap) hx hy hne h
  next hle =>
    have hn : pos P x ≠ pos P y := fun e => hne (idx hx hy e)
    have hh := wrap_bound r hm hy hx (by omega) h.rev
    unfold span
    rw [if_neg hle]
    omega

lemma sameSum (hi : Set.InjOn σ ↑Y) (hσ : ∀ x ∈ Y, σ x ∈ Y) (F : V → ℕ) :
    ∑ x ∈ Y, F (σ x) = ∑ x ∈ Y, F x := by
  have he : Y.image σ = Y := eq_of_subset_of_card_le (image_subset_iff.mpr hσ)
    (card_image_of_injOn hi).ge
  rw [← sum_image hi, he]

lemma pairedTax (r : Long P) (hcap : c ≤ P.length+1)
    (hm : ∀ i, ∀ D : G.Walk i i, D.IsCycle → D.length ≤ c)
    (hY : ∀ x ∈ Y, x ∈ P.support) (hcard : 2 ≤ Y.card)
    (hj : ∀ x ∈ Y, j x ∈ Y ∧ ∀ y ∈ Y, span P x (j x) ≤ span P x y)
    (hne : ∀ x ∈ Y, x ≠ j x) (hin : Set.InjOn j ↑Y)
    (hσ : ∀ x ∈ Y, σ x ∈ Y) (hi : Set.InjOn σ ↑Y)
    (hcol : ∀ x ∈ Y, col (σ x) = col x ∧ col (j (σ x)) = col (j x) ∧
      (σ x = x ↔ col x = col (j x)))
    (U : κ → Set V) (hU : ∀ k l, k ≠ l → Disjoint (U k) (U l))
    (F : V → V → ℕ)
    (hJ : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → col x = col y →
      ∃ Q : G.Walk x y, Shortcut P Q ∧ (∀ z ∈ Q.support, z ∉ P.support → z ∈ U (col x)) ∧
        F x y + 2 ≤ Q.length) :
    (∑ x ∈ Y, (F x (switchTarget col j σ x) + F (j (σ x)) (reverseTarget col j σ x))) +
      4*Y.card ≤ 2*c := by
  let T x := tax P c x (j x)
  let S x := span P x (j x)
  have hx (x) (h : x ∈ Y) :
      F x (switchTarget col j σ x) + F (j (σ x)) (reverseTarget col j σ x) +
        4 + T x + T (σ x) ≤ S x + S (σ x) := by
    obtain ⟨h1,h2,h3⟩ := hcol x h
    have hs := hσ x h
    have ht := (hj _ h).1
    have hu := (hj _ hs).1
    unfold switchTarget reverseTarget T S
    by_cases he : col x = col (j x)
    · rw [if_pos he,if_pos he,h3.mpr he]
      obtain ⟨p,hp,-,hp'⟩ := hJ _ h _ ht (hne _ h) he
      obtain ⟨q,hq,-,hq'⟩ := hJ _ ht _ h (hne _ h).symm he.symm
      have h4 := oneTax r hcap hm (hY _ h) (hY _ ht) (hne _ h)
        (show Jump P x (j x) (F x (j x)) from ⟨p,hp.1,hp',hp.2⟩)
      have h5 := oneTax r hcap hm (hY _ h) (hY _ ht) (hne _ h)
        (Jump.rev (show Jump P (j x) x (F (j x) x) from ⟨q,hq.1,hq',hq.2⟩))
      omega
    rw [if_neg he,if_neg he]
    have hsx : σ x ≠ x := mt h3.mp he
    obtain ⟨L,hL,hl,hl'⟩ := hJ _ h _ hs hsx.symm h1.symm
    obtain ⟨M,hM,hr,hr'⟩ := hJ _ hu _ ht (fun e => hsx (hin hs h e)) h2
    have hd : L.support.Disjoint M.support := by
      intro v hv hw
      by_cases hh : v ∈ P.support
      · have h4 : col v = col x := (hL.2 v hv hh).elim (congrArg col)
          (fun e => (congrArg col e).trans h1)
        have h5 : col v = col (j x) := (hM.2 v hw hh).elim
          (fun e => (congrArg col e).trans h2) (congrArg col)
        exact he (h4.symm.trans h5)
      exact Set.disjoint_left.mp (hU _ _ (by rw [h2]; exact he)) (hl _ hv hh) (hr _ hw hh)
    have hx' := (hj x h).2 _ hs
    have hz' := (hj _ hs).2 _ h
    rcases lt_or_gt_of_ne (show pos P x ≠ pos P (σ x) from fun e =>
        hsx (idx (hY _ h) (hY _ hs) e).symm) with lt|lt
    · have hh := turnTax r hcap hm (hY _ h) (hY _ ht) (hY _ hs) (hY _ hu) hx' hz' lt
        hL hM.rev (by simpa using hd)
      rw [length_reverse] at hh
      omega
    · have hh := turnTax r hcap hm (hY _ hs) (hY _ hu) (hY _ h) (hY _ ht) hz' hx' lt
        hL.rev hM (by simpa using hd)
      rw [length_reverse] at hh
      omega
  obtain ⟨z,hz,hz'⟩ := exists_max_image Y (pos P) (card_pos.mp (by omega))
  have hh : P.length+1-c ≤ ∑ x ∈ Y, T x := by
    apply le_trans _ (single_le_sum (f := T) (fun _ _ => Nat.zero_le _) hz)
    exact (if_neg (hz' _ (hj z hz).1).not_gt).ge
  have hu := sum_le_sum hx
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at hu
  rw [sameSum hi hσ T,sameSum hi hσ S] at hu
  have hc := span_count hY S (fun x h => (hj x h).2)
  rw [sum_add_distrib]
  omega

end OP3440.Forest

namespace OP3440.Forest
open Finset
variable {V ι κ : Type*} [DecidableEq V] [DecidableEq κ]
    {Y : Finset V} {j σ : V → V} {col : V → κ}

def charge (col : V → κ) (k : κ) (f g : V → Bool) (x y : V) :=
  if k = col x then bit (f x) (f y) + bit (f x) (g y) + bit (g x) (f y) + bit (g x) (g y)
    else 0

def tally (Y : Finset V) (col : V → κ) (j σ : V → V) (F : V → V → ℕ) :=
  ∑ x ∈ Y, (F x (switchTarget col j σ x) + F (j (σ x)) (reverseTarget col j σ x))

lemma slots (hj : ∀ x ∈ Y, j x ∈ Y)
    (hne : ∀ x ∈ Y, x ≠ j x) (hin : Set.InjOn j ↑Y)
    (hσ : ∀ x ∈ Y, σ x ∈ Y)
    (hcol : ∀ x ∈ Y, col (σ x) = col x ∧ col (j (σ x)) = col (j x) ∧
      (σ x = x ↔ col x = col (j x)))
    (x : V) (hx : x ∈ Y) :
    (switchTarget col j σ x ∈ Y ∧ col (switchTarget col j σ x) = col x ∧
      x ≠ switchTarget col j σ x) ∧
    (reverseTarget col j σ x ∈ Y ∧ col (reverseTarget col j σ x) = col (j (σ x)) ∧
      j (σ x) ≠ reverseTarget col j σ x) := by
  obtain ⟨h1,h2,h3⟩ := hcol x hx
  unfold switchTarget reverseTarget
  by_cases he : col x = col (j x)
  · rw [if_pos he,if_pos he,h3.mpr he]
    exact ⟨⟨hj _ hx,he.symm,hne _ hx⟩,hx,he,(hne _ hx).symm⟩
  rw [if_neg he,if_neg he]
  have hn : σ x ≠ x := mt h3.mp he
  exact ⟨⟨hσ _ hx,h1,hn.symm⟩,hj _ hx,h2.symm,fun e => hn (hin (hσ _ hx) hx e)⟩

lemma cutCharge (hj : ∀ x ∈ Y, j x ∈ Y)
    (hne : ∀ x ∈ Y, x ≠ j x) (hin : Set.InjOn j ↑Y)
    (hσ : ∀ x ∈ Y, σ x ∈ Y) (hi : Set.InjOn σ ↑Y)
    (hcol : ∀ x ∈ Y, col (σ x) = col x ∧ col (j (σ x)) = col (j x) ∧
      (σ x = x ↔ col x = col (j x)))
    (k : κ) (f g : V → Bool)
    (hconn : ∀ S ⊂ Y.filter (fun x => col x = k), S.Nonempty →
      ∃ x ∈ Y, (x ∈ S ∧ switchTarget col j σ x ∉ S) ∨
        (j (σ x) ∈ S ∧ reverseTarget col j σ x ∉ S))
    (hb : ∀ r, ∃ x ∈ Y, col x = k ∧ (f x = r ∨ g x = r)) :
    8 ≤ tally Y col j σ (charge col k f g) := by
  classical
  have hs := slots hj hne hin hσ hcol
  by_cases hm : ∃ z ∈ Y, col z = k ∧ f z ≠ g z
  · obtain ⟨z,hz,hk,hm⟩ := hm
    let I (x : V) := if x = z then 2 else 0
    have cost (x y : V) (hc : col y = col x) (hn : x ≠ y) :
        I x + I y ≤ charge col k f g x y := by
      have two : ∀ a b c d : Bool, a ≠ b ∨ c ≠ d →
          bit a c + bit a d + bit b c + bit b d = 2 := by unfold bit; decide
      by_cases h : x = z
      · subst x
        simp [I,charge,hk,hn.symm,two _ _ _ _ (.inl hm)]
      by_cases h' : y = z
      · subst y
        have hkx := hc.symm.trans hk
        simp [I,charge,h,hkx,two _ _ _ _ (.inr hm)]
      simp [I,h,h']
    have low (x) (hx : x ∈ Y) :
        I x + I (j x) + (I (σ x) + I (j (σ x))) ≤
        charge col k f g x (switchTarget col j σ x) +
          charge col k f g (j (σ x)) (reverseTarget col j σ x) := by
      obtain ⟨⟨-,ha,hb⟩,⟨-,hc,hd⟩⟩ := hs x hx
      have hh := Nat.add_le_add (cost _ _ ha hb) (cost _ _ hc hd)
      apply le_trans _ hh
      unfold switchTarget reverseTarget
      by_cases e : col x = col (j x)
      · rw [if_pos e,if_pos e]; omega
      · rw [if_neg e,if_neg e]; omega
    have h := sum_le_sum low
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
      sameSum hi hσ I, sameSum hi hσ (fun x => I (j x)),sameSum hin hj I] at h
    have he : ∑ x ∈ Y, I x = 2 := by simp [I,hz]
    rw [he] at h
    exact h
  push Not at hm
  let F (r : Bool) (x y : V) :=
    if col x = k ∧ f x = r ∧ f y ≠ r then 4 else 0
  have pay (r : Bool) : 4 ≤ tally Y col j σ (F r) := by
    let A := Y.filter fun x => col x = k
    let S := A.filter fun x => f x = r
    have pick (b : Bool) : ∃ x ∈ A, f x = b := by
      obtain ⟨x,hx,hk,he⟩ := hb b
      exact ⟨x,mem_filter.mpr ⟨hx,hk⟩,he.elim id (fun h => (hm x hx hk).trans h)⟩
    obtain ⟨x,hx,hxr⟩ := pick r
    obtain ⟨y,hy,hyr⟩ := pick (!r)
    have sub : S ⊂ A := by
      refine ⟨filter_subset _ _,fun h => ?_⟩
      have he := (mem_filter.mp (h hy)).2
      rw [hyr] at he
      cases r <;> contradiction
    obtain ⟨u,hu,hout⟩ := hconn S sub ⟨x,mem_filter.mpr ⟨hx,hxr⟩⟩
    have out (a b : V) (ha : a ∈ S) (hb : b ∉ S) (hy : b ∈ Y) (he : col b = col a) :
        F r a b = 4 := by
      obtain ⟨ha,har⟩ := mem_filter.mp ha
      have hk := (mem_filter.mp ha).2
      exact if_pos ⟨hk,har,fun h => hb (mem_filter.mpr ⟨mem_filter.mpr ⟨hy,he.trans hk⟩,h⟩)⟩
    unfold tally
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hu)
    obtain ⟨⟨h1,h2,-⟩,⟨h3,h4,-⟩⟩ := hs u hu
    rcases hout with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [out _ _ ha hb h1 h2]; omega
    · rw [out _ _ ha hb h3 h4]; omega
  have cost (x y : V) (hx : x ∈ Y) (hy : y ∈ Y) (he : col y = col x) :
      F true x y + F false x y ≤ charge col k f g x y := by
    by_cases h : col x = k
    · simp only [F,charge,h,if_true,← hm x hx h,← hm y hy (he.trans h),bit]
      cases f x <;> cases f y <;> decide
    · simp [F,h]
  have bound := Nat.add_le_add (pay true) (pay false)
  apply bound.trans
  unfold tally
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  obtain ⟨⟨ha,hb,-⟩,⟨hc,hd,-⟩⟩ := hs x hx
  have h1 := cost _ _ hx ha hb
  have h2 := cost _ _ (hj _ (hσ _ hx)) hc hd
  omega
end OP3440.Forest

open SimpleGraph Finset OP3440.Forest OP3440.Rect OP3440.Fans.Strong in
theorem op3440_multicomponent_cut_budget {V ι κ : Type*} [DecidableEq V] [DecidableEq κ]
    {G : SimpleGraph V} {a b : V} (P : G.Walk a b) (hp : P.IsPath)
    (hmax : ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ P.length)
    (c : ℕ) (hcap : c ≤ P.length + 1)
    (hm : ∀ x, ∀ D : G.Walk x x, D.IsCycle → D.length ≤ c)
    (Y : Finset V) (hY : ∀ x ∈ Y, x ∈ P.support) (hcard : 2 ≤ Y.card)
    (j : V → V) (hj : ∀ x ∈ Y, j x ∈ Y ∧ ∀ y ∈ Y, span P x (j x) ≤ span P x y)
    (hne : ∀ x ∈ Y, x ≠ j x) (hin : Set.InjOn j ↑Y)
    (col : V → κ) (σ : V → V) (hσ : ∀ x ∈ Y, σ x ∈ Y)
    (hi : Set.InjOn σ ↑Y)
    (hcol : ∀ x ∈ Y, col (σ x) = col x ∧ col (j (σ x)) = col (j x) ∧
      (σ x = x ↔ col x = col (j x)))
    (hconn : ∀ k : κ, ∀ S ⊂ Y.filter (fun x => col x = k), S.Nonempty →
      ∃ x ∈ Y, (x ∈ S ∧ switchTarget col j σ x ∉ S) ∨
        (j (σ x) ∈ S ∧ reverseTarget col j σ x ∉ S))
    (E : Finset ι) (tag : ι → κ) (f g : ι → V → Bool)
    (hboth : ∀ e ∈ E, ∀ r, ∃ x ∈ Y, col x = tag e ∧ (f e x = r ∨ g e x = r))
    (U : κ → Set V) (hU : ∀ k l, k ≠ l → Disjoint (U k) (U l))
    (hJ : ∀ i, i = f ∨ i = g → ∀ t, t = f ∨ t = g →
      ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → col x = col y →
      ∃ Q : G.Walk x y, Shortcut P Q ∧ (∀ z ∈ Q.support, z ∉ P.support → z ∈ U (col x)) ∧
        OP3440.Forest.cross i t (E.filter (fun e => tag e = col x)) x y + 2 ≤ Q.length) :
    E.card + 2 * Y.card ≤ c := by
  classical
  let D (a b : ι → V → Bool) (x y : V) :=
    OP3440.Forest.cross a b (E.filter (fun e => tag e = col x)) x y
  have up (a) (ha : a = f ∨ a = g) (b) (hb : b = f ∨ b = g) :
      tally Y col j σ (D a b) + 4 * Y.card ≤ 2 * c :=
    pairedTax ⟨hp,hmax⟩ hcap hm hY hcard hj hne hin hσ hi hcol U hU (D a b) (hJ a ha b hb)
  have h1 := up f (.inl rfl) f (.inl rfl)
  have h2 := up f (.inl rfl) g (.inr rfl)
  have h3 := up g (.inr rfl) f (.inl rfl)
  have h4 := up g (.inr rfl) g (.inr rfl)
  have low := sum_le_sum (s := E) (fun e he => cutCharge (fun x hx => (hj x hx).1)
    hne hin hσ hi hcol (tag e) (f e) (g e) (hconn (tag e)) (hboth e he))
  have agg (x y : V) :
      ∑ e ∈ E, charge col (tag e) (f e) (g e) x y =
        D f f x y + D f g x y + D g f x y + D g g x y := by
    simp only [D,OP3440.Forest.cross,charge,← sum_filter,sum_add_distrib]
  unfold tally at *
  rw [sum_const,smul_eq_mul,sum_comm] at low
  simp only [sum_add_distrib,agg] at low
  simp only [sum_add_distrib] at h1 h2 h3 h4
  omega
