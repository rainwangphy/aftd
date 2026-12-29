import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.Op3412SkewSupportPartition

/-!
# carousel_light_walk

Topic: combinatorics   Node: 229a9595dce4

Provenance: helper lemma. Step toward canonical_carousel_unique_maximizer, OP-4571. Conjecture 3 of arXiv:2103.07047. Walk construction from the OP-3412 technique note.

For a cyclic order of at least five positions with each consecutive pair having opposite comparisons to all other positions and the second beating the first, an outside column summing to one gives a positive kernel after a single substitution.
-/

/-
For a cyclic column of signs with total one, rotate at the last minimum
of the prefix sums. Erasing the first step leaves a nonnegative walk D
ending at zero. Give old position j weight D j + D (j+1) and the outsider
weight one. At old row v, the payoff of step j together with the outsider
term at j (when v is at j) telescopes as F j - F (j+1), where
F j = (S v (g j) - [v = g j]) * D j. At the outsider use F j = (D j)^2.
-/

namespace CrWalk
open Finset

lemma cut {m : ℕ} (hm : 0 < m) (e : ℕ → ℤ) (per : Function.Periodic e m)
    (unit : ∀ j, e j = 1 ∨ e j = -1) (total : ∑ j ∈ range m, e j = 1) :
    ∃ l < m, ∃ D : ℕ → ℤ, D 0 = 0 ∧ D (m-1) = 0 ∧
      (∀ i ≤ m-1, 0 ≤ D i) ∧ ∀ i, D (i+1) = D i + e (l+1+i) := by
  let P := fun k : ℕ => ∑ j ∈ range k, e j
  have diff (k) : P (k+1) = P k + e k := sum_range_succ e k
  have shift (k) : P (k+m) = 1 + P k := by
    unfold P
    rw [Nat.add_comm k m,sum_range_add,total]
    refine congrArg (fun a : ℤ => 1+a) (sum_congr rfl ?_)
    intro j _
    rw [Nat.add_comm m j, per j]
  obtain ⟨a,ha,low⟩ := exists_min_image (range m) P ⟨0,mem_range.mpr hm⟩
  let T := (range m).filter fun i => P i = P a
  have ne : T.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  let l := T.max' ne
  have hl : l ∈ T := max'_mem T ne
  obtain ⟨lm,eq⟩ := mem_filter.mp hl
  have lt := mem_range.mp lm
  have later (k : ℕ) (lk : l < k) (km : k ≤ l+m) : P l < P k := by
    by_cases small : k < m
    · have u := low k (mem_range.mpr small)
      have h : P k ≠ P a := fun e => (not_le.mpr lk)
        (le_max' T k (mem_filter.mpr ⟨mem_range.mpr small,e⟩))
      omega
    have u := low (k-m) (mem_range.mpr (by omega))
    have v := shift (k-m)
    rw [show k-m+m = k by omega] at v
    omega
  have first : P (l+1) = P l+1 := by
    have h := later (l+1) (by omega) (by omega)
    have := diff l
    rcases unit l with z|z <;> omega
  refine ⟨l,lt,fun i => P (l+1+i) - P (l+1),by simp,?_,?_,?_⟩
  · dsimp only
    rw [show l+1+(m-1) = l+m by omega, shift]
    omega
  · intro i hi
    dsimp only
    have := later (l+1+i) (by omega) (by omega)
    omega
  · intro i
    dsimp only
    rw [← Nat.add_assoc (l+1) i 1, diff (l+1+i)]
    omega

variable {V : Type} [DecidableEq V] {S : V → V → ℤ} {X : Finset V}

lemma rotated (f : ℕ → V) (per : Function.Periodic f X.card)
    (img : (range X.card).image f = X) (inside : ∀ i, f i ∈ X)
    (l : ℕ) (lt : l < X.card) :
    (range (X.card-1)).image (fun i => f (l+1+i)) = X.erase (f l) := by
  let T := (range (X.card-1)).image fun i => f (l+1+i)
  have sub : X.erase (f l) ⊆ T := by
    intro v hv
    obtain ⟨ne,vx⟩ := mem_erase.mp hv
    rw [← img] at vx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp vx
    have jm := mem_range.mp hj
    have jl : j ≠ l := fun h => ne (congrArg f h)
    apply mem_image.mpr
    rcases lt_or_gt_of_ne jl with h|h
    · refine ⟨j+X.card-(l+1),mem_range.mpr (by omega),?_⟩
      rw [show l+1+(j+X.card-(l+1)) = j+X.card by omega, per j]
    refine ⟨j-(l+1),mem_range.mpr (by omega),?_⟩
    rw [show l+1+(j-(l+1)) = j by omega]
  apply Eq.symm
  refine eq_of_subset_of_card_le sub ?_
  rw [card_erase_of_mem (inside l)]
  exact card_image_le.trans_eq (card_range _)

lemma adjacent (hs : Cr.Skew S) {a b v : V} (gap : Cr.Gap S X a b) (hv : v ∈ X) :
    S v a + (if v = a then 1 else 0) =
      -(S v b - (if v = b then 1 else 0)) := by
  obtain ⟨_,_,ba,h⟩ := gap
  have ne : a ≠ b := by
    rintro rfl
    rw [hs.diag] at ba
    omega
  by_cases va : v = a
  · subst v
    rw [hs.diag, hs.skew a b, ba, if_pos rfl, if_neg ne]
    norm_num
  by_cases vb : v = b
  · subst v
    rw [hs.diag,ba,if_neg va,if_pos rfl]
    norm_num
  rw [if_neg va,if_neg vb,h v hv va vb]
  ring

set_option maxHeartbeats 900000 in
lemma old_row (hs : Cr.Skew S) {z v : V} {N : ℕ} (g : ℕ → V)
    (inj : Set.InjOn g (↑(range N) : Set ℕ))
    (gaps : ∀ i, Cr.Gap S X (g i) (g (i+1)))
    (hv : v ∈ X) (ht : v ∈ (range N).image g)
    (D : ℕ → ℤ) (zero : D 0 = 0) (last : D N = 0)
    (step : ∀ i, D (i+1) = D i + S (g i) z) :
    S v z + (∑ i ∈ range N, S v (g i) * (D i + D (i+1))) = 0 := by
  let F := fun i => (S v (g i) - (if v = g i then 1 else 0)) * D i
  have term (i) :
      S v (g i) * (D i + D (i+1)) + (if v = g i then S v z else 0) =
        F i - F (i+1) := by
    have h := adjacent hs (gaps i) hv
    unfold F
    by_cases hi : v = g i
    · have e := step i
      rw [← hi] at e
      simp only [if_pos hi] at h ⊢
      linear_combination D (i+1) * h - e
    simp only [if_neg hi] at h ⊢
    linear_combination D (i+1) * h
  have delta : (∑ i ∈ range N, if v = g i then S v z else 0) = S v z := by
    have e := sum_image (f := fun y => if v = y then S v z else 0) inj
    rw [← e, sum_ite_eq, if_pos ht]
  have tel := sum_congr (s₁ := range N) rfl (fun i _ => term i)
  rw [sum_add_distrib,delta,sum_range_sub'] at tel
  rw [add_comm]
  exact tel.trans (by simp [F,zero,last])

set_option maxHeartbeats 1500000 in
lemma good (hs : Cr.Skew S) {z a : V} (hz : z ∉ X) (ha : a ∈ X)
    (g : ℕ → V) (img : (range (X.card-1)).image g = X.erase a)
    (gaps : ∀ i, Cr.Gap S X (g i) (g (i+1)))
    (D : ℕ → ℤ) (zero : D 0 = 0) (last : D (X.card-1) = 0)
    (nn : ∀ i ≤ X.card-1, 0 ≤ D i)
    (step : ∀ i, D (i+1) = D i + S (g i) z) :
    AltGame.Good (Cr.realS S) (insert z (X.erase a)) := by
  let N := X.card-1
  have inj : Set.InjOn g (↑(range N) : Set ℕ) := by
    apply card_image_iff.mp
    unfold N
    rw [img,card_erase_of_mem ha,card_range]
  let w := fun v : V => if v = z then (1:ℤ) else
    ∑ j ∈ range N, if g j = v then D j + D (j+1) else 0
  have wz : w z = 1 := if_pos rfl
  have diff (i) : g i ≠ z := ne_of_mem_of_not_mem (gaps i).1 hz
  have value (i) (hi : i ∈ range N) : w (g i) = D i + D (i+1) := by
    unfold w
    rw [if_neg (diff i),sum_eq_single_of_mem i hi,if_pos rfl]
    intro j hj ji
    exact if_neg fun eq => ji (inj hj hi eq)
  have pos (v) (hv : v ∈ insert z (X.erase a)) : 0 < w v := by
    rcases mem_insert.mp hv with vz|hv
    · subst v; rw [wz]; norm_num
    rw [← img] at hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [value i hi]
    have l := mem_range.mp hi
    have n0 := nn i (by omega)
    have n1 := nn (i+1) (by omega)
    have := step i
    rcases hs.unit (g i) z (diff i) with u|u <;> omega
  have nz : z ∉ X.erase a := fun h => hz (mem_of_mem_erase h)
  have row (v) (hv : v ∈ insert z (X.erase a)) :
      (∑ b ∈ insert z (X.erase a), S v b * w b) = 0 := by
    rw [sum_insert nz,wz,mul_one,← img, sum_image inj]
    rw [sum_congr (s₁ := range N) (f := fun i => S v (g i) * w (g i)) rfl
      (g := fun i => S v (g i) * (D i + D (i+1)))
      (fun i hi => by rw [value i hi])]
    rcases mem_insert.mp hv with vz|hv
    · subst v
      have point (i) : S z (g i) * (D i + D (i+1)) = D i ^ 2 - D (i+1) ^ 2 := by
        rw [hs.skew z (g i),step i]
        ring
      rw [hs.diag,zero_add,sum_congr rfl (fun i _ => point i),
        sum_range_sub' (fun i => D i ^ 2)]
      simp [zero,last,N]
    exact old_row hs g inj gaps (mem_of_mem_erase hv) (by rw [img]; exact hv)
      D zero last step
  refine ⟨fun v => (w v : ℝ), ⟨z,mem_insert_self _ _⟩, ?_, ?_⟩
  · intro v hv
    exact Int.cast_pos.mpr (pos v hv)
  intro v hv
  simpa only [Cr.realS,Int.cast_sum,Int.cast_mul,Int.cast_zero] using
    congrArg (fun r : ℤ => (r:ℝ)) (row v hv)

end CrWalk

open Finset in
theorem carousel_light_walk {V : Type} [DecidableEq V] {S : V → V → ℤ}
    (hs : Cr.Skew S) {X : Finset V} (hc : Cr.Circle S X) (h5 : 5 ≤ X.card)
    {z : V} (hz : z ∉ X) (hd : Cr.d S X z = 1) :
    ∃ a ∈ X, AltGame.Good (Cr.realS S) (insert z (X.erase a)) := by
  obtain ⟨f,per,img,gaps⟩ := hc
  let e := fun i => S (f i) z
  have inj : Set.InjOn f (↑(range X.card) : Set ℕ) := by
    apply card_image_iff.mp
    rw [img,card_range]
  have tot : ∑ i ∈ range X.card, e i = 1 := by
    unfold e
    rw [← sum_image (f := fun v => S v z) inj,img]
    exact hd
  have ep : Function.Periodic e X.card := by
    intro i
    unfold e
    rw [per i]
  have unit (i) : e i = 1 ∨ e i = -1 :=
    hs.unit (f i) z (ne_of_mem_of_not_mem (gaps i).1 hz)
  obtain ⟨l,hl,D,zero,last,nn,step⟩ := CrWalk.cut (by omega : 0 < X.card) e ep unit tot
  refine ⟨f l,(gaps l).1,CrWalk.good hs hz (gaps l).1 (fun i => f (l+1+i))
    (CrWalk.rotated f per img (fun i => (gaps i).1) l hl) ?_ D zero last nn step⟩
  intro i
  simpa only [Nat.add_assoc] using gaps (l+1+i)
