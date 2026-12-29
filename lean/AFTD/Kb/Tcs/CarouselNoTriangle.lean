import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.Op3412SkewSupportPartition

/-!
# carousel_no_triangle

Topic: combinatorics   Node: 5773fcef7407

Provenance: helper lemma. Step toward canonical_carousel_unique_maximizer, OP-4571. Conjecture 3 of arXiv:2103.07047.

If all positive supports two vertices larger than a fixed regular set are regular, no directed triangle of duplicates can replace a vertex of the set. The set has size at least three.
-/

open Finset in
set_option maxHeartbeats 1200000 in
theorem carousel_no_triangle {V : Type} [DecidableEq V] {S : V → V → ℤ}
    (hs : Cr.Skew S) {Y : Finset V} (hr : Cr.Reg S Y) (h3 : 3 ≤ Y.card)
    (hg : ∀ Z : Finset V, Z.card = Y.card+2 → AltGame.Good (Cr.realS S) Z → Cr.Reg S Z)
    {a u v : V} (ha : a ∈ Y) (hu : u ∉ Y) (hv : v ∉ Y)
    (h1 : S a u = 1) (h2 : S v a = 1) (h3' : S u v = 1)
    (du : ∀ b ∈ Y, b ≠ a → S b u = S b a)
    (dv : ∀ b ∈ Y, b ≠ a → S b v = S b a) : False := by
  let Z := insert u (insert v Y)
  have uv : u ≠ v := by
    intro e
    rw [e,hs.diag] at h3'
    omega
  have hu' : u ∉ insert v Y := by simp [uv,hu]
  have size : Z.card = Y.card+2 := by
    unfold Z
    rw [card_insert_of_notMem hu',card_insert_of_notMem hv]
  let w : V → ℤ := fun j => if j ∈ Y.erase a then 3 else 1
  have wa : w a = 1 := by simp [w]
  have wu : w u = 1 := by simp [w,hu]
  have wv : w v = 1 := by simp [w,hv]
  have old (i : V) (hi : i ∈ Y) :
      S a i + (∑ j ∈ Y.erase a, S j i) = 0 :=
    (add_sum_erase Y (fun j => S j i) ha).trans (hr i hi)
  have za : (∑ j ∈ Y.erase a, S j a) = 0 := by
    simpa only [hs.diag,zero_add] using old a ha
  have zu : (∑ j ∈ Y.erase a, S j u) = 0 := by
    refine Eq.trans (sum_congr rfl ?_) za
    exact fun j hj => du j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  have zv : (∑ j ∈ Y.erase a, S j v) = 0 := by
    refine Eq.trans (sum_congr rfl ?_) za
    exact fun j hj => dv j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  have col (i : V) (hi : i ∈ Z) : (∑ j ∈ Z, S j i * w j) = 0 := by
    have tail : (∑ j ∈ Y.erase a, S j i * w j) = (∑ j ∈ Y.erase a, S j i) * 3 := by
      rw [sum_mul]
      exact sum_congr rfl fun j hj => by rw [show w j = 3 from if_pos hj]
    unfold Z at hi ⊢
    rw [sum_insert hu',sum_insert hv,← add_sum_erase Y _ ha,tail,wa,wu,wv]
    simp only [mul_one]
    rcases mem_insert.mp hi with e|hi
    · subst i
      rw [hs.diag,hs.skew v u,h3',h1,zu]; omega
    rcases mem_insert.mp hi with e|hi
    · subst i
      rw [hs.diag,h3',hs.skew a v,h2,zv]; omega
    by_cases e : i = a
    · subst i
      rw [hs.diag,hs.skew u a,h1,h2,za]; omega
    rw [hs.skew u i,hs.skew v i,du i hi e,dv i hi e,hs.skew i a]
    have := old i hi
    omega
  have good : AltGame.Good (Cr.realS S) Z := by
    refine ⟨fun j => (w j : ℝ),⟨u,mem_insert_self _ _⟩,?_,?_⟩
    · intro i _
      change 0 < (w i : ℝ)
      unfold w
      split <;> norm_num
    intro i hi
    have row : (∑ j ∈ Z, S i j * w j) = 0 := by
      calc
        _ = -(∑ j ∈ Z, S j i * w j) := by
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun j _ => by rw [hs.skew i j,neg_mul]
        _ = 0 := by rw [col i hi,neg_zero]
    change (∑ j ∈ Z, (S i j : ℝ) * (w j : ℝ)) = 0
    exact_mod_cast row
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (Y.erase a).card by rw [card_erase_of_mem ha]; omega)
  obtain ⟨ne,hby⟩ := mem_erase.mp hb
  have bz : b ∈ Z := mem_insert_of_mem (mem_insert_of_mem hby)
  have full := hg Z size good b bz
  have base := hr b hby
  unfold Cr.d at full base
  unfold Z at full
  rw [sum_insert hu',sum_insert hv,hs.skew u b,hs.skew v b,du b hby ne,dv b hby ne] at full
  rcases hs.unit b a ne with h|h <;> omega
