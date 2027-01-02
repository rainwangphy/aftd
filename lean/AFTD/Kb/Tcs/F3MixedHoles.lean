import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCountCompress
import AFTD.Kb.Tcs.F3HyperplaneMomentBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# f3_mixed_holes

Topic: combinatorics   Node: ab9abe7bd2ae

Provenance: helper lemma. OP-4931, first campaign. Follow-up to arXiv:2612.49715, Section 6 and the full dimension result for OP-4857. See the technique note 2027-01-01-op-4857-2 and experiment 102595.

Let A,B,C be in ternary volume Q. Suppose |A|<7Q/8 and every three parallel levels with indices summing to zero in the three sets have combined size at most |A|. For arbitrary nonzero forms in B and C let h be the sum of the two chosen level sizes. Then 9hQ≤5Q²+216w, where w counts pairs from B and C whose completion misses A.
-/

set_option maxHeartbeats 1200000
open TriF Finset

namespace TriH
variable {d : ℕ}

def plane (u : V d) (j : ZMod 3) := fiber univ u j

lemma mem_plane (x u : V d) (j : ZMod 3) : x ∈ plane u j ↔ dot u x = j := by
  simp only [plane, fiber, mem_filter, mem_univ, true_and]

lemma fiber_as_inter (S : Finset (V d)) (u : V d) (j : ZMod 3) :
    fiber S u j = S ∩ plane u j := by
  ext x
  rw [mem_inter, mem_plane, fiber, mem_filter]

lemma shift_count (S : Finset (V d)) (u t : V d) (hs : ∀ x ∈ S, x + t ∈ S)
    (ht : dot u t ≠ 0) (j : ZMod 3) : 3 * (fiber S u j).card = S.card := by
  have move (i : ZMod 3) : (fiber S u i).card ≤ (fiber S u (i + dot u t)).card := by
    apply card_le_card_of_injOn (fun x => x + t)
    · intro x hx
      obtain ⟨h, e⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hs _ h, by rw [dot_add, e]⟩
    · exact fun _ _ _ _ h => add_right_cancel h
  have cover : ∀ b i a : ZMod 3, a ≠ 0 →
      (if b = i then (1 : ℕ) else 0) + (if b = i + a then 1 else 0) +
      (if b = i + a + a then 1 else 0) = 1 := by decide
  have count : (fiber S u j).card + (fiber S u (j + dot u t)).card +
      (fiber S u (j + dot u t + dot u t)).card = S.card := by
    have h := sum_congr (s₁ := S) (s₂ := S) rfl (fun x _ => cover (dot u x) j _ ht)
    simpa only [fiber, sum_add_distrib, sum_boole, Nat.cast_id, sum_const, smul_eq_mul, mul_one] using h
  have last := move (j + dot u t + dot u t)
  rw [show j + dot u t + dot u t + dot u t = j by
        rw [add_assoc j, add_assoc j, zz3, add_zero]] at last
  have first := move j
  have second := move (j + dot u t)
  omega

lemma plane_count (u : V d) (hu : u ≠ 0) (j : ZMod 3) :
    3 * (plane u j).card = 3^d := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  let t : V d := fun k => if k = i then 1 else 0
  have ht : dot u t ≠ 0 := by simpa [t, dot, mul_ite] using hi
  exact (shift_count univ u t (fun _ _ => mem_univ _) ht j).trans (cap d)

lemma cross_count (u v t : V d) (hu : u ≠ 0) (htu : dot u t = 0) (htv : dot v t ≠ 0)
    (j k : ZMod 3) : 9 * (plane u j ∩ plane v k).card = 3^d := by
  have hs (x) (hx : x ∈ plane u j) : x + t ∈ plane u j :=
    (mem_plane _ _ _).mpr (by rw [dot_add, htu, add_zero, (mem_plane _ _ _).mp hx])
  have cnt := shift_count (plane u j) v t hs htv k
  rw [fiber_as_inter] at cnt
  have := plane_count u hu j
  omega

lemma parallel_plane (u v : V d) (hu : u ≠ 0) (hv : v ≠ 0)
    (par : ∀ t, dot u t = 0 → dot v t = 0) (k : ZMod 3) :
    ∃ l, plane v k = plane u l := by
  have cnt := plane_count v hv k
  have pos : 0 < 3^d := by positivity
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (plane v k).card by omega)
  have hcnt := plane_count u hu (dot u x)
  refine ⟨dot u x, (eq_of_subset_of_card_le ?_ (by omega : (plane v k).card ≤
      (plane u (dot u x)).card)).symm⟩
  intro y hy
  have sub (w : V d) : dot w (y - x) = dot w y - dot w x := by
    simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]
  have e := par (y - x) (by rw [sub, (mem_plane _ _ _).mp hy, sub_self])
  rw [sub, (mem_plane _ _ _).mp hx] at e
  exact (mem_plane _ _ _).mpr (sub_eq_zero.mp e)

def reflSum (x y : V d) : V d := -(x + y)

lemma refl_invol (x : V d) : Function.Involutive (reflSum x) := by
  intro y
  unfold reflSum
  abel

lemma mem_refl (S : Finset (V d)) (x y : V d) :
    y ∈ S.image (reflSum x) ↔ reflSum x y ∈ S := by
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    rwa [refl_invol x z]
  · exact fun h => mem_image.mpr ⟨_, h, refl_invol x y⟩

lemma refl_plane (u x : V d) (k : ZMod 3) :
    (plane u k).image (reflSum x) = plane u (-(dot u x + k)) := by
  ext y
  have neg (z : V d) : dot u (-z) = - dot u z := by
    simp only [dot, Pi.neg_apply, mul_neg, sum_neg_distrib]
  rw [mem_refl, mem_plane, mem_plane, reflSum, neg, dot_add]
  constructor <;> intro h <;> linear_combination -h

def pairsAt (B C : Finset (V d)) (x : V d) := (B ∩ C.image (reflSum x)).card

lemma tr_at (D B C : Finset (V d)) :
    tr D B C = ∑ x ∈ D, pairsAt B C x := by
  unfold tr
  simp only [tr_completion]
  simp only [sum_boole, Nat.cast_id]
  refine sum_congr rfl fun x _ => ?_
  unfold pairsAt
  apply congrArg Finset.card
  ext y
  rw [mem_inter, mem_refl, mem_filter, reflSum]

lemma overlap (B C U W : Finset (V d)) (x : V d) :
    (B ∩ U).card + (C ∩ W).card ≤ (U ∪ W.image (reflSum x)).card + pairsAt B C x := by
  let f := reflSum x
  have card := card_union_add_card_inter (B ∩ U) ((C ∩ W).image f)
  rw [card_image_of_injective _ (refl_invol x).injective] at card
  rw [← card]
  exact Nat.add_le_add
    (card_le_card (union_subset_union inter_subset_right (image_subset_image inter_subset_right)))
    (card_le_card (inter_subset_inter inter_subset_left (image_subset_image inter_subset_left)))

lemma weighted (A B C X : Finset (V d)) (hs : X ⊆ Aᶜ) (m : ℕ)
    (n : ℕ) (bound : ∀ x ∈ X, m ≤ n * pairsAt B C x) :
    X.card * m ≤ n * (B.card * C.card - tr A B C) := by
  have all := tr_union B C (disjoint_compl_right (a := A))
  rw [union_compl, tr_rot univ, tr_full] at all
  have sub := tr_mono_left hs B C
  rw [tr_at X] at sub
  calc
    _ = ∑ _x ∈ X, m := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ X, n * pairsAt B C x := sum_le_sum bound
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (by omega)

lemma transverse_arith (q a h l : ℕ) (ha : 8 * a < 7 * q)
    (cnt : (q - a) * (9 * h - 5 * q) ≤ 9 * l) :
    9 * h * q ≤ 5 * q^2 + 216 * l := by
  have p := Nat.mul_le_mul_right (9 * h - 5 * q) (show q ≤ 8 * (q - a) by omega)
  have r := Nat.mul_le_mul_left q (show 9 * h ≤ 9 * h - 5 * q + 5 * q by omega)
  nlinarith only [cnt, p, r, Nat.zero_le l]

lemma parallel_arith (q a h x l : ℕ) (ha : 8 * a < 7 * q)
    (hx : q + 3 * h ≤ 3 * a + 3 * x) (cnt : x * (3 * h - q) ≤ 3 * l) :
    9 * h * q ≤ 5 * q^2 + 216 * l := by
  by_cases low : 9 * h ≤ 5 * q
  · nlinarith only [Nat.mul_le_mul_right q low, Nat.zero_le l]
  have p := Nat.mul_le_mul_left x (show q ≤ 2 * (3 * h - q) by omega)
  have r := Nat.mul_le_mul_left q (show 9 * h ≤ 5 * q + 9 * x by omega)
  nlinarith only [cnt, p, r, Nat.zero_le l]

lemma transverse (A B C : Finset (V d)) (u v t : V d)
    (hu : u ≠ 0) (hv : v ≠ 0) (htu : dot u t = 0) (htv : dot v t ≠ 0)
    (j k : ZMod 3) (holes : 8 * A.card < 7 * 3^d) :
    9 * ((fiber B u j).card + (fiber C v k).card) * 3^d ≤
      5 * (3^d)^2 + 216 * (B.card * C.card - tr A B C) := by
  apply transverse_arith _ _ _ _ holes
  rw [← cap d, ← card_sdiff_of_subset (subset_univ A), cap d]
  apply weighted _ _ _ _ (Subset.refl _) _ 9
  intro x _
  have he := overlap B C (plane u j) (plane v k) x
  rw [← fiber_as_inter, ← fiber_as_inter, refl_plane] at he
  let l := -(dot v x + k)
  have ucnt := plane_count u hu j
  have vcnt := plane_count v hv l
  have both := cross_count u v t hu htu htv j l
  have union := card_union_add_card_inter (plane u j) (plane v l)
  dsimp only [l] at vcnt both union
  omega

lemma parallel (A B C : Finset (V d))
    (hmax : ∀ v : V d, v ≠ 0 → ∀ i j k : ZMod 3, i + j + k = 0 →
      (fiber A v i).card + (fiber B v j).card + (fiber C v k).card ≤ A.card)
    (u : V d) (hu : u ≠ 0) (j k : ZMod 3) (holes : 8 * A.card < 7 * 3^d) :
    9 * ((fiber B u j).card + (fiber C u k).card) * 3^d ≤
      5 * (3^d)^2 + 216 * (B.card * C.card - tr A B C) := by
  let i := -(j + k)
  let X := plane u i \ A
  apply parallel_arith _ _ _ X.card _ holes
  · have cnt := plane_count u hu i
    have hm := hmax u hu i j k (by unfold i; abel)
    rw [fiber_as_inter, inter_comm] at hm
    have add : X.card + (plane u i ∩ A).card = (plane u i).card :=
      card_sdiff_add_card_inter _ _
    omega
  · have hx : X ⊆ univ \ A := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    apply weighted _ _ _ _ hx _ 3
    intro x h
    have hi := (mem_plane _ _ _).mp (mem_sdiff.mp h).1
    have eq : -(dot u x + k) = j := by rw [hi]; unfold i; abel
    have he := overlap B C (plane u j) (plane u k) x
    rw [← fiber_as_inter, ← fiber_as_inter, refl_plane, eq, union_idempotent] at he
    have := plane_count u hu j
    omega

end TriH
open TriH

theorem f3_mixed_holes {d : ℕ} (A B C : Finset (V d))
    (hmax : ∀ v : V d, v ≠ 0 → ∀ i j k : ZMod 3, i + j + k = 0 →
      (fiber A v i).card + (fiber B v j).card + (fiber C v k).card ≤ A.card)
    (u v : V d) (hu : u ≠ 0) (hv : v ≠ 0) (j k : ZMod 3)
    (holes : 8 * A.card < 7 * 3^d) :
    9 * ((fiber B u j).card + (fiber C v k).card) * 3^d ≤
      5 * (3^d)^2 + 216 * (B.card * C.card - tr A B C) := by
  by_cases h : ∃ t, dot u t = 0 ∧ dot v t ≠ 0
  · obtain ⟨t, ht, ht'⟩ := h
    exact transverse A B C u v t hu hv ht ht' j k holes
  push Not at h
  obtain ⟨l, hp⟩ := parallel_plane u v hu hv h k
  rw [fiber_as_inter C, hp, ← fiber_as_inter]
  exact parallel A B C hmax u hu j l holes
