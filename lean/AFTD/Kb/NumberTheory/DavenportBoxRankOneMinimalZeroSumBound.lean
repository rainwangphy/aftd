import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportIntMinimalZeroSumCardLeOfTwoLe
import AFTD.Kb.NumberTheory.MultisetMinimalZeroSumMapOfReflects
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# davenport_box_rank_one_minimal_zero_sum_bound

Topic: elementary_number_theory   Node: f43736281388

Provenance: helper lemma.

A minimal zero-sum multiset in the square whose support is collinear with the origin has length at most 2m−1.
-/

theorem davenport_box_rank_one_minimal_zero_sum_bound (m : ℕ) (hm : 2 ≤ m)
    (s : Multiset (ℤ × ℤ)) (hmin : multiset_is_minimal_zero_sum s)
    (hbox : ∀ v ∈ s, v ∈ int_box_two m)
    (hline : ∀ u ∈ s, ∀ v ∈ s, u.1*v.2-u.2*v.1 = 0) :
    s.card ≤ 2*m-1 := by
  classical
  have project (f : (ℤ × ℤ) →+ ℤ) (hf : ∀ z ∈ s, f z ∈ Finset.Icc (-(m:ℤ)) m)
      (htrans : ∀ t ≤ s, f t.sum = 0 → t.sum = 0) : s.card ≤ 2*m-1 := by
    have h := davenport_int_minimal_zero_sum_card_le_of_two_le m hm (s.map f)
      (multiset_minimal_zero_sum_map_of_reflects f s hmin htrans) (by
        intro a ha
        obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ha
        exact hf z hz)
    simpa using h
  have annihilate (f : (ℤ × ℤ) →+ ℤ) (hf : ∀ z ∈ s,f z=0)
      (t : Multiset (ℤ × ℤ)) (ht : t ≤ s) : f t.sum=0 := by
    rw [map_multiset_sum]
    apply Multiset.sum_eq_zero
    intro q hq
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hq
    exact hf z (Multiset.mem_of_le ht hz)
  by_cases he : ∃ p ∈ s, p.1 ≠ 0
  · obtain ⟨p,hp,hpx⟩ := he
    let detP : (ℤ × ℤ) →+ ℤ :=
      { toFun := fun z => p.1*z.2-p.2*z.1
        map_zero' := by simp
        map_add' := by intro z w; simp; ring }
    apply project (AddMonoidHom.fst ℤ ℤ) (fun z hz => (Finset.mem_product.mp (hbox z hz)).1)
    intro t ht hx
    change t.sum.1 = 0 at hx
    have hdet := annihilate detP (fun q hq => hline p hp q hq) t ht
    change p.1*t.sum.2 - p.2*t.sum.1 = 0 at hdet
    rw [hx,mul_zero,sub_zero] at hdet
    exact Prod.ext hx ((mul_eq_zero.mp hdet).resolve_left hpx)
  · push_neg at he
    apply project (AddMonoidHom.snd ℤ ℤ) (fun z hz => (Finset.mem_product.mp (hbox z hz)).2)
    intro t ht hy
    exact Prod.ext (annihilate (AddMonoidHom.fst ℤ ℤ) he t ht) hy
