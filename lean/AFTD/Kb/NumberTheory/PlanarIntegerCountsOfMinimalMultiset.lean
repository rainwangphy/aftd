import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum

/-!
# planar_integer_counts_of_minimal_multiset

Topic: elementary_number_theory   Node: a540f726b956

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

A coordinatewise zero subrelation lifts to a submultiset. If it fills the multiset, equality of cardinalities forces equality of the counts.
-/

theorem planar_integer_counts_of_minimal_multiset
    {n : ℕ} (v : Fin n → ℤ × ℤ) (x : Fin n → ℕ)
    (s : Multiset (ℤ × ℤ)) (hs : multiset_is_minimal_zero_sum s)
    (he : s = ∑ i, Multiset.replicate (x i) (v i)) :
    (∑ i, (x i : ℤ)*(v i).1)=0 ∧ (∑ i, (x i : ℤ)*(v i).2)=0 ∧
    ∀ y : Fin n → ℤ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ x i) →
      (∑ i, y i*(v i).1)=0 → (∑ i,y i*(v i).2)=0 →
      y=0 ∨ y=(fun i => (x i : ℤ)) := by
  classical
  let M (z : Fin n → ℕ) := ∑ i, Multiset.replicate (z i) (v i)
  have sumM (z : Fin n → ℕ) : (M z).sum = ∑ i, (z i) • v i := by
    change Multiset.sumAddMonoidHom _ = _
    rw [map_sum]
    simp [Multiset.coe_sumAddMonoidHom]
  have components (z : Fin n → ℕ) :
      (M z).sum = (∑ i, (z i : ℤ)*(v i).1, ∑ i, (z i : ℤ)*(v i).2) := by
    rw [sumM]
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,nsmul_eq_mul]
  have h0 := hs.2.1
  have hM : s=M x := he
  rw [hM,components] at h0
  refine ⟨congrArg Prod.fst h0,congrArg Prod.snd h0,?_⟩
  intro y hy hle h1 h2
  let z := fun i => (y i).toNat
  have zcast (i) : (z i : ℤ) = y i := Int.toNat_of_nonneg (hy i)
  have hx (i) : z i ≤ x i := by exact_mod_cast (show (z i : ℤ) ≤ x i by rw [zcast]; exact hle i)
  have hsub : M z ≤ s := by
    rw [hM]
    exact Finset.sum_le_sum fun i _ => (Multiset.replicate_le_replicate _).mpr (hx i)
  have hzs : (M z).sum = 0 := by rw [components]; simp only [zcast,h1,h2]; rfl
  have cards (t : Fin n → ℕ) : (M t).card = ∑ i, t i := by
    simp [M,Multiset.card_sum]
  by_cases hz : M z=0
  · left
    have hsum := cards z
    rw [hz,Multiset.card_zero] at hsum
    funext i
    have hi : z i=0 := (Finset.sum_eq_zero_iff.mp hsum.symm i (Finset.mem_univ i))
    have := zcast i
    change y i = (0:ℤ)
    omega
  · right
    have he' := hs.2.2 _ hsub hz hzs
    rw [hM] at he'
    have hc := congrArg Multiset.card he'
    rw [cards,cards] at hc
    have hh : (∑ i, ((x i : ℤ)-(z i : ℤ)))=0 := by
      rw [Finset.sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,hc]
      simp
    have hn i (_ : i ∈ (Finset.univ : Finset (Fin n))) : (0:ℤ) ≤ (x i:ℤ)-(z i:ℤ) := by
      exact sub_nonneg.mpr (by exact_mod_cast hx i)
    funext i
    have H := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hh i (Finset.mem_univ i)
    rw [zcast] at H
    omega
