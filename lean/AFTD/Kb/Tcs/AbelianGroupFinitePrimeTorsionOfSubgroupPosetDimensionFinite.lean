import AFTD.Prelude
import AFTD.Kb.Tcs.IsPosetRealizer
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.C

/-!
# abelian_group_finite_prime_torsion_of_subgroup_poset_dimension_finite

Topic: combinatorics   Node: a19194525b02

Provenance: formalization of a published result. Source: arXiv:2612.07407 Sec. 4 -- Finite-Dimensional Posets

Let A be an abelian additive group. If the subgroup lattice of A, ordered by inclusion, has finite Dushnik-Miller dimension (there exist a natural number d and d linear orders on AddSubgroup A realizing the inclusion order), then the set of elements x in A satisfying p • x = 0 for some prime p is finite.
-/

private instance abelian_group_finite_prime_torsion_of_subgroup_poset_dimension_finite_zmodModule
    (p : ℕ) (A : Type*) [AddCommGroup A] :
    Module (ZMod p) ↥(AddSubgroup.torsionBy A (p:ℤ)) := AddSubgroup.torsionBy.zmodModule

set_option maxHeartbeats 1000000 in
private theorem abelian_group_finite_prime_torsion_of_subgroup_poset_dimension_finite_cfg_le_dim
    {A : Type*} [AddCommGroup A] {d : ℕ} (R : Fin d → LinearOrder (AddSubgroup A))
    (hR : is_poset_realizer (· ≤ ·) R)
    (m : ℕ) (a b : Fin m → AddSubgroup A)
    (hle : ∀ i j, i ≠ j → a i ≤ b j)
    (hnot : ∀ i, ¬ a i ≤ b i) : m ≤ d := by
  have hk : ∀ i, ∃ k : Fin d, ¬ (R k).le (a i) (b i) := by
    intro i
    exact not_forall.mp (fun h => hnot i ((hR (a i) (b i)).mpr h))
  let kk : Fin m → Fin d := fun i => Classical.choose (hk i)
  have hkspec : ∀ i, ¬ (R (kk i)).le (a i) (b i) := fun i => Classical.choose_spec (hk i)
  have hinj : Function.Injective kk := by
    intro i j hij
    by_contra hne
    have h1 : (R (kk i)).le (a i) (b j) := (hR (a i) (b j)).mp (hle i j hne) (kk i)
    have h2 : (R (kk i)).le (a j) (b i) := (hR (a j) (b i)).mp (hle j i (Ne.symm hne)) (kk i)
    have hii : ¬ (R (kk i)).le (a i) (b i) := hkspec i
    have hjj : ¬ (R (kk i)).le (a j) (b j) := by rw [hij]; exact hkspec j
    have hA : ¬ (R (kk i)).le (a j) (a i) := fun h => hjj ((R (kk i)).le_trans (a j) (a i) (b j) h h1)
    have hB : ¬ (R (kk i)).le (a i) (a j) := fun h => hii ((R (kk i)).le_trans (a i) (a j) (b i) h h2)
    rcases (R (kk i)).le_total (a i) (a j) with h | h
    · exact hB h
    · exact hA h
  simpa using Fintype.card_le_of_injective kk hinj

set_option maxHeartbeats 1000000 in
private theorem abelian_group_finite_prime_torsion_of_subgroup_poset_dimension_finite_infinite_torsion
    (p : ℕ) [hp : Fact p.Prime] (A : Type*) [AddCommGroup A]
    (hinf : ¬ (AddSubgroup.torsionBy A (p:ℤ) : Set A).Finite) (m : ℕ) :
    ∃ a b : Fin m → AddSubgroup A, (∀ i j, i ≠ j → a i ≤ b j) ∧ (∀ i, ¬ a i ≤ b i) := by
  obtain ⟨v, hv⟩ : ∃ v : Fin m → (AddSubgroup.torsionBy A (p:ℤ)), LinearIndependent (ZMod p) v := by
    have hrank : (m : Cardinal) ≤ Module.rank (ZMod p) (AddSubgroup.torsionBy A (p:ℤ)) := by
      by_contra h
      have hlt : Module.rank (ZMod p) (AddSubgroup.torsionBy A (p:ℤ)) < (m : Cardinal) :=
        lt_of_not_ge h
      have hlt' : Module.rank (ZMod p) (AddSubgroup.torsionBy A (p:ℤ)) < Cardinal.aleph0 :=
        hlt.trans Cardinal.natCast_lt_aleph0
      have hfr : Module.Free (ZMod p) (AddSubgroup.torsionBy A (p:ℤ)) :=
        Module.Free.of_divisionRing (ZMod p) _
      haveI := hfr
      have hfin : Module.Finite (ZMod p) (AddSubgroup.torsionBy A (p:ℤ)) :=
        Module.rank_lt_aleph0_iff.mp hlt'
      haveI := hfin
      have hfinB : Finite (AddSubgroup.torsionBy A (p:ℤ)) :=
        Module.finite_of_finite (ZMod p) (M := AddSubgroup.torsionBy A (p:ℤ))
      exact hinf (Set.finite_coe_iff.mpr hfinB)
    exact natCast_le_rank_iff.mp hrank
  let B : AddSubgroup A := AddSubgroup.torsionBy A (p:ℤ)
  let φ : ↥B →+ A := B.subtype
  let a : Fin m → AddSubgroup A := fun i =>
    AddSubgroup.map φ ((Submodule.span (ZMod p) ({v i} : Set ↥B)).toAddSubgroup)
  let b : Fin m → AddSubgroup A := fun i =>
    AddSubgroup.map φ
      ((Submodule.span (ZMod p) (Set.range (fun t : {t : Fin m // t ≠ i} => v t))).toAddSubgroup)
  refine ⟨a, b, ?_, ?_⟩
  · intro i j hij
    have hspan : Submodule.span (ZMod p) ({v i} : Set ↥B) ≤
        Submodule.span (ZMod p) (Set.range (fun t : {t : Fin m // t ≠ j} => v t)) := by
      rw [Submodule.span_le]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Submodule.subset_span ⟨⟨i, hij⟩, rfl⟩
    exact AddSubgroup.map_mono (Submodule.toAddSubgroup_mono hspan)
  · intro i h
    have hmem : φ (v i) ∈ b i :=
      h (AddSubgroup.mem_map_of_mem φ (Submodule.subset_span (Set.mem_singleton _)))
    rw [AddSubgroup.mem_map] at hmem
    obtain ⟨y, hy, hyeq⟩ := hmem
    have hyv : y = v i := B.subtype_injective hyeq
    have hvmem : v i ∈ Submodule.span (ZMod p) (Set.range (fun t : {t : Fin m // t ≠ i} => v t)) := by
      rw [← hyv]; exact hy
    have hvmem' : v i ∈ Submodule.span (ZMod p) (v '' {j : Fin m | j ≠ i}) := by
      rwa [Set.image_eq_range]
    exact hv.notMem_span_image (s := {j : Fin m | j ≠ i}) (x := i) (by simp) hvmem'

set_option maxHeartbeats 1000000 in
private theorem abelian_group_finite_prime_torsion_of_subgroup_poset_dimension_finite_infinite_primes
    (A : Type*) [AddCommGroup A]
    (hPinf : Set.Infinite {p : ℕ | p.Prime ∧ ∃ x : A, x ≠ 0 ∧ p • x = 0}) (m : ℕ) :
    ∃ a b : Fin m → AddSubgroup A, (∀ i j, i ≠ j → a i ≤ b j) ∧ (∀ i, ¬ a i ≤ b i) := by
  let e := Set.Infinite.natEmbedding {p : ℕ | p.Prime ∧ ∃ x : A, x ≠ 0 ∧ p • x = 0} hPinf
  let q : Fin m → ℕ := fun i => (e (i : ℕ)).val
  have hqprime : ∀ i, (q i).Prime := fun i => (e (i : ℕ)).prop.1
  have hqinj : Function.Injective q := by
    intro i j hij
    have h1 : e (i : ℕ) = e (j : ℕ) := Subtype.ext hij
    have h2 : (i : ℕ) = (j : ℕ) := e.injective h1
    exact Fin.ext h2
  let x : Fin m → A := fun i => Classical.choose (e (i : ℕ)).prop.2
  have hxne : ∀ i, x i ≠ 0 := fun i => (Classical.choose_spec (e (i : ℕ)).prop.2).1
  have hxzero : ∀ i, q i • x i = 0 := fun i => (Classical.choose_spec (e (i : ℕ)).prop.2).2
  let a : Fin m → AddSubgroup A := fun i => AddSubgroup.closure ({x i} : Set A)
  let b : Fin m → AddSubgroup A := fun i =>
    AddSubgroup.closure (Set.range (fun t : {t : Fin m // t ≠ i} => x t))
  let Pi : Fin m → ℕ := fun i => ∏ t ∈ Finset.univ.erase i, q t
  have hPidvd : ∀ (i : Fin m) (t : {t : Fin m // t ≠ i}), q t ∣ Pi i := fun i t =>
    Finset.dvd_prod_of_mem (f := q) (Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩)
  refine ⟨a, b, ?_, ?_⟩
  · intro i j hij
    dsimp only [a, b]
    refine (AddSubgroup.closure_le _).mpr ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact AddSubgroup.subset_closure ⟨⟨i, hij⟩, rfl⟩
  · intro i h
    have hximem : x i ∈ b i := h (AddSubgroup.subset_closure (Set.mem_singleton _))
    have hb_le : b i ≤ AddSubgroup.torsionBy A ((Pi i : ℕ) : ℤ) := by
      refine (AddSubgroup.closure_le _).mpr ?_
      intro y hy
      rw [Set.mem_range] at hy
      obtain ⟨t, rfl⟩ := hy
      obtain ⟨c, hc⟩ : ∃ c, Pi i = q t * c := hPidvd i t
      exact (AddSubgroup.torsionBy.nsmul_iff (n := Pi i) (x := x t)).mpr
        (by rw [hc, mul_nsmul, hxzero t, nsmul_zero])
    have hxPi : (Pi i) • x i = 0 :=
      (AddSubgroup.torsionBy.nsmul_iff (n := Pi i) (x := x i)).mp (hb_le hximem)
    have hdvd : q i ∣ Pi i := by
      have hord : addOrderOf (x i) = q i := by
        haveI : Fact (q i).Prime := Fact.mk (hqprime i)
        exact addOrderOf_eq_prime_iff.mpr ⟨hxzero i, hxne i⟩
      have h2 : addOrderOf (x i) ∣ Pi i :=
        (addOrderOf_dvd_iff_nsmul_eq_zero (x := x i) (n := Pi i)).mpr hxPi
      rwa [hord] at h2
    have hdvd' : q i ∣ ∏ t ∈ Finset.univ.erase i, q t := hdvd
    obtain ⟨t, htmem, hdt⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp (hqprime i)) q).mp hdvd'
    have hq : q t = q i := (Nat.Prime.dvd_iff_eq (hqprime t) (hqprime i).ne_one).mp hdt
    exact (Finset.mem_erase.mp htmem).1 (hqinj hq)

/-- If the subgroup lattice of an abelian group has finite Dushnik-Miller dimension, then it contains only finitely many elements of prime order. -/
theorem abelian_group_finite_prime_torsion_of_subgroup_poset_dimension_finite (A : Type*) [AddCommGroup A]
    (h_dim : ∃ (d : ℕ) (R : Fin d → LinearOrder (AddSubgroup A)), is_poset_realizer (· ≤ ·) R) :
    Set.Finite {x : A | ∃ p : ℕ, p.Prime ∧ p • x = 0} := by
  obtain ⟨d, R, hR⟩ := h_dim
  by_contra hInf
  have hcfg : ∀ m : ℕ, ∃ a b : Fin m → AddSubgroup A,
      (∀ i j, i ≠ j → a i ≤ b j) ∧ (∀ i, ¬ a i ≤ b i) := by
    intro m
    let S : Set ℕ := {p : ℕ | p.Prime ∧ ∃ x : A, x ≠ 0 ∧ p • x = 0}
    by_cases hP : Set.Finite S
    · have hex : ∃ p ∈ S, ¬ (↑(AddSubgroup.torsionBy A (p:ℤ)) : Set A).Finite := by
        by_contra hcon
        have hall : ∀ p ∈ S, (↑(AddSubgroup.torsionBy A (p:ℤ)) : Set A).Finite := by
          intro p hp
          by_contra hnp
          exact hcon ⟨p, hp, hnp⟩
        refine hInf ?_
        have hsub : {x : A | ∃ p : ℕ, p.Prime ∧ p • x = 0} ⊆ ({0} : Set A) ∪
            ⋃ p ∈ S, (↑(AddSubgroup.torsionBy A (p:ℤ)) : Set A) := by
          intro x hx
          by_cases h0 : x = 0
          · exact Or.inl (by simp [h0])
          · obtain ⟨p, hp, hpx⟩ := hx
            exact Or.inr (Set.mem_iUnion₂.mpr ⟨p, ⟨hp, x, h0, hpx⟩,
              (AddSubgroup.torsionBy.nsmul_iff).mpr hpx⟩)
        have hfin : (({0} : Set A) ∪ ⋃ p ∈ S,
            (↑(AddSubgroup.torsionBy A (p:ℤ)) : Set A)).Finite :=
          Set.Finite.union (Set.finite_singleton 0) (Set.Finite.biUnion hP hall)
        exact hfin.subset hsub
      obtain ⟨p, hpS, hpinf⟩ := hex
      haveI : Fact p.Prime := ⟨hpS.1⟩
      exact abelian_group_finite_prime_torsion_of_subgroup_poset_dimension_finite_infinite_torsion
        p A hpinf m
    · have hPin : S.Infinite := hP
      exact abelian_group_finite_prime_torsion_of_subgroup_poset_dimension_finite_infinite_primes
        A hPin m
  obtain ⟨a, b, hle, hnot⟩ := hcfg (d + 1)
  have hle' := abelian_group_finite_prime_torsion_of_subgroup_poset_dimension_finite_cfg_le_dim
    R hR (d + 1) a b hle hnot
  omega
