import AFTD.Prelude
import AFTD.Kb.Tcs.BinaryErasureRank
import AFTD.Kb.Tcs.BinaryDualWords

/-!
# binary_erasure_nullity_count

Topic: information   Node: 576edcaf4ae5

Provenance: helper lemma. PR-3003, arXiv:2612.27233, Lemma V.9 (Rank and nullity), equation (33). Proof step.

For a binary linear code H of length n and a set R of coordinates, the number of dual words of H whose support is contained in R is exactly 2^(|R|−d(R)), where d(R) is binary_erasure_rank H R.
-/

theorem binary_erasure_nullity_count {n : ℕ} (H : Submodule (ZMod 2) (Fin n → ZMod 2))
    (R : Finset (Fin n)) :
    ((binary_dual_words H).filter fun v =>
      (Finset.univ.filter fun i => v i ≠ 0) ⊆ R).card =
    2^(R.card - binary_erasure_rank H R) := by
  classical
  let f := LinearMap.funLeft (ZMod 2) (ZMod 2) (fun i : R => (i : Fin n))
  let W := H.map f
  let D := (binary_dual_words H).filter fun v =>
    (Finset.univ.filter fun i => v i ≠ 0) ⊆ R
  let e := dotProductEquiv (ZMod 2) R
  have z (v : Fin n → ZMod 2) : v ∈ D ↔
      (∀ u ∈ H, dotProduct v u = 0) ∧ (∀ i, i ∉ R → v i = 0) := by
    simp only [D,binary_dual_words,Finset.mem_filter,Finset.mem_univ,true_and]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h i hi
      exact by_contra fun a => hi (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩))
    · intro h i hi
      exact by_contra fun a => (Finset.mem_filter.mp hi).2 (h i a)
  have eq (v u : Fin n → ZMod 2) (hv : ∀ i, i ∉ R → v i = 0) :
      e (f v) (f u) = dotProduct v u := by
    change (∑ i : R, v i * u i) = ∑ i : Fin n, v i * u i
    rw [← Finset.sum_subtype R (fun i => Iff.rfl) (fun i => v i * u i)]
    exact Finset.sum_subset (Finset.subset_univ R) fun i _ hi => by rw [hv i hi,zero_mul]
  have into (v : D) : e (f v.val) ∈ W.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨he,hz⟩ := (z v.val).mp v.property
    rw [eq _ _ hz, he u hu]
  let E : D → W.dualAnnihilator := fun v => ⟨e (f v.val),into v⟩
  have bij : Function.Bijective E := by
    constructor
    · intro x y h
      have q : f x.val = f y.val := e.injective (congrArg Subtype.val h)
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ R
      · exact congrFun q (⟨i,hi⟩ : R)
      rw [((z _).mp x.property).2 i hi, ((z _).mp y.property).2 i hi]
    · intro w
      let v : Fin n → ZMod 2 := fun i => if hi : i ∈ R then e.symm w.val ⟨i,hi⟩ else 0
      have vz (i : Fin n) (hi : i ∉ R) : v i = 0 := dif_neg hi
      have ev : e (f v) = w.val := by
        have fe : f v = e.symm w.val := by
          funext i
          simp [f,v,i.property]
        rw [fe,e.apply_symm_apply]
      have m : v ∈ D := by
        refine (z v).mpr ⟨?_,vz⟩
        intro u hu
        rw [← eq _ _ vz,ev]
        exact (Submodule.mem_dualAnnihilator _).mp w.property _ (Submodule.mem_map.mpr ⟨u,hu,rfl⟩)
      exact ⟨⟨v,m⟩,Subtype.ext ev⟩
  have card := Nat.card_congr (Equiv.ofBijective E bij)
  rw [Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=W.dualAnnihilator),
    Nat.card_eq_fintype_card (α:=ZMod 2), ZMod.card,
    Nat.card_eq_fintype_card,Fintype.card_coe] at card
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_pi,Fintype.card_coe] at dim
  change D.card = 2^(R.card - Module.finrank (ZMod 2) W)
  rw [card]
  congr 1
  omega
