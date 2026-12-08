import AFTD.Prelude
import AFTD.Kb.Tcs.FlatWitness
import AFTD.Kb.Tcs.AffineKFlats
import AFTD.Kb.Tcs.VectorialHasDegreeLe
import AFTD.Kb.Tcs.HasDegreeLe
import AFTD.Kb.Tcs.C

/-!
# flat_witness_zero_of_degree_lt

Topic: cryptography   Node: 5f7cc6fd4038

Provenance: helper lemma. arXiv:2612.07480, Proposition 2.1(1)

Let 1 ≤ k ≤ n. If a vectorial function F : (Fin n → ZMod 2) → (Fin m → ZMod 2) satisfies vectorial_has_degree_le F (k - 1), then for every affine k-flat A in affine_k_flats n k, flat_witness F (A : Set (Fin n → ZMod 2)) = 0.
-/

open Classical in
private lemma flat_witness_zero_of_degree_lt_exists_dir_vec {n k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin n))
    (s : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hfr : Module.finrank (ZMod 2) s.direction = k) (hS : S.card ≤ k - 1) :
    ∃ v ∈ s.direction, v ≠ 0 ∧ ∀ i ∈ S, (v : Fin n → ZMod 2) i = 0 := by
  let φ : s.direction →ₗ[ZMod 2] (S → ZMod 2) :=
    LinearMap.pi (fun i : S => (LinearMap.proj (i : Fin n)).comp (Submodule.subtype s.direction))
  have hker : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    rw [LinearMap.ker_eq_bot] at hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (f := φ) hbot
    rw [hfr, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
    omega
  obtain ⟨x, hx, hxne⟩ := (Submodule.ne_bot_iff (LinearMap.ker φ)).1 hker
  have hxval : (x : Fin n → ZMod 2) ≠ 0 := fun h => hxne (Subtype.ext h)
  refine ⟨x.val, x.2, hxval, ?_⟩
  intro i hi
  have hx0 : φ x = 0 := hx
  have := congrFun hx0 ⟨i, hi⟩
  simpa [φ] using this

open Classical in
private lemma flat_witness_zero_of_degree_lt_monomial_sum_zero {n k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin n))
    (s : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hfr : Module.finrank (ZMod 2) s.direction = k) (hS : S.card ≤ k - 1) :
    (∑ x : Fin n → ZMod 2, if x ∈ (s : Set (Fin n → ZMod 2)) then ∏ i ∈ S, x i else 0) = 0 := by
  obtain ⟨v0, hv0dir, hv0ne, hv0zero⟩ := flat_witness_zero_of_degree_lt_exists_dir_vec hk S s hfr hS
  have hex : ∃ i : Fin n, v0 i ≠ 0 := by
    by_contra h; push Not at h; exact hv0ne (funext h)
  obtain ⟨i0, hi0⟩ := hex
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
    intro z
    have hz : z = (z.val : ZMod 2) := (ZMod.natCast_zmod_val z).symm
    have hlt : z.val < 2 := ZMod.val_lt z
    rw [hz]
    interval_cases z.val
    · left; simp
    · right; norm_num
  have hv0i0 : v0 i0 = 1 := by
    rcases h01 (v0 i0) with h | h
    · exact absurd h hi0
    · exact h
  have hself : ∀ x : Fin n → ZMod 2, x + x = 0 := by
    intro x
    have h2 : (2 : ZMod 2) = 0 := by decide
    have h : (2 : ZMod 2) • x = 0 := by rw [h2]; exact zero_smul (ZMod 2) x
    rw [two_smul] at h
    exact h
  rw [← Finset.sum_filter (fun x => x ∈ (s : Set (Fin n → ZMod 2))) (fun x => ∏ i ∈ S, x i)]
  set t : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x => x ∈ (s : Set (Fin n → ZMod 2))) with ht
  have hmem : ∀ x, x ∈ t ↔ x ∈ (s : Set (Fin n → ZMod 2)) := by intro x; simp [t]
  have hsplit := Finset.sum_filter_add_sum_filter_not t (fun x => x i0 = 0) (fun x => ∏ i ∈ S, x i)
  have heq : (∑ x ∈ t.filter (fun x => ¬ x i0 = 0), (∏ i ∈ S, x i))
      = (∑ x ∈ t.filter (fun x => x i0 = 0), (∏ i ∈ S, x i)) := by
    apply Finset.sum_bij (fun x _ => x + v0)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      obtain ⟨hxt, hxne⟩ := hx
      refine ⟨?_, ?_⟩
      · rw [hmem]
        have hxs : x ∈ (s : Set (Fin n → ZMod 2)) := (hmem x).1 hxt
        have hv := AffineSubspace.vadd_mem_of_mem_direction hv0dir hxs
        simpa [vadd_eq_add, add_comm] using hv
      · simp only [Pi.add_apply, hv0i0]
        rcases h01 (x i0) with h | h
        · exact absurd h hxne
        · rw [h]; decide
    · intro a1 _ a2 _ h
      exact add_right_cancel h
    · intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨hbt, hb0⟩ := hb
      refine ⟨b + v0, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [hmem]
          have hbs : b ∈ (s : Set (Fin n → ZMod 2)) := (hmem b).1 hbt
          have hv := AffineSubspace.vadd_mem_of_mem_direction hv0dir hbs
          simpa [vadd_eq_add, add_comm] using hv
        · simp only [Pi.add_apply, hv0i0, hb0]
          decide
      · rw [add_assoc, hself v0, add_zero]
    · intro x _
      apply Finset.prod_congr rfl
      intro i hi
      simp only [Pi.add_apply, hv0zero i hi, add_zero]
  rw [← hsplit]
  rw [heq]
  exact CharTwo.add_self_eq_zero _

open Classical in
private lemma flat_witness_zero_of_degree_lt_scalar_sum_zero {n k : ℕ} (hk : 1 ≤ k)
    (f : (Fin n → ZMod 2) → ZMod 2) (hf : has_degree_le f (k - 1))
    (s : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hne : (s : Set (Fin n → ZMod 2)).Nonempty)
    (hfr : Module.finrank (ZMod 2) s.direction = k) :
    (∑ x : Fin n → ZMod 2, if x ∈ (s : Set (Fin n → ZMod 2)) then f x else 0) = 0 := by
  obtain ⟨c, hc_card, hc_sum⟩ := hf
  have step1 : (∑ x : Fin n → ZMod 2, if x ∈ (s : Set (Fin n → ZMod 2)) then f x else 0)
      = ∑ x : Fin n → ZMod 2, ∑ S ∈ c, if x ∈ (s : Set (Fin n → ZMod 2)) then (∏ i ∈ S, x i) else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    rw [hc_sum x]
    by_cases hx : x ∈ (s : Set (Fin n → ZMod 2))
    · rw [if_pos hx]
      apply Finset.sum_congr rfl
      intro S _
      rw [if_pos hx]
    · rw [if_neg hx]
      rw [Finset.sum_eq_zero]
      intro S _
      rw [if_neg hx]
  rw [step1, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro S hS
  exact flat_witness_zero_of_degree_lt_monomial_sum_zero hk S s hfr (hc_card S hS)

open Classical in
private lemma flat_witness_zero_of_degree_lt_apply_indicator {n m : ℕ} (F : (Fin n → ZMod 2) → Fin m → ZMod 2)
    (s : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (j : Fin m) :
    flat_witness F (s : Set (Fin n → ZMod 2)) j = ∑ x, if x ∈ (s : Set (Fin n → ZMod 2)) then F x j else 0 := by
  rw [flat_witness, Finset.sum_apply]
  have h := Set.Finite.toFinset_ofPred
    (p := fun x => x ∈ (s : Set (Fin n → ZMod 2)))
    (h := (Set.toFinite (s : Set (Fin n → ZMod 2))))
  rw [h, Finset.sum_filter]

/-- If F has algebraic degree strictly less than k, then its witness vanishes on every affine k-flat. -/
theorem flat_witness_zero_of_degree_lt {n m k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (hdeg : vectorial_has_degree_le F (k - 1)) (A : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (hA : A ∈ affine_k_flats n k) : flat_witness F (A : Set (Fin n → ZMod 2)) = 0 := by
  obtain ⟨hne_bot, hfr⟩ := by simpa [affine_k_flats] using hA
  have hne : (A : Set (Fin n → ZMod 2)).Nonempty :=
    (AffineSubspace.nonempty_iff_ne_bot A).2 hne_bot
  funext j
  rw [flat_witness_zero_of_degree_lt_apply_indicator]
  exact flat_witness_zero_of_degree_lt_scalar_sum_zero hk1 (fun x => F x j) (hdeg j) A hne hfr
