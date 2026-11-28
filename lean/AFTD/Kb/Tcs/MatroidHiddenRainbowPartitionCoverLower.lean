import AFTD.Prelude
import AFTD.Kb.Tcs.G

/-!
# matroid_hidden_rainbow_partition_cover_lower

Topic: algorithms   Node: 148c86be88da

Provenance: original. Related work: Hidden full-fiber route to OP-1998, based on https://arxiv.org/abs/2611.23624. The certificate model and harmonic counting argument are developed in state/campaigns/matroid-in1302/rainbow.md. For the different exact counting objective with ordinary pooled tests see https://arxiv.org/abs/2001.00441.

Fix natural numbers n, k and m, including zero. For each output l in Fin m, let part(l) assign each row of Fin n a block index in Fin n, and let label(l) assign it a prescribed color in Fin k. Assume label(l) is injective on each fiber of part(l). Assume further that for every coloring f from Fin n to Fin k, some output l and a permutation of each fiber realize f by assigning row x the prescribed label of its permuted row in the same fiber. Then the nth power of the rational harmonic sum of the reciprocals of 1 through k is at most the natural number m viewed as a rational.
-/

open scoped BigOperators

private theorem rainbow_factorial (s : Finset ℕ) :
    s.card.factorial ≤ ∏ i ∈ s, (i+1) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
    let z := s.max' hs
    have hz : z ∈ s := s.max'_mem hs
    have hle : s.card ≤ z+1 := by
      have hsub : s ⊆ Finset.range (z+1) := fun i hi => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (s.le_max' i hi))
      simpa using Finset.card_le_card hsub
    have hsmall := ih (s.erase z) (Finset.erase_ssubset hz)
    have hcard := Finset.card_erase_add_one hz
    calc
      s.card.factorial = ((s.erase z).card+1) * (s.erase z).card.factorial := by
        conv_lhs => rw [← hcard,Nat.factorial_succ]
      _ ≤ (z+1) * (∏ i ∈ s.erase z, (i+1)) := Nat.mul_le_mul (by omega) hsmall
      _ = ∏ i ∈ s, (i+1) := Finset.mul_prod_erase _ _ hz

private theorem rainbow_block {α : Type*} [Fintype α] {k : ℕ} (h : α → Fin k)
    (hinj : Function.Injective h) :
    (Fintype.card α).factorial * (∏ x, ((h x).val+1 : ℚ)⁻¹) ≤ 1 := by
  classical
  let g : α → ℕ := fun x => (h x).val
  have hg : Function.Injective g := Fin.val_injective.comp hinj
  have hnat := rainbow_factorial (Finset.univ.image g)
  rw [Finset.card_image_of_injective _ hg,Finset.card_univ,Finset.prod_image hg.injOn] at hnat
  rw [Finset.prod_inv_distrib, mul_inv_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hnat

theorem matroid_hidden_rainbow_partition_cover_lower (n k m : ℕ)
    (part : Fin m → Fin n → Fin n) (label : Fin m → Fin n → Fin k)
    (hrainbow : ∀ l x y, part l x = part l y → label l x = label l y → x = y)
    (hcover : ∀ f : Fin n → Fin k, ∃ l : Fin m,
      ∃ p : (c : Fin n) → Equiv.Perm {x : Fin n // part l x = c},
        ∀ x, f x = label l ((p (part l x) ⟨x,rfl⟩).val)) :
    (∑ i : Fin k, (i.val+1 : ℚ)⁻¹)^n ≤ m := by
  classical
  let w (i : Fin k) : ℚ := (i.val+1 : ℚ)⁻¹
  let W (f : Fin n → Fin k) := ∏ x, w (f x)
  let F (l : Fin m) (c : Fin n) := {x : Fin n // part l x = c}
  let P (l : Fin m) := (c : Fin n) → Equiv.Perm (F l c)
  let gen (y : (l : Fin m) × P l) (x : Fin n) := label y.1 ((y.2 (part y.1 x) ⟨x,rfl⟩).val)
  have hgen : Function.Surjective gen := by
    intro f
    obtain ⟨l,p,h⟩ := hcover f
    exact ⟨⟨l,p⟩,(funext h).symm⟩
  have heq (l : Fin m) (p : P l) : W (gen ⟨l,p⟩) = W (label l) := by
    let e := Equiv.sigmaFiberEquiv (part l)
    let perm := e.symm.trans ((Equiv.sigmaCongrRight p).trans e)
    exact Equiv.prod_comp perm (fun x => w (label l x))
  have hleaf (l : Fin m) : (∑ p : P l, W (gen ⟨l,p⟩)) ≤ 1 := by
    simp only [heq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hcard : Fintype.card (P l) = ∏ c, (Fintype.card (F l c)).factorial := by
      simp [P,Fintype.card_pi,Fintype.card_perm]
    rw [hcard,Nat.cast_prod]
    change (∏ c : Fin n, ((Fintype.card (F l c)).factorial : ℚ)) * (∏ x, w (label l x)) ≤ 1
    rw [← Fintype.prod_fiberwise (part l) (fun x => w (label l x)),← Finset.prod_mul_distrib]
    apply Finset.prod_le_one
    · intro c _; dsimp [w]; positivity
    · intro c _
      apply rainbow_block (fun x : F l c => label l x.val)
      intro x y hxy
      exact Subtype.ext (hrainbow l _ _ (x.property.trans y.property.symm) hxy)
  calc
    (∑ i : Fin k, (i.val+1 : ℚ)⁻¹)^n = ∑ f : Fin n → Fin k, W f := Fintype.sum_pow w n
    _ ≤ ∑ f : Fin n → Fin k, ∑ _y : {y // gen y = f}, W f := by
      apply Finset.sum_le_sum
      intro f _
      obtain ⟨y,hy⟩ := hgen f
      haveI : Nonempty {y // gen y = f} := ⟨⟨y,hy⟩⟩
      have hcard : (1 : ℚ) ≤ Fintype.card {y // gen y = f} := by
        exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos)
      have hw : 0 ≤ W f := by dsimp [W,w]; positivity
      simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard hw
    _ = ∑ y, W (gen y) := Fintype.sum_fiberwise' gen W
    _ = ∑ l : Fin m, ∑ p : P l, W (gen ⟨l,p⟩) := Fintype.sum_sigma _
    _ ≤ ∑ _l : Fin m, (1 : ℚ) := Finset.sum_le_sum fun l _ => hleaf l
    _ = m := by simp
