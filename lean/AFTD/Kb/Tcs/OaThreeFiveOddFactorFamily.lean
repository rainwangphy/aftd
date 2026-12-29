import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.OaThreeFiveTernaryScaling
import AFTD.Kb.Tcs.HasIndexOneOaThreeFiveOdd
import AFTD.Kb.Tcs.OaThreeFiveTernaryHoleRows
import AFTD.Kb.Tcs.OaThreeFiveTernaryInflation
import AFTD.Kb.Tcs.ZmodDiffIsUnitOfCoprimeSix

/-!
# oa_three_five_odd_factor_family

Topic: combinatorics   Node: 053c00dae7eb

Provenance: original. Related work: OP-4505. Extends the order-198 construction https://rainwangphy.github.io/aftd-platform/blog/2026-12-26-op-4505/ using the starred design from oa_three_five_ternary_hole_rows. Compare arXiv:2612.40199, Section 1, Lemma 3.2 and Construction 3.3, and J. Combin. Theory Ser. A 204 (2024), Theorems 1.5 and 1.6, https://doi.org/10.1016/j.jcta.2024.105864. Experiments 91298 and 91357.

For all odd natural numbers k at least three and g at least five such that either three does not divide g or nine divides g, there is an index-one orthogonal array of strength three, degree five and order 3k times (3g+1).
-/

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
namespace OAweave

theorem small_factor (G : Type) [CommRing G] [Fintype G] (hg : 5 ≤ Fintype.card G)
    (u : Fin 5 → G) (hu : ∀ i j, i ≠ j → IsUnit (u i - u j)) :
    has_index_one_oa 3 5 (3*3*(3*Fintype.card G+1)) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F := GaloisField 3 3
  let H := Fin 9
  let _ : Fintype F := Fintype.ofFinite F
  have cf : Fintype.card F = 27 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 3 (by decide)
  have ch : Fintype.card H = 9 := Fintype.card_fin _
  obtain ⟨S,hS,oS⟩ := oa_three_five_ternary_hole_rows F H (by omega) (by omega)
  have hF : has_index_one_oa 3 5 (Fintype.card F) := by
    rw [cf]
    exact has_index_one_oa_three_five_odd (by decide) (by decide)
  have hH : has_index_one_oa 3 5 (Fintype.card H) := by
    rw [ch]
    exact has_index_one_oa_three_five_odd (by decide) (by decide)
  have h := compose G F H hg (by omega) (by omega) u hu hF hH S hS oS
  rw [cf,ch] at h
  convert h using 1
  ring

theorem oddLabels {g : ℕ} (hg : 5 ≤ g) (ho : Odd g) (h3 : ¬ 3 ∣ g ∨ 9 ∣ g) :
    ∃ (G : Type) (r : CommRing G) (f : Fintype G), letI := r; letI := f;
      Fintype.card G = g ∧ ∃ u : Fin 5 → G, ∀ i j, i ≠ j → IsUnit (u i - u j) := by
  obtain ⟨a,m,h,h₂,hm,h₆⟩ := split_odd hg ho
  have hm0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero _)
  let _ : NeZero m := ⟨hm0⟩
  have lift (h5 : 5 ≤ m) : ∀ i j : Fin 5, i ≠ j →
      IsUnit ((i.val : ZMod m) - (j.val : ZMod m)) :=
    zmod_diff_isUnit_of_coprime_six m h5 h₆
  by_cases z : a = 0
  · simp [z] at h
    exact ⟨ZMod m, inferInstance, inferInstance, by rw [ZMod.card,h], fun i => i.val, lift (by omega)⟩
  have ha : 2 ≤ a := by
    by_contra! hh
    rw [show a = 1 by omega,pow_one] at h
    omega
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let K := GaloisField 3 a
  let _ : Fintype K := Fintype.ofFinite K
  have ck : Fintype.card K = 3^a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 a z
  have ht : 5 ≤ Fintype.card K := by
    rw [ck]
    exact le_trans (by decide : 5 ≤ 3^2) (Nat.pow_le_pow_right (by decide) ha)
  obtain ⟨u⟩ : Nonempty (Fin 5 ↪ K) := Function.Embedding.nonempty_of_card_le (by simpa)
  have good (i j : Fin 5) (hij : i ≠ j) : IsUnit (u i - u j) :=
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (u.injective.ne hij))
  by_cases m1 : m = 1
  · exact ⟨K, inferInstance, inferInstance, by rw [h,m1,mul_one,ck], u, good⟩
  refine ⟨K × ZMod m, inferInstance, inferInstance, by rw [Fintype.card_prod,ck,ZMod.card,h],
    fun i => (u i,i.val), ?_⟩
  intro i j hij
  exact Prod.isUnit_iff.mpr ⟨good i j hij,lift (by omega) i j hij⟩

end OAweave

theorem oa_three_five_odd_factor_family {k g : ℕ} (hk : 3 ≤ k) (ok : Odd k)
    (hg : 5 ≤ g) (og : Odd g) (h3 : ¬ 3 ∣ g ∨ 9 ∣ g) :
    has_index_one_oa 3 5 (3*k*(3*g+1)) := by
  obtain ⟨G,r,f,cg,u,hu⟩ := OAweave.oddLabels hg og h3
  let _ := r
  let _ := f
  rw [← cg] at hg ⊢
  by_cases h : k = 3
  · subst k
    exact OAweave.small_factor G hg u hu
  exact OAweave.scale G hg u hu
    (has_index_one_oa_three_five_odd (by obtain ⟨x,hx⟩ := ok; omega) ok)
    (has_index_one_oa_three_five_odd (by omega) ((by decide : Odd 3).mul ok))
