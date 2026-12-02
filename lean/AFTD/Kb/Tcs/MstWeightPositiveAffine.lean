import AFTD.Prelude
import AFTD.Kb.Tcs.MstWeight

/-!
# mst_weight_positive_affine

Topic: algorithms   Node: 8aa001df818c

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4: normalize independent instances into separated intervals without changing their optimal spanning trees.

For a finite connected simple graph on Fin n, replacing every edge weight w by a*w+b with a positive changes the minimum spanning tree weight to a times its former value plus b times n-1.
-/

open scoped Classical
open Finset

private noncomputable def costs {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) : Set ℝ :=
  {z | ∃ T : SimpleGraph (Fin n), ∃ _ : T ≤ G, ∃ _ : T.IsTree, (∑ e ∈ T.edgeFinset, w e) = z}

private lemma costs_finite {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) : (costs G w).Finite := by
  apply (Set.finite_range (fun T : SimpleGraph (Fin n) => ∑ e ∈ T.edgeFinset, w e)).subset
  rintro z ⟨T, _, _, rfl⟩
  exact ⟨T, rfl⟩

private lemma costs_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (hG : G.Connected) : (costs G w).Nonempty := by
  obtain ⟨T, hle, ht⟩ := hG.exists_isTree_le
  exact ⟨_, T, hle, ht, rfl⟩

private lemma costs_affine_sum {n : ℕ} (T : SimpleGraph (Fin n)) (ht : T.IsTree)
    (w : Sym2 (Fin n) → ℝ) (a b : ℝ) :
    (∑ e ∈ T.edgeFinset, (a * w e + b)) = a * (∑ e ∈ T.edgeFinset, w e) + b * (n - 1 : ℕ) := by
  have h := ht.card_edgeFinset
  have hc : T.edgeFinset.card = n - 1 := by simp only [Fintype.card_fin] at h; omega
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const_zero, Finset.sum_const,
    nsmul_eq_mul, hc]
  ring

theorem mst_weight_positive_affine {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (w : Sym2 (Fin n) → ℝ) (a b : ℝ) (ha : 0 < a) :
    mst_weight G (fun e => a * w e + b) = a * mst_weight G w + b * (n - 1 : ℕ) := by
  let S := costs G w
  let R := costs G (fun e => a * w e + b)
  have hs : S.Nonempty := costs_nonempty G w hG
  have hr : R.Nonempty := costs_nonempty G _ hG
  have hsfin : S.Finite := costs_finite G w
  have hrfin : R.Finite := costs_finite G _
  have hsim : ∀ x ∈ S, a*x+b*(n-1:ℕ) ∈ R := by
    rintro x ⟨T, hle, ht, rfl⟩
    exact ⟨T, hle, ht, costs_affine_sum T ht w a b⟩
  have hrim : ∀ y ∈ R, ∃ x ∈ S, y = a*x+b*(n-1:ℕ) := by
    rintro y ⟨T, hle, ht, rfl⟩
    exact ⟨_, ⟨T,hle,ht,rfl⟩, costs_affine_sum T ht w a b⟩
  change sInf R = a * sInf S + b * (n - 1 : ℕ)
  apply le_antisymm
  · apply csInf_le hrfin.bddBelow
    exact hsim _ (hs.csInf_mem hsfin)
  · apply le_csInf hr
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hrim y hy
    have h := csInf_le hsfin.bddBelow hx
    nlinarith
