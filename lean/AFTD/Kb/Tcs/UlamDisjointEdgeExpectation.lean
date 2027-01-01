import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_disjoint_edge_expectation

Topic: combinatorics   Node: d06a33f7e35b

Provenance: helper lemma. IN-3898, OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. Toward the uniform case at common length three in ulam_anticode_conjecture. See state/campaigns/ulam_anticode_conjecture/matching.md.

Given four distinct positions of a uniform random permutation of at least eight symbols, the mean of the product of two nonnegative functions of the first and second pairs of labels respectively is at most 1+16/n times the product of their means.
-/

set_option maxHeartbeats 1800000
namespace UWeak
open UBound Finset
open scoped BigOperators

private lemma coupled_relabel {n : ℕ} (W : Pool n) {c d i j : Fin n}
    (hc : c ∈ W) (hd : d ∈ W) (cd : c ≠ d)
    (hi : i ∈ W) (hj : j ∈ W) (ij : i ≠ j) :
    ∃ e : Word n, e c = i ∧ e d = j ∧ ∀ x ∉ W, e x = x := by
  let t := Equiv.swap c i
  have tc : t c = i := Equiv.swap_apply_left _ _
  have td : t d ≠ i := fun h => cd (t.injective (tc.trans h.symm))
  refine ⟨t.trans (Equiv.swap (t d) j), ?_, Equiv.swap_apply_left _ _, ?_⟩
  · change Equiv.swap (t d) j (t c) = i
    rw [tc, Equiv.swap_apply_of_ne_of_ne td.symm ij]
  intro x hx
  have tx : t x = x := Equiv.swap_apply_of_ne_of_ne
    (fun e => hx (e.symm ▸ hc)) (fun e => hx (e.symm ▸ hi))
  have xd : x ≠ t d := fun e => hx ((t.injective (tx.trans e)).symm ▸ hd)
  change Equiv.swap (t d) j (t x) = x
  rw [tx, Equiv.swap_apply_of_ne_of_ne xd (show x ≠ j from fun e => hx (e.symm ▸ hj))]

private lemma coupled_mass {n : ℕ} (W : Pool n) {c d : Fin n}
    (hc : c ∈ W) (hd : d ∈ W) (cd : c ≠ d)
    (F : Word n → ℝ) (g : Fin n → Fin n → ℝ)
    (fixF : ∀ p e : Word n, (∀ x ∉ W, e x = x) → F (p * e) = F p) :
    (W.offDiag.card : ℝ) * (𝔼 p : Word n, F p * g (p c) (p d)) =
      𝔼 p : Word n, F p * ∑ q ∈ W.offDiag, g (p q.1) (p q.2) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.expect_sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl ?_
  intro q hq
  obtain ⟨hi,hj,ij⟩ := Finset.mem_offDiag.mp hq
  obtain ⟨e,ec,ed,ef⟩ := coupled_relabel W hc hd cd hi hj ij
  symm
  refine Fintype.expect_equiv (Equiv.mulRight e) _ _ ?_
  intro p
  change F p * g (p q.1) (p q.2) = F (p * e) * g (p (e c)) (p (e d))
  rw [fixF p e ef, ec, ed]

private lemma coupled_total {n : ℕ} {c d : Fin n} (cd : c ≠ d)
    (g : Fin n → Fin n → ℝ) (p : Word n) :
    (∑ q ∈ (univ : Pool n).offDiag, g (p q.1) (p q.2)) =
      ((univ : Pool n).offDiag.card : ℝ) * (𝔼 r : Word n, g (r c) (r d)) := by
  have eq (r : Word n) :
      (∑ q ∈ (univ : Pool n).offDiag, g (r q.1) (r q.2)) =
        ∑ q ∈ (univ : Pool n).offDiag, g q.1 q.2 := by
    refine Finset.sum_equiv (Equiv.prodCongr r r) ?_ (fun _ _ => rfl)
    intro q
    simp [Finset.mem_offDiag, r.injective.eq_iff]
  have h := coupled_mass univ (mem_univ c) (mem_univ d) cd
    (fun _ => 1) g (fun _ _ _ => rfl)
  simp only [one_mul, eq, Fintype.expect_const] at h
  exact (eq p).trans h.symm

private lemma coupled_factor {n : ℕ} (hn : 8 ≤ n) :
    (n : ℝ) * (n - 1 : ℝ) ≤ (n - 2 : ℝ) * (n - 3 : ℝ) * (1 + 16 / (n : ℝ)) := by
  have h : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith only [h]
  field_simp
  nlinarith only [h, sq_nonneg ((n : ℝ) - 8)]

end UWeak
open UWeak UBound Finset
open scoped BigOperators

theorem ulam_disjoint_edge_expectation {n : ℕ} (hn : 8 ≤ n) (a b c d : Fin n)
    (ab : a ≠ b) (cd : c ≠ d) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (f g : Fin n → Fin n → ℝ) (fpos : ∀ i j, 0 ≤ f i j) (gpos : ∀ i j, 0 ≤ g i j) :
    (𝔼 p : Word n, f (p a) (p b) * g (p c) (p d)) ≤
      (1 + 16 / (n : ℝ)) * (𝔼 p : Word n, f (p a) (p b)) *
        (𝔼 p : Word n, g (p c) (p d)) := by
  let W : Pool n := (univ.erase a).erase b
  let F (p : Word n) := f (p a) (p b)
  let G := 𝔼 p : Word n, g (p c) (p d)
  have hc : c ∈ W := by simp [W, ac.symm, bc.symm]
  have hd : d ∈ W := by simp [W, ad.symm, bd.symm]
  have hf : ∀ p e : Word n, (∀ x ∉ W, e x = x) → F (p * e) = F p := by
    intro p e he
    change f (p (e a)) (p (e b)) = f (p a) (p b)
    rw [he a (by simp [W]), he b (by simp [W])]
  have cw : W.card = n - 2 := by
    unfold W
    rw [card_erase_of_mem (show b ∈ univ.erase a by simp [ab.symm]), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  have wcard : (W.offDiag.card : ℝ) = (n - 2 : ℝ) * (n - 3 : ℝ) := by
    rw [offDiag_card, ← Nat.mul_sub_one, cw, Nat.sub_sub, Nat.cast_mul,
      Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 2 + 1 ≤ n by omega)]
    norm_num
  have ucard : ((univ : Pool n).offDiag.card : ℝ) = (n : ℝ) * (n - 1 : ℝ) := by
    rw [offDiag_card, ← Nat.mul_sub_one, card_univ, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have h : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have wp : 0 < (W.offDiag.card : ℝ) := by
    rw [wcard]
    exact mul_pos (by linarith only [h]) (by linarith only [h])
  have fac : ((univ : Pool n).offDiag.card : ℝ) ≤
      (W.offDiag.card : ℝ) * (1 + 16 / (n : ℝ)) := by
    rw [ucard, wcard]
    exact coupled_factor hn
  have fp : 0 ≤ 𝔼 p : Word n, F p := Finset.expect_nonneg fun _ _ => fpos _ _
  have gp : 0 ≤ G := Finset.expect_nonneg fun _ _ => gpos _ _
  apply le_of_mul_le_mul_left _ wp
  calc
    _ = (𝔼 p : Word n, F p * ∑ q ∈ W.offDiag, g (p q.1) (p q.2)) :=
      coupled_mass W hc hd cd F g hf
    _ ≤ (𝔼 p : Word n, F p * (((univ : Pool n).offDiag.card : ℝ) * G)) := by
      apply Finset.expect_le_expect
      intro p _
      refine mul_le_mul_of_nonneg_left ?_ (fpos _ _)
      refine le_trans ?_ (coupled_total cd g p).le
      exact sum_le_sum_of_subset_of_nonneg (offDiag_mono (subset_univ W))
        (fun _ _ _ => gpos _ _)
    _ = ((univ : Pool n).offDiag.card : ℝ) * ((𝔼 p : Word n, F p) * G) := by
      rw [← Finset.expect_mul]
      ring
    _ ≤ (W.offDiag.card : ℝ) * (1 + 16 / (n : ℝ)) * ((𝔼 p : Word n, F p) * G) :=
      mul_le_mul_of_nonneg_right fac (mul_nonneg fp gp)
    _ = _ := by
      dsimp only [F, G]
      ring
