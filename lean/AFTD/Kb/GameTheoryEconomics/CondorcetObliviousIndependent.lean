import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousMatch
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousCapacity
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousIidBalance
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_oblivious_independent

Topic: social_choice   Node: b20382773b03

Provenance: original. Related work: OP-4157, IN-2930. The opposition bound in https://arxiv.org/pdf/2506.22133 and the exposition https://arxiv.org/pdf/2606.14666 motivate this independent-query sharpness question. The sharp arbitrary coupling in https://arxiv.org/pdf/1602.05807 (Theorem 3 and Corollary 5) does not require a deterministic outsider on finite sets. This result concerns just one order and independent draws.

For any real t and ε with t ≥ 0, 4t³ = 1 and ε > 0, there are a natural n ≥ 5 and a single function g from finite subsets of Fin n to Fin n such that g(W) is outside W whenever 1 ≤ |W| ≤ 4. For every natural r with 1 ≤ r ≤ 4 both of the following hold. For each a in Fin n, n times the number of functions x from Fin r to Fin n with g(image x) = a is n^r. The number of functions x from Fin r to Fin n such that x(i) < g(image x) for all i is at least (1 − (t − t^4) − ε)n^r. Here image x is the set of distinct values, so samples may repeat.
-/

open Finset

theorem condorcet_oblivious_independent (t ε : ℝ) (ht : 0 ≤ t) (hc : 4*t^3 = 1) (he : 0 < ε) :
    ∃ n : ℕ, 5 ≤ n ∧ ∃ g : Finset (Fin n) → Fin n,
      (∀ W : Finset (Fin n), 1 ≤ #W → #W ≤ 4 → g W ∉ W) ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      (∀ a : Fin n, n * #((univ : Finset (Fin r → Fin n)).filter
        (fun x => g (univ.image x) = a)) = n ^ r) ∧
      (1 - (t - t^4) - ε) * (n : ℝ)^r ≤
        (#((univ : Finset (Fin r → Fin n)).filter
        (fun x => ∀ i, x i < g (univ.image x))) : ℝ) := by
  classical
  have ht1 : t ≤ 1 := by
    by_contra! h
    nlinarith [one_le_pow₀ h.le (n:=3)]
  have hd : 0 ≤ t-t^4 := by nlinarith [congrArg (fun z : ℝ => z*t) hc]
  have hdu : t-t^4 ≤ 3/4 := by nlinarith [congrArg (fun z : ℝ => z*t) hc]
  obtain ⟨n, hn, hp⟩ := Nat.exists_infinite_primes (40 + ⌈9/ε⌉₊)
  have hn' : (40:ℝ) ≤ n := by exact_mod_cast (show 40 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hne : 9 ≤ (n:ℝ)*ε := by
    apply (div_le_iff₀ he).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈9/ε⌉₊ ≤ n by omega))
  let L := ⌈(n:ℝ)*(t-t^4)⌉₊ + 8
  have hu : (L:ℝ) < (n:ℝ)*(t-t^4) + 9 := by
    unfold L
    push_cast
    linarith [Nat.ceil_lt_add_one (mul_nonneg hn0.le hd)]
  have hL : L < n := by
    have h : (L:ℝ) < n := by nlinarith
    exact_mod_cast h
  let l : Fin n := ⟨L, hL⟩
  have hl : (n:ℝ)*(t-t^4) + 4 ≤ l.val := by
    change _ ≤ (L:ℝ)
    unfold L
    push_cast
    linarith [Nat.le_ceil ((n:ℝ)*(t-t^4))]
  have hbal (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) :
      ∃ G : Finset (Fin n) → Fin n,
        (∀ W : Finset (Fin n), #W = k → G W ∉ W ∧ (l ≤ G W → ∀ x ∈ W, x < G W)) ∧
        (∀ a b, #(((univ : Finset (Fin n)).powersetCard k).filter (fun W => G W = a)) =
          #(((univ : Finset (Fin n)).powersetCard k).filter (fun W => G W = b))) := by
    obtain ⟨R, hR⟩ := hp.dvd_choose_self (k := k) (by omega) (by omega)
    have hsize : 2*k ≤ l.val := by change 2*k ≤ L; unfold L; omega
    obtain ⟨G,hG,hGb⟩ := condorcet_oblivious_match n k R l hsize hR
      (condorcet_oblivious_capacity n k R l hk hk' hR t ht hc hl)
    exact ⟨G,hG,fun a b => (hGb a).trans (hGb b).symm⟩
  letI : Nonempty (Fin n) := ⟨l⟩
  choose! G hG hGb using hbal
  let g (W : Finset (Fin n)) := G (#W) W
  have hg (W : Finset (Fin n)) (hw : 1 ≤ #W) (hw' : #W ≤ 4) :
      g W ∉ W ∧ (l ≤ g W → ∀ x ∈ W, x < g W) := hG _ hw hw' W rfl
  refine ⟨n, by omega, g, fun W h h' => (hg W h h').1, ?_⟩
  intro r hr hr'
  have hb (a : Fin n) : n * #((univ : Finset (Fin r → Fin n)).filter
      (fun x => g (univ.image x) = a)) = n ^ r := by
    apply condorcet_oblivious_iid_balance n r hr hr' g _ a
    intro k hk hk' a b
    have hh (d : Fin n) :
        (((univ : Finset (Fin n)).powersetCard k).filter (fun W => g W = d)) =
        (((univ : Finset (Fin n)).powersetCard k).filter (fun W => G k W = d)) := by
      apply filter_congr
      intro W hw
      simp only [g, (mem_powersetCard.mp hw).2]
    rw [hh, hh]
    exact hGb k hk hk' a b
  refine ⟨hb, ?_⟩
  let out (x : Fin r → Fin n) := g (univ.image x)
  let S := (univ : Finset (Fin r → Fin n)).filter (fun x => l ≤ out x)
  have hct : n * #S = (n-L) * n^r := by
    have hm : Set.MapsTo out ↑S ↑(Ici l) := fun x hx => mem_Ici.mpr (mem_filter.mp hx).2
    rw [card_eq_sum_card_fiberwise hm, mul_sum]
    have H (a : Fin n) (ha : a ∈ Ici l) :
        n * #(S.filter (fun x => out x = a)) = n ^ r := by
      have hs : S.filter (fun x => out x = a) = univ.filter (fun x => out x = a) := by
        ext x
        simp only [S, mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact mem_Ici.mp ha,h⟩⟩
      rw [hs]
      exact hb a
    rw [sum_const_nat H, Fin.card_Ici]
  have sub : S ⊆ (univ : Finset (Fin r → Fin n)).filter
      (fun x => ∀ i, x i < g (univ.image x)) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    have hi : x i ∈ univ.image x := mem_image_of_mem _ (mem_univ _)
    exact (hg _ (card_pos.mpr ⟨_,hi⟩) (card_image_le.trans (by simpa using hr'))).2
      (mem_filter.mp hx).2 _ hi
  apply le_trans _ (Nat.cast_le.mpr (card_le_card sub))
  have hrct : (n:ℝ)*#S = ((n:ℝ)-L)*n^r := by
    have h : (n:ℝ)*#S = ((n-L : ℕ):ℝ)*n^r := by exact_mod_cast hct
    rwa [Nat.cast_sub hL.le] at h
  apply le_of_mul_le_mul_left _ hn0
  rw [hrct, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [hu,hne]
