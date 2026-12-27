import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412SharpAllTournaments
import AFTD.Kb.Tcs.AlternatingTransitiveCount
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.IsAlternatingTransitiveSet
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op3412_exact_maximum

Topic: combinatorics   Node: 72dc2a05f849

Provenance: original. Related work: OP-3412, arXiv:2612.14000 Question 9.2(b), Conjecture 1.11 in version 3; exact finite form of the upper bound op3412_sharp_all_tournaments

For all natural numbers n and m with m ≥ 1, the number choose(floor((n+m)/2), m) + choose(floor((n+m−1)/2), m) is the greatest element (IsGreatest) of the set of natural numbers k for which there are a digraph T on Fin n that is a tournament and a colouring c : Fin n → Bool with exactly k alternating transitive m-sets, that is alternating_transitive_count T c m = k.
-/

namespace AltAttain

theorem gap {m : ℕ} (f : Fin m → ℕ) (hf : StrictMono f) :
    ∀ (d : ℕ) (i j : Fin m), i.val + d = j.val → f i + d ≤ f j := by
  intro d
  induction d with
  | zero =>
    intro i j h
    have : i = j := Fin.ext (by omega)
    subst this
    simp
  | succ d ih =>
    intro i j h
    have h1 := ih i ⟨i.val + d, by omega⟩ rfl
    have h2 : f ⟨i.val + d, by omega⟩ < f j := hf (Fin.mk_lt_of_lt_val (by omega))
    omega

/-- Position of the j-th chosen vertex, for the parity class e. -/
theorem pos_lt {n m : ℕ} (e : Bool) (f : Fin m → ℕ) (hf : StrictMono f)
    (hb : ∀ j, f j < (n + m - e.toNat) / 2) (j : Fin m) :
    j.val ≤ f j ∧ 2 * f j - j.val + e.toNat < n := by
  have hj := j.isLt
  have h0 := gap f hf j.val ⟨0, by omega⟩ j (by simp)
  have h1 := gap f hf (m - 1 - j.val) j ⟨m - 1, by omega⟩ (by simp; omega)
  have h2 := hb ⟨m - 1, by omega⟩
  have he : e.toNat ≤ 1 := Bool.toNat_le e
  omega

theorem pos_mono {m : ℕ} (e : ℕ) (f : Fin m → ℕ) (hf : StrictMono f)
    (i j : Fin m) (h : i < j) : 2 * f i - i.val + e < 2 * f j - j.val + e := by
  have h1 := gap f hf (j.val - i.val) i j (by have := Fin.lt_def.mp h; omega)
  have h0 := gap f hf i.val ⟨0, by have := i.isLt; omega⟩ i (by simp)
  have := Fin.lt_def.mp h
  omega

def line (n : ℕ) : Digraph (Fin n) := ⟨fun i j => i < j⟩
def col (n : ℕ) (i : Fin n) : Bool := decide (i.val % 2 = 0)

theorem line_tournament (n : ℕ) : digraph_is_tournament (line n) :=
  ⟨fun _ => lt_irrefl _, fun _ _ h =>
    ⟨fun a => not_lt_of_gt a, fun a => lt_of_le_of_ne (not_lt.mp a) h⟩⟩

theorem lower (n m : ℕ) (hm : 1 ≤ m) :
    ((n+m)/2).choose m + ((n+m-1)/2).choose m ≤
      alternating_transitive_count (line n) (col n) m := by
  classical
  let D : Finset (Σ _ : Bool, Finset ℕ) :=
    Finset.univ.sigma fun e => (Finset.range ((n + m - e.toNat) / 2)).powersetCard m
  have hD : D.card = ((n+m)/2).choose m + ((n+m-1)/2).choose m := by
    simp only [D, Finset.card_sigma, Fintype.sum_bool, Finset.card_powersetCard,
      Finset.card_range, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero]
    omega
  have hmem (p : Σ _ : Bool, Finset ℕ) (hp : p ∈ D) :
      p.2 ⊆ Finset.range ((n + m - p.1.toNat) / 2) ∧ p.2.card = m := by
    simpa [D, Finset.mem_powersetCard] using hp
  have hlt (p : Σ _ : Bool, Finset ℕ) (hp : p ∈ D) (j : Fin m) :
      p.2.orderEmbOfFin (hmem p hp).2 j < (n + m - p.1.toNat) / 2 :=
    Finset.mem_range.mp ((hmem p hp).1 (Finset.orderEmbOfFin_mem _ _ _))
  let q (p : Σ _ : Bool, Finset ℕ) (hp : p ∈ D) (j : Fin m) : Fin n :=
    ⟨2 * p.2.orderEmbOfFin (hmem p hp).2 j - j.val + p.1.toNat,
      (pos_lt p.1 _ (p.2.orderEmbOfFin (hmem p hp).2).strictMono (hlt p hp) j).2⟩
  have hq (p) (hp : p ∈ D) : StrictMono (q p hp) := fun i j h =>
    pos_mono _ _ (p.2.orderEmbOfFin (hmem p hp).2).strictMono i j h
  rw [← hD, alternating_transitive_count]
  refine Finset.card_le_card_of_injOn
    (fun p => if hp : p ∈ D then Finset.univ.image (q p hp) else ∅) ?_ ?_
  · intro p hp
    have hp' : p ∈ D := hp
    have hc : (Finset.univ.image (q p hp')).card = m := by
      rw [Finset.card_image_of_injective _ (hq p hp').injective, Finset.card_univ,
        Fintype.card_fin]
    simp only [hp', dif_pos]
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, hc, q p hp',
        (hq p hp').injective, rfl, fun i j h => hq p hp' h, ?_⟩)
    intro i h he
    have a := (pos_lt p.1 _ (p.2.orderEmbOfFin (hmem p hp').2).strictMono (hlt p hp')
      ⟨i, by omega⟩).1
    have b := (pos_lt p.1 _ (p.2.orderEmbOfFin (hmem p hp').2).strictMono (hlt p hp')
      ⟨i+1, h⟩).1
    simp only [col, q, decide_eq_decide] at he
    simp only at a b
    omega
  · intro p hp r hr h
    have hp' : p ∈ D := hp
    have hr' : r ∈ D := hr
    simp only [hp', hr', dif_pos] at h
    have hfun : q p hp' = q r hr' := by
      refine (StrictMono.range_inj (hq p hp') (hq r hr')).mp ?_
      simpa using congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) h
    have hv (j : Fin m) := congrArg Fin.val (congrFun hfun j)
    have a (j : Fin m) := (pos_lt p.1 _ (p.2.orderEmbOfFin (hmem p hp').2).strictMono
      (hlt p hp') j).1
    have b (j : Fin m) := (pos_lt r.1 _ (r.2.orderEmbOfFin (hmem r hr').2).strictMono
      (hlt r hr') j).1
    have he : p.1.toNat = r.1.toNat := by
      have h0 := hv ⟨0, by omega⟩
      have := Bool.toNat_le p.1
      have := Bool.toNat_le r.1
      simp only [q] at h0
      omega
    have hs (j : Fin m) : p.2.orderEmbOfFin (hmem p hp').2 j =
        r.2.orderEmbOfFin (hmem r hr').2 j := by
      have h0 := hv j
      have := a j
      have := b j
      simp only [q] at h0
      omega
    have h2 : p.2 = r.2 := by
      apply Finset.coe_injective
      rw [← Finset.range_orderEmbOfFin p.2 (hmem p hp').2,
        ← Finset.range_orderEmbOfFin r.2 (hmem r hr').2]
      exact congrArg Set.range (funext hs)
    have h1 : p.1 = r.1 := by
      cases hx : p.1 <;> cases hy : r.1 <;> simp_all
    exact Sigma.ext h1 (heq_of_eq h2)

end AltAttain

theorem op3412_exact_maximum (n m : ℕ) (hm : 1 ≤ m) :
    IsGreatest {k : ℕ | ∃ (T : Digraph (Fin n)) (c : Fin n → Bool),
      digraph_is_tournament T ∧ alternating_transitive_count T c m = k}
      (((n+m)/2).choose m + ((n+m-1)/2).choose m) := by
  refine ⟨⟨AltAttain.line n, AltAttain.col n, AltAttain.line_tournament n, ?_⟩, ?_⟩
  · exact le_antisymm
      (op3412_sharp_all_tournaments hm _ (AltAttain.line_tournament n) _)
      (AltAttain.lower n m hm)
  · rintro k ⟨T, c, ht, rfl⟩
    exact op3412_sharp_all_tournaments hm T ht c
