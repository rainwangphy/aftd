import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselPoolStandard
import AFTD.Kb.Tcs.CanonicalCarouselTournament
import AFTD.Kb.Tcs.OddCarouselDoubledAdjacency
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.DigraphInducedCopyCount
import AFTD.Kb.Tcs.DigraphHasInducedCopy
import AFTD.Kb.Tcs.CarouselTournament
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.DigraphInduce
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CarouselPhi
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# carousel_standard_count

Topic: combinatorics   Node: 74669490caf4

Provenance: helper lemma. Step toward canonical_carousel_unique_maximizer, OP-4571. Conjecture 3 of arXiv:2103.07047.

The induced canonical carousel count is the number of subsets of the specified size admitting a ranking where forward edges join equal parities and backward edges join opposite parities.
-/

namespace CrPos

/- The two possible values of doubling before reduction, as in
AFTD.Kb.Tcs.ExistsTournamentCarouselCopyCountEq. -/
private theorem double_wrap {k x : ℕ} (hx : x < 2*k+1) :
    (carousel_phi (2*k+1) x).val = x + x ∨
      x + x = (carousel_phi (2*k+1) x).val + (2*k+1) := by
  have wrap (a : ZMod (2*k+1)) :
      (carousel_phi (2*k+1) a).val = a.val + a.val ∨
        a.val + a.val = (carousel_phi (2*k+1) a).val + (2*k+1) := by
    unfold carousel_phi
    rw [two_mul a]
    exact (lt_or_ge (a.val+a.val) (2*k+1)).imp ZMod.val_add_of_lt ZMod.val_add_val_of_le
  simpa only [ZMod.val_natCast_of_lt hx] using wrap (x : ZMod (2*k+1))

private theorem shift {d x y : ℕ} (hd : d ≤ 1) (hx : d ≤ x) (hy : d ≤ y) :
    ((x < y ∧ x % 2 = y % 2) ∨ (y < x ∧ x % 2 ≠ y % 2)) ↔
      ((x-d < y-d ∧ (x-d) % 2 = (y-d) % 2) ∨
       (y-d < x-d ∧ (x-d) % 2 ≠ (y-d) % 2)) := by
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;> omega

end CrPos

theorem carousel_canonical_positions (n : ℕ) :
    ∃ p : Fin n ≃ Fin n, ∀ i j, (canonical_carousel_tournament n).Adj i j ↔
      (p i < p j ∧ (p i).val % 2 = (p j).val % 2) ∨
      (p j < p i ∧ (p i).val % 2 ≠ (p j).val % 2) := by
  classical
  -- In even order the translation sends the omitted residue to zero.
  let d := 2 * (n / 2) + 1 - n
  have hd : d ≤ 1 := by unfold d; omega
  have hn : n + d = 2 * (n / 2) + 1 := by unfold d; omega
  let a (i : Fin n) := (↑(i.val + d) : ZMod (2 * (n / 2) + 1))
  let q (i : Fin n) := (carousel_phi (2 * (n / 2) + 1) (a i)).val
  have hw (i : Fin n) :
      q i = i.val + d + (i.val + d) ∨
      i.val + d + (i.val + d) = q i + (2 * (n / 2) + 1) :=
    CrPos.double_wrap (k := n / 2) (x := i.val + d) (by omega)
  have hlo (i : Fin n) : d ≤ q i := by
    have := hw i
    omega
  let p (i : Fin n) : Fin n := ⟨q i - d, by
    have hi := hlo i
    have hv : q i < 2 * (n / 2) + 1 := ZMod.val_lt _
    omega⟩
  have hinj : Function.Injective p := by
    intro i j hij
    have he := congrArg Fin.val hij
    change q i - d = q j - d at he
    have hi := hlo i
    have hj := hlo j
    have wi := hw i
    have wj := hw j
    apply Fin.ext
    omega
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro i j
  have ha : (canonical_carousel_tournament n).Adj i j ↔
      (carousel_tournament (n / 2)).Adj (a i) (a j) := by
    simp only [canonical_carousel_tournament, carousel_tournament, a, Nat.cast_add,
      add_sub_add_right_eq_sub]
  exact ha.trans ((odd_carousel_doubled_adjacency (a i) (a j)).trans
    (CrPos.shift hd (hlo i) (hlo j)))

namespace Cr
open Finset

variable {V : Type}

noncomputable def signT (T : Digraph V) (i j : V) : ℤ := by
  classical
  exact if T.Adj i j then 1 else if T.Adj j i then -1 else 0

theorem signT_pos (T : Digraph V) (i j : V) : signT T i j = 1 ↔ T.Adj i j := by
  classical
  by_cases h : T.Adj i j <;> by_cases h' : T.Adj j i <;> norm_num [signT, h, h']

theorem signT_skew {T : Digraph V} (ht : digraph_is_tournament T) : Skew (signT T) := by
  classical
  constructor
  · intro i j
    by_cases hij : i = j
    · subst j
      simp [signT, ht.1 i]
    by_cases h : T.Adj i j
    · norm_num [signT, h, (ht.2 i j hij).mp h]
    · norm_num [signT, h, (ht.2 j i (Ne.symm hij)).mpr h]
  · intro i j hij
    by_cases h : T.Adj i j
    · exact Or.inl ((signT_pos T i j).mpr h)
    · exact Or.inr (by simp [signT, h, (ht.2 j i hij.symm).mpr h])

theorem tourn (n : ℕ) : digraph_is_tournament (canonical_carousel_tournament n) := by
  obtain ⟨p, hp⟩ := carousel_canonical_positions n
  refine ⟨fun i => by simp [hp], ?_⟩
  intro i j hij
  have hn : p i ≠ p j := fun e => hij (p.injective e)
  rcases lt_or_gt_of_ne hn with hl|hl <;> simp [hp, hl, not_lt_of_ge hl.le, eq_comm]

variable [DecidableEq V]

noncomputable def copies (S : V → V → ℤ) (m : ℕ) (U : Finset V) : Finset (Finset V) := by
  classical
  exact (U.powersetCard m).filter (Std S)

omit [DecidableEq V] in
theorem mem_copies {S : V → V → ℤ} {m : ℕ} {U X : Finset V} :
    X ∈ copies S m U ↔ X ⊆ U ∧ X.card = m ∧ Std S X := by
  classical
  simp only [copies, mem_filter, mem_powersetCard, and_assoc]

omit [DecidableEq V] in
private theorem std_adj {T : Digraph V} (ht : digraph_is_tournament T) {X : Finset V}
    {f : V → ℕ} (h : StdAt (signT T) X f) {i j : V} (hi : i ∈ X) (hj : j ∈ X) :
    T.Adj i j ↔ (f i < f j ∧ f i % 2 = f j % 2) ∨
      (f j < f i ∧ f i % 2 ≠ f j % 2) := by
  rw [← signT_pos]
  rcases lt_trichotomy (f i) (f j) with hl|he|hl
  · rw [h.edge i hi j hj hl]
    by_cases hp : f i % 2 = f j % 2 <;> norm_num [alt, hl, not_lt_of_ge hl.le, hp]
  · have hij := h.toRank.inj hi hj he
    subst j
    simp [(signT_skew ht).diag]
  · rw [(signT_skew ht).skew i j, h.edge j hj i hi hl]
    by_cases hp : f i % 2 = f j % 2
    · norm_num [alt, hl, not_lt_of_ge hl.le, hp]
    · norm_num [alt, hl, not_lt_of_ge hl.le, hp, Ne.symm hp]

theorem std_copy {T : Digraph V} (ht : digraph_is_tournament T)
    {m : ℕ} {X : Finset V} (hc : X.card = m) :
    Std (signT T) X ↔
      digraph_has_induced_copy (canonical_carousel_tournament m) (digraph_induce T X) := by
  classical
  obtain ⟨p, hp⟩ := carousel_canonical_positions m
  constructor
  · rintro ⟨f, hf⟩
    let g : X → Fin m := fun i => ⟨f i.val, (hf.toRank.lt i.prop).trans_eq hc⟩
    have hg : Function.Bijective g := by
      constructor
      · intro i j he
        exact Subtype.ext (hf.toRank.inj i.prop j.prop (congrArg Fin.val he))
      · intro i
        obtain ⟨x, hx, hfx⟩ := hf.toRank.atIdx i.val (i.isLt.trans_eq hc.symm)
        exact ⟨⟨x, hx⟩, Fin.ext hfx⟩
    let e : X ≃ Fin m := Equiv.ofBijective g hg
    let b : Fin m ≃ X := p.trans e.symm
    have hpos (i : Fin m) : f (b i).val = (p i).val :=
      congrArg Fin.val (e.apply_symm_apply (p i))
    refine ⟨b.toEmbedding, ?_⟩
    intro i j
    change T.Adj (b i).val (b j).val ↔ _
    simp only [std_adj ht hf (b i).prop (b j).prop, hpos, hp, Fin.lt_def]
  · rintro ⟨g, hg⟩
    let e : Fin m ≃ X := Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, by simp [hc]⟩)
    let r : X ≃ Fin m := e.symm.trans p
    let f (i : V) := if hi : i ∈ X then (r ⟨i, hi⟩).val else 0
    have hf (i : X) : f i.val = (r i).val := by simp [f, i.prop]
    have ha (i j : X) : T.Adj i.val j.val ↔
        (f i.val < f j.val ∧ f i.val % 2 = f j.val % 2) ∨
        (f j.val < f i.val ∧ f i.val % 2 ≠ f j.val % 2) := by
      have h := hg (e.symm i) (e.symm j)
      change T.Adj (e (e.symm i)).val (e (e.symm j)).val ↔ _ at h
      rw [e.apply_symm_apply, e.apply_symm_apply, hp] at h
      rw [hf, hf]
      exact h
    refine ⟨f, { image := ?_, edge := ?_ }⟩
    · ext k
      rw [mem_image, mem_range, hc]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hf ⟨x, hx⟩).trans_lt (r ⟨x, hx⟩).isLt
      · intro hk
        let j : Fin m := ⟨k, hk⟩
        let i := r.symm j
        exact ⟨i.val, i.prop, (hf i).trans (congrArg Fin.val (r.apply_symm_apply j))⟩
    · intro i hi j hj hl
      have hadj : T.Adj i j ↔ f i % 2 = f j % 2 := by
        simpa only [hl, not_lt_of_ge hl.le, true_and, false_and, or_false]
          using ha ⟨i, hi⟩ ⟨j, hj⟩
      have hij : i ≠ j := fun h => hl.ne (congrArg f h)
      unfold alt
      split
      · rename_i he
        exact (signT_pos T i j).mpr (hadj.mpr he)
      · rename_i he
        exact ((signT_skew ht).unit i j hij).resolve_left
          (fun h => he (hadj.mp ((signT_pos T i j).mp h)))

theorem std_whole {n : ℕ} {T : Digraph (Fin n)} (ht : digraph_is_tournament T) :
    Std (signT T) Finset.univ ↔ digraph_has_induced_copy (canonical_carousel_tournament n) T := by
  rw [std_copy ht (m := n) (X := Finset.univ) (by simp)]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨fun i => (g i).val, fun _ _ h => g.injective (Subtype.ext h)⟩, hg⟩
  · rintro ⟨g, hg⟩
    let b : Fin n ↪ (Finset.univ : Finset (Fin n)) :=
      ⟨fun i => ⟨g i, mem_univ _⟩, fun _ _ h => g.injective (congrArg Subtype.val h)⟩
    exact ⟨b, hg⟩

end Cr

theorem carousel_standard_count {n m : ℕ} {T : Digraph (Fin n)} (ht : digraph_is_tournament T) :
    digraph_induced_copy_count (canonical_carousel_tournament m) T =
      (Cr.copies (Cr.signT T) m Finset.univ).card := by
  classical
  unfold digraph_induced_copy_count
  rw [Fintype.card_fin]
  apply congrArg Finset.card
  ext X
  rw [Cr.mem_copies, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]
  by_cases hc : X.card = m
  · rw [Cr.std_copy ht hc]
  · simp [hc]
