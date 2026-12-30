import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionOfPowerStep
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionStableRanks
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_factored_difference

Topic: combinatorics   Node: b3a332f20cc9

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Raw power monotonicity when the top event factors into pure wins. The construction permits mixed edges not altering this event. See raw-products.md and experiment 92766.

Suppose there are p disjoint winning blocks inside a ground with matching number at most p, all edges are nonempty, and every subset retaining p contains a win in each block. Other edges may cross the blocks. With p held fixed the sum of the power gaps on every restriction is bounded above by that on the full ground.
-/

set_option maxHeartbeats 1200000
namespace Retain.Factored
open Finset Retain.Pure Power Reserve
open scoped Classical
variable {V : Type} [DecidableEq V] {p : ℕ}
  {H : Finset (Finset V)} {B : Fin p → Finset V} {W U X : Finset V}

/-- For the blocks in I either side can win. Every other block must win on X. -/
noncomputable def choices (H : Finset (Finset V)) (B : Fin p → Finset V)
    (W : Finset V) (I : Finset (Fin p)) :=
  W.powerset.filter fun X => ∀ i, Pack H (X ∩ B i) 1 ∨ (i ∈ I ∧ Pack H (B i \ X) 1)

lemma choices_card (hB : ∀ i, B i ⊆ W)
    (sep : Pairwise fun i j => Disjoint (B i) (B j))
    (ex : ∀ i X, Pack H (X ∩ B i) 1 → ¬ Pack H (B i \ X) 1)
    (I : Finset (Fin p)) :
    (choices H B W I).card = 2^I.card * (good H B W univ).card := by
  induction I using Finset.induction_on with
  | empty =>
    simp [choices,good]
  | @insert i I hi ih =>
    let D := choices H B W (insert i I)
    let P := fun X => Pack H (X ∩ B i) 1
    have closed : ∀ X ∈ D, Retain.Pure.flip (B i) X ∈ D := by
      intro X hx
      obtain ⟨x,h⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset
        (sdiff_subset.trans (mem_powerset.mp x)) (sdiff_subset.trans (hB i))),?_⟩
      intro j
      by_cases e : i = j
      · subst j
        rw [flip_on,show B i \ Retain.Pure.flip (B i) X = X ∩ B i by
          ext v
          by_cases hv : v ∈ B i <;> simp [Retain.Pure.flip,hv]]
        rcases h i with a|a
        · exact Or.inr ⟨mem_insert_self _ _,a⟩
        · exact Or.inl a.2
      · rw [flip_off (sep e),flip_sdiff (sep e)]
        exact h j
    have a := flip_count D closed P (by intro X x; unfold P; rw [flip_on]; exact ex i X x)
    have b : D.filter P = choices H B W I := by
      ext X
      simp only [D,choices,mem_filter,P]
      constructor
      · rintro ⟨⟨x,h⟩,w⟩
        refine ⟨x,fun j => ?_⟩
        by_cases e : j = i
        · subst j; exact Or.inl w
        · exact (h j).imp_right fun t => ⟨(mem_insert.mp t.1).resolve_left e,t.2⟩
      · rintro ⟨x,h⟩
        exact ⟨⟨x,fun j => (h j).imp_right fun t => ⟨mem_insert_of_mem t.1,t.2⟩⟩,
          (h i).resolve_right (fun a => hi a.1)⟩
    have c : (D.filter fun X => ¬ P X ∧ ¬ P (Retain.Pure.flip (B i) X)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X x
      obtain ⟨d,e,f⟩ := mem_filter.mp x
      apply f
      unfold P
      rw [flip_on]
      exact (((mem_filter.mp d).2 i).resolve_left e).2
    rw [b,c,card_empty,add_zero,ih] at a
    rw [card_insert_of_notMem hi,pow_succ']
    rw [mul_assoc]
    exact a.symm

/-- The blocks with a win on X alone. -/
noncomputable def active (H : Finset (Finset V)) (B : Fin p → Finset V)
    (X : Finset V) :=
  univ.filter fun i => Pack H (X ∩ B i) 1

def covers (H : Finset (Finset V)) (B : Fin p → Finset V)
    (U X : Finset V) :=
  ∀ i, Pack H (X ∩ B i) 1 ∨ Pack H ((U \ X) ∩ B i) 1

lemma active_pack (hne : ∀ a ∈ H, a.Nonempty)
    (sep : Pairwise fun i j => Disjoint (B i) (B j)) (X : Finset V) :
    Pack H X (active H B X).card :=
  pack_all (I := active H B X) (B := B) hne sep fun _ a => (mem_filter.mp a).2

lemma covered (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (sep : Pairwise fun i j => Disjoint (B i) (B j)) (x : X ⊆ U)
    (u : U ⊆ W) (c : covers H B U X) :
    ¬ exceptional H U p X ∧ level H X ≤ (active H B X).card := by
  let I := active H B X
  have a : Pack H (U \ X) (Iᶜ).card := by
    refine pack_all (B := B) hne sep fun i t => ?_
    exact (c i).resolve_left fun h => (mem_compl.mp t) (mem_filter.mpr ⟨mem_univ i,h⟩)
  have b : I.card + (Iᶜ).card = p := by
    rw [card_compl]
    have d : I.card ≤ p := by simpa using card_le_univ I
    simp only [Fintype.card_fin]
    omega
  have r : Pack H X (level H X) := le_rfl
  constructor
  · rintro ⟨Y,y,h,f⟩
    have ys := mem_powerset.mp y
    have l : I.card ≤ level H X := active_pack hne sep X
    have t : Pack H Y I.card := l.trans h
    have z := join_pack hne t a (Disjoint.mono_left ys disjoint_sdiff_self_right)
    rw [b] at z
    apply f
    apply grow z
    intro i hi
    rcases mem_union.mp hi with k|k
    · exact mem_sdiff.mpr ⟨x (ys k),fun m => (mem_sdiff.mp m).2 k⟩
    · exact mem_sdiff.mpr ⟨(mem_sdiff.mp k).1,
        fun m => (mem_sdiff.mp k).2 (mem_sdiff.mp m).1⟩
  · change level H X ≤ I.card
    by_contra! g
    have t := grow (join_pack hne r a disjoint_sdiff_self_right)
      ((union_subset x sdiff_subset).trans u)
    exact hp (le_trans (by omega : p+1 ≤ level H X + (Iᶜ).card) t)

lemma cover_of_regular (hne : ∀ a ∈ H, a.Nonempty)
    (sep : Pairwise fun i j => Disjoint (B i) (B j))
    (factor : ∀ Y ⊆ W, Pack H Y p → haveAll H B univ Y) (u : U ⊆ W)
    (r : ¬ exceptional H U p X) (l : level H X ≤ (active H B X).card) :
    covers H B U X := by
  intro i
  by_cases e : Pack H (X ∩ B i) 1
  · exact Or.inl e
  have g : haveAll H B (active H B X) (X \ B i) := by
    intro j t
    have z := (mem_filter.mp t).2
    have ne : j ≠ i := fun a => e (a ▸ z)
    apply grow z
    intro k s
    obtain ⟨m,n⟩ := mem_inter.mp s
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨m,disjoint_left.mp (sep ne) n⟩,n⟩
  have t : Pack H (U \ (X \ (X \ B i))) p := by
    by_contra h
    exact r ⟨X \ B i,mem_powerset.mpr sdiff_subset,l.trans (pack_all hne sep g),h⟩
  refine Or.inr (grow (factor _ (sdiff_subset.trans u) t i (mem_univ i)) ?_)
  intro k s
  obtain ⟨m,n⟩ := mem_inter.mp s
  refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,?_⟩,n⟩
  exact fun h => (mem_sdiff.mp m).2 (mem_sdiff.mpr ⟨h,fun q => (mem_sdiff.mp q).2 n⟩)

lemma covers_card (hne : ∀ a ∈ H, a.Nonempty)
    (sep : Pairwise fun i j => Disjoint (B i) (B j))
    (ex : ∀ i X, Pack H (X ∩ B i) 1 → ¬ Pack H (B i \ X) 1)
    (factor : ∀ Y ⊆ W, Pack H Y p → haveAll H B univ Y) (u : U ⊆ W) :
    cnt U (covers H B U) = 2^p * total H U p := by
  let T := fun i => U ∩ B i
  have st : Pairwise fun i j => Disjoint (T i) (T j) :=
    fun _ _ h => (sep h).mono inter_subset_right inter_subset_right
  have et : ∀ i X, Pack H (X ∩ T i) 1 → ¬ Pack H (T i \ X) 1 :=
    fun i X a b => ex i X (grow a (subset_inter inter_subset_left (inter_subset_right.trans inter_subset_right)))
      (grow b (sdiff_subset_sdiff_left _ inter_subset_right))
  have xeq : ∀ X ⊆ U, ∀ i, X ∩ T i = X ∩ B i := by
    intro X x i
    rw [show T i = U ∩ B i from rfl,← inter_assoc,inter_eq_left.mpr x]
  have a : U.powerset.filter (covers H B U) = choices H T U univ := by
    ext X
    rw [mem_filter,choices,mem_filter]
    refine and_congr_right fun x => ?_
    unfold covers
    apply forall_congr'
    intro i
    rw [xeq X (mem_powerset.mp x), show T i \ X = (U \ X) ∩ B i by
      ext k; simp [T,and_assoc,and_left_comm,and_comm]]
    simp
  have b : (good H T U univ).card = total H U p := by
    unfold total cnt
    refine congrArg Finset.card ?_
    ext X
    simp only [good,mem_filter]
    refine and_congr_right fun x => ?_
    have y := mem_powerset.mp x
    constructor
    · intro h
      have z : haveAll H B univ X := by
        intro i hi
        rw [← xeq X y i]
        exact h i hi
      simpa using pack_all hne sep z
    · intro h i hi
      rw [xeq X y]
      exact factor _ (y.trans u) h i hi
  have q := choices_card (fun i => show T i ⊆ U from inter_subset_left) st et univ
  rw [card_univ,Fintype.card_fin,b] at q
  change (U.powerset.filter (covers H B U)).card = _
  rw [a]
  exact q

lemma gap_count (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (sep : Pairwise fun i j => Disjoint (B i) (B j))
    (ex : ∀ i X, Pack H (X ∩ B i) 1 → ¬ Pack H (B i \ X) 1)
    (factor : ∀ Y ⊆ W, Pack H Y p → haveAll H B univ Y) (u : U ⊆ W) :
    sumV H U p = (cnt U (fun X => ¬ exceptional H U p X ∧
      ¬ level H X ≤ (active H B X).card) : ℤ) := by
  have a := cnt_split U (fun X => ¬ exceptional H U p X)
    (fun X => level H X ≤ (active H B X).card)
  have b : cnt U (fun X => ¬ exceptional H U p X ∧ level H X ≤ (active H B X).card) =
      cnt U (covers H B U) := le_antisymm
    (cnt_le fun _ _ h => cover_of_regular hne sep factor u h.1 h.2)
    (cnt_le fun _ x h => covered hne hp sep x u h)
  rw [b,covers_card hne sep ex factor u] at a
  rw [sumV_regular hne (fun t => hp (grow t u))]
  omega
end Retain.Factored

open Retain Retain.Pure Retain.Power Retain.Factored Finset in
/-- Suppose there are p disjoint winning blocks inside a ground with matching number at most p, all edges are nonempty, and every subset retaining p contains a win in each block. Other edges may cross the blocks. With p held fixed the sum of the power gaps on every restriction is bounded above by that on the full ground. -/
theorem matching_retention_factored_difference {V : Type} [DecidableEq V]
    {p : ℕ} (H : Finset (Finset V)) (B : Fin p → Finset V)
    {W U : Finset V} (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (sep : Pairwise fun i j => Disjoint (B i) (B j))
    (hB : ∀ i, B i ⊆ W) (win : ∀ i, Pack H (B i) 1)
    (factor : ∀ Y ⊆ W, Pack H Y p → haveAll H B univ Y) (u : U ⊆ W) :
    sumV H U p ≤ sumV H W p := by
  classical
  have e := exclusive hne sep hB win (by simpa using hp)
  rw [gap_count hne hp sep e factor u,gap_count hne hp sep e factor (Subset.refl W)]
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro X x
  obtain ⟨s,r,t⟩ := mem_filter.mp x
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp s).trans u),
    fun a => r (exceptional_restrict u a),t⟩
