import AFTD.Prelude

/-!
# ulam_independent_transversal

Topic: combinatorics   Node: 24861b0d896f

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Compare shattering by orders in arXiv:2112.01946 and independent transversals in arXiv:1811.02687. See state/campaigns/ulam_anticode_conjecture/shatter-4048.md

Consider a finite set of indices with L>0 choices at each index. A symmetric incompatibility relation between indexed choices rules out at most D indexed choices per choice, summed over all indices including the same index. If L≥4D, one can make a choice at every index with no conflicts between different indices.
-/

set_option maxHeartbeats 1400000
namespace UTransversal
open Finset
variable {ι β : Type} [DecidableEq ι] [DecidableEq β]
variable (A : ι → Finset β) (bad : ι → β → ι → β → Prop) (d : β)

noncomputable def assignments (J : Finset ι) : Finset (ι → β) := by
  classical
  let extend (u : ∀ i ∈ J, β) (i : ι) := if h : i ∈ J then u i h else d
  exact ((J.pi (β := fun _ => β) A).image extend).filter
    (fun f => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ bad i (f i) j (f j))

omit [DecidableEq β] in
lemma mem_assignments {J : Finset ι} {f : ι → β} :
    f ∈ assignments A bad d J ↔
      (∀ i ∈ J, f i ∈ A i) ∧ (∀ i ∉ J, f i = d) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ bad i (f i) j (f j)) := by
  classical
  simp only [assignments,mem_filter]
  constructor
  · rintro ⟨hf,ok⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
    refine ⟨?_,?_,ok⟩
    · intro i hi
      simpa only [dif_pos hi] using mem_pi.mp hu i hi
    · intro i hi
      simp only [dif_neg hi]
  · rintro ⟨inside,outside,ok⟩
    refine ⟨mem_image.mpr ⟨fun i _ => f i,mem_pi.mpr inside,?_⟩,ok⟩
    funext i
    by_cases hi : i ∈ J
    · simp only [dif_pos hi]
    · simp only [dif_neg hi, outside i hi]

lemma delete_one (J : Finset ι) (j : ι) (b : β) :
    ((assignments A bad d J).filter (fun f => f j = b)).card ≤
      (assignments A bad d (J.erase j)).card := by
  classical
  refine card_le_card_of_injOn (fun f : ι → β => Function.update f j d) ?_ ?_
  · intro f hf
    obtain ⟨inside,outside,ok⟩ := (mem_assignments A bad d).mp (mem_filter.mp hf).1
    apply (mem_assignments A bad d).mpr
    refine ⟨?_,?_,?_⟩
    · intro i hi
      obtain ⟨ne,h⟩ := mem_erase.mp hi
      simp only [Function.update_of_ne ne]
      exact inside i h
    · intro i hi
      by_cases h : i = j
      · subst i
        exact Function.update_self _ _ _
      simp only [Function.update_of_ne h]
      exact outside i fun v => hi (mem_erase.mpr ⟨h,v⟩)
    · intro i hi k hk ne
      obtain ⟨ij,ii⟩ := mem_erase.mp hi
      obtain ⟨kj,kk⟩ := mem_erase.mp hk
      simp only [Function.update_of_ne ij,Function.update_of_ne kj]
      exact ok i ii k kk ne
  · intro f hf g hg e
    funext i
    by_cases h : i = j
    · subst i
      exact (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
    simpa only [Function.update_of_ne h] using congrFun e i

variable [∀ i a j b, Decidable (bad i a j b)]

lemma lost {L D : ℕ} (pos : 0 < L) (room : 4*D ≤ L)
    (J : Finset ι) (i : ι) (a : β)
    (deg : (∑ j ∈ J, ((A j).filter (fun b => bad i a j b)).card) ≤ D)
    (ih : ∀ j ∈ J, L * (assignments A bad d (J.erase j)).card ≤
      2 * (assignments A bad d J).card) :
    2 * ((assignments A bad d J).filter (fun f => ∃ j ∈ J, bad i a j (f j))).card ≤
      (assignments A bad d J).card := by
  classical
  let G := assignments A bad d J
  let K := 2 * G.card / L
  let H (j : ι) := (A j).filter (fun b => bad i a j b)
  let V (j : ι) (b : β) := G.filter (fun f => f j = b)
  let B := G.filter (fun f => ∃ j ∈ J, bad i a j (f j))
  have sub : B ⊆ J.biUnion (fun j => (H j).biUnion (V j)) := by
    intro f hf
    obtain ⟨fg,j,hj,badf⟩ := mem_filter.mp hf
    have val := ((mem_assignments A bad d).mp fg).1 j hj
    exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr
      ⟨f j,mem_filter.mpr ⟨val,badf⟩,mem_filter.mpr ⟨fg,rfl⟩⟩⟩
  have charge (j : ι) (hj : j ∈ J) (b : β) : (V j b).card ≤ K := by
    apply (delete_one A bad d J j b).trans
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    exact ih j hj
  have total : B.card ≤ D*K := by
    calc
      _ ≤ ∑ j ∈ J, ((H j).biUnion (V j)).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ j ∈ J, (H j).card * K := by
        refine sum_le_sum fun j hj => ?_
        calc
          _ ≤ ∑ b ∈ H j, (V j b).card := card_biUnion_le
          _ ≤ ∑ _b ∈ H j, K := sum_le_sum fun b _ => charge j hj b
          _ = _ := by simp
      _ ≤ D*K := by rw [← sum_mul]; exact Nat.mul_le_mul_right K deg
  have bound : 4 * B.card ≤ 2 * G.card := by
    calc
      _ ≤ 4 * (D*K) := Nat.mul_le_mul_left _ total
      _ = K * (4*D) := by ring
      _ ≤ K * L := Nat.mul_le_mul_left _ room
      _ ≤ _ := Nat.div_mul_le_self _ _
  change 2 * B.card ≤ G.card
  omega

lemma add_one {L D : ℕ} (pos : 0 < L) (room : 4*D ≤ L)
    (symm : ∀ i a j b, bad i a j b → bad j b i a)
    (J : Finset ι) (i : ι) (hi : i ∉ J) (size : (A i).card = L)
    (deg : ∀ a ∈ A i, (∑ j ∈ J, ((A j).filter (fun b => bad i a j b)).card) ≤ D)
    (ih : ∀ j ∈ J, L * (assignments A bad d (J.erase j)).card ≤
      2 * (assignments A bad d J).card) :
    L * (assignments A bad d J).card ≤ 2 * (assignments A bad d (insert i J)).card := by
  classical
  let G := assignments A bad d J
  let T := assignments A bad d (insert i J)
  have one (a : β) (ha : a ∈ A i) : G.card ≤ 2 * (T.filter fun f => f i = a).card := by
    let fails (f : ι → β) := ∃ j ∈ J, bad i a j (f j)
    have few : 2 * (G.filter fails).card ≤ G.card :=
      lost A bad d pos room J i a (deg a ha) ih
    have split := card_filter_add_card_filter_not (s := G) fails
    have fill : (G.filter fun f => ¬ fails f).card ≤ (T.filter fun f => f i = a).card := by
      refine card_le_card_of_injOn (fun f : ι → β => Function.update f i a) ?_ ?_
      · intro f hf
        obtain ⟨fg,free⟩ := mem_filter.mp hf
        obtain ⟨inside,outside,ok⟩ := (mem_assignments A bad d).mp fg
        refine mem_filter.mpr ⟨(mem_assignments A bad d).mpr ⟨?_,?_,?_⟩,Function.update_self _ _ _⟩
        · intro j hj
          by_cases e : j = i
          · subst j
            simp only [Function.update_self]
            exact ha
          simp only [Function.update_of_ne e]
          exact inside j ((mem_insert.mp hj).resolve_left e)
        · intro j hj
          have e : j ≠ i := fun h => hj (mem_insert.mpr (Or.inl h))
          simp only [Function.update_of_ne e]
          exact outside j fun h => hj (mem_insert_of_mem h)
        · intro j hj k hk ne
          by_cases e : j = i
          · subst j
            simp only [Function.update_self,Function.update_of_ne ne.symm]
            exact fun h => free ⟨k,(mem_insert.mp hk).resolve_left ne.symm,h⟩
          by_cases e' : k = i
          · subst k
            simp only [Function.update_self,Function.update_of_ne e]
            exact fun h => free ⟨j,(mem_insert.mp hj).resolve_left e,symm _ _ _ _ h⟩
          simp only [Function.update_of_ne e,Function.update_of_ne e']
          exact ok j ((mem_insert.mp hj).resolve_left e) k ((mem_insert.mp hk).resolve_left e') ne
      · intro f hf g hg e
        funext j
        by_cases h : j = i
        · subst j
          have u := ((mem_assignments A bad d).mp (mem_filter.mp hf).1).2.1 i hi
          have v := ((mem_assignments A bad d).mp (mem_filter.mp hg).1).2.1 i hi
          exact u.trans v.symm
        simpa only [Function.update_of_ne h] using congrFun e j
    omega
  calc
    _ = ∑ _a ∈ A i, G.card := by simp [size,G]
    _ ≤ ∑ a ∈ A i, 2 * (T.filter fun f => f i = a).card := sum_le_sum one
    _ ≤ 2 * T.card := by
      rw [← mul_sum, sum_card_fiberwise_eq_card_filter T (A i) (fun f => f i)]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)

end UTransversal

open Finset UTransversal

theorem ulam_independent_transversal {ι β : Type} [DecidableEq ι] [DecidableEq β]
    [Nonempty β] {L D : ℕ} (I : Finset ι) (A : ι → Finset β)
    (bad : ι → β → ι → β → Prop) [∀ i a j b, Decidable (bad i a j b)]
    (symm : ∀ i a j b, bad i a j b → bad j b i a)
    (size : ∀ i ∈ I, (A i).card = L)
    (deg : ∀ i ∈ I, ∀ a ∈ A i,
      (∑ j ∈ I, ((A j).filter (fun b => bad i a j b)).card) ≤ D)
    (pos : 0 < L) (room : 4*D ≤ L) :
    ∃ f : ι → β, (∀ i ∈ I, f i ∈ A i) ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ bad i (f i) j (f j) := by
  classical
  let d := Classical.arbitrary β
  let G := assignments A bad d
  have grow (J : Finset ι) : J ⊆ I → (G J).Nonempty ∧
      ∀ i ∈ J, L * (G (J.erase i)).card ≤ 2 * (G J).card := by
    induction J using Finset.strongInductionOn with
    | _ J ih =>
      intro sub
      have step (i : ι) (hi : i ∈ J) : L * (G (J.erase i)).card ≤ 2 * (G J).card := by
        have e : J.erase i ⊆ I := (erase_subset _ _).trans sub
        have prev := ih _ (erase_ssubset hi) e
        have bound (a : β) (ha : a ∈ A i) :
            (∑ j ∈ J.erase i, ((A j).filter (fun b => bad i a j b)).card) ≤ D :=
          (sum_le_sum_of_subset_of_nonneg e (fun _ _ _ => Nat.zero_le _)).trans
            (deg i (sub hi) a ha)
        have t := UTransversal.add_one A bad d pos room symm (J.erase i) i
          (notMem_erase _ _) (size i (sub hi)) bound prev.2
        rw [insert_erase hi] at t
        exact t
      refine ⟨?_,step⟩
      rcases J.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
      · exact ⟨fun _ => d,(mem_assignments A bad d).mpr (by simp)⟩
      have prev := ih _ (erase_ssubset hi) ((erase_subset _ _).trans sub)
      exact card_pos.mp (Nat.pos_of_mul_pos_left
        ((Nat.mul_pos pos (card_pos.mpr prev.1)).trans_le (step i hi)))
  obtain ⟨f,hf⟩ := (grow I Subset.rfl).1
  obtain ⟨inside,_,ok⟩ := (mem_assignments A bad d).mp hf
  exact ⟨f,inside,ok⟩
