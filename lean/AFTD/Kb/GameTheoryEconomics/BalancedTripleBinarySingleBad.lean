import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTriplePivotDichotomy

/-!
# balanced_triple_binary_single_bad

Topic: fair_division   Node: 77a5b16a0e75

Provenance: original. Related work: IN-3290, OP-3985. Balanced Fair Division arXiv:2612.29275, §7. Compare balanced_ef_one_one_binary on full allocations, balanced_pair_binary_single_bad on retained pairs, and the closed matching criterion in arXiv:1901.09527. See pivot.md and experiment 90691.

For every positive number n of agents and every natural number s of spare items, take 3n+s items indexed from zero. Give each agent i an arbitrary predicate H_i on sets of items. There are n pairwise disjoint triples F_i, one per agent. A spare is any item in none of these triples. Call an item x safe at triple F_j if there is a single three-element subset Y of the union of F_j and {x} such that for every agent i, H_i(Y) implies H_i(F_i). Then some assigned triple is safe for every spare, and for every assigned triple any two spares that are both unsafe at it are equal.
-/

open Finset

namespace Rain3290

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

lemma closed_matching (R : Finset ι) (B : Finset α) (d : α → Finset ι)
    (non : B.Nonempty) (big : R.card ≤ B.card)
    (hits : ∀ a ∈ B, (d a).Nonempty ∧ d a ⊆ R) :
    ∃ S ⊆ R, S.Nonempty ∧ ∃ g : ι → α,
      (∀ i ∈ S, g i ∈ B ∧ i ∈ d (g i) ∧ d (g i) ⊆ S) ∧
      ∀ i ∈ S, ∀ j ∈ S, g i = g j → i = j := by
  classical
  have inside : B.biUnion d ⊆ R := by
    intro i hi
    obtain ⟨a, ha, h⟩ := mem_biUnion.mp hi
    exact (hits a ha).2 h
  let W := B.powerset.filter fun F => F.Nonempty ∧ (F.biUnion d).card ≤ F.card
  have hW : W.Nonempty :=
    ⟨B, mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl B), non,
      (card_le_card inside).trans big⟩⟩
  obtain ⟨F, hF, minimal⟩ := exists_min_image W (fun X => X.card) hW
  obtain ⟨hsub, hn, hsmall⟩ := mem_filter.mp hF
  have fb : F ⊆ B := mem_powerset.mp hsub
  have bound : ∀ A ⊆ F, A.card ≤ (A.biUnion d).card := by
    intro A ha
    by_contra! bad
    obtain ⟨a, h⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨i, hi⟩ := (hits a (fb (ha h))).1
    have pos : 0 < (A.biUnion d).card :=
      card_pos.mpr ⟨i, mem_biUnion.mpr ⟨a, h, hi⟩⟩
    have erase := card_erase_add_one h
    have less : (A.erase a).biUnion d ⊆ A.biUnion d := by
      intro j hj
      obtain ⟨x, hx, hjx⟩ := mem_biUnion.mp hj
      exact mem_biUnion.mpr ⟨x, (mem_erase.mp hx).2, hjx⟩
    have lim := card_le_card less
    have mem : A.erase a ∈ W :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (ha.trans fb)),
        card_pos.mp (by omega), by omega⟩
    have mn : F.card ≤ (A.erase a).card := minimal _ mem
    have le := card_le_card ha
    omega
  let D : ↥F → Finset ι := fun x => d x.val
  have hall : ∀ T : Finset ↥F, T.card ≤ (T.biUnion D).card := by
    intro T
    let A := T.image (fun x => x.val)
    have af : A ⊆ F := by
      intro a ha
      obtain ⟨x, _, rfl⟩ := mem_image.mp ha
      exact x.property
    have same : A.card = T.card := card_image_of_injective _ Subtype.val_injective
    have incl : A.biUnion d ⊆ T.biUnion D := by
      intro i hi
      obtain ⟨a, ha, h⟩ := mem_biUnion.mp hi
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨x, hx, h⟩
    rw [← same]
    exact (bound A af).trans (card_le_card incl)
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective D).mp hall
  let S := F.biUnion d
  have sr : S ⊆ R := by
    intro i hi
    obtain ⟨a, ha, h⟩ := mem_biUnion.mp hi
    exact (hits a (fb ha)).2 h
  obtain ⟨a, ha⟩ := hn
  have sn : S.Nonempty := by
    obtain ⟨i, hi⟩ := (hits a (fb ha)).1
    exact ⟨i, mem_biUnion.mpr ⟨a, ha, hi⟩⟩
  have range : F.attach.image f = S := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨x, _, rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨x.val, x.property, hf x⟩
    · rw [card_image_of_injective _ inj, card_attach]
      exact hsmall
  have pre : ∀ i : ι, ∃ x : ↥F, i ∈ S → f x = i := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨x, _, hx⟩ := mem_image.mp (show i ∈ F.attach.image f by rw [range]; exact hi)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨⟨a, ha⟩, fun h => (hi h).elim⟩
  choose g hg using pre
  refine ⟨S, sr, sn, fun i => (g i).val, ?_, ?_⟩
  · intro i hi
    refine ⟨fb (g i).property, ?_, ?_⟩
    · have h := hf (g i)
      rw [hg i hi] at h
      exact h
    · intro j hj
      exact mem_biUnion.mpr ⟨(g i).val, (g i).property, hj⟩
  · intro i hi j hj eq
    exact (hg i hi).symm.trans ((congrArg f (Subtype.ext eq)).trans (hg j hj))

end Rain3290
open Finset

namespace Rain3290

variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype α] [Fintype ι]

def locked (H : ι → Finset α → Prop) (A : Finset ι) (C : ι → Finset α) : Prop :=
  (∀ i ∈ A, (C i).card = 3 ∧ H i (C i) ∧ ∀ j, H j (C i) → j ∈ A) ∧
  (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (C i) (C j))

lemma lock_max (H : ι → Finset α → Prop) :
    ∃ (A : Finset ι) (C : ι → Finset α), locked H A C ∧
      ∀ B : Finset (Finset α),
        (∀ a ∈ B, a.card = 3 ∧ a ⊆ (A.biUnion C)ᶜ ∧ ∃ i ∈ Aᶜ, H i a) →
        (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Disjoint a b) →
        B.Nonempty → B.card < (Aᶜ).card := by
  classical
  let P := univ.filter fun t : Finset ι × (ι → Finset α) => locked H t.1 t.2
  have hp : P.Nonempty := by
    refine ⟨(∅, fun _ => ∅), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp [locked]
  obtain ⟨⟨A, C⟩, hac, best⟩ := exists_max_image P (fun t => t.1.card) hp
  have la : locked H A C := (mem_filter.mp hac).2
  refine ⟨A, C, la, ?_⟩
  intro B hb dis non
  by_contra! big
  let d : Finset α → Finset ι := fun a => (Aᶜ).filter fun i => H i a
  have hits : ∀ a ∈ B, (d a).Nonempty ∧ d a ⊆ Aᶜ := by
    intro a ha
    obtain ⟨i, hi, hia⟩ := (hb a ha).2.2
    exact ⟨⟨i, mem_filter.mpr ⟨hi, hia⟩⟩, fun _ hj => (mem_filter.mp hj).1⟩
  obtain ⟨S, sub, sne, g, hg, inj⟩ := closed_matching Aᶜ B d non big hits
  let D : ι → Finset α := fun i => if i ∈ A then C i else g i
  have old : ∀ i ∈ A, D i = C i := fun i hi => if_pos hi
  have fresh : ∀ i ∈ S, D i = g i := fun i hi => if_neg (mem_compl.mp (sub hi))
  have cross : ∀ i ∈ A, ∀ j ∈ S, Disjoint (C i) (g j) := by
    intro i hi j hj
    refine disjoint_left.mpr ?_
    intro x hx hy
    have out := (hb (g j) (hg j hj).1).2.1 hy
    exact (mem_compl.mp out) (mem_biUnion.mpr ⟨i, hi, hx⟩)
  have extended : locked H (A ∪ S) D := by
    constructor
    · intro i hi
      rcases mem_union.mp hi with oi | si
      · rw [old i oi]
        obtain ⟨size, high, closed⟩ := la.1 i oi
        exact ⟨size, high, fun j hj => mem_union.mpr (Or.inl (closed j hj))⟩
      · rw [fresh i si]
        obtain ⟨gi, hit, closed⟩ := hg i si
        refine ⟨(hb _ gi).1, (mem_filter.mp hit).2, ?_⟩
        intro j hj
        by_cases oj : j ∈ A
        · exact mem_union.mpr (Or.inl oj)
        · have jd : j ∈ d (g i) := mem_filter.mpr ⟨mem_compl.mpr oj, hj⟩
          exact mem_union.mpr (Or.inr (closed jd))
    · intro i hi j hj ne
      rcases mem_union.mp hi with oi | si <;> rcases mem_union.mp hj with oj | sj
      · rw [old i oi, old j oj]
        exact la.2 i oi j oj ne
      · rw [old i oi, fresh j sj]
        exact cross i oi j sj
      · rw [fresh i si, old j oj]
        exact (cross j oj i si).symm
      · rw [fresh i si, fresh j sj]
        exact dis _ (hg i si).1 _ (hg j sj).1 (fun eq => ne (inj i si j sj eq))
  have more : A.card < (A ∪ S).card := by
    apply card_lt_card
    refine ⟨fun _ h => mem_union.mpr (Or.inl h), ?_⟩
    intro back
    obtain ⟨i, hi⟩ := sne
    exact (mem_compl.mp (sub hi)) (back (mem_union.mpr (Or.inr hi)))
  have upper : (A ∪ S).card ≤ A.card :=
    best (A ∪ S, D) (mem_filter.mpr ⟨mem_univ _, extended⟩)
  exact (not_lt_of_ge upper) more

end Rain3290
open Finset Pivot3290
namespace Rain3290
variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype α] [Fintype ι]

lemma fill {A : Finset ι} {C : ι → Finset α} {H : ι → Finset α → Prop}
    (lock : locked H A C) {Z : Finset α} (off : Z ⊆ (A.biUnion C)ᶜ)
    {B : Family α} (sz : B.card = (Aᶜ).card) (tr : ∀ b ∈ B, b.card = 3)
    (sep : apart B) (eq : B.biUnion id = (A.biUnion C)ᶜ \ Z) :
    ∃ F : ι → Finset α, (∀ i, (F i).card = 3) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
      (∀ i ∈ A, F i = C i) ∧ (∀ i ∈ Aᶜ, F i ∈ B) ∧
      (∀ b ∈ B, ∃ i, F i = b) ∧ (∀ x, (∀ i, x ∉ F i) → x ∈ Z) := by
  clear off
  let q : ↥(Aᶜ : Finset ι) ≃ ↥B := Finset.equivOfCardEq sz.symm
  let F : ι → Finset α := fun i =>
    if h : i ∈ A then C i else (q ⟨i, mem_compl.mpr h⟩).val
  have inside : ∀ i ∈ A, F i = C i := by
    intro i hi
    simp only [F, dif_pos hi]
  have outside : ∀ i (hi : i ∈ Aᶜ), F i = (q ⟨i, hi⟩).val := by
    intro i hi
    simp only [F, dif_neg (mem_compl.mp hi)]
  have assigned : ∀ i ∈ Aᶜ, F i ∈ B := by
    intro i hi
    rw [outside i hi]
    exact (q ⟨i, hi⟩).property
  have onto : ∀ b ∈ B, ∃ i, F i = b := by
    intro b hb
    obtain ⟨⟨i, hi⟩, hiq⟩ := q.surjective ⟨b, hb⟩
    refine ⟨i, ?_⟩
    rw [outside i hi]
    exact congrArg Subtype.val hiq
  have cross : ∀ i ∈ A, ∀ j ∈ Aᶜ, Disjoint (F i) (F j) := by
    intro i hi j hj
    rw [inside i hi]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hc : x ∈ A.biUnion C := mem_biUnion.mpr ⟨i, hi, hx⟩
    have hb : x ∈ B.biUnion id := mem_biUnion.mpr ⟨F j, assigned j hj, hy⟩
    rw [eq] at hb
    exact mem_compl.mp (mem_sdiff.mp hb).1 hc
  refine ⟨F, ?_, ?_, inside, assigned, onto, ?_⟩
  · intro i
    by_cases hi : i ∈ A
    · rw [inside i hi]
      exact (lock.1 i hi).1
    · exact tr _ (assigned i (mem_compl.mpr hi))
  · intro i j hij
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · rw [inside i hi, inside j hj]
        exact lock.2 i hi j hj hij
      · exact cross i hi j (mem_compl.mpr hj)
    · have hi' : i ∈ Aᶜ := mem_compl.mpr hi
      by_cases hj : j ∈ A
      · exact (cross j hj i hi').symm
      · have hj' : j ∈ Aᶜ := mem_compl.mpr hj
        apply sep _ (assigned i hi') _ (assigned j hj')
        rw [outside i hi', outside j hj']
        intro he
        have he' : (⟨i, hi'⟩ : ↥(Aᶜ : Finset ι)) = ⟨j, hj'⟩ :=
          q.injective (Subtype.ext he)
        exact hij (congrArg Subtype.val he')
  · intro x hx
    have hc : x ∉ A.biUnion C := by
      intro h
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp h
      apply hx i
      rw [inside i hi]
      exact hxi
    by_contra hz
    have hb : x ∈ B.biUnion id := by
      rw [eq]
      exact mem_sdiff.mpr ⟨mem_compl.mpr hc, hz⟩
    obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hb
    obtain ⟨i, rfl⟩ := onto b hb
    exact hx i hxb

end Rain3290
open Finset Pivot3290
set_option maxHeartbeats 1800000
namespace Rain3290
variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype α] [Fintype ι]
variable {H : ι → Finset α → Prop} {A : Finset ι} {C : ι → Finset α}

def freeHigh (H : ι → Finset α → Prop) (A : Finset ι) (C : ι → Finset α) (a : Finset α) :=
  a ⊆ (A.biUnion C)ᶜ ∧ ∃ i ∈ Aᶜ, H i a

def thin (H : ι → Finset α → Prop) (A : Finset ι) (C : ι → Finset α) :=
  ∀ B : Family α, (∀ a ∈ B, a.card = 3 ∧ freeHigh H A C a) →
    apart B → B.Nonempty → B.card < (Aᶜ).card

lemma leftovers (lock : locked H A C) (few : thin H A C) (s : ℕ)
    (total : Fintype.card α = 3*Fintype.card ι+s) :
    ∃ Z ⊆ (A.biUnion C)ᶜ, Z.card = s ∧
      tiles (good (freeHigh H A C) Z) ((A.biUnion C)ᶜ \ Z) := by
  classical
  let V := (A.biUnion C)ᶜ
  have sz : V.card = 3*(Aᶜ).card+s := by
    unfold V
    rw [card_compl,card_biUnion (fun i hi j hj ne => lock.2 i hi j hj ne)]
    have eq : ∑ i ∈ A, (C i).card = ∑ _i ∈ A, 3 := sum_congr rfl (fun i h => (lock.1 i h).1)
    rw [eq,sum_const,smul_eq_mul,mul_comm A.card,card_compl]
    have := card_le_univ A
    omega
  by_cases emp : (Aᶜ).card = 0
  · rw [emp] at sz
    refine ⟨V,Subset.refl _,by simpa using sz,∅,by simp,by simp,?_⟩
    simp [V]
  let K := freeHigh H A C
  let F := (univ : Finset (Family α)).filter fun B =>
     (∀ a ∈ B, a.card = 3 ∧ K a) ∧ apart B
  have non : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [apart]⟩⟩
  obtain ⟨M,mem,mx⟩ := exists_max_image F card non
  obtain ⟨high,sep⟩ := (mem_filter.mp mem).2
  have lt : M.card < (Aᶜ).card := by
    by_cases h : M.Nonempty
    · exact few M high sep h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega
  let U := V \ M.biUnion id
  have inside : M.biUnion id ⊆ V :=
    biUnion_subset.mpr (fun a ha => (high a ha).2.1)
  have hm : optimal K U M := by
    refine ⟨?_,sep,fun N a b => mx N (mem_filter.mpr ⟨mem_univ _,a,b⟩)⟩
    intro e he
    exact ⟨(high e he).1,(high e he).2,disjoint_left.mpr (fun x hx xu =>
      (mem_sdiff.mp xu).2 (mem_biUnion.mpr ⟨e,he,hx⟩))⟩
  have len : U.card = 3*((Aᶜ).card-M.card-1+1)+s := by
    unfold U
    rw [card_sdiff_of_subset inside,size_tiles high sep]
    omega
  obtain ⟨Z,zu,cs,sol⟩ := sweep hm (Subset.refl _) s ((Aᶜ).card-M.card-1) len
  have eq : M.biUnion id ∪ (U \ Z) = V \ Z := by
    ext x
    have a : x ∈ M.biUnion id → x ∈ V := fun h => inside h
    have b : x ∈ Z → x ∈ V ∧ x ∉ M.biUnion id := fun h => mem_sdiff.mp (zu h)
    simp only [mem_union,U,mem_sdiff]
    tauto
  rw [eq] at sol
  exact ⟨Z,zu.trans sdiff_subset,cs,sol⟩

def safe (H : ι → Finset α → Prop) (F : ι → Finset α) (j : ι) (x : α) :=
  ∃ Y ⊆ insert x (F j), Y.card = 3 ∧ ∀ i, H i Y → H i (F i)


end Rain3290
open Rain3290

theorem balanced_triple_binary_single_bad {n : ℕ} (hn : 0 < n) (s : ℕ)
    (H : Fin n → Finset (Fin (3*n+s)) → Prop) :
    ∃ F : Fin n → Finset (Fin (3*n+s)),
      (∀ i, (F i).card = 3) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
      (∃ j, ∀ x, (∀ i, x ∉ F i) → safe H F j x) ∧
      ∀ j x y, (∀ i, x ∉ F i) → (∀ i, y ∉ F i) →
        ¬ safe H F j x → ¬ safe H F j y → x = y := by
  classical
  obtain ⟨A,C,lock,few⟩ := lock_max H
  obtain ⟨Z,off,cs,B,tr,sep,eq⟩ := leftovers lock few s (by simp)
  have sz : B.card = (Aᶜ).card := by
    have size := size_tiles tr sep
    rw [eq,card_sdiff_of_subset off,card_compl,cs,card_biUnion
      (fun i hi j hj ne => lock.2 i hi j hj ne)] at size
    have e : ∑ i ∈ A, (C i).card = ∑ _i ∈ A, 3 := sum_congr rfl (fun i h => (lock.1 i h).1)
    rw [e,sum_const,smul_eq_mul,mul_comm A.card,Fintype.card_fin] at size
    rw [card_compl,Fintype.card_fin]
    have : A.card ≤ n := by simpa using card_le_univ A
    omega
  obtain ⟨F,ct,ap,onA,onB,onto,unused⟩ := fill lock off sz (fun b h => (tr b h).1) sep eq
  have rich (i) (h : i ∈ A) : H i (F i) := (onA i h).symm ▸ (lock.1 i h).2.1
  have steady (j) (h : j ∈ A) (x) : safe H F j x := by
    refine ⟨F j,subset_insert _ _,ct j,?_⟩
    intro i hi
    rw [onA j h] at hi
    exact rich i ((lock.1 j h).2.2 i hi)
  have free (b) (hb : b ∈ B) : b ⊆ (A.biUnion C)ᶜ := by
    have h : b ⊆ B.biUnion id := fun x hx => mem_biUnion.mpr ⟨b,hb,hx⟩
    rw [eq] at h
    exact h.trans sdiff_subset
  have translate {b} (sub : b ⊆ (A.biUnion C)ᶜ) (low' : ¬ freeHigh H A C b) :
      ∀ i, H i b → H i (F i) := by
    intro i hi
    by_cases h : i ∈ A
    · exact rich i h
    exact False.elim (low' ⟨sub,i,mem_compl.mpr h,hi⟩)
  refine ⟨F,ct,ap,?_,?_⟩
  · by_cases h : A.Nonempty
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun x _ => steady j hj x⟩
    have non : B.Nonempty := ⟨F ⟨0,hn⟩,onB _ (mem_compl.mpr (fun a => h ⟨_,a⟩))⟩
    obtain ⟨b,hb,low'⟩ : ∃ b ∈ B, ¬ freeHigh H A C b := by
      by_contra! all
      exact (few B (fun a ha => ⟨(tr a ha).1,all a ha⟩) sep non).ne sz
    obtain ⟨j,hj⟩ := onto b hb
    refine ⟨j,fun x _ => ⟨b,?_,(tr b hb).1,translate (free b hb) low'⟩⟩
    rw [hj]
    exact subset_insert _ _
  intro j x y hx hy bx by'
  by_cases h : j ∈ A
  · exact False.elim (bx (steady j h x))
  have bj := onB j (mem_compl.mpr h)
  have step (d) (hd : d ∈ Z) (bad : ¬ safe H F j d) :
      ¬ low (freeHigh H A C) (F j) d := by
    rintro ⟨Y,sub,card,_,neg⟩
    exact bad ⟨Y,sub,card,translate (sub.trans (insert_subset (off hd) (free _ bj))) neg⟩
  exact (tr _ bj).2 x (unused x hx) y (unused y hy)
    (step x (unused x hx) bx) (step y (unused y hy) by')
