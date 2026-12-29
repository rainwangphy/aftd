import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1TwoFixedSidesSharp
import AFTD.Kb.GameTheoryEconomics.Ef1BothDeletionSidesRequired
import AFTD.Kb.GameTheoryEconomics.Ef1ItemExtensionCriterion
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_spare_one_swap_sharp

Topic: fair_division   Node: e504057e2593

Provenance: original. Related work: OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . Sharp exchange theorem for the spare witnesses of ef1_four_vacancy_second_round. Extends the cycle proof in ef1_two_fixed_sides_sharp. The construction uses three score levels, simplifying the profiles suggested by 90156 and 90164.

Both assertions hold. For n slots and m items a profile v is a list of n arbitrary real set functions, including a dummy entry for index b. A seating A with spare b means a partition (EfRestore.Full A, empty slots allowed), where for all i distinct from b and every slot j, the EF1 comparison EfVacant.Test (v i) (A i) (A j) passes, allowing at most one deletion total. A shortening of a bundle is itself or the result of deleting one item. Say EfSwitch.One u X A if either for every slot j some shortening of X is worth at least u(A j), or for every j some shortening of A j is worth at most u(X). First, for all n at least three, every item count m, profile v, partition A and index b, given a seating with spare b there is a permutation p of the slots that fixes b or is exactly the transposition exchanging b with a single i different from b. Each i different from b weakly improves in their valuation by receiving A(p i), passes EF1 against all original slots A j and there are distinct i and j, both different from b, satisfying EfSwitch.One for their valuations with their respective new bundles against the full list A. Second, for each natural number n there exist a profile v of n+4 real set functions on n+5 items and a seating A with spare index zero, such that every seating B for v with spare index zero and some common shortening Z of A 0 and B 0 satisfies both B 0 = A 0 and uniqueness in the following sense. For all i and j distinct from zero, if EfSwitch.One (v i) (B i) B and EfSwitch.One (v j) (B j) B then i = j. Both existential variables v and A range over all profiles and all partitions of those sizes, with no prescribed formula.
-/

open Finset EfVacant EfRestore in
lemma EfRed.up {n m : ℕ} (hn : 3 ≤ n) (v : Values n m) (A : Parts n m)
    (b : Fin n) (full : Full A) (ok : ∀ i, i ≠ b → ∀ j, Test (v i) (A i) (A j)) :
    ∃ p : Equiv.Perm (Fin n), (p b = b ∨ ∃ i, i ≠ b ∧ p = Equiv.swap i b) ∧
    (∀ i, i ≠ b → v i (A i) ≤ v i (A (p i))) ∧
    (∀ i, i ≠ b → ∀ j, Test (v i) (A (p i)) (A j)) ∧
    ∃ i j, i ≠ b ∧ j ≠ b ∧ i ≠ j ∧ EfSwitch.One (v i) (A (p i)) A ∧
      EfSwitch.One (v j) (A (p j)) A := by
  classical
  by_cases pair : ∃ i j, i ≠ b ∧ j ≠ b ∧ i ≠ j ∧
      EfSwitch.One (v i) (A i) A ∧ EfSwitch.One (v j) (A j) A
  · exact ⟨Equiv.refl _,.inl rfl,fun _ _ => le_rfl,ok,pair⟩
  have exc : ∃ c, (c ≠ b → EfSwitch.One (v c) (A c) A) ∧
      ∀ i, i ≠ b → i ≠ c → ¬ EfSwitch.One (v i) (A i) A := by
    by_cases ex : ∃ c, c ≠ b ∧ EfSwitch.One (v c) (A c) A
    · obtain ⟨c,cb,hc⟩ := ex
      exact ⟨c,fun _ => hc,fun i ib ic hi => pair ⟨i,c,ib,cb,ic,hi,hc⟩⟩
    exact ⟨b,fun e => (e rfl).elim,fun i ib _ hi => ex ⟨i,ib,hi⟩⟩
  obtain ⟨c,good,bad⟩ := exc
  let D := (univ : Finset (Fin n)).erase c
  let T := D.erase b
  have mem (i) : i ∈ D ↔ i ≠ c := by simp [D]
  have mt (i) : i ∈ T ↔ i ≠ b ∧ i ≠ c := by simp [T,D]
  have sz : D.card = n - 1 := by
    unfold D
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have dn : D.Nonempty := card_pos.mp (by omega)
  have tn : T.Nonempty := by
    apply card_pos.mp
    unfold T
    by_cases hb : b ∈ D
    · rw [card_erase_of_mem hb]
      omega
    rw [erase_eq_of_notMem hb]
    omega
  choose f step best using fun i => D.exists_max_image (fun j => v i (A j)) dn
  have improve (i) (hi : i ∈ T) :=
    EfSwitch.bestOff (v i) A i c (f i) ((mt i).mp hi).2 full (ok i ((mt i).mp hi).1 c)
      (bad i ((mt i).mp hi).1 ((mt i).mp hi).2) (fun j hj => best i j ((mem j).mpr hj))
  have passes (i) (hi : i ∈ T) (j) : Test (v i) (A (f i)) (A j) := by
    by_cases h : f i = j
    · rw [h]
      exact .inl le_rfl
    exact (test_iff (EfRestore.apart full h)).mpr (.inl ((improve i hi).2 j))
  by_cases hit : ∃ i ∈ T, f i = b
  · obtain ⟨i,hi,e⟩ := hit
    obtain ⟨ib,ic⟩ := (mt i).mp hi
    have cb : c ≠ b := (e ▸ (mem _).mp (step i) : b ≠ c).symm
    have left : Equiv.swap i b i = f i := (Equiv.swap_apply_left i b).trans e.symm
    refine ⟨Equiv.swap i b,.inr ⟨i,ib,rfl⟩,?_,?_,i,c,ib,cb,ic,?_,?_⟩
    · intro l lb
      by_cases li : l = i
      · subst l
        rw [left]
        exact (improve i hi).1.le
      rw [Equiv.swap_apply_of_ne_of_ne li lb]
    · intro l lb j
      by_cases li : l = i
      · subst l
        rw [left]
        exact passes i hi j
      rw [Equiv.swap_apply_of_ne_of_ne li lb]
      exact ok l lb j
    · rw [left]
      exact .inr (improve i hi).2
    · rw [Equiv.swap_apply_of_ne_of_ne ic.symm cb]
      exact good cb
  have closed : ∀ i ∈ T, f i ∈ T := fun i hi =>
    mem_erase.mpr ⟨fun e => hit ⟨i,hi,e⟩,step i⟩
  obtain ⟨S,sub,sn,fs⟩ := EfSwitch.cycleOn T f tn closed
  let g (i : Fin n) := if i ∈ S then f i else i
  have sur : Function.Surjective g := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨j,hj,e⟩ := mem_image.mp (show i ∈ S.image f by rwa [fs])
      exact ⟨j,by simp [g,hj,e]⟩
    exact ⟨i,by simp [g,hi]⟩
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
  have pin (i) (hi : i ∈ S) : p i = f i := if_pos hi
  have pout (i) (hi : i ∉ S) : p i = i := if_neg hi
  have nb (i) (hi : i ∈ S) : i ≠ b := ((mt i).mp (sub hi)).1
  have uni (i) (hi : i ∈ S) : EfSwitch.One (v i) (A (p i)) A := by
    rw [pin i hi]
    exact .inr (improve i (sub hi)).2
  refine ⟨p,.inl (pout b fun h => nb b h rfl),?_,?_,?_⟩
  · intro i _
    by_cases hi : i ∈ S
    · rw [pin i hi]
      exact (improve i (sub hi)).1.le
    rw [pout i hi]
  · intro i ib j
    by_cases hi : i ∈ S
    · rw [pin i hi]
      exact passes i (sub hi) j
    rw [pout i hi]
    exact ok i ib j
  · obtain ⟨i,hi⟩ := sn
    have fi : f i ∈ S := fs ▸ mem_image_of_mem f hi
    refine ⟨i,f i,nb i hi,nb _ fi,?_,uni i hi,uni _ fi⟩
    intro he
    have lt := (improve i (sub hi)).1
    rw [← he] at lt
    exact (lt_irrefl _ lt)

namespace EfRed
open Finset EfVacant EfRestore

lemma onlyEmpty {n : ℕ} {A : Parts n (n+1)} {b : Fin n} (full : Full A)
    (three : (A b).card = 3)
    (small : ∀ e, e ≠ b → A e = ∅ → ∀ i, i ≠ b → (A i).card ≤ 1) :
    ∃! e, e ≠ b ∧ A e = ∅ := by
  have ex : ∃ e, e ≠ b ∧ A e = ∅ := by
    by_contra! no
    have lower (i : Fin n) : 1 + (if i = b then 2 else 0) ≤ (A i).card := by
      by_cases h : i = b
      · simp [h, three]
      simpa [h] using card_pos.mpr (no i h)
    have h := sum_le_sum (s := univ) fun i _ => lower i
    simp [sum_add_distrib, EfSides.total full] at h
  obtain ⟨e, eb, he⟩ := ex
  refine ⟨e, ⟨eb, he⟩, ?_⟩
  rintro f ⟨fb, hf⟩
  by_contra fe
  have upper (i : Fin n) :
      (A i).card + (if i = e then 1 else 0) + (if i = f then 1 else 0) ≤
        1 + (if i = b then 2 else 0) := by
    by_cases ib : i = b
    · simp [ib, eb.symm, fb.symm, three]
    by_cases ie : i = e
    · simp [ie, Ne.symm fe, he]
    by_cases ih : i = f
    · simp [ih, fe, hf]
    simpa [ib, ie, ih] using small e eb he i ib
  have h := sum_le_sum (s := univ) fun i _ => upper i
  simp [sum_add_distrib, EfSides.total full] at h

end EfRed

namespace EfRed
open Finset EfRestore EfVacant
variable {n : ℕ}

def red (n : ℕ) : Bag (n+5) := {0, 1, 2}
def cut (i : Fin (n+4)) : Fin (n+5) := ⟨(i.val - 1) % 3, by omega⟩
noncomputable def v (i : Fin (n+4)) (X : Bag (n+5)) : ℝ :=
  if Disjoint X (red n) then (if X = ∅ then 1 else 0)
  else if X = (red n).erase (cut i) then 0 else 2

lemma mem_red (x : Fin (n+5)) : x ∈ red n ↔ x.val < 3 := by
  rw [red,mem_insert,mem_insert,mem_singleton,Fin.ext_iff,Fin.ext_iff,Fin.ext_iff]
  change x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ↔ x.val < 3
  omega
lemma card_red : (red n).card = 3 := by
  have a : (0 : Fin (n+5)) ≠ 1 := by intro h; have q : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have b : (0 : Fin (n+5)) ≠ 2 := by intro h; have q : (0 : ℕ) = 2 := congrArg Fin.val h; omega
  have c : (1 : Fin (n+5)) ≠ 2 := by intro h; have q : (1 : ℕ) = 2 := congrArg Fin.val h; omega
  rw [red,card_insert_of_notMem (by simp [a,b]),card_insert_of_notMem (by simp [c]),card_singleton]
lemma in_red (i : Fin (n+4)) : cut i ∈ red n :=
  (mem_red _).mpr (by unfold cut; simp only; omega)
lemma card_low (i : Fin (n+4)) : ((red n).erase (cut i)).card = 2 := by
  rw [card_erase_of_mem (in_red _),card_red]
lemma red_score (i : Fin (n+4)) : v i (red n) = 2 := by
  have d : ¬ Disjoint (red n) (red n) := fun h => disjoint_left.mp h (in_red i) (in_red i)
  have ns : red n ≠ (red n).erase (cut i) := by
    intro e
    have := congrArg Finset.card e
    rw [card_low, card_red] at this
    contradiction
  rw [v,if_neg d,if_neg ns]

variable {A : Parts (n+4) (n+5)} {B C : Bag (n+5)}
lemma two_free (full : Full A) (d : Short C (red n)) (sub : C ⊆ A 0) :
    ∃ i j, i ≠ 0 ∧ j ≠ 0 ∧ cut i ≠ cut j ∧ Disjoint (A i) (red n) ∧
      Disjoint (A j) (red n) := by
  obtain ⟨g,hg⟩ : ∃ g, (red n).erase g ⊆ A 0 := by
    rcases d with rfl | ⟨g,_,rfl⟩
    · exact ⟨0,(erase_subset _ _).trans sub⟩
    exact ⟨g,sub⟩
  obtain ⟨h,hh,_⟩ := full g
  have free (i) (hi : i ≠ 0) (e : i ≠ h) : Disjoint (A i) (red n) := by
    refine disjoint_left.mpr fun x hx hr => ?_
    by_cases eq : x = g
    · subst x
      exact e ((full _).unique hx hh)
    exact hi ((full _).unique hx (hg (mem_erase.mpr ⟨eq,hr⟩)))
  have alt : ∃ i j : Fin (n+4), i ≠ 0 ∧ j ≠ 0 ∧ i ≠ h ∧ j ≠ h ∧ cut i ≠ cut j := by
    by_cases a : h.val = 1
    · refine ⟨⟨2,by omega⟩, ⟨3,by omega⟩, ?_⟩
      simp [Fin.ext_iff,cut,a]
    by_cases b : h.val = 2
    · refine ⟨⟨1,by omega⟩, ⟨3,by omega⟩, ?_⟩
      simp [Fin.ext_iff,cut,b]
    refine ⟨⟨1,by omega⟩, ⟨2,by omega⟩, ?_⟩
    simp [Fin.ext_iff,cut,Ne.symm a,Ne.symm b]
  obtain ⟨i,j,hi,hj,di,dj,e⟩ := alt
  exact ⟨i,j,hi,hj,e,free _ hi di,free _ hj dj⟩

lemma force (full : Full A) (ok : ∀ i, i ≠ 0 → ∀ j, Test (v i) (A i) (A j))
    (dc : Short C (red n)) (db : Short C (A 0)) : A 0 = red n := by
  have sub := EfRestore.subset db
  have meet (Z) (d : Short Z (A 0)) : ¬ Disjoint Z (red n) := by
    intro e
    have cp : 2 ≤ C.card := by have := EfSides.sizes dc; rw [card_red] at this; omega
    have q := EfSides.sizes d
    have u := card_le_card (union_subset (EfRestore.subset d) sub)
    rw [card_union_of_disjoint (e.mono_right (EfRestore.subset dc))] at u
    omega
  obtain ⟨i,j,hi,hj,diff,di,dj⟩ := two_free full dc sub
  have must (k) (hk : k ≠ 0) (dk : Disjoint (A k) (red n)) :
      Short ((red n).erase (cut k)) (A 0) := by
    have cap (Z) (d : Short Z (A k)) : v k Z ≤ 1 := by
      rw [v,if_pos (dk.mono_left (EfRestore.subset d))]
      split <;> norm_num
    have aux (Z) (d : Short Z (A 0)) (l : v k Z ≤ 1) :
        Short ((red n).erase (cut k)) (A 0) := by
      by_cases e : Z = (red n).erase (cut k)
      · exact e ▸ d
      simp [v,meet Z d,e] at l
    rcases (test_iff (EfRestore.apart full hk)).mp (ok k hk 0) with ⟨Z,d,h⟩ | ⟨Z,d,h⟩
    · exact aux Z d (h.trans (cap _ (.inl rfl)))
    exact aux _ (.inl rfl) (h.trans (cap _ d))
  have si := must i hi di
  have sj := must j hj dj
  have subr : red n ⊆ A 0 := by
    intro x hx
    by_cases a : x = cut i
    · exact EfRestore.subset sj (mem_erase.mpr ⟨a.trans_ne diff,hx⟩)
    exact EfRestore.subset si (mem_erase.mpr ⟨a,hx⟩)
  have size := EfSides.sizes si
  rw [card_low] at size
  exact (eq_of_subset_of_card_le subr (by rw [card_red]; omega)).symm


lemma unique (full : Full A) (ok : ∀ i, i ≠ 0 → ∀ j, Test (v i) (A i) (A j))
    (b : A 0 = red n) (i j : Fin (n+4)) (hi : i ≠ 0) (hj : j ≠ 0)
    (oi : EfSwitch.One (v i) (A i) A) (oj : EfSwitch.One (v j) (A j) A) : i = j := by
  have plain (k) (hk : k ≠ 0) : Disjoint (A k) (red n) := b ▸ EfRestore.apart full hk
  have empty (k : Fin (n+4)) {e} (he : A e = ∅) (Z) (d : Short Z (A e)) :
      v k Z = 1 := by
    have : Z = ∅ := by simpa [he] using EfRestore.subset d
    simp [this,v]
  have small (e) (_ : e ≠ 0) (he : A e = ∅) (k) (hk : k ≠ 0) :
      (A k).card ≤ 1 := by
    by_contra! sz
    have ke : k ≠ e := by intro h; simp [h,he] at sz
    have zero (Z) (d : Short Z (A k)) : v k Z = 0 := by
      have nz : Z ≠ ∅ := by
        have := EfSides.sizes d
        intro eq
        simp [eq] at this
        omega
      simp [v,(plain _ hk).mono_left (EfRestore.subset d),nz]
    rcases (test_iff (EfRestore.apart full ke)).mp (ok _ hk e) with ⟨Z,d,l⟩ | ⟨Z,d,l⟩
    · rw [empty _ he _ d,zero _ (.inl rfl)] at l
      norm_num at l
    rw [empty _ he _ (.inl rfl),zero _ d] at l
    norm_num at l
  obtain ⟨e,⟨_,he⟩,sole⟩ := onlyEmpty full (b := 0) (by rw [b,card_red]) small
  have fix (k) (hk : k ≠ 0) (o : EfSwitch.One (v k) (A k) A) : k = e := by
    apply sole
    refine ⟨hk,?_⟩
    by_contra ne
    rcases o with h|h
    · obtain ⟨Z,d,l⟩ := h 0
      rw [b,red_score,v,if_pos ((plain _ hk).mono_left (EfRestore.subset d))] at l
      split at l <;> norm_num at l
    obtain ⟨Z,d,l⟩ := h e
    rw [empty _ he _ d,v,if_pos (plain _ hk),if_neg ne] at l
    norm_num at l
  exact (fix _ hi oi).trans (fix _ hj oj).symm


def base (n : ℕ) (i : Fin (n+4)) : Bag (n+5) :=
  if i = 0 then red n else if i.val = 1 then ∅ else {⟨i.val+1,by omega⟩}

lemma initial (n : ℕ) : Full (base n) ∧ base n 0 = red n ∧
    ∀ i, i ≠ 0 → ∀ j, Test (v i) (base n i) (base n j) := by
  have first : base n 0 = red n := by simp [base]
  have mem (x : Fin (n+5)) (i : Fin (n+4)) :
      x ∈ base n i ↔ (i.val = 0 ∧ x.val < 3) ∨ (2 ≤ i.val ∧ x.val = i.val + 1) := by
    unfold base
    split_ifs with a b
    · rw [mem_red,a,Fin.val_zero]
      omega
    · simp [b]
    rw [mem_singleton,Fin.ext_iff]
    have nz : i.val ≠ 0 := fun h => a (Fin.ext h)
    simp only
    omega
  have full : Full (base n) := by
    intro x
    by_cases lt : x.val < 3
    · refine ⟨0,(mem x 0).mpr (.inl ⟨rfl,lt⟩),?_⟩
      intro i h
      rw [mem] at h
      apply Fin.ext
      rw [Fin.val_zero]
      omega
    let i : Fin (n+4) := ⟨x.val - 1,by omega⟩
    refine ⟨i,(mem _ _).mpr (.inr ⟨?_,?_⟩),?_⟩
    · change 2 ≤ x.val - 1
      omega
    · change x.val = x.val - 1 + 1
      omega
    intro j h
    rw [mem] at h
    apply Fin.ext
    change j.val = x.val - 1
    omega
  refine ⟨full,first,?_⟩
  have plain (i) (hi : i ≠ 0) : Disjoint (base n i) (red n) := first ▸ EfRestore.apart full hi
  intro i hi j
  by_cases e : i = j
  · exact .inl (by rw [e])
  apply (test_iff (EfRestore.apart full e)).mpr
  by_cases hj : j = 0
  · rw [hj,first]
    refine .inl ⟨_,.inr ⟨_,in_red i,rfl⟩,?_⟩
    have nz : (red n).erase (cut i) ≠ ∅ := by
      intro h
      have q := card_low i
      rw [h,card_empty] at q
      contradiction
    simp only [v,if_pos (plain i hi),if_neg nz]
    split_ifs <;> norm_num
  have can : Short ∅ (base n i) := by
    unfold base
    rw [if_neg hi]
    split
    · exact .inl rfl
    exact .inr ⟨_,mem_singleton_self _,by simp⟩
  refine .inr ⟨_,can,?_⟩
  rw [v,if_pos (plain j hj)]
  simp [v]
  split <;> norm_num

end EfRed

open EfVacant EfRestore in
theorem ef1_spare_one_swap_sharp :
    (∀ n m : ℕ, 3 ≤ n → ∀ (v : Values n m) (A : Parts n m) (b : Fin n), Full A →
      (∀ i, i ≠ b → ∀ j, Test (v i) (A i) (A j)) →
      ∃ p : Equiv.Perm (Fin n), (p b = b ∨ ∃ i, i ≠ b ∧ p = Equiv.swap i b) ∧
        (∀ i, i ≠ b → v i (A i) ≤ v i (A (p i))) ∧
        (∀ i, i ≠ b → ∀ j, Test (v i) (A (p i)) (A j)) ∧
        ∃ i j, i ≠ b ∧ j ≠ b ∧ i ≠ j ∧ EfSwitch.One (v i) (A (p i)) A ∧
          EfSwitch.One (v j) (A (p j)) A) ∧
    (∀ n : ℕ, ∃ (v : Values (n+4) (n+5)) (A : Parts (n+4) (n+5)),
      Full A ∧ (∀ i, i ≠ 0 → ∀ j, Test (v i) (A i) (A j)) ∧
      ∀ B : Parts (n+4) (n+5), Full B → (∀ i, i ≠ 0 → ∀ j, Test (v i) (B i) (B j)) →
        (∃ Z, Short Z (A 0) ∧ Short Z (B 0)) →
        B 0 = A 0 ∧ ∀ i j, i ≠ 0 → j ≠ 0 → EfSwitch.One (v i) (B i) B →
          EfSwitch.One (v j) (B j) B → i = j) := by
  refine ⟨fun _ _ h => EfRed.up h,?_⟩
  intro n
  obtain ⟨fa,h,oa⟩ := EfRed.initial n
  refine ⟨EfRed.v,EfRed.base n,fa,oa,?_⟩
  rintro B fb ob ⟨Z,d,e⟩
  rw [h] at d ⊢
  have b := EfRed.force fb ob d e
  exact ⟨b,EfRed.unique fb ob b⟩
