import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.EfcTwoBadDonors

/-!
# efc_trimmed_copy_count

Topic: fair_division   Node: a5b9bc5be079

Provenance: original. Related work: OP-4563, IN-3550, related to arXiv:2610.14994. A binomial criterion for the trimmed-copy comparison on prescribed bundle sizes.

Prescribe feasible sizes s for n slots on m goods, all at most c+1, witnessed by one allocation with these sizes. For every ordered pair of distinct slots a and b with s(a) greater than c, charge two divided by the binomial coefficient choosing s(a) out of s(a)+s(b). If the sum of these charges is less than one, every profile of nonnegative monotone valuations admits a partition with those sizes satisfying the following comparison. For any permutation assigning slots, any agent i and any slot j, replace i’s slot with a copy of j. After some deletion of at most c goods from the copy, total value is at most that of some permutation of the original slots.
-/

set_option maxHeartbeats 1000000
namespace CopyCount
open Finset
variable {n m : ℕ}
abbrev Menu (n m : ℕ) := Fin m → Fin n
abbrev Val (n m : ℕ) := Fin n → Finset (Fin m) → ℝ
abbrev B {n m : ℕ} (P : Menu n m) := allocation_bundle P
lemma mem (P : Menu n m) (i : Fin n) (x : Fin m) : x ∈ B P i ↔ P x = i := by
  simp [B,allocation_bundle]

def fits (s : Fin n → ℕ) (P : Menu n m) := ∀ i, (B P i).card = s i

def ok (c : ℕ) (v : Val n m) (a b : Fin n) (P : Menu n m) :=
  ∀ π : Equiv.Perm (Fin n),
    ∃ R ⊆ B P a, R.card ≤ c ∧ ∃ σ : Equiv.Perm (Fin n), σ a = π a ∧
      (∑ k ∈ (univ.erase a).erase b, v (π k) (B P k)) + v (π b) (B P a \ R) ≤
      (∑ k ∈ (univ.erase a).erase b, v (σ k) (B P k)) + v (σ b) (B P b)

def fuse (a b : Fin n) (P : Menu n m) : Menu n m := fun x =>
  if P x = b then a else P x

def restore (a b : Fin n) (Q : Menu n m) (X : Finset (Fin m)) : Menu n m :=
  fun x => if x ∈ X then a else if Q x = a then b else Q x

lemma left (a b : Fin n) (P : Menu n m) : B P a ⊆ B (fuse a b P) a := by
  intro x hx
  simp only [mem,fuse] at *
  split <;> grind

lemma right {a b : Fin n} (ab : a ≠ b) (P : Menu n m) :
    B P b = B (fuse a b P) a \ B P a := by
  ext x
  simp only [mem_sdiff,mem,fuse]
  split <;> grind

lemma other {a b k : Fin n} (ka : k ≠ a) (kb : k ≠ b) (P : Menu n m) :
    B P k = B (fuse a b P) k := by
  ext x
  simp only [mem,fuse]
  split <;> grind

lemma back (a b : Fin n) (P : Menu n m) : restore a b (fuse a b P) (B P a) = P := by
  funext x
  simp only [restore,mem,fuse]
  split_ifs <;> grind

lemma fiber {s : Fin n → ℕ} {a b : Fin n} (ab : a ≠ b)
    (P : Menu n m) (hP : fits s P) :
    ∀ X ∈ powersetCard (s a) (B (fuse a b P) a),
      let A := restore a b (fuse a b P) X
      fits s A ∧ fuse a b A = fuse a b P ∧ B A a = X := by
  intro X hx
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  let A := restore a b (fuse a b P) X
  have q : fuse a b A = fuse a b P := by
    funext x
    have g : x ∈ X → (if P x = b then a else P x) = a :=
      fun h => (mem (fuse a b P) a x).mp (sub h)
    simp only [A,fuse,restore]
    split_ifs <;> grind
  have l : B A a = X := by
    ext x
    simp only [mem,A,restore]
    split_ifs <;> grind
  refine ⟨?_,q,l⟩
  intro i
  by_cases ia : i = a
  · rw [ia,l,sz]
  by_cases ib : i = b
  · have z := card_sdiff_add_card_eq_card (left a b P)
    rw [← right ab,hP b,hP a] at z
    rw [ib,right ab,q,l,card_sdiff_of_subset sub,sz,z.symm]
    omega
  rw [other ia ib A,q,← other ia ib P,hP i]

open scoped Classical in
lemma count (c : ℕ) (s : Fin n → ℕ) {a b : Fin n} (ab : a ≠ b)
    (hs : s a = c+1) (v : Val n m) (hv : ∀ i, is_monotone_valuation (v i)) :
    let S := (univ : Finset (Menu n m)).filter (fits s)
    let F := S.filter (fun P => ¬ok c v a b P)
    (s a + s b).choose (s a) * F.card ≤ 2 * S.card := by
  classical
  let S := (univ : Finset (Menu n m)).filter (fits s)
  let F := S.filter (fun P => ¬ok c v a b P)
  let q := fuse (m := m) a b
  let Z := S.image q
  change (s a + s b).choose (s a) * F.card ≤ 2 * S.card
  have hS : (S : Set (Menu n m)).MapsTo q Z := fun _ h => mem_image_of_mem q h
  have hF : (F : Set (Menu n m)).MapsTo q Z := fun _ h => hS (mem_filter.mp h).1
  rw [card_eq_sum_card_fiberwise hF, card_eq_sum_card_fiberwise hS, mul_sum,mul_sum]
  apply sum_le_sum
  intro Q hQ
  obtain ⟨P,memP,rfl⟩ := mem_image.mp hQ
  have hP := (mem_filter.mp memP).2
  let U := B (q P) a
  let SF := S.filter fun A => q A = q P
  let FF := F.filter fun A => q A = q P
  let K := FF.image fun A => B A a
  have sz : U.card = s a + s b := by
    have z := card_sdiff_add_card_eq_card (left a b P)
    rw [← right ab,hP b,hP a] at z
    exact z.symm.trans (Nat.add_comm _ _)
  have large : (s a + s b).choose (s a) ≤ SF.card := by
    rw [← sz, ← card_powersetCard]
    apply card_le_card_of_injOn (restore a b (q P))
    · intro X h
      obtain ⟨r,g,-⟩ := fiber ab P hP X h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,r⟩,g⟩
    intro X h Y j e
    exact (fiber ab P hP X h).2.2.symm.trans
      ((congrArg (fun A => B A a) e).trans (fiber ab P hP Y j).2.2)
  have eq : K.card = FF.card := by
    refine card_image_of_injOn ?_
    intro A h D k e
    have t : q A = q D := (mem_filter.mp h).2.trans (mem_filter.mp k).2.symm
    exact (back a b A).symm.trans
      (by change restore a b (q A) (B A a) = D; rw [t,show B A a = B D a from e]; exact back a b D)
  have data (X) (hx : X ∈ K) : X ⊆ U ∧ X.card = c+1 := by
    obtain ⟨A,h,rfl⟩ := mem_image.mp hx
    obtain ⟨k,t⟩ := mem_filter.mp h
    refine ⟨?_,((mem_filter.mp (mem_filter.mp k).1).2 a).trans hs⟩
    unfold U
    rw [← t]
    exact left _ _ _
  have small : K.card ≤ 2 := by
    apply efc_two_bad_donors (c := c) a b ab (fun i k => v i (B (q P) k)) v hv U K
      (fun X h => (data X h).1)
    · intro X x Y y ne
      have p := (data X x).2
      have r := (data Y y).2
      by_contra! e
      have x' : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
      have y' : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact ne (x'.symm.trans y')
    intro X x
    obtain ⟨A,h,rfl⟩ := mem_image.mp x
    obtain ⟨k,t⟩ := mem_filter.mp h
    have no := (mem_filter.mp k).2
    unfold ok at no
    push Not at no
    have sc (π : Equiv.Perm (Fin n)) :
        (∑ j ∈ (univ.erase a).erase b, v (π j) (B (q P) j)) =
          ∑ j ∈ (univ.erase a).erase b, v (π j) (B A j) := by
      rw [← t]
      apply sum_congr rfl
      intro j jh
      obtain ⟨jb,ja⟩ := mem_erase.mp jh
      exact congrArg (v (π j)) (other (mem_erase.mp ja).1 jb A).symm
    have rb : U \ B A a = B A b := by unfold U; rw [← t]; exact (right ab A).symm
    obtain ⟨π,loss⟩ := no
    refine ⟨π,fun R sub lim σ ha => ?_⟩
    rw [sc,sc,rb]
    exact loss R sub lim σ ha
  rw [eq] at small
  exact (Nat.mul_le_mul large small).trans_eq (Nat.mul_comm _ _)

lemma lift_copy {c : ℕ} {v : Val n m} (hv : ∀ i, is_monotone_valuation (v i))
    (P : Menu n m) (protect : ∀ a b, a ≠ b → c < (B P a).card → ok c v a b P) :
    ∀ (π : Equiv.Perm (Fin n)) (i j : Fin n),
      ∃ R ⊆ B P j, R.card ≤ c ∧ ∃ σ : Equiv.Perm (Fin n),
        (∑ h ∈ univ.erase i, v h (B P (π h))) + v i (B P j \ R) ≤
          ∑ h, v h (B P (σ h)) := by
  intro π i a
  let b := π i
  have trivialCopy (r : Finset (Fin m)) (hr : r ⊆ B P a) (lim : r.card ≤ c)
      (eq : B P a \ r ⊆ B P b) :
      (∑ h ∈ univ.erase i, v h (B P (π h))) + v i (B P a \ r) ≤
          ∑ h, v h (B P (π h)) := by
    conv_rhs => rw [← sum_erase_add _ _ (mem_univ i)]
    exact add_le_add_right ((hv i).2 _ _ eq) _
  by_cases few : (B P a).card ≤ c
  · exact ⟨B P a,Subset.rfl,few,π,trivialCopy _ Subset.rfl few (by simp)⟩
  by_cases eq : a = b
  · exact ⟨∅,empty_subset _,by simp,π,trivialCopy _ (empty_subset _) (by simp) (by simp [eq])⟩
  obtain ⟨R,sub,lim,σ,fix,bound⟩ := protect a b eq (by omega) π.symm
  refine ⟨R,sub,lim,σ.symm,?_⟩
  let L (τ : Equiv.Perm (Fin n)) := ∑ k ∈ (univ.erase a).erase b, v (τ k) (B P k)
  have score (τ : Equiv.Perm (Fin n)) :
      (∑ h, v h (B P (τ.symm h))) = L τ + v (τ b) (B P b) + v (τ a) (B P a) := by
    rw [← Equiv.sum_comp τ (fun h => v h (B P (τ.symm h)))]
    simp only [Equiv.symm_apply_apply]
    rw [← sum_erase_add _ _ (mem_univ a),
        ← sum_erase_add _ _ (mem_erase.mpr ⟨Ne.symm eq,mem_univ b⟩)]
  have old := score π.symm
  rw [Equiv.symm_symm,← sum_erase_add _ _ (mem_univ i)] at old
  have h : π.symm b = i := π.symm_apply_apply i
  rw [score σ,fix]
  change L π.symm + v (π.symm b) (B P a \ R) ≤ L σ + v (σ b) (B P b) at bound
  rw [h] at old bound
  change (∑ h ∈ univ.erase i, v h (B P (π h))) + v i (B P b) = _ at old
  linarith only [old,bound]

end CopyCount


open CopyCount

open Finset in
/-- Prescribe feasible sizes s for n slots on m goods, all at most c+1, witnessed by one allocation with these sizes. For every ordered pair of distinct slots a and b with s(a) greater than c, charge two divided by the binomial coefficient choosing s(a) out of s(a)+s(b). If the sum of these charges is less than one, every profile of nonnegative monotone valuations admits a partition with those sizes satisfying the following comparison. For any permutation assigning slots, any agent i and any slot j, replace i’s slot with a copy of j. After some deletion of at most c goods from the copy, total value is at most that of some permutation of the original slots. -/
theorem efc_trimmed_copy_count {n m c : ℕ} (s : Fin n → ℕ)
    (P₀ : Fin m → Fin n) (hs : ∀ i, (allocation_bundle P₀ i).card = s i)
    (small : ∀ i, s i ≤ c+1)
    (budget : (∑ a ∈ univ.filter (fun i => c < s i), ∑ b ∈ univ.erase a,
      (2 : ℝ) / ((s a + s b).choose (s a) : ℝ)) < 1)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i)) :
    ∃ A : Fin m → Fin n, (∀ i, (allocation_bundle A i).card = s i) ∧
      ∀ (π : Equiv.Perm (Fin n)) (i j : Fin n),
        ∃ R ⊆ allocation_bundle A j, R.card ≤ c ∧ ∃ σ : Equiv.Perm (Fin n),
          (∑ h ∈ univ.erase i, v h (allocation_bundle A (π h))) +
              v i (allocation_bundle A j \ R) ≤
            ∑ h, v h (allocation_bundle A (σ h)) := by
  classical
  let S := (univ : Finset (Menu n m)).filter (fits s)
  let L := univ.filter (fun i => c < s i)
  let F (a b : Fin n) := S.filter fun P => ¬ok c v a b P
  let U := L.biUnion fun a => (univ.erase a).biUnion (F a)
  have pos : 0 < (S.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨P₀,mem_filter.mpr ⟨mem_univ _,hs⟩⟩)
  have steps : U.card ≤ ∑ a ∈ L, ∑ b ∈ univ.erase a, (F a b).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
  have bound : (U.card : ℝ) < S.card := by
    calc
      _ ≤ ∑ a ∈ L, ∑ b ∈ univ.erase a, ((F a b).card : ℝ) := by exact_mod_cast steps
      _ ≤ (∑ a ∈ L, ∑ b ∈ univ.erase a, (2 : ℝ) / ((s a + s b).choose (s a) : ℝ)) *
          S.card := by
        rw [sum_mul]
        refine sum_le_sum fun a ha => ?_
        rw [sum_mul]
        refine sum_le_sum fun b hb => ?_
        have ab := (mem_erase.mp hb).1.symm
        have lo := (mem_filter.mp ha).2
        have hi := small a
        have r := CopyCount.count c s ab (by omega) v hv
        have p : 0 < ((s a + s b).choose (s a) : ℝ) := by
          exact_mod_cast Nat.choose_pos (Nat.le_add_right (s a) (s b))
        rw [div_mul_eq_mul_div,le_div_iff₀ p,mul_comm]
        exact_mod_cast r
      _ < S.card := by simpa using mul_lt_mul_of_pos_right budget pos
  have h : U.card < S.card := by exact_mod_cast bound
  obtain ⟨A,hA,no⟩ := exists_mem_notMem_of_card_lt_card h
  have eq := (mem_filter.mp hA).2
  refine ⟨A,eq,CopyCount.lift_copy hv A ?_⟩
  intro a b ab big
  by_contra bad
  apply no
  have ha : a ∈ L := mem_filter.mpr ⟨mem_univ _,(eq a) ▸ big⟩
  exact mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨ab.symm,mem_univ _⟩,
    mem_filter.mpr ⟨hA,bad⟩⟩⟩
