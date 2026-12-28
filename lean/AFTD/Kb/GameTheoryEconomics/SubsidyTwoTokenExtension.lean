import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyTwoTokenSelection
import AFTD.Kb.GameTheoryEconomics.SubsidyTwoSlotExchange
import AFTD.Kb.GameTheoryEconomics.SubsidyIffDuplicateWelfare

/-!
# subsidy_two_token_extension

Topic: fair_division   Node: 0ecd4db2a65c

Provenance: original. Related work: OP-4525, IN-3117. Final two unallocated goods for the monotone subsidy problem in arXiv:2612.40813, Section 6. Normalize by subtracting old utilities on an envy-free baseline. Experiments 85051, 85060 and 85094.

For any natural number n≥2 let M(j,i) be a real value for each column j and row i in Fin n. Suppose M(j,i)≤0 everywhere and M(i,i)=0. For each Boolean c let V(c,j,i) be a real value between M(j,i) and M(j,i)+1 inclusive for all j,i. There exist two distinct Booleans c,d and distinct columns x,y such that replacing column x with V(c,x,·) and column y with V(d,y,·) and leaving all other columns of M unchanged gives a matrix L with the following property. There exist a permutation π of Fin n and real payments p indexed by Fin n such that every p(i) belongs to [0,1] and L(π(j),i)+p(j)≤L(π(i),i)+p(i) for all i,j.
-/

open Finset Function
set_option maxHeartbeats 1500000
namespace TokenAssign

variable {n : ℕ}
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
abbrev Col (n : ℕ) := Fin n → ℝ

private theorem attained (M : Mat n) :
    ∃ s : ℝ, (∀ π : Equiv.Perm (Fin n), ∑ j, M j (π j) ≤ s) ∧
      ∃ π : Equiv.Perm (Fin n), s = ∑ j, M j (π j) := by
  obtain ⟨π, _, hi⟩ := exists_max_image univ
    (fun π : Equiv.Perm (Fin n) => ∑ j, M j (π j)) univ_nonempty
  exact ⟨_, fun τ => hi τ (mem_univ _), π, rfl⟩

noncomputable def W (M : Mat n) : ℝ := (attained M).choose
lemma opt (M : Mat n) : (∀ π : Equiv.Perm (Fin n), ∑ j, M j (π j) ≤ W M) ∧
    ∃ π : Equiv.Perm (Fin n), W M = ∑ j, M j (π j) := (attained M).choose_spec

lemma edit_sum (M : Mat n) (a : Fin n) (u : Col n) (π : Equiv.Perm (Fin n)) :
    ∑ j, update M a u j (π j) = (∑ j, M j (π j)) + u (π a) - M a (π a) := by
  rw [← sum_erase_add _ _ (mem_univ a),
      ← sum_erase_add univ (fun j => M j (π j)) (mem_univ a)]
  have e : ∑ j ∈ univ.erase a, update M a u j (π j) =
      ∑ j ∈ univ.erase a, M j (π j) := sum_congr rfl fun _ h => by
        rw [update_of_ne (mem_erase.mp h).1]
  rw [e, update_self]
  ring

lemma step (M : Mat n) (a : Fin n) (u v : Col n) (t : ℝ)
    (h : ∀ i, u i ≤ v i + t) :
    W (update M a u) ≤ W (update M a v) + t := by
  obtain ⟨π,e⟩ := (opt (update M a u)).2
  have z := (opt (update M a v)).1 π
  rw [edit_sum] at e z
  linarith only [e,z,h (π a)]

lemma swap (M : Mat n) (a b : Fin n) (hab : a ≠ b) (u v : Col n) :
    W (update (update M a u) b v) = W (update (update M a v) b u) := by
  have eq (s t : Col n) (π : Equiv.Perm (Fin n)) :
      (∑ j, update (update M a s) b t j (π j)) =
        ∑ j, update (update M a t) b s j ((Equiv.swap a b).trans π j) := by
    rw [← Equiv.sum_comp (Equiv.swap a b)
      (fun j => update (update M a t) b s j ((Equiv.swap a b).trans π j))]
    refine sum_congr rfl fun j _ => ?_
    by_cases ja : j = a
    · simp [ja, hab]
    by_cases jb : j = b
    · simp [jb, hab]
    simp [Equiv.swap_apply_of_ne_of_ne ja jb, ja, jb]
  apply le_antisymm
  · obtain ⟨π,e⟩ := (opt (update (update M a u) b v)).2
    rw [e, eq u v π]
    exact (opt _).1 _
  · obtain ⟨π,e⟩ := (opt (update (update M a v) b u)).2
    rw [e, eq v u π]
    exact (opt _).1 _

lemma two (M : Mat n) (a b : Fin n) (hab : a ≠ b) (u v : Col n) :
    W (update (update M a u) b v) + W M ≤
      max (W (update M a u) + W (update M b v))
          (W (update M b u) + W (update M a v)) := by
  let H := fun s t : Col n => W (update (update M a s) b t)
  have E := subsidy_two_slot_exchange a b hab M H
  have spec (s t : Col n) (π : Equiv.Perm (Fin n)) :
      (∑ j, if j = a ∨ j = b then (0:ℝ) else M j (π j)) + s (π a) + t (π b) =
        ∑ j, update (update M a s) b t j (π j) := by
    have hd : (∑ j, if j = a ∨ j = b then (0:ℝ) else M j (π j)) =
        ∑ j, update (update M a (fun _ => 0)) b (fun _ => 0) j (π j) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases ja : j = a
      · simp [ja, hab]
      by_cases jb : j = b
      · simp [jb]
      simp [ja, jb]
    rw [hd, edit_sum, edit_sum, edit_sum, edit_sum]
    simp only [update_of_ne hab.symm]
    ring
  have ex : H u v + H (M b) (M a) ≤
      max (H u (M b) + H v (M a)) (H u (M a) + H v (M b)) := by
    apply E
    intro s t
    constructor
    · intro π
      exact (spec s t π).le.trans ((opt _).1 π)
    · obtain ⟨π,hπ⟩ := (opt (update (update M a s) b t)).2
      exact ⟨π,hπ.trans (spec s t π).symm⟩
  have first (s : Col n) : H s (M b) = W (update M a s) := by
    unfold H
    rw [update_comm hab, update_eq_self]
  have second (s : Col n) : H s (M a) = W (update M b s) := by
    unfold H
    rw [swap M a b hab, update_eq_self]
  rw [second, update_eq_self, first, second, second, first] at ex
  exact ex

lemma lower (M : Mat n) (a b : Fin n) (hab : a ≠ b) (v : Col n) :
    W (update M a (M b)) + W (update M b v) ≤ W M + W (update M a v) := by
  let K := update M b v
  have e := two K a b hab (M b) (M b)
  have ea : W (update (update K a (M b)) b (M b)) = W (update M a (M b)) := by
    unfold K
    rw [update_comm hab, update_idem, update_eq_self]
  have eb : W (update K a (M b)) = W (update M a v) := by
    unfold K
    rw [update_comm hab.symm, swap M a b hab, update_comm hab, update_eq_self]
  have ec : update K b (M b) = M := by unfold K; rw [update_idem, update_eq_self]
  rw [ea, eb, ec, add_comm (W (update M a v)), max_self] at e
  exact e

end TokenAssign

namespace TokenAssign
open Function Finset
variable {n : ℕ}

lemma zero (M : Mat n) (hM : ∀ j i, M j i ≤ 0) (hd : ∀ j, M j j = 0) : W M = 0 := by
  obtain ⟨π,hπ⟩ := (opt M).2
  apply le_antisymm
  · rw [hπ]
    exact sum_nonpos fun j _ => hM j _
  · simpa [hd] using (opt M).1 (Equiv.refl _)

lemma one (M : Mat n) (hM : ∀ j i, M j i ≤ 0) (x : Fin n) (X : Col n)
    (hx : ∀ i, X i ≤ 1) : W (update M x X) ≤ 1 := by
  obtain ⟨π,hπ⟩ := (opt (update M x X)).2
  rw [hπ, ← sum_erase_add _ _ (mem_univ x), update_self]
  have h : (∑ j ∈ univ.erase x, update M x X j (π j)) ≤ 0 := by
    refine sum_nonpos fun j hj => ?_
    rw [update_of_ne (mem_erase.mp hj).1]
    exact hM j _
  linarith only [h,hx (π x)]

lemma force (M : Mat n) (hzero : W M = 0)
    (X Y : Col n) (a x y : Fin n) (ha : a ≠ x) (hb : a ≠ y)
    (hY : W (update M a Y) ≤ 1)
    (bad : W (update (update M x X) y Y) + 1 <
      W (update (update (update M x X) y Y) a Y)) :
    1 + W (update M x X) < W (update M a X) + W (update M x Y) := by
  have e := two (update M x X) y a hb.symm Y Y
  rw [add_comm (W (update (update M x X) a Y)), max_self] at e
  have g := two M x a ha.symm X Y
  rcases le_max_iff.mp g with h|h
  · linarith only [hzero,hY,bad,e,h]
  · linarith only [hzero,bad,e,h]

lemma edge (M : Mat n) (hM : ∀ j i, M j i ≤ 0) (hzero : W M = 0)
    (X Y : Col n) (x y : Fin n) (hxy : x ≠ y)
    (hx : ∀ i, M x i ≤ X i) (hy : ∀ i, Y i ≤ 1)
    (t : ℝ) (ht : ∀ j, t ≤ 1 - W (update M j X))
    (a : Fin n)
    (bad : W (update (update M x X) y Y) + 1 <
      W (update (update (update M x X) y Y) a Y)) :
    1 - W (update M x Y) < 1 - W (update M x X) - t ∧
      1 - W (update M y X) > 1 - W (update M y Y) + t := by
  have ha : a ≠ x := by
    rintro rfl
    rw [update_comm hxy X Y M, update_idem] at bad
    have c := step (update M y Y) a (M a) X 0 (fun i => by simpa using hx i)
    rw [update_comm hxy.symm Y (M a) M,update_eq_self] at c
    have q := two M y a hxy.symm Y Y
    rw [add_comm (W (update M a Y)), max_self] at q
    linarith only [q,c,hzero,bad,one M hM a Y hy]
  have hb : a ≠ y := by
    intro e
    rw [e,update_idem] at bad
    linarith
  have upper := one M hM a Y hy
  have e := force M hzero X Y a x y ha hb upper bad
  have alt : W (update (update M y X) x Y) + 1 <
      W (update (update (update M y X) x Y) a Y) := by
    have val : W (update (update M y X) x Y) = W (update (update M x X) y Y) := by
      rw [update_comm hxy.symm, swap M x y hxy]
    have val' : W (update (update (update M y X) x Y) a Y) =
        W (update (update (update M x X) y Y) a Y) := by
      rw [update_comm ha.symm Y Y (update M y X), update_comm hb.symm X Y M,
          update_comm hxy.symm X Y (update M a Y), swap (update M a Y) x y hxy Y X,
          update_comm ha Y X M, update_comm hb Y Y (update M x X)]
    rw [val,val']
    exact bad
  have r := force M hzero X Y a y x hb ha upper alt
  constructor <;> linarith only [ht a,e,r]

end TokenAssign

namespace TokenAssign
open Function Finset
variable {n : ℕ}

lemma edit_general (w : Mat n) (d : Fin n → Fin n) (i a : Fin n) :
    (∑ j, w j (update d i a j)) + w i (d i) = (∑ j, w j (d j)) + w i a := by
  rw [← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add univ (fun j => w j (d j)) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, w j (update d i a j) =
      ∑ j ∈ univ.erase i, w j (d j) := sum_congr rfl fun _ h => by
        rw [update_of_ne (mem_erase.mp h).1]
  rw [he,update_self]
  ring

lemma eq_perm (d : Fin n → Fin n)
    (h : ∀ r : Fin n → ℝ, ∑ i, r (d i) = ∑ i, r i) : Bijective d := by
  apply (Finite.surjective_iff_bijective).mp
  intro j
  by_contra! hj
  have z := h fun a => if a = j then 1 else 0
  simp [hj] at z

lemma by_row (M : Mat n) (d : Fin n → Fin n) (hd : Bijective d) :
    (∑ i, M (d i) i) ≤ W M := by
  let π := Equiv.ofBijective d hd
  have e := (opt M).1 π.symm
  rw [← Equiv.sum_comp π (fun j => M j (π.symm j))] at e
  change (∑ i, M (π i) i) ≤ W M
  simpa using e

def dup (d : Fin n → Fin n) (a b : Fin n) : Prop :=
  ∀ r : Fin n → ℝ, (∑ i, r (d i)) + r a = (∑ i, r i) + r b

lemma bound (M : Mat n) (d : Fin n → Fin n) (a b : Fin n) (hab : a ≠ b)
    (hd : dup d a b) :
    (∑ i, M (d i) i) ≤ W (update M a (M b)) := by
  have skip (j) : d j ≠ a := by
    have z := hd (fun i => if i = a then 1 else 0)
    simp only [hab.symm, if_false, sum_ite_eq', mem_univ] at z
    have u := single_le_sum (s := univ) (f := fun i => if d i = a then (1:ℝ) else 0)
      (fun i _ => by split <;> norm_num) (mem_univ j)
    intro h
    rw [if_pos h] at u
    linarith
  have ex : ∃ j, d j = b := by
    by_contra! he
    have t := hd (fun i => if i = b then 1 else 0)
    simp [hab,he] at t
    norm_num at t
  obtain ⟨j,hj⟩ := ex
  have bij : Bijective (update d j a) := by
    apply eq_perm
    intro r
    have e := edit_general (fun _ => r) d j a
    rw [hj] at e
    linarith only [e,hd r]
  refine le_trans (le_of_eq ?_) (by_row _ _ bij)
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = j
  · simp [hi,hj]
  rw [update_of_ne hi,update_of_ne (skip i)]

lemma pay (M : Mat n) (x y : Fin n)
    (hd : ∀ i, 0 ≤ M i i)
    (hc : ∀ b, b ≠ x → b ≠ y → ∀ i, M b i ≤ 0)
    (hx : ∀ a, W (update M a (M x)) ≤ W M + 1)
    (hy : ∀ a, W (update M a (M y)) ≤ W M + 1) :
    ∃ (π : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      ∀ i j, M (π j) i + p j ≤ M (π i) i + p i := by
  classical
  apply (subsidy_iff_duplicate_welfare (fun i j => M j i) 1).2
  intro a b d h
  obtain ⟨π,e⟩ := (opt M).2
  refine ⟨π.symm,?_⟩
  have eq : ∑ i, M (π.symm i) i = W M := by
    rw [← Equiv.sum_comp π (fun i => M (π.symm i) i),e]
    simp
  rw [eq]
  by_contra! bad
  let S := univ.filter fun f : Fin n → Fin n =>
    W M + 1 < (∑ i, M (f i) i) ∧ ∃ c, dup f a c
  let moved := fun f : Fin n → Fin n => univ.filter fun i => f i ≠ i
  have ne : S.Nonempty := ⟨d,mem_filter.mpr ⟨mem_univ _,bad,b,h⟩⟩
  obtain ⟨f,hf,ht⟩ := exists_min_image S (fun f => (moved f).card) ne
  obtain ⟨bad',c,du⟩ := (mem_filter.mp hf).2
  have ac : a ≠ c := by
    rintro rfl
    have bf := eq_perm f (fun r => add_right_cancel (du r))
    linarith only [by_row M f bf, bad']
  have ub := bound M f a c ac du
  have cx : c ≠ x := fun e => by rw [e] at ub; exact bad'.not_ge (ub.trans (hx a))
  have cy : c ≠ y := fun e => by rw [e] at ub; exact bad'.not_ge (ub.trans (hy a))
  have ex : ∃ i, f i = c ∧ i ≠ c := by
    by_contra! hn
    have e' := du (fun i => if i = c then 1 else 0)
    have l : ∑ i, (if f i = c then (1 : ℝ) else 0) ≤ ∑ i, (if i = c then 1 else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : f i = c
      · rw [if_pos hi, if_pos (hn i hi)]
      rw [if_neg hi]
      split <;> norm_num
    simp only [ac, if_false, if_true] at e'
    linarith only [l,e']
  obtain ⟨i,hi,hic⟩ := ex
  let g := update f i i
  have hg : g ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,?_,i,?_⟩
    · have e' := edit_general (fun u v => M v u) f i i
      rw [hi] at e'
      unfold g
      linarith only [bad',e',hd i,hc c cx cy i]
    intro r
    have e' := edit_general (fun _ => r) f i i
    rw [hi] at e'
    unfold g
    linarith only [du r,e']
  have ss : moved g ⊂ moved f := by
    constructor
    · intro j hj
      by_cases hji : j = i
      · simp [moved,g,hji] at hj
      simpa [moved,g,hji] using hj
    intro ge
    have fi : i ∈ moved f := mem_filter.mpr ⟨mem_univ i,hi ▸ hic.symm⟩
    have gi := ge fi
    simp [moved,g] at gi
  exact (card_lt_card ss).not_ge (ht _ hg)
end TokenAssign
open Finset Function TokenAssign

set_option maxHeartbeats 2000000

theorem subsidy_two_token_extension {n : ℕ} (hn : 2 ≤ n)
    (M : Fin n → Fin n → ℝ) (V : Bool → Fin n → Fin n → ℝ)
    (hM : ∀ j i, M j i ≤ 0) (hdiag : ∀ i, M i i = 0)
    (hV : ∀ c j i, M j i ≤ V c j i ∧ V c j i ≤ M j i + 1) :
    ∃ (c d : Bool) (x y : Fin n), c ≠ d ∧ x ≠ y ∧
      let L := Function.update (Function.update M x (V c x)) y (V d y)
      ∃ (π : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
        ∀ i j, L (π j) i + p j ≤ L (π i) i + p i := by
  classical
  let C : Bool × Fin n → Fin n → ℝ := fun X => V X.1 X.2
  let D := fun X Y : Bool × Fin n => 1 - W (update M X.2 (C Y))
  have hz : W M = 0 := TokenAssign.zero M hM hdiag
  have cap (X : Bool × Fin n) (i : Fin n) : C X i ≤ 1 :=
    (hV X.1 X.2 i).2.trans (by linarith only [hM X.2 i])
  have nn (X Y) : 0 ≤ D X Y := sub_nonneg.mpr (TokenAssign.one M hM _ _ (cap Y))
  have tri (X Y Z) : D X Z ≤ D X Y + D Y Z := by
    by_cases eq : X.2 = Y.2
    · have e : D X Z = D Y Z := by simp [D,eq]
      linarith only [e,nn X Y]
    have lo := TokenAssign.lower M X.2 Y.2 eq (C Z)
    have st := TokenAssign.step M X.2 (C Y) (M Y.2) 1 (fun i => (hV Y.1 Y.2 i).2)
    unfold D
    linarith only [lo,st,hz]
  have : NeZero n := ⟨by omega⟩
  choose J _ hJ using fun Y => exists_min_image univ (fun X => D X Y) univ_nonempty
  let δ := fun Y => D (J Y) Y
  have low (X : Bool × Fin n) (j : Fin n) :
      δ X ≤ 1 - W (update M j (C X)) := hJ X (false,j) (mem_univ _)
  obtain ⟨X,Y,hcol,hxy,h1,h2⟩ := subsidy_two_token_selection hn D
    (fun X Y Z e => by simp [D,e]) nn tri δ (fun Y =>
      ⟨fun X => hJ Y X (mem_univ _), J Y,rfl⟩)
  refine ⟨X.1,Y.1,X.2,Y.2,hcol,hxy,?_⟩
  let L := update (update M X.2 (C X)) Y.2 (C Y)
  change ∃ (π : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
    ∀ i j, L (π j) i + p j ≤ L (π i) i + p i
  have lx : L X.2 = C X := by simp [L,hxy]
  have ly : L Y.2 = C Y := by simp [L]
  have rest (j : Fin n) (a : j ≠ X.2) (b : j ≠ Y.2) : L j = M j := by simp [L,a,b]
  have diag (i) : 0 ≤ L i i := by
    by_cases a : i = X.2
    · subst i
      rw [lx, ← hdiag X.2]
      exact (hV _ _ _).1
    by_cases b : i = Y.2
    · subst i
      rw [ly, ← hdiag Y.2]
      exact (hV _ _ _).1
    rw [rest i a b,hdiag]
  apply TokenAssign.pay L X.2 Y.2 diag (fun j a b i => by rw [rest _ a b]; exact hM _ _)
  · intro a
    rw [lx]
    by_contra! bad
    unfold L at bad
    rw [update_comm hxy] at bad
    exact h2 (TokenAssign.edge M hM hz (C Y) (C X) Y.2 X.2 hxy.symm
      (fun i => (hV _ _ i).1) (cap X) (δ Y) (low Y) a bad)
  · intro a
    rw [ly]
    by_contra! bad
    exact h1 (TokenAssign.edge M hM hz (C X) (C Y) X.2 Y.2 hxy
      (fun i => (hV _ _ i).1) (cap Y) (δ X) (low X) a bad)
