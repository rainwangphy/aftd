import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1ItemExtensionCriterion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_one_item_two_layers

Topic: fair_division   Node: 1c12f5a76b8e

Provenance: original. Related work: Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Helper toward ef1_arbitrary_valuations_four_agents. Related work on counterexamples for eight or more voters and restricted valuations in Section 6 of https://hexagonmath.org/2612.03439v2. See also the balanced two-deletion theorem https://arxiv.org/abs/2612.29275 and the four-slot common-layer result ef1_four_equal_layer_secretive. Here the number of observers is unrestricted, and the common value is required only away from g.

Let n,m,k,t be natural numbers with m = nk+t+1 and t < n. There are n observers with real set valuations on the m items. Fix an item g. For each observer i all k-element bundles omitting g have value a_i. For this observer either all (k+1)-element bundles omitting g have value at least a_i, or all have value at most a_i. The choice may differ across observers. All other scores, including every score on a bundle containing g, are arbitrary. There is a partition of all items into n indexed bundles, allowing empty bundles. For every ordered pair, the observer values their own bundle at least as much as the other, directly or after deleting one item from the union from both wherever present. After removing g the n bundle sizes are k or k+1. Moreover, if h receives g, then after removing g either h weakly prefers their own bundle to each other bundle, or every other observer weakly prefers their own bundle to the bundle of h.
-/

namespace EfPivot
open Finset
variable {n : ℕ}

lemma veto (I T : Finset (Fin n)) (s : Fin n → Fin n → ℝ) (ht : T.Nonempty)
    (hi : T.card < I.card) :
    ∃ p ∈ T, ∀ h ∈ I, ∃ f : Fin n → Fin n, Set.InjOn f ↑(T.erase p) ∧
      ∀ j ∈ T.erase p, f j ∈ I ∧ f j ≠ h ∧ s (f j) p ≤ s (f j) j := by
  classical
  induction T using Finset.strongInductionOn generalizing I with
  | _ T ih =>
    choose top htop best using fun i : Fin n => T.exists_max_image (s i) ht
    obtain ⟨i, mi, l, ml, il, same⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to (f := top) hi (fun a _ => htop a)
    let b := top i
    have mb : b ∈ T := htop i
    rcases (T.erase b).eq_empty_or_nonempty with empty | ne
    · refine ⟨b, mb, fun _ _ => ⟨id, ?_, ?_⟩⟩
      · intro j _ j' _ e
        exact e
      · simp [empty]
    have lt : (T.erase b).card < (I.erase i).card := by
      rw [card_erase_of_mem mb, card_erase_of_mem mi]
      have pos := card_pos.mpr ht
      omega
    obtain ⟨p, hp, recMatch⟩ := ih (T.erase b) (erase_ssubset mb) (I.erase i) ne lt
    have mp : p ∈ T := (mem_erase.mp hp).2
    refine ⟨p, mp, ?_⟩
    intro h mh
    -- Reserve one supporter of b and keep the recursive assignment clear of h.
    have pair : ∃ k ∈ I.erase i, ∃ r ∈ I, r ≠ h ∧ s r p ≤ s r b ∧
        ∀ v ∈ I.erase i, v ≠ k → v ≠ h ∧ v ≠ r := by
      by_cases e : h = i
      · subst h
        refine ⟨l, mem_erase.mpr ⟨il.symm, ml⟩, l, ml, il.symm, ?_, ?_⟩
        · change s l p ≤ s l (top i)
          rw [same]
          exact best l p mp
        · exact fun _ mv vk => ⟨(mem_erase.mp mv).1, vk⟩
      · exact ⟨h, mem_erase.mpr ⟨e, mh⟩, i, mi, Ne.symm e, best i p mp,
          fun _ mv vk => ⟨vk, (mem_erase.mp mv).1⟩⟩
    obtain ⟨k, mk, r, mr, rh, rb, avoid⟩ := pair
    obtain ⟨f, inj, good⟩ := recMatch k mk
    have rest (j : Fin n) (hj : j ∈ T.erase p) (jb : j ≠ b) :
        j ∈ (T.erase b).erase p :=
      mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_erase.mpr ⟨jb, (mem_erase.mp hj).2⟩⟩
    have free (j : Fin n) (hj : j ∈ (T.erase b).erase p) : f j ≠ h ∧ f j ≠ r :=
      avoid (f j) (good j hj).1 (good j hj).2.1
    refine ⟨fun j => if j = b then r else f j, ?_, ?_⟩
    · intro x hx y hy eq
      change (if x = b then r else f x) = (if y = b then r else f y) at eq
      by_cases xb : x = b
      · by_cases yb : y = b
        · exact xb.trans yb.symm
        · rw [if_pos xb, if_neg yb] at eq
          exact ((free y (rest y hy yb)).2 eq.symm).elim
      · by_cases yb : y = b
        · rw [if_neg xb, if_pos yb] at eq
          exact ((free x (rest x hx xb)).2 eq).elim
        · rw [if_neg xb, if_neg yb] at eq
          exact inj (rest x hx xb) (rest y hy yb) eq
    · intro j hj
      by_cases jb : j = b
      · subst j
        simpa using (show r ∈ I ∧ r ≠ h ∧ s r p ≤ s r b from ⟨mr, rh, rb⟩)
      · have u := rest j hj jb
        simp only [if_neg jb]
        exact ⟨(mem_erase.mp (good j u).1).2, (free j u).1, (good j u).2.2⟩

end EfPivot

namespace EfPivot

open Finset

variable {n : ℕ}

lemma serial (H T : Finset (Fin n)) (s : Fin n → Fin n → ℝ) (ht : H.card ≤ T.card) :
    ∃ U ⊆ T, U.card = T.card - H.card ∧ ∃ f : Fin n → Fin n,
      Set.InjOn f ↑(T \ U) ∧
      (∀ j ∈ T \ U, f j ∈ H ∧ ∀ p ∈ U, s (f j) p ≤ s (f j) j) ∧
      (∀ i ∈ H, ∃ j ∈ T \ U, f j = i) := by
  classical
  induction H using Finset.induction_on generalizing T with
  | empty =>
      refine ⟨T, fun _ h => h, by simp, id, ?_, by simp, by simp⟩
      intro j _ k _ h
      exact h
  | @insert a H ha ih =>
      rw [card_insert_of_notMem ha] at ht
      have nt : T.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image T (s a) nt
      have hcard : (T.erase x).card = T.card - 1 := card_erase_of_mem hx
      obtain ⟨U, hU, hc, f, hinj, hok, hall⟩ := ih (T.erase x) (by omega)
      have hUT : U ⊆ T := hU.trans (erase_subset x T)
      have hxu : x ∉ U := fun h => (mem_erase.mp (hU h)).1 rfl
      have rest {j : Fin n} (hj : j ∈ T \ U) (hne : j ≠ x) : j ∈ T.erase x \ U :=
        mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, (mem_sdiff.mp hj).1⟩, (mem_sdiff.mp hj).2⟩
      let F : Fin n → Fin n := fun j => if j = x then a else f j
      have other {j : Fin n} (hj : j ∈ T \ U) (hne : j ≠ x) : F j ≠ a := by
        have hf := (hok j (rest hj hne)).1
        simp only [F, if_neg hne]
        intro he
        rw [he] at hf
        exact ha hf
      refine ⟨U, hUT, ?_, F, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem ha]
        omega
      · intro j hj k hk he
        change j ∈ T \ U at hj
        change k ∈ T \ U at hk
        by_cases ej : j = x
        · by_cases ek : k = x
          · exact ej.trans ek.symm
          · exact False.elim (other hk ek (by rw [← he, ej]; simp [F]))
        · by_cases ek : k = x
          · exact False.elim (other hj ej (by rw [he, ek]; simp [F]))
          · simp only [F, if_neg ej, if_neg ek] at he
            exact hinj (rest hj ej) (rest hk ek) he
      · intro j hj
        by_cases ej : j = x
        · subst j
          simp only [F, if_pos rfl]
          exact ⟨mem_insert_self _ _, fun p hp => hmax p (hUT hp)⟩
        · simp only [F, if_neg ej]
          obtain ⟨hf, hp⟩ := hok j (rest hj ej)
          exact ⟨mem_insert.mpr (Or.inr hf), hp⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact ⟨x, mem_sdiff.mpr ⟨hx, hxu⟩, by simp [F]⟩
        · obtain ⟨j, hj, he⟩ := hall i hi
          obtain ⟨hje, hju⟩ := mem_sdiff.mp hj
          obtain ⟨jne, jt⟩ := mem_erase.mp hje
          exact ⟨j, mem_sdiff.mpr ⟨jt, hju⟩, by simpa [F, jne] using he⟩

end EfPivot

namespace EfPivot
open Finset EfVacant

lemma splitBy {n m : ℕ} (R : Bag m) (d : Fin n → ℕ) (hd : ∑ j, d j = R.card) :
    ∃ B : Fin n → Bag m, (∀ j, B j ⊆ R) ∧ (∀ x ∈ R, ∃! j, x ∈ B j) ∧
      ∀ j, (B j).card = d j := by
  classical
  let e : (Σ j, Fin (d j)) ≃ ↥R := Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma, Fintype.card_coe]
    simpa only [Fintype.card_fin] using hd)
  let f (j : Fin n) (i : Fin (d j)) := (e ⟨j,i⟩).val
  refine ⟨fun j => univ.image (f j), ?_, ?_, ?_⟩
  · intro j x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (e ⟨j,i⟩).property
  · intro x hx
    obtain ⟨⟨j,i⟩, he⟩ := e.surjective ⟨x,hx⟩
    have h : f j i = x := congrArg Subtype.val he
    refine ⟨j, mem_image.mpr ⟨i, mem_univ _, h⟩, fun l hl => ?_⟩
    obtain ⟨a, _, ha⟩ := mem_image.mp hl
    have heq : e ⟨l,a⟩ = e ⟨j,i⟩ := Subtype.ext (ha.trans h.symm)
    exact congrArg Sigma.fst (e.injective heq)
  · intro j
    have hi : Function.Injective (f j) := by
      intro a b h
      have heq : e ⟨j,a⟩ = e ⟨j,b⟩ := Subtype.ext h
      exact eq_of_heq (Sigma.mk.inj (e.injective heq)).2
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]

lemma splitAround {n m k : ℕ} (g : Fin m) (T : Finset (Fin n)) (hm : m = n*k+T.card+1)
    (i : Fin n) (hi : i ∉ T) (X : Bag m) (hx : g ∉ X) (hs : X.card = k) :
    ∃ A : Fin n → Bag m, (∀ j, g ∉ A j) ∧ (∀ x, x ≠ g → ∃! j, x ∈ A j) ∧
      (∀ j ∈ T, (A j).card = k+1) ∧ (∀ j ∉ T, (A j).card = k) ∧ A i = X := by
  classical
  let U := (univ : Bag m).erase g
  let R := U \ X
  let d (j : Fin n) := if j = i then 0 else k + if j ∈ T then 1 else 0
  have hU : U.card = n*k + T.card := by
    dsimp only [U]
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have hsub : X ⊆ U := by
    intro x h
    exact mem_erase.mpr ⟨fun he => hx (he ▸ h), mem_univ _⟩
  have hr : R.card + k = U.card := by
    simpa only [hs] using card_sdiff_add_card_eq_card hsub
  have hd : ∑ j, d j = R.card := by
    suffices hz : (∑ j, d j) + k = R.card + k by exact Nat.add_right_cancel hz
    calc
      (∑ j, d j) + k = ∑ j, (d j + if j = i then k else 0) := by
        rw [sum_add_distrib]
        simp
      _ = ∑ j : Fin n, (k + if j ∈ T then 1 else 0) := by
        apply sum_congr rfl
        intro j _
        by_cases h : j = i
        · subst j
          simp [d, hi]
        · simp [d, h]
      _ = R.card + k := by
        rw [hr, hU]
        simp [sum_add_distrib]
  obtain ⟨B, hB, hpart, hcard⟩ := splitBy R d hd
  have hbi : B i = ∅ := card_eq_zero.mp (by simp [hcard, d])
  let A (j : Fin n) := if j = i then X else B j
  refine ⟨A, ?_, ?_, ?_, ?_, by simp [A]⟩
  · intro j
    by_cases h : j = i
    · simpa [A, h] using hx
    · simp only [A, if_neg h]
      intro hg
      exact (mem_erase.mp (mem_sdiff.mp (hB j hg)).1).1 rfl
  · intro x xg
    by_cases h : x ∈ X
    · refine ⟨i, by simpa [A] using h, fun j hj => ?_⟩
      by_contra hji
      have h' : x ∈ B j := by simpa [A, hji] using hj
      exact (mem_sdiff.mp (hB j h')).2 h
    · have hrx : x ∈ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨xg, mem_univ _⟩, h⟩
      have heq (j : Fin n) : x ∈ A j ↔ x ∈ B j := by
        by_cases hji : j = i
        · subst j
          simp [A, h, hbi]
        · simp [A, hji]
      simp only [heq]
      exact hpart x hrx
  · intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp [A, hji, hcard, d, hj]
  · intro j hj
    by_cases hji : j = i
    · simp [A, hji, hs]
    · simp [A, hji, hcard, d, hj]

end EfPivot

namespace EfPivot
open Finset EfVacant

lemma splitSizes {n m k : ℕ} (g : Fin m) (T : Finset (Fin n)) (hm : m = n*k+T.card+1) :
    ∃ A : Fin n → Bag m, (∀ j, g ∉ A j) ∧ (∀ x, x ≠ g → ∃! j, x ∈ A j) ∧
      (∀ j ∈ T, (A j).card = k+1) ∧ (∀ j ∉ T, (A j).card = k) := by
  classical
  let R := (univ : Finset (Fin m)).erase g
  let d (j : Fin n) := k + if j ∈ T then 1 else 0
  have hr : R.card = n*k + T.card := by
    dsimp only [R]
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have hd : ∑ j, d j = R.card := by
    rw [hr]
    simp [d, sum_add_distrib]
  obtain ⟨A,sub,all,card⟩ := splitBy R d hd
  exact ⟨A,fun _ h => (mem_erase.mp (sub _ h)).1 rfl,
    fun x nx => all x (mem_erase.mpr ⟨nx,mem_univ _⟩),
    fun j hj => by simp [card,d,hj],fun j hj => by simp [card,d,hj]⟩

end EfPivot

namespace EfPivot
open Finset EfVacant EfRestore

variable {n m k : ℕ} {g : Fin m} {v : Values n m} {a : Fin n → ℝ}
  {T H : Finset (Fin n)} {A : Parts n m}

structure Levels (v : Values n m) (g : Fin m) (k : ℕ) (a : Fin n → ℝ) (H : Finset (Fin n)) :
    Prop where
  base : ∀ i X, g ∉ X → X.card = k → v i X = a i
  up : ∀ i ∈ H, ∀ X, g ∉ X → X.card = k+1 → a i ≤ v i X
  down : ∀ i ∉ H, ∀ X, g ∉ X → X.card = k+1 → v i X ≤ a i

structure Board (A : Parts n m) (g : Fin m) (k : ℕ) (T : Finset (Fin n)) : Prop where
  missing : ∀ j, g ∉ A j
  all : ∀ x, x ≠ g → ∃! j, x ∈ A j
  big : ∀ j ∈ T, (A j).card = k+1
  small : ∀ j ∉ T, (A j).card = k

variable (lv : Levels v g k a H) (b : Board A g k T)

include lv b in
lemma ordinary (i j : Fin n) :
    (j ∈ T → i ∈ H → a i ≤ v i (A j)) ∧
    (j ∉ T → v i (A j) = a i) ∧
    (i ∉ H → v i (A j) ≤ a i) ∧
    ∃ X, Short X (A j) ∧ v i X = a i := by
  have base (h : j ∉ T) := lv.base i _ (b.missing j) (b.small j h)
  refine ⟨fun h hi => lv.up i hi _ (b.missing j) (b.big j h),base,?_,?_⟩
  · intro hi
    by_cases hj : j ∈ T
    · exact lv.down i hi _ (b.missing j) (b.big j hj)
    · exact (base hj).le
  · by_cases hj : j ∈ T
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A j).card by rw [b.big j hj]; omega)
      exact ⟨_,.inr ⟨x,hx,rfl⟩,lv.base i _ (fun h => b.missing j (mem_of_mem_erase h))
        (by rw [card_erase_of_mem hx,b.big j hj]; omega)⟩
    · exact ⟨_,.inl rfl,base hj⟩

def Pass (v : Bag m → ℝ) (X Y : Bag m) :=
  (∃ Z, Short Z Y ∧ v Z ≤ v X) ∨ (∃ Z, Short Z X ∧ v Y ≤ v Z)

include lv b in
lemma between (i j l : Fin n) : Pass (v i) (A j) (A l) := by
  obtain ⟨X,sx,qx⟩ := (ordinary lv b i j).2.2.2
  obtain ⟨Y,sy,qy⟩ := (ordinary lv b i l).2.2.2
  by_cases h : i ∈ H
  · refine .inl ⟨Y,sy,?_⟩
    rw [qy]
    by_cases hj : j ∈ T
    · exact (ordinary lv b i j).1 hj h
    · exact ((ordinary lv b i j).2.1 hj).ge
  · exact .inr ⟨X,sx,((ordinary lv b i l).2.2.1 h).trans qx.ge⟩

lemma peel {X : Bag m} (h : g ∉ X) : Short X (insert g X) :=
  .inr ⟨g,mem_insert_self _ _,(erase_insert h).symm⟩

include lv b in
lemma earns (i j : Fin n) (Y : Bag m) (h : a i ≤ v i Y) : Pass (v i) Y (A j) := by
  obtain ⟨X,sx,qx⟩ := (ordinary lv b i j).2.2.2
  exact .inl ⟨_,sx,qx.le.trans h⟩

/-- Balanced off g, with a common way to erase g in all comparisons
made by the holder, or all comparisons made against the holder. -/
def Winning (v : Values n m) (g : Fin m) (k : ℕ) :=
  ∃ A : Parts n m, Full A ∧ (∀ i j, Test (v i) (A i) (A j)) ∧
    (∀ i, (A i \ {g}).card = k ∨ (A i \ {g}).card = k+1) ∧
    ∃ h, g ∈ A h ∧
      ((∀ j, j ≠ h → v h (A j) ≤ v h ((A h).erase g)) ∨
       (∀ j, j ≠ h → v j ((A h).erase g) ≤ v j (A j)))

include b in
lemma give (p : Fin n) (e : Equiv.Perm (Fin n))
    (own : ∀ j, j ≠ p → Pass (v (e p)) (insert g (A p)) (A j))
    (other : ∀ j, j ≠ p → Pass (v (e j)) (A j) (insert g (A p)))
    (peer : ∀ i j l, Pass (v i) (A j) (A l))
    (dir : (∀ j, j ≠ p → v (e p) (A j) ≤ v (e p) (A p)) ∨
           (∀ j, j ≠ p → v (e j) (A p) ≤ v (e j) (A j))) : Winning v g k := by
  let D (j : Fin n) := if j = p then insert g (A j) else A j
  have mem (x : Fin m) (j : Fin n) : x ∈ D j ↔ x ∈ A j ∨ x = g ∧ j = p := by
    by_cases h : j = p
    · simp [D,h,or_comm]
    · simp [D,h]
  have full : Full D := by
    intro x
    by_cases h : x = g
    · subst x
      exact ⟨p,(mem _ _).mpr (.inr ⟨rfl,rfl⟩),fun j hj =>
        ((mem _ _).mp hj).elim (fun h => (b.missing j h).elim) And.right⟩
    · obtain ⟨j,hj,u⟩ := b.all x h
      exact ⟨j,(mem _ _).mpr (.inl hj),fun l hl => u _ (((mem _ _).mp hl).resolve_right
        (fun he => h he.1))⟩
  refine ⟨fun i => D (e.symm i),?_,?_,?_,?_⟩
  · intro x
    obtain ⟨j,hj,uj⟩ := full x
    exact ⟨e j,by simpa,fun l hl => e.symm.injective (by rw [e.symm_apply_apply]; exact uj _ hl)⟩
  · intro i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [e.symm_apply_apply]
    by_cases eq : i = j
    · subst j
      exact .inl le_rfl
    apply (test_iff (A := D i) (B := D j)
      (disjoint_left.mpr fun x hi hj => eq ((full x).unique hi hj))).mpr
    by_cases h : i = p
    · subst i
      simpa [D,Ne.symm eq,Pass] using own j (Ne.symm eq)
    by_cases l : j = p
    · subst j
      simpa [D,h,Pass] using other i h
    simpa [D,h,l,Pass] using peer (e i) i j
  · intro i
    have clean (j) : D j \ {g} = A j := by
      rw [← erase_eq]
      by_cases h : j = p
      · rw [show D j = insert g (A j) from if_pos h,erase_insert (b.missing j)]
      · rw [show D j = A j from if_neg h,erase_eq_of_notMem (b.missing j)]
    rw [clean]
    by_cases hi : e.symm i ∈ T
    · exact .inr (b.big _ hi)
    · exact .inl (b.small _ hi)
  · refine ⟨e p,by simp [D],?_⟩
    have del : (D (e.symm (e p))).erase g = A p := by simp [D,erase_insert (b.missing p)]
    rw [del]
    rcases dir with left|right
    · left
      intro j hj
      obtain ⟨j,rfl⟩ := e.surjective j
      have ne : j ≠ p := fun h => hj (congrArg e h)
      simpa [D,ne] using left j ne
    · right
      intro j hj
      obtain ⟨j,rfl⟩ := e.surjective j
      have ne : j ≠ p := fun h => hj (congrArg e h)
      simpa [D,ne] using right j ne

variable {t : ℕ}

include lv in
lemma smallSlot (hm : m = n*k+T.card+1) (h : Fin n) (hn : h ∉ T)
    (X : Bag m) (hx : g ∉ X) (hs : X.card = k)
    (pay : h ∉ H ∨ T = ∅ ∨ (a h ≤ v h (insert g X) ∧ T ⊆ H))
    (cost : ∀ j ∈ T, j ∈ H ∨ v j (insert g X) ≤ a j) : Winning v g k := by
  obtain ⟨B,o,w,u,d,hb⟩ := splitAround g T hm h hn X hx hs
  have b : Board B g k T := ⟨o,w,u,d⟩
  subst X
  refine give b h (Equiv.refl _) ?_ ?_ (between lv b) ?_
  · intro j _
    change Pass (v h) _ _
    rcases pay with lo|e|q
    · exact .inr ⟨_,peel (o h),((ordinary lv b h j).2.2.1 lo).trans
        ((ordinary lv b h h).2.1 hn).ge⟩
    · exact .inr ⟨_,peel (o h),((ordinary lv b h j).2.1 (by simp [e])).le.trans
        ((ordinary lv b h h).2.1 hn).ge⟩
    · exact earns lv b h j _ q.1
  · intro j _
    change Pass (v j) _ _
    have hj := ordinary lv b j j
    have small := ((ordinary lv b j h).2.1 hn).le
    by_cases big : j ∈ T
    · rcases cost j big with up|low
      · exact .inl ⟨_,peel (o h),small.trans (hj.1 big up)⟩
      · obtain ⟨Y,sy,qy⟩ := hj.2.2.2
        exact .inr ⟨_,sy,low.trans qy.ge⟩
    · exact .inl ⟨_,peel (o h),small.trans (hj.2.1 big).ge⟩

  · rcases pay with lo|empty|up
    · exact .inl fun j _ => ((ordinary lv b h j).2.2.1 lo).trans ((ordinary lv b h h).2.1 hn).ge
    · exact .inl fun j _ => ((ordinary lv b h j).2.1 (by simp [empty])).le.trans
        ((ordinary lv b h h).2.1 hn).ge
    · right
      intro j _
      refine ((ordinary lv b j h).2.1 hn).le.trans ?_
      by_cases hj : j ∈ T
      · exact (ordinary lv b j j).1 hj (up.2 hj)
      · exact ((ordinary lv b j j).2.1 hj).ge

include lv in
lemma manyUp (hm : m = n*k+t+1) (pos : 0 < t) (ht : t < H.card) : Winning v g k := by
  by_cases some : ∃ (i : Fin n) (X : Bag m), g ∉ X ∧ X.card = k ∧ a i ≤ v i (insert g X)
  · obtain ⟨i,X,hx,hs,q⟩ := some
    have hc : t ≤ (H.erase i).card := by
      by_cases hi : i ∈ H
      · rw [card_erase_of_mem hi]; omega
      · rw [erase_eq_of_notMem hi]; omega
    obtain ⟨S,sub,eq⟩ := exists_subset_card_eq hc
    exact smallSlot lv (T := S) (by rw [eq]; exact hm) i
      (fun l => notMem_erase i H (sub l)) X hx hs (.inr (.inr ⟨q,fun _ l => mem_of_mem_erase (sub l)⟩))
      (fun j hj => .inl (mem_of_mem_erase (sub hj)))
  obtain ⟨S,sub,eq⟩ := exists_subset_card_eq ht.le
  obtain ⟨B,o,w,u,d⟩ := splitSizes (k := k) g S (by rw [eq]; exact hm)
  have b : Board B g k S := ⟨o,w,u,d⟩
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨h,hh⟩ := ne
  obtain ⟨p,hp,best⟩ := S.exists_max_image (fun j => v h (B j)) ⟨h,hh⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (B p).card by rw [u p hp]; omega)
  let X := (B p).erase x
  have hxg : x ≠ g := fun e => o p (e ▸ hx)
  have sx : Short (insert g X) (insert g (B p)) := by
    refine .inr ⟨x,mem_insert_of_mem hx,?_⟩
    change insert g ((B p).erase x) = _
    rw [erase_insert_of_ne (Ne.symm hxg)]
  have hk : X.card = k := by unfold X; rw [card_erase_of_mem hx,u p hp]; omega
  have low (i : Fin n) : v i (insert g X) ≤ a i :=
    le_of_not_ge (fun l => some ⟨i,X,fun z => o p (mem_of_mem_erase z),hk,l⟩)
  refine give b p (Equiv.swap p h) ?_ ?_ (between lv b) ?_
  · intro j _
    rw [Equiv.swap_apply_left]
    refine .inr ⟨_,peel (o p),?_⟩
    by_cases hj : j ∈ S
    · exact best _ hj
    · exact ((ordinary lv b h j).2.1 hj).le.trans ((ordinary lv b h p).1 hp (sub hh))
  · intro j _
    have good : a ((Equiv.swap p h) j) ≤ v ((Equiv.swap p h) j) (B j) := by
      by_cases hj : j ∈ S
      · apply (ordinary lv b _ j).1 hj
        rw [Equiv.swap_apply_def]
        split_ifs
        · exact sub hh
        · exact sub hp
        · exact sub hj
      · exact ((ordinary lv b _ j).2.1 hj).ge
    exact .inl ⟨_,sx,(low _).trans good⟩
  · left
    intro j _
    rw [Equiv.swap_apply_left]
    by_cases hj : j ∈ S
    · exact best _ hj
    · exact ((ordinary lv b h j).2.1 hj).le.trans ((ordinary lv b h p).1 hp (sub hh))

lemma reserve (H T : Finset (Fin n)) (s : Fin n → Fin n → ℝ)
    (ht : H.card < T.card) (lt : T.card < n) :
    ∃ p ∈ T, ∀ h ∉ H, ∃ e : Equiv.Perm (Fin n), e p = h ∧
      (∀ j ∈ T, j ≠ p → s (e j) p ≤ s (e j) j) ∧
      (∀ j ∉ T, e j ∉ H) := by
  classical
  obtain ⟨U,us,cu,f,inj,ok,hit⟩ := serial H T s ht.le
  let L := univ \ H
  have size : L.card = n - H.card := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  obtain ⟨p,hp,pick⟩ := veto L U s (card_pos.mp (by omega)) (by omega)
  refine ⟨p,us hp,?_⟩
  intro h hh
  obtain ⟨r,ir,good⟩ := pick h (mem_sdiff.mpr ⟨mem_univ _,hh⟩)
  let d j := if j = p then h else if j ∈ U then r j else f j
  have dp : d p = h := by simp [d]
  have du (j) (hj : j ∈ U.erase p) : d j = r j := by
    obtain ⟨a,b⟩ := mem_erase.mp hj
    simp [d,a,b]
  have df (j) (hj : j ∈ T \ U) : d j = f j := by
    have a := (mem_sdiff.mp hj).2
    have b : j ≠ p := fun e => a (e.symm ▸ hp)
    simp [d,a,b]
  have low (j) (hj : j ∈ U) : d j ∉ H := by
    by_cases he : j = p
    · simpa [he,dp] using hh
    have u := mem_erase.mpr ⟨he,hj⟩
    rw [du j u]
    exact (mem_sdiff.mp (good j u).1).2
  have high (j) (hj : j ∈ T \ U) : d j ∈ H := (df j hj).symm ▸ (ok j hj).1
  have di : Set.InjOn d ↑T := by
    intro x hx y hy eq
    by_cases a : x ∈ U
    · by_cases b : y ∈ U
      · by_cases l : x = p
        · by_cases t : y = p
          · exact l.trans t.symm
          have t' := mem_erase.mpr ⟨t,b⟩
          rw [l,dp,du y t'] at eq
          exact ((good y t').2.1 eq.symm).elim
        have l' := mem_erase.mpr ⟨l,a⟩
        rw [du x l'] at eq
        by_cases t : y = p
        · rw [t,dp] at eq
          exact ((good x l').2.1 eq).elim
        have t' := mem_erase.mpr ⟨t,b⟩
        rw [du y t'] at eq
        exact ir l' t' eq
      · exact (low x a (eq.symm ▸ high y (mem_sdiff.mpr ⟨hy,b⟩))).elim
    have a' := mem_sdiff.mpr ⟨show x ∈ T from hx,a⟩
    by_cases b : y ∈ U
    · exact (low y b (eq ▸ high x a')).elim
    have b' := mem_sdiff.mpr ⟨show y ∈ T from hy,b⟩
    rw [df x a',df y b'] at eq
    exact inj a' b' eq
  obtain ⟨G,gG⟩ := exists_equiv_extend_of_card_eq
    (t := (univ : Finset (Fin n))) (card_univ.symm) (subset_univ _) di
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i => (G i).val)
    ⟨fun _ _ q => G.injective (Subtype.ext q),fun i =>
      ⟨G.symm ⟨i,mem_univ _⟩,by simp⟩⟩
  have ge (i) (hi : i ∈ T) : e i = d i := gG i hi
  refine ⟨e,(ge p (us hp)).trans dp,?_,?_⟩
  · intro j hj ne
    rw [ge j hj]
    by_cases hu : j ∈ U
    · have q := mem_erase.mpr ⟨ne,hu⟩
      rw [du j q]
      exact (good _ q).2.2
    have q := mem_sdiff.mpr ⟨hj,hu⟩
    rw [df j q]
    exact (ok _ q).2 p hp
  · intro j hj hj'
    obtain ⟨l,hl,eq⟩ := hit _ hj'
    have lt := (mem_sdiff.mp hl).1
    have le : l = j := e.injective ((ge l lt).trans ((df l hl).trans eq))
    exact hj (le ▸ lt)

include lv in
lemma fewUp (hm : m = n*k+T.card+1) (lt : T.card < n) (ht : H.card < T.card)
    (b : Board A g k T) : Winning v g k := by
  classical
  obtain ⟨p,hp,pick⟩ := reserve H T (fun i j => v i (A j)) ht lt
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A p).card by rw [b.big p hp]; omega)
  let X := (A p).erase x
  have hxg : x ≠ g := fun e => b.missing p (e ▸ hx)
  have ng : g ∉ X := fun h => b.missing p (mem_of_mem_erase h)
  have hk : X.card = k := by unfold X; rw [card_erase_of_mem hx,b.big p hp]; omega
  by_cases pay : ∃ h ∉ H, a h ≤ v h (insert g X)
  · obtain ⟨h,hh,q⟩ := pay
    obtain ⟨e,eh,big,small⟩ := pick h hh
    refine give b p e ?_ ?_ (between lv b) ?_
    · intro j _
      rw [eh]
      refine .inr ⟨insert g X,?_,((ordinary lv b h j).2.2.1 hh).trans q⟩
      refine .inr ⟨x,mem_insert_of_mem hx,?_⟩
      change insert g ((A p).erase x) = _
      rw [erase_insert_of_ne (Ne.symm hxg)]
    · intro j hj
      refine .inl ⟨_,peel (b.missing p),?_⟩
      by_cases h' : j ∈ T
      · exact big j h' hj
      · exact ((ordinary lv b (e j) p).2.2.1 (small j h')).trans
          ((ordinary lv b (e j) j).2.1 h').ge
    · right
      intro j hj
      by_cases h' : j ∈ T
      · exact big j h' hj
      · exact ((ordinary lv b (e j) p).2.2.1 (small j h')).trans
          ((ordinary lv b (e j) j).2.1 h').ge
  · obtain ⟨S,sub,_,cs⟩ := exists_subsuperset_card_eq (subset_univ H) ht.le
      (show T.card ≤ (univ : Finset (Fin n)).card by simpa using lt.le)
    obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (univ \ S).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,cs]; omega)
    have hs := (mem_sdiff.mp hh).2
    refine smallSlot lv (T := S) (by rw [cs]; exact hm) h hs X ng hk
      (.inl (fun l => hs (sub l))) ?_
    intro j _
    exact or_iff_not_imp_left.mpr fun hj => le_of_not_ge (fun he => pay ⟨j,hj,he⟩)

include lv in
lemma solve (hm : m = n*k+t+1) (lt : t < n) : Winning v g k := by
  classical
  have sz : k ≤ ((univ : Bag m).erase g).card := by
    have hn : 1 ≤ n := by omega
    have hnk := Nat.mul_le_mul_right k hn
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨X,hx,hk⟩ := exists_subset_card_eq sz
  have ng : g ∉ X := fun h => (mem_erase.mp (hx h)).1 rfl
  by_cases z : t = 0
  · subst t
    exact smallSlot lv (T := ∅) (by simpa using hm) ⟨0,lt⟩ (notMem_empty _)
      X ng hk (.inr (.inl rfl)) (by simp)
  rcases lt_trichotomy t H.card with l|e|r
  · exact manyUp lv hm (by omega) l
  · obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (univ \ H).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega)
    have hs := (mem_sdiff.mp hh).2
    exact smallSlot lv (T := H) (by rw [← e]; exact hm) h hs X ng hk
      (.inl hs) (fun _ l => .inl l)
  · obtain ⟨S,_,cs⟩ := exists_subset_card_eq
      (show t ≤ (univ : Finset (Fin n)).card by simpa using lt.le)
    have size : m = n*k+S.card+1 := by omega
    obtain ⟨B,o,w,u,d⟩ := splitSizes g S size
    exact fewUp lv size (by omega) (by omega) (A := B) ⟨o,w,u,d⟩

end EfPivot

open EfVacant EfRestore in
theorem ef1_one_item_two_layers {n m k t : ℕ} (hm : m = n*k+t+1) (ht : t < n)
    (v : Fin n → Finset (Fin m) → ℝ) (g : Fin m) (a : Fin n → ℝ)
    (base : ∀ i (X : Finset (Fin m)), g ∉ X → X.card = k → v i X = a i)
    (side : ∀ i,
      (∀ X : Finset (Fin m), g ∉ X → X.card = k+1 → a i ≤ v i X) ∨
      (∀ X : Finset (Fin m), g ∉ X → X.card = k+1 → v i X ≤ a i)) :
    ∃ A : Fin n → Finset (Fin m), (∀ x, ∃! i, x ∈ A i) ∧ (∀ i j,
      v i (A j) ≤ v i (A i) ∨
        ∃ x ∈ A i ∪ A j, v i ((A j).erase x) ≤ v i ((A i).erase x)) ∧
      (∀ i, (A i \ {g}).card = k ∨ (A i \ {g}).card = k+1) ∧
      ∃ h, g ∈ A h ∧
        ((∀ j, j ≠ h → v h (A j) ≤ v h ((A h).erase g)) ∨
         (∀ j, j ≠ h → v j ((A h).erase g) ≤ v j (A j))) := by
  classical
  let H := Finset.univ.filter (fun i =>
    ∀ X : Finset (Fin m), g ∉ X → X.card = k+1 → a i ≤ v i X)
  refine EfPivot.solve (H := H) (v := v) (a := a) (g := g) ?_ hm ht
  exact ⟨base,fun _ hi => (Finset.mem_filter.mp hi).2,
    fun i hi => (side i).resolve_left (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))⟩
