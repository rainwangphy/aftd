import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa

/-!
# not_has_index_one_oa_three_five_three

Topic: combinatorics   Node: 00ee7ec49126

Provenance: helper lemma. Standard radius-one packing bound for the fixed subarrays arising in OP-4505.

There is no index-one orthogonal array of strength three with five columns and three symbols.
-/

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxSize 4096

-- Each row and its ten single-position changes have disjoint images
-- from every other such family. That would require 297 distinct words.

theorem not_has_index_one_oa_three_five_three : ¬ has_index_one_oa 3 5 3 := by
  rintro ⟨_,_,A,h⟩
  let e : Fin 3 → Fin 5 := ![0,1,2]
  have he : Function.Injective e := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e]
  choose R hR hy using fun x => (h e he x).exists
  let tweak (x : Fin 3) (b : Fin 2) : Fin 3 := if b = 0 then x + 1 else x + 2
  have ne : ∀ x b, tweak x b ≠ x := by unfold tweak; decide +kernel
  have inj : ∀ x b c, tweak x b = tweak x c → b = c := by unfold tweak; decide +kernel
  let loc (o : Option (Fin 5 × Fin 2)) : Fin 5 := o.elim 0 Prod.fst
  let edit (r : Fin 5 → Fin 3) (o : Option (Fin 5 × Fin 2)) (i : Fin 5) :=
    o.elim (r i) (fun t => if i = t.1 then tweak (r i) t.2 else r i)
  have unchanged (r : Fin 5 → Fin 3) (o : Option (Fin 5 × Fin 2)) (i : Fin 5)
      (hi : i ≠ loc o) : edit r o i = r i := by
    rcases o with _ | ⟨j,b⟩
    · rfl
    · change i ≠ j at hi
      exact if_neg hi
  have edits (r : Fin 5 → Fin 3) : Function.Injective (edit r) := by
    rintro (_|⟨i,b⟩) (_|⟨j,c⟩) hw
    · rfl
    · have hx : tweak (r j) c = r j := by simpa [edit] using (congrFun hw j).symm
      exact (ne _ _ hx).elim
    · have hx : tweak (r i) b = r i := by simpa [edit] using congrFun hw i
      exact (ne _ _ hx).elim
    · by_cases hij : i = j
      · subst j
        have hx : tweak (r i) b = tweak (r i) c := by simpa [edit] using congrFun hw i
        rw [inj _ _ _ hx]
      · have hx : tweak (r i) b = r i := by simpa [edit,hij] using congrFun hw i
        exact (ne _ _ hx).elim
  have spare : ∀ i j : Fin 5, ∃ a b c : Fin 5,
      let p : Fin 3 → Fin 5 := ![a,b,c]
      (∀ l m, p l = p m → l = m) ∧ (∀ k, p k ≠ i ∧ p k ≠ j) := by decide +kernel
  let code (w : (Fin 3 → Fin 3) × Option (Fin 5 × Fin 2)) := edit (R w.1) w.2
  have hi : Function.Injective code := by
    rintro ⟨x,o⟩ ⟨y,q⟩ hw
    change edit (R x) o = edit (R y) q at hw
    obtain ⟨a,b,c,hp,away⟩ := spare (loc o) (loc q)
    let p : Fin 3 → Fin 5 := ![a,b,c]
    have hp' : Function.Injective p := fun _ _ eq => hp _ _ eq
    have agree (k) : R x (p k) = R y (p k) :=
      (unchanged (R x) o (p k) (away k).1).symm.trans
        ((congrFun hw (p k)).trans (unchanged (R y) q (p k) (away k).2))
    have hr : R x = R y :=
      (h p hp' (fun k => R y (p k))).unique ⟨hR x,agree⟩ ⟨hR y,fun _ => rfl⟩
    have hxy : x = y := funext fun k =>
      (hy x k).symm.trans ((congrFun hr (e k)).trans (hy y k))
    subst y
    exact Prod.ext rfl (edits (R x) hw)
  have bad := Fintype.card_le_of_injective code hi
  norm_num [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] at bad
