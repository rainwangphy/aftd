import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# not_supertoken_odd_boundary_z_injective_on_C

Topic: graphs   Node: bc9ba3d891b7

Provenance: helper lemma. Counterexample to an intermediate step toward Conjecture 4.5 of arXiv:2611.06275.

The destination-injectivity helper without the requirement that g start at the double positive site is false. Two labels at that site can both survive the deletion.
-/

open SimpleGraph Finset Fin.CommRing

theorem not_supertoken_odd_boundary_z_injective_on_C : ¬ (∀ (m k l h : ℕ) (hm : 2 ≤ m) (hl : h < l)
    (boundary : l + 2 = 2*m + 1)
    (x y z : {g : Fin k → Fin (2*m+1) // ∀ v, (univ.filter fun i => g i = v).card ≤ 2})
    (A : Finset (Fin k)) (e f g : Fin k)
    (ea : e ∈ A) (fa : f ∈ A) (fe : f ≠ e)
    (e0 : x.val e = 0) (f0 : x.val f = -1)
    (pos : ∀ i ∈ A, y.val i = x.val i + (m : Fin (2*m+1)))
    (swapped : ∀ i, z.val i = y.val (Equiv.swap e f i))
    (acount : ∀ v, (A.filter fun i => x.val i = v).card =
      if v = (⟨h+1, by omega⟩ : Fin (2*m+1)) then 2 else 1),
    let C := A \ {f, g}
    ∀ i ∈ C, ∀ j ∈ C, z.val i = z.val j → i = j) := by
  intro claim
  let x : {x : Fin 9 → Fin 5 // ∀ v, (univ.filter fun i => x i=v).card ≤ 2} :=
    ⟨![0,4,1,2,2,3,0,3,4],by decide⟩
  let A : Finset (Fin 9) := univ.filter fun i => i.val<6
  let y : {x : Fin 9 → Fin 5 // ∀ v, (univ.filter fun i => x i=v).card ≤ 2} :=
    ⟨![2,1,3,4,4,0,3,1,2],by decide⟩
  let z : {x : Fin 9 → Fin 5 // ∀ v, (univ.filter fun i => x i=v).card ≤ 2} :=
    ⟨![1,2,3,4,4,0,3,1,2],by decide⟩
  have same : (3 : Fin 9)=4 := claim 2 9 3 1 (by decide) (by decide) (by decide)
    x y z A 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 3 (by decide) 4 (by decide) (by decide)
  exact (by decide : (3 : Fin 9) ≠ 4) same
