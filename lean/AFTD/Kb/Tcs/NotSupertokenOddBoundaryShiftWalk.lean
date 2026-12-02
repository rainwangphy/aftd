import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# not_supertoken_odd_boundary_shift_walk

Topic: graphs   Node: 435d89b5556e

Provenance: helper lemma. Counterexample to an intermediate step toward Conjecture 4.5 of arXiv:2611.06275.

The interval-shift helper without a prescribed starting site for the marked label f is false. On the five-cycle its forced shift places three labels at site four.
-/

open SimpleGraph Finset Fin.CommRing

theorem not_supertoken_odd_boundary_shift_walk : ¬ (∀ (m k l h : ℕ) (hm : 2 ≤ m) (hl : h < l)
    (boundary : l + 2 = 2*m + 1) (vac : k + 1 = (2*m+1)*2)
    (x : {g : Fin k → Fin (2*m+1) // ∀ v, (univ.filter fun i => g i = v).card ≤ 2})
    (A : Finset (Fin k)) (e f g : Fin k) (ea : e ∈ A) (fa : f ∈ A) (ga : g ∈ A)
    (ge : g ≠ e) (gf : g ≠ f)
    (gpos : x.val g = (⟨h+1, by omega⟩ : Fin (2*m+1)))
    (hole : (univ.filter fun i => x.val i = (⟨h, by omega⟩ : Fin (2*m+1))).card < 2)
    (acount : ∀ v, (A.filter fun i => x.val i = v).card =
      if v = (⟨h+1, by omega⟩ : Fin (2*m+1)) then 2 else 1)
    (bcount : ∀ v, ((univ \ A).filter fun i => x.val i = v).card =
      if v = (⟨h, by omega⟩ : Fin (2*m+1)) ∨ v = (⟨h+1, by omega⟩ : Fin (2*m+1)) then 0 else 1),
    ∃ w : {gg : Fin k → Fin (2*m+1) // ∀ v, (univ.filter fun i => gg i = v).card ≤ 2},
      (∀ i, w.val i = if i ∈ insert f (insert g ((univ \ A).filter (fun i => h < (x.val i + 1).val)))
          then x.val i - 1 else x.val i) ∧
      (∃ v, (univ.filter fun i => w.val i = v).card < 2) ∧
      ∃ p : (supertoken_graph (cycleGraph (2*m+1)) k 2).Walk x w,
        p.length = (insert f (insert g ((univ \ A).filter (fun i => h < (x.val i + 1).val)))).card) := by
  intro claim
  let x : {x : Fin 9 → Fin 5 // ∀ v, (univ.filter fun i => x i=v).card ≤ 2} :=
    ⟨![0,4,1,2,2,3,0,3,4],by decide⟩
  let A : Finset (Fin 9) := univ.filter fun i => i.val<6
  obtain ⟨w,hw,rest⟩ := claim 2 9 3 1 (by decide) (by decide) (by decide) (by decide)
    x A 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  let F : Finset (Fin 9) := insert 0 (insert 3 ((univ \ A).filter fun i => 1<(x.val i+1).val))
  let target (i : Fin 9) := if i∈F then x.val i-1 else x.val i
  have heq : w.val=target := funext hw
  have cap := w.property 4
  rw [heq] at cap
  have overloaded : (univ.filter fun i => target i=(4:Fin 5)).card=3 := by decide
  omega
