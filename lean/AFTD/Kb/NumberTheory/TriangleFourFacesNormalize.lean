import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet

/-!
# triangle_four_faces_normalize

Topic: elementary_number_theory   Node: ce32b92414d1

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 (three-point normalization)

Three nondegenerate square-lattice points touching all four sides can be reordered and reflected so one is the negative corner and the other two meet the positive sides.
-/

theorem triangle_four_faces_normalize
    (m : ℕ) (hm : 2 ≤ m) (a b c : ℤ × ℤ)
    (hxp : a.1=(m:ℤ) ∨ b.1=m ∨ c.1=m)
    (hxn : a.1=-(m:ℤ) ∨ b.1=-(m:ℤ) ∨ c.1=-(m:ℤ))
    (hyp : a.2=(m:ℤ) ∨ b.2=m ∨ c.2=m)
    (hyn : a.2=-(m:ℤ) ∨ b.2=-(m:ℤ) ∨ c.2=-(m:ℤ))
    (hab : davenport_det a b ≠ 0) (hbc : davenport_det b c ≠ 0)
    (hca : davenport_det c a ≠ 0) :
    let P : Fin 3 → ℤ × ℤ := ![a,b,c]
    ∃ (i j k : Fin 3) (sx sy : ℤ),
      i≠j ∧ i≠k ∧ j≠k ∧ (sx=1 ∨ sx= -1) ∧ (sy=1 ∨ sy= -1) ∧
      sx*(P i).1=-(m:ℤ) ∧ sy*(P i).2=-(m:ℤ) ∧
      sx*(P j).1=(m:ℤ) ∧ sy*(P k).2=(m:ℤ) := by
  let P : Fin 3 → ℤ × ℤ := ![a,b,c]
  change ∃ (i j k : Fin 3) (sx sy : ℤ),
      i≠j ∧ i≠k ∧ j≠k ∧ (sx=1 ∨ sx= -1) ∧ (sy=1 ∨ sy= -1) ∧
      sx*(P i).1=-(m:ℤ) ∧ sy*(P i).2=-(m:ℤ) ∧
      sx*(P j).1=(m:ℤ) ∧ sy*(P k).2=(m:ℤ)
  have hmz : (2:ℤ) ≤ m := by exact_mod_cast hm
  rcases hxp with hxp | hxp | hxp <;>
  rcases hxn with hxn | hxn | hxn <;>
  rcases hyp with hyp | hyp | hyp <;>
  rcases hyn with hyn | hyn | hyn
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exfalso
    apply hab
    dsimp [davenport_det]
    simp only [hxp,hxn,hyp,hyn]
    ring
  · refine ⟨0,1,2,-1,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · exfalso
    apply hab
    dsimp [davenport_det]
    simp only [hxp,hxn,hyp,hyn]
    ring
  · omega
  · refine ⟨1,0,2,1,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · refine ⟨0,1,2,-1,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · refine ⟨1,0,2,1,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · omega
  · omega
  · refine ⟨0,2,1,-1,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · exfalso
    apply hca
    dsimp [davenport_det]
    simp only [hxp,hxn,hyp,hyn]
    ring
  · refine ⟨0,2,1,-1,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · omega
  · refine ⟨2,0,1,1,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · exfalso
    apply hca
    dsimp [davenport_det]
    simp only [hxp,hxn,hyp,hyn]
    ring
  · refine ⟨2,0,1,1,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · omega
  · omega
  · exfalso
    apply hab
    dsimp [davenport_det]
    simp only [hxp,hxn,hyp,hyn]
    ring
  · refine ⟨0,1,2,1,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · exfalso
    apply hab
    dsimp [davenport_det]
    simp only [hxp,hxn,hyp,hyn]
    ring
  · omega
  · refine ⟨1,0,2,-1,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · refine ⟨0,1,2,1,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · refine ⟨1,0,2,-1,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨1,2,0,-1,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · refine ⟨2,1,0,1,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · refine ⟨1,2,0,-1,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · omega
  · exfalso
    apply hbc
    dsimp [davenport_det]
    simp only [hxp,hxn,hyp,hyn]
    ring
  · refine ⟨2,1,0,1,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · exfalso
    apply hbc
    dsimp [davenport_det]
    simp only [hxp,hxn,hyp,hyn]
    ring
  · omega
  · omega
  · refine ⟨0,2,1,1,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · exfalso
    apply hca
    dsimp [davenport_det]
    simp only [hxp,hxn,hyp,hyn]
    ring
  · refine ⟨0,2,1,1,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · omega
  · refine ⟨2,0,1,-1,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · exfalso
    apply hca
    dsimp [davenport_det]
    simp only [hxp,hxn,hyp,hyn]
    ring
  · refine ⟨2,0,1,-1,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · omega
  · omega
  · refine ⟨1,2,0,1,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · refine ⟨2,1,0,-1,1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · refine ⟨1,2,0,1,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · omega
  · exfalso
    apply hbc
    dsimp [davenport_det]
    simp only [hxp,hxn,hyp,hyn]
    ring
  · refine ⟨2,1,0,-1,-1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [P, Matrix.cons_val] <;> omega
  · exfalso
    apply hbc
    dsimp [davenport_det]
    simp only [hxp,hxn,hyp,hyn]
    ring
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
