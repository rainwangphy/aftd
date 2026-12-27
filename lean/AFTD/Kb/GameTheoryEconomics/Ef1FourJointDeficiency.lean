import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourCommonPair
import AFTD.Kb.GameTheoryEconomics.Ef1FourRepeatedFavorite

/-!
# ef1_four_joint_deficiency

Topic: fair_division   Node: d12386d6848a

Provenance: helper lemma. For the six-item case of OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Auxiliary lemma of the singleton eligibility argument. Experiments 82553, 82595, 82601, 82605 and 82618 concern the abstract split and miss implications.

The finite system EfJoint.Data of singleton orders and comparison constraints for four observers, two per mark, and four residuals is inconsistent. It requires the local miss and split rules as well as propagation through each observer’s order.
-/

namespace EfJoint
open EfRepeat
abbrev I := Fin 4
def Teams (i j k l : I) : Prop :=
  Four i j k l ∧ i.val < 2 ∧ 2 ≤ j.val ∧ k.val < 2 ∧ 2 ≤ l.val

structure Data where
  L : I → I → I → Prop
  U : I → I → I → Prop
  H : I → I → Prop
  Q : I → I → Prop
  F : I → I → I → Bool → Prop
  rev : ∀ i x y, x ≠ y → (L i x y ↔ ¬ L i y x)
  trans : ∀ i x y z, L i x y → L i y z → L i x z
  order : ∀ x y, x < y → L 0 x y
  noH : ∀ i x y r s, Four x y r s → ¬ H i x → ¬ U i x y → ¬ U i x r → ¬ U i x s → False
  up : ∀ i x y z, U i x y → L i y z → U i x z
  cheap : ∀ i x y, x ≠ y → U i x y → H i x → Q i x
  via : ∀ i x y w, x ≠ y → L i x y → F i x y w
  own : ∀ i x y, x ≠ y → Q i x → F i x y true
  other : ∀ i x y, x ≠ y → ¬ H i x → F i x y false
  miss : ∀ i j k l x y r s, Four i j k l → Four x y r s →
    U i x y → U j x r → U k x s → False
  split : ∀ i j k l x y r s, Teams i j k l → Four x y r s →
    F k x r true → F k y r false → F l x s false → F l y s true →
    (H i y ∨ H j x) ∧ (H i y → H j x → False) ∧
    (H i y → Q i x ∧ U i x y) ∧ (H j x → Q j y ∧ U j y x)

def Result (p : Data) (i j x y : I) : Prop :=
  (p.H i y ∨ p.H j x) ∧ (p.H i y → p.H j x → False) ∧
  (p.H i y → p.Q i x ∧ p.U i x y) ∧ (p.H j x → p.Q j y ∧ p.U j y x)

private lemma f0123 : Four 0 1 2 3 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f0132 : Four 0 1 3 2 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f0213 : Four 0 2 1 3 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f0231 : Four 0 2 3 1 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f0312 : Four 0 3 1 2 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f0321 : Four 0 3 2 1 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f1023 : Four 1 0 2 3 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f1032 : Four 1 0 3 2 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f1203 : Four 1 2 0 3 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f1230 : Four 1 2 3 0 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f1302 : Four 1 3 0 2 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f1320 : Four 1 3 2 0 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f2013 : Four 2 0 1 3 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f2031 : Four 2 0 3 1 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f2103 : Four 2 1 0 3 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f2130 : Four 2 1 3 0 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f2301 : Four 2 3 0 1 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f2310 : Four 2 3 1 0 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f3012 : Four 3 0 1 2 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f3021 : Four 3 0 2 1 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f3102 : Four 3 1 0 2 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f3120 : Four 3 1 2 0 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f3201 : Four 3 2 0 1 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma f3210 : Four 3 2 1 0 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
private lemma t02 : Teams 0 2 1 3 := ⟨f0213,by decide,by decide,by decide,by decide⟩
private lemma t03 : Teams 0 3 1 2 := ⟨f0312,by decide,by decide,by decide,by decide⟩
private lemma t12 : Teams 1 2 0 3 := ⟨f1203,by decide,by decide,by decide,by decide⟩
private lemma t13 : Teams 1 3 0 2 := ⟨f1302,by decide,by decide,by decide,by decide⟩

-- The following unit deductions use the comparison rules above. The input
-- comparisons and the intermediate implications all have ordinary Lean proofs.
-- Experiment 82618 gives the ordered list of inputs and deduction hints.
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

private lemma derive0 (p : Data) :
    ¬ p.H 2 1 → ¬ Result p 1 3 1 0 → ¬ Result p 1 3 1 2 → False := by
  intro u0 u1 u2
  have u3 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u4 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u3
  have u5 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u6 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u5
  have u7 : p.F 2 1 2 false := p.other 2 1 2 (by decide) u0
  have u8 : ¬ p.F 2 0 2 true := fun w => u1 (p.split 1 3 0 2 1 0 3 2 t13 f1032 u4 u6 u7 w)
  have u9 : ¬ p.L 2 0 2 := fun w => u8 (p.via 2 0 2 true (by decide) w)
  have u10 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u11 : p.F 0 2 3 false := p.via 0 2 3 false (by decide) u10
  have u12 : p.F 2 1 0 false := p.other 2 1 0 (by decide) u0
  have u13 : ¬ p.F 2 2 0 true := fun w => u2 (p.split 1 3 0 2 1 2 3 0 t13 f1230 u4 u11 u12 w)
  exact u13 (p.via 2 2 0 true (by decide) ((p.rev 2 2 0 (by decide)).mpr u9))

private lemma derive1 (p : Data) :
    p.Q 2 0 → ¬ Result p 1 3 1 0 → ¬ Result p 1 3 2 0 → False := by
  intro u0 u1 u2
  have u3 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u4 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u3
  have u5 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u6 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u5
  have u7 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u8 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u7
  have u9 : p.F 2 0 2 true := p.own 2 0 2 (by decide) u0
  have u10 : ¬ p.F 2 1 2 false := fun w => u1 (p.split 1 3 0 2 1 0 3 2 t13 f1032 u8 u6 w u9)
  have u11 : ¬ p.L 2 1 2 := fun w => u10 (p.via 2 1 2 false (by decide) w)
  have u12 : p.F 2 2 1 false := p.via 2 2 1 false (by decide) ((p.rev 2 2 1 (by decide)).mpr u11)
  have u13 : p.F 2 0 1 true := p.own 2 0 1 (by decide) u0
  exact u2 (p.split 1 3 0 2 2 0 3 1 t13 f2031 u4 u6 u12 u13)

private lemma derive2 (p : Data) :
    ¬ p.L 2 1 2 → ¬ Result p 1 3 1 2 → ¬ Result p 1 3 2 0 → False := by
  intro u0 u1 u2
  have u3 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u4 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u3
  have u5 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u6 : p.F 0 2 3 false := p.via 0 2 3 false (by decide) u5
  have u7 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u5
  have u8 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u9 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u8
  have u10 : p.F 2 2 1 false := p.via 2 2 1 false (by decide) ((p.rev 2 2 1 (by decide)).mpr u0)
  have u11 : ¬ p.F 2 0 1 true := fun w => u2 (p.split 1 3 0 2 2 0 3 1 t13 f2031 u7 u9 u10 w)
  have u12 : ¬ p.L 2 0 1 := fun w => u11 (p.via 2 0 1 true (by decide) w)
  have u13 : p.F 2 1 0 false := p.via 2 1 0 false (by decide) ((p.rev 2 1 0 (by decide)).mpr u12)
  have u14 : ¬ p.F 2 2 0 true := fun w => u1 (p.split 1 3 0 2 1 2 3 0 t13 f1230 u4 u6 u13 w)
  have u15 : p.L 2 0 2 := Classical.byContradiction (fun w => u14 (p.via 2 2 0 true (by decide) ((p.rev 2 2 0 (by decide)).mpr w)))
  exact u12 (p.trans 2 0 2 1 u15 ((p.rev 2 2 1 (by decide)).mpr u0))

private lemma derive3 (p : Data) :
    ¬ p.U 3 1 2 → ¬ p.L 3 2 3 → ¬ p.H 3 1 → p.L 3 0 2 → False := by
  intro u0 u1 u2 u3
  have u4 : ¬ p.U 3 1 0 := fun w => u0 (p.up 3 1 0 2 w u3)
  have u5 : ¬ p.U 3 1 3 := fun w => u0 (p.up 3 1 3 2 w ((p.rev 3 3 2 (by decide)).mpr u1))
  exact p.noH 3 1 0 2 3 f1023 u2 u4 u0 u5

private lemma derive4 (p : Data) :
    Result p 0 2 1 3 → ¬ p.U 0 1 3 → ¬ p.H 2 1 → False := by
  intro u0 u1 u2
  have u3 : p.H 0 3 := Classical.byContradiction (fun w => u0.1.elim w u2)
  exact u1 ((u0.2.2.1 u3).2)

private lemma derive5 (p : Data) :
    ¬ p.L 3 2 3 → p.F 3 1 2 false → p.F 2 0 2 true → p.F 2 1 2 false → ¬ p.H 2 1 → p.L 3 0 2 → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u7 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u6
  have u8 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u9 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u8
  have u10 : p.F 3 0 2 true := p.via 3 0 2 true (by decide) u5
  have u11 : Result p 1 2 1 0 := p.split 1 2 0 3 1 0 3 2 t12 f1032 u7 u9 u1 u10
  have u12 : p.H 1 0 := Classical.byContradiction (fun w => u11.1.elim w u4)
  have u13 : p.Q 1 1 := (u11.2.2.1 u12).1
  have u14 : p.F 1 1 3 true := p.own 1 1 3 (by decide) u13
  have u15 : p.F 1 1 0 true := p.own 1 1 0 (by decide) u13
  have u16 : p.F 3 3 2 true := p.via 3 3 2 true (by decide) ((p.rev 3 3 2 (by decide)).mpr u0)
  have u17 : p.U 1 1 0 := (u11.2.2.1 u12).2
  have u18 : Result p 1 3 1 0 := p.split 1 3 0 2 1 0 3 2 t13 f1032 u7 u9 u3 u2
  have u19 : ¬ p.H 3 1 := fun w => u18.2.1 u12 w
  have u20 : p.U 3 1 2 := Classical.byContradiction (fun w => derive3 p w u0 u19 u5)
  have u21 : ¬ p.U 0 1 3 := fun w => p.miss 1 3 0 2 1 0 2 3 f1302 f1023 u17 u20 w
  have u22 : ¬ Result p 0 2 1 3 := fun w => derive4 p w u21 u4
  have u23 : ¬ p.F 1 3 0 false := fun w => u22 (p.split 0 2 1 3 1 3 0 2 t02 f1302 u15 w u1 u16)
  have u24 : p.L 1 0 3 := Classical.byContradiction (fun w => u23 (p.via 1 3 0 false (by decide) ((p.rev 1 3 0 (by decide)).mpr w)))
  have u25 : p.F 1 0 3 false := p.via 1 0 3 false (by decide) u24
  have u26 : Result p 0 3 1 0 := p.split 0 3 1 2 1 0 3 2 t03 f1032 u14 u25 u3 u2
  have u27 : p.H 0 0 := Classical.byContradiction (fun w => u26.1.elim w u19)
  have u28 : ¬ p.U 0 1 0 := fun w => u21 (p.up 0 1 0 3 w u8)
  exact u28 ((u26.2.2.1 u27).2)

private lemma derive6 (p : Data) :
    p.U 3 1 2 → ¬ p.H 2 1 → p.L 2 0 2 → p.U 1 1 0 → p.L 3 2 3 → False := by
  intro u0 u1 u2 u3 u4
  have u5 : p.U 3 1 3 := p.up 3 1 2 3 u0 u4
  have u6 : ¬ p.U 2 1 2 := fun w => p.miss 1 2 3 0 1 0 2 3 f1230 f1023 u3 w u5
  have u7 : ¬ p.U 2 1 0 := fun w => u6 (p.up 2 1 0 2 w u2)
  have u8 : ¬ p.U 2 1 3 := fun w => p.miss 1 3 2 0 1 0 2 3 f1320 f1023 u3 u0 w
  exact p.noH 2 1 0 2 3 f1023 u1 u7 u6 u8

private lemma derive7 (p : Data) :
    Result p 0 2 1 2 → ¬ p.U 0 1 2 → ¬ p.H 2 1 → False := by
  intro u0 u1 u2
  have u3 : p.H 0 2 := Classical.byContradiction (fun w => u0.1.elim w u2)
  exact u1 ((u0.2.2.1 u3).2)

private lemma derive8 (p : Data) :
    p.F 3 1 2 false → p.L 3 0 2 → p.L 2 0 2 → p.F 2 1 2 false → ¬ p.Q 2 0 → False := by
  intro u0 u1 u2 u3 u4
  have u5 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u6 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u5
  have u7 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u8 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u7
  have u9 : p.F 3 0 2 true := p.via 3 0 2 true (by decide) u1
  have u10 : Result p 1 2 1 0 := p.split 1 2 0 3 1 0 3 2 t12 f1032 u6 u8 u0 u9
  have u11 : ¬ p.H 2 1 := fun w => u4 ((u10.2.2.2 w).1)
  have u12 : p.H 1 0 := Classical.byContradiction (fun w => u10.1.elim w u11)
  have u13 : p.Q 1 1 := (u10.2.2.1 u12).1
  have u14 : p.F 1 1 2 true := p.own 1 1 2 (by decide) u13
  have u15 : p.F 1 1 0 true := p.own 1 1 0 (by decide) u13
  have u16 : p.F 2 0 2 true := p.via 2 0 2 true (by decide) u2
  have u17 : Result p 1 3 1 0 := p.split 1 3 0 2 1 0 3 2 t13 f1032 u6 u8 u3 u16
  have u18 : ¬ p.H 3 1 := fun w => u17.2.1 u12 w
  have u19 : p.F 3 1 3 false := p.other 3 1 3 (by decide) u18
  have u20 : p.L 3 2 3 := Classical.byContradiction (fun w => derive5 p w u0 u16 u3 u11 u1)
  have u21 : p.F 3 2 3 true := p.via 3 2 3 true (by decide) u20
  have u22 : p.U 1 1 0 := (u10.2.2.1 u12).2
  have u23 : ¬ p.U 3 1 2 := fun w => derive6 p w u11 u2 u22 u20
  have u24 : ¬ p.U 3 1 0 := fun w => u23 (p.up 3 1 0 2 w u1)
  have u25 : p.U 3 1 3 := Classical.byContradiction (fun w => p.noH 3 1 0 2 3 f1023 u18 u24 u23 w)
  have u26 : ¬ p.U 0 1 2 := fun w => p.miss 1 0 3 2 1 0 2 3 f1032 f1023 u22 w u25
  have u27 : ¬ Result p 0 2 1 2 := fun w => derive7 p w u26 u11
  have u28 : ¬ p.F 1 2 0 false := fun w => u27 (p.split 0 2 1 3 1 2 0 3 t02 f1203 u15 w u19 u21)
  have u29 : p.L 1 0 2 := Classical.byContradiction (fun w => u28 (p.via 1 2 0 false (by decide) ((p.rev 1 2 0 (by decide)).mpr w)))
  have u30 : p.F 1 0 2 false := p.via 1 0 2 false (by decide) u29
  have u31 : p.L 3 0 3 := p.trans 3 0 2 3 u1 u20
  have u32 : p.F 3 0 3 true := p.via 3 0 3 true (by decide) u31
  have u33 : Result p 0 2 1 0 := p.split 0 2 1 3 1 0 2 3 t02 f1023 u14 u30 u19 u32
  have u34 : p.H 0 0 := Classical.byContradiction (fun w => u33.1.elim w u11)
  have u35 : p.L 0 0 2 := p.order 0 2 (by decide)
  have u36 : ¬ p.U 0 1 0 := fun w => u26 (p.up 0 1 0 2 w u35)
  exact u36 ((u33.2.2.1 u34).2)

private lemma derive9 (p : Data) :
    p.L 3 0 2 → ¬ Result p 1 2 2 0 → p.L 2 0 2 → p.F 2 1 2 false → ¬ p.Q 2 0 → False := by
  intro u0 u1 u2 u3 u4
  have u5 : ¬ p.F 3 1 2 false := fun w => derive8 p w u0 u2 u3 u4
  have u6 : ¬ p.L 3 1 2 := fun w => u5 (p.via 3 1 2 false (by decide) w)
  have u7 : p.L 3 0 1 := p.trans 3 0 2 1 u0 ((p.rev 3 2 1 (by decide)).mpr u6)
  have u8 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u9 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u8
  have u10 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u11 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u10
  have u12 : p.F 3 2 1 false := p.via 3 2 1 false (by decide) ((p.rev 3 2 1 (by decide)).mpr u6)
  have u13 : ¬ p.F 3 0 1 true := fun w => u1 (p.split 1 2 0 3 2 0 3 1 t12 f2031 u9 u11 u12 w)
  exact u13 (p.via 3 0 1 true (by decide) u7)

private lemma derive10 (p : Data) :
    ¬ p.F 3 1 2 false → ¬ Result p 1 2 2 0 → Result p 1 3 1 0 → False := by
  intro u0 u1 u2
  have u3 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u4 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u3
  have u5 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u6 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u5
  have u7 : ¬ p.L 3 1 2 := fun w => u0 (p.via 3 1 2 false (by decide) w)
  have u8 : p.F 3 2 1 false := p.via 3 2 1 false (by decide) ((p.rev 3 2 1 (by decide)).mpr u7)
  have u9 : p.H 3 1 := Classical.byContradiction (fun w => u0 (p.other 3 1 2 (by decide) w))
  have u10 : p.Q 3 0 := (u2.2.2.2 u9).1
  have u11 : p.F 3 0 1 true := p.own 3 0 1 (by decide) u10
  exact u1 (p.split 1 2 0 3 2 0 3 1 t12 f2031 u4 u6 u8 u11)

private lemma derive11 (p : Data) :
    p.H 3 1 → ¬ p.Q 2 0 → p.F 3 1 2 false → Result p 1 3 1 0 → False := by
  intro u0 u1 u2 u3
  have u4 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u5 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u4
  have u6 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u7 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u6
  have u8 : p.Q 3 0 := (u3.2.2.2 u0).1
  have u9 : p.F 3 0 2 true := p.own 3 0 2 (by decide) u8
  have u10 : Result p 1 2 1 0 := p.split 1 2 0 3 1 0 3 2 t12 f1032 u5 u7 u2 u9
  have u11 : ¬ p.H 1 0 := fun w => u3.2.1 w u0
  have u12 : ¬ p.H 2 1 := fun w => u1 ((u10.2.2.2 w).1)
  exact u10.1.elim u11 u12

private lemma derive12 (p : Data) :
    Result p 1 2 2 1 → ¬ p.H 2 1 → p.F 3 1 0 false → p.F 1 1 2 true → p.U 1 1 2 → Result p 1 3 0 1 → p.U 1 1 0 → p.H 2 2 → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : ¬ p.H 1 1 := fun w => u0.2.1 w u7
  have u9 : p.H 3 0 := Classical.byContradiction (fun w => u5.1.elim u8 w)
  have u10 : p.U 3 1 0 := (u5.2.2.2 u9).2
  have u11 : p.U 2 1 2 := (u0.2.2.2 u7).2
  have u12 : ¬ p.U 1 1 3 := fun w => p.miss 3 2 1 0 1 0 2 3 f3210 f1023 u10 u11 w
  have u13 : ¬ p.L 1 2 3 := fun w => u12 (p.up 1 1 2 3 u4 w)
  have u14 : p.F 1 3 2 false := p.via 1 3 2 false (by decide) ((p.rev 1 3 2 (by decide)).mpr u13)
  have u15 : ¬ p.U 3 1 3 := fun w => p.miss 1 2 3 0 1 0 2 3 f1230 f1023 u6 u11 w
  have u16 : ¬ p.L 3 0 3 := fun w => u15 (p.up 3 1 0 3 u10 w)
  have u17 : p.F 3 3 0 true := p.via 3 3 0 true (by decide) ((p.rev 3 3 0 (by decide)).mpr u16)
  have u18 : Result p 0 2 1 3 := p.split 0 2 1 3 1 3 2 0 t02 f1320 u3 u14 u2 u17
  have u19 : ¬ p.U 0 1 3 := fun w => p.miss 1 2 0 3 1 0 2 3 f1203 f1023 u6 u11 w
  have u20 : ¬ p.H 0 3 := fun w => u19 ((u18.2.2.1 w).2)
  exact u18.1.elim u20 u1

private lemma derive13 (p : Data) :
    ¬ p.F 2 0 1 true → p.F 2 1 2 false → p.F 2 1 2 true → ¬ Result p 1 3 2 1 → ¬ Result p 1 3 1 2 → False := by
  intro u0 u1 u2 u3 u4
  have u5 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u6 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u5
  have u7 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u8 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u7
  have u9 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u10 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u9
  have u11 : ¬ p.L 2 0 1 := fun w => u0 (p.via 2 0 1 true (by decide) w)
  have u12 : p.F 2 1 0 true := p.via 2 1 0 true (by decide) ((p.rev 2 1 0 (by decide)).mpr u11)
  have u13 : ¬ p.F 2 2 0 false := fun w => u3 (p.split 1 3 0 2 2 1 3 0 t13 f2130 u6 u10 w u12)
  have u14 : p.H 2 2 := Classical.byContradiction (fun w => u13 (p.other 2 2 0 (by decide) w))
  have u15 : ¬ p.Q 2 0 := fun w => u0 (p.own 2 0 1 (by decide) w)
  have u16 : ¬ Result p 1 2 2 0 := fun w => u15 ((w.2.2.2 u14).1)
  have u17 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u9
  have u18 : p.F 0 2 3 false := p.via 0 2 3 false (by decide) u5
  have u19 : p.F 2 1 0 false := p.via 2 1 0 false (by decide) ((p.rev 2 1 0 (by decide)).mpr u11)
  have u20 : ¬ p.F 2 2 0 true := fun w => u4 (p.split 1 3 0 2 1 2 3 0 t13 f1230 u17 u18 u19 w)
  have u21 : p.L 2 0 2 := Classical.byContradiction (fun w => u20 (p.via 2 2 0 true (by decide) ((p.rev 2 2 0 (by decide)).mpr w)))
  have u22 : ¬ p.L 3 0 2 := fun w => derive9 p w u16 u21 u1 u15
  have u23 : p.F 3 2 0 false := p.via 3 2 0 false (by decide) ((p.rev 3 2 0 (by decide)).mpr u22)
  have u24 : p.F 2 0 2 true := p.via 2 0 2 true (by decide) u21
  have u25 : Result p 1 3 1 0 := p.split 1 3 0 2 1 0 3 2 t13 f1032 u17 u8 u1 u24
  have u26 : p.F 3 1 2 false := Classical.byContradiction (fun w => derive10 p w u16 u25)
  have u27 : ¬ p.H 3 1 := fun w => derive11 p w u15 u26 u25
  have u28 : p.F 3 1 0 false := p.other 3 1 0 (by decide) u27
  have u29 : p.F 3 2 0 true := p.via 3 2 0 true (by decide) ((p.rev 3 2 0 (by decide)).mpr u22)
  have u30 : Result p 1 2 1 2 := p.split 1 2 0 3 1 2 3 0 t12 f1230 u17 u18 u28 u29
  have u31 : ¬ p.Q 2 2 := fun w => u20 (p.own 2 2 0 (by decide) w)
  have u32 : ¬ p.U 2 2 1 := fun w => u31 (p.cheap 2 2 1 (by decide) w u14)
  have u33 : ¬ p.H 2 1 := fun w => u32 ((u30.2.2.2 w).2)
  have u34 : p.H 1 0 := Classical.byContradiction (fun w => u25.1.elim w u27)
  have u35 : p.Q 1 1 := (u25.2.2.1 u34).1
  have u36 : p.F 1 1 2 true := p.own 1 1 2 (by decide) u35
  have u37 : p.H 1 2 := Classical.byContradiction (fun w => u30.1.elim w u33)
  have u38 : p.U 1 1 2 := (u30.2.2.1 u37).2
  have u39 : p.F 0 0 3 true := p.via 0 0 3 true (by decide) u7
  have u40 : p.F 2 0 2 false := p.via 2 0 2 false (by decide) u21
  have u41 : Result p 1 3 0 1 := p.split 1 3 0 2 0 1 3 2 t13 f0132 u39 u10 u40 u2
  have u42 : p.U 1 1 0 := (u25.2.2.1 u34).2
  have u43 : ¬ Result p 1 2 2 1 := fun w => derive12 p w u33 u28 u36 u38 u41 u42 u14
  have u44 : ¬ p.F 3 1 0 true := fun w => u43 (p.split 1 2 0 3 2 1 3 0 t12 f2130 u6 u10 u23 w)
  have u45 : p.L 3 0 1 := Classical.byContradiction (fun w => u44 (p.via 3 1 0 true (by decide) ((p.rev 3 1 0 (by decide)).mpr w)))
  have u46 : ¬ p.L 3 1 2 := fun w => u22 (p.trans 3 0 1 2 u45 w)
  have u47 : p.F 3 2 1 false := p.via 3 2 1 false (by decide) ((p.rev 3 2 1 (by decide)).mpr u46)
  have u48 : p.F 3 0 1 true := p.via 3 0 1 true (by decide) u45
  exact u16 (p.split 1 2 0 3 2 0 3 1 t12 f2031 u6 u8 u47 u48)

private lemma derive14 (p : Data) :
    ¬ p.L 3 0 2 → ¬ Result p 1 2 2 1 → ¬ Result p 1 2 2 0 → False := by
  intro u0 u1 u2
  have u3 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u4 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u3
  have u5 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u6 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u5
  have u7 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u8 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u7
  have u9 : p.F 3 2 0 false := p.via 3 2 0 false (by decide) ((p.rev 3 2 0 (by decide)).mpr u0)
  have u10 : ¬ p.F 3 1 0 true := fun w => u1 (p.split 1 2 0 3 2 1 3 0 t12 f2130 u4 u8 u9 w)
  have u11 : p.L 3 0 1 := Classical.byContradiction (fun w => u10 (p.via 3 1 0 true (by decide) ((p.rev 3 1 0 (by decide)).mpr w)))
  have u12 : ¬ p.L 3 1 2 := fun w => u0 (p.trans 3 0 1 2 u11 w)
  have u13 : p.F 3 2 1 false := p.via 3 2 1 false (by decide) ((p.rev 3 2 1 (by decide)).mpr u12)
  have u14 : p.F 3 0 1 true := p.via 3 0 1 true (by decide) u11
  exact u2 (p.split 1 2 0 3 2 0 3 1 t12 f2031 u4 u6 u13 u14)

private lemma derive15 (p : Data) :
    p.L 3 0 2 → ¬ p.H 2 1 → p.F 1 1 2 true → p.F 1 1 0 true → p.U 1 1 0 → ¬ p.H 3 1 → p.L 2 0 2 → p.F 2 1 2 false → p.F 3 1 2 false → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7 u8
  have u9 : p.F 3 1 3 false := p.other 3 1 3 (by decide) u5
  have u10 : p.F 2 0 2 true := p.via 2 0 2 true (by decide) u6
  have u11 : p.L 3 2 3 := Classical.byContradiction (fun w => derive5 p w u8 u10 u7 u1 u0)
  have u12 : p.F 3 2 3 true := p.via 3 2 3 true (by decide) u11
  have u13 : ¬ p.U 3 1 2 := fun w => derive6 p w u1 u6 u4 u11
  have u14 : ¬ p.U 3 1 0 := fun w => u13 (p.up 3 1 0 2 w u0)
  have u15 : p.U 3 1 3 := Classical.byContradiction (fun w => p.noH 3 1 0 2 3 f1023 u5 u14 u13 w)
  have u16 : ¬ p.U 0 1 2 := fun w => p.miss 1 0 3 2 1 0 2 3 f1032 f1023 u4 w u15
  have u17 : ¬ Result p 0 2 1 2 := fun w => derive7 p w u16 u1
  have u18 : ¬ p.F 1 2 0 false := fun w => u17 (p.split 0 2 1 3 1 2 0 3 t02 f1203 u3 w u9 u12)
  have u19 : p.L 1 0 2 := Classical.byContradiction (fun w => u18 (p.via 1 2 0 false (by decide) ((p.rev 1 2 0 (by decide)).mpr w)))
  have u20 : p.F 1 0 2 false := p.via 1 0 2 false (by decide) u19
  have u21 : p.L 3 0 3 := p.trans 3 0 2 3 u0 u11
  have u22 : p.F 3 0 3 true := p.via 3 0 3 true (by decide) u21
  have u23 : Result p 0 2 1 0 := p.split 0 2 1 3 1 0 2 3 t02 f1023 u2 u20 u9 u22
  have u24 : p.H 0 0 := Classical.byContradiction (fun w => u23.1.elim w u1)
  have u25 : p.L 0 0 2 := p.order 0 2 (by decide)
  have u26 : ¬ p.U 0 1 0 := fun w => u16 (p.up 0 1 0 2 w u25)
  exact u26 ((u23.2.2.1 u24).2)

private lemma derive16 (p : Data) :
    ¬ p.H 2 1 → ¬ p.H 3 1 → p.H 2 2 → ¬ Result p 1 3 1 2 → p.F 3 1 2 false → p.F 2 1 2 true → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : Result p 1 3 1 0 := Classical.byContradiction (fun w => derive0 p u0 w u3)
  have u7 : p.H 1 0 := Classical.byContradiction (fun w => u6.1.elim w u1)
  have u8 : p.Q 1 1 := (u6.2.2.1 u7).1
  have u9 : p.F 1 1 2 true := p.own 1 1 2 (by decide) u8
  have u10 : p.F 1 1 0 true := p.own 1 1 0 (by decide) u8
  have u11 : p.U 1 1 0 := (u6.2.2.1 u7).2
  have u12 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u13 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u12
  have u14 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u15 : p.F 0 2 3 false := p.via 0 2 3 false (by decide) u14
  have u16 : p.F 2 1 0 false := p.other 2 1 0 (by decide) u0
  have u17 : ¬ p.F 2 2 0 true := fun w => u3 (p.split 1 3 0 2 1 2 3 0 t13 f1230 u13 u15 u16 w)
  have u18 : p.L 2 0 2 := Classical.byContradiction (fun w => u17 (p.via 2 2 0 true (by decide) ((p.rev 2 2 0 (by decide)).mpr w)))
  have u19 : p.F 2 1 2 false := p.other 2 1 2 (by decide) u0
  have u20 : ¬ p.L 3 0 2 := fun w => derive15 p w u0 u9 u10 u11 u1 u18 u19 u4
  have u21 : ¬ Result p 1 2 2 0 := fun w => w.2.1 u7 u2
  have u22 : Result p 1 2 2 1 := Classical.byContradiction (fun w => derive14 p u20 w u21)
  have u23 : p.F 3 1 0 false := p.other 3 1 0 (by decide) u1
  have u24 : p.F 3 2 0 true := p.via 3 2 0 true (by decide) ((p.rev 3 2 0 (by decide)).mpr u20)
  have u25 : Result p 1 2 1 2 := p.split 1 2 0 3 1 2 3 0 t12 f1230 u13 u15 u23 u24
  have u26 : p.H 1 2 := Classical.byContradiction (fun w => u25.1.elim w u0)
  have u27 : p.U 1 1 2 := (u25.2.2.1 u26).2
  have u28 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u29 : p.F 0 0 3 true := p.via 0 0 3 true (by decide) u28
  have u30 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u12
  have u31 : p.F 2 0 2 false := p.via 2 0 2 false (by decide) u18
  have u32 : Result p 1 3 0 1 := p.split 1 3 0 2 0 1 3 2 t13 f0132 u29 u30 u31 u5
  exact derive12 p u22 u0 u23 u9 u27 u32 u11 u2

private lemma derive17 (p : Data) :
    p.F 3 2 0 true → p.H 2 1 → ¬ p.H 3 1 → p.L 2 1 2 → ¬ Result p 1 3 1 2 → False := by
  intro u0 u1 u2 u3 u4
  have u5 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u6 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u5
  have u7 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u8 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u7
  have u9 : p.F 2 1 2 false := p.via 2 1 2 false (by decide) u3
  have u10 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u11 : p.F 0 2 3 false := p.via 0 2 3 false (by decide) u10
  have u12 : p.F 3 1 0 false := p.other 3 1 0 (by decide) u2
  have u13 : Result p 1 2 1 2 := p.split 1 2 0 3 1 2 3 0 t12 f1230 u6 u11 u12 u0
  have u14 : p.Q 2 2 := (u13.2.2.2 u1).1
  have u15 : p.F 2 2 0 true := p.own 2 2 0 (by decide) u14
  have u16 : ¬ p.F 2 1 0 false := fun w => u4 (p.split 1 3 0 2 1 2 3 0 t13 f1230 u6 u11 w u15)
  have u17 : p.L 2 0 1 := Classical.byContradiction (fun w => u16 (p.via 2 1 0 false (by decide) ((p.rev 2 1 0 (by decide)).mpr w)))
  have u18 : p.L 2 0 2 := p.trans 2 0 1 2 u17 u3
  have u19 : p.F 2 0 2 true := p.via 2 0 2 true (by decide) u18
  have u20 : Result p 1 3 1 0 := p.split 1 3 0 2 1 0 3 2 t13 f1032 u6 u8 u9 u19
  have u21 : p.H 1 0 := Classical.byContradiction (fun w => u20.1.elim w u2)
  have u22 : p.Q 1 1 := (u20.2.2.1 u21).1
  have u23 : p.F 1 1 3 true := p.own 1 1 3 (by decide) u22
  have u24 : ¬ p.H 1 2 := fun w => u13.2.1 w u1
  have u25 : p.F 1 2 3 false := p.other 1 2 3 (by decide) u24
  have u26 : Result p 0 2 1 2 := p.split 0 2 1 3 1 2 3 0 t02 f1230 u23 u25 u12 u0
  have u27 : ¬ p.H 0 2 := fun w => u26.2.1 w u1
  have u28 : p.L 0 0 1 := p.order 0 1 (by decide)
  have u29 : p.F 0 0 3 true := p.via 0 0 3 true (by decide) u7
  have u30 : p.F 2 0 1 false := p.via 2 0 1 false (by decide) u17
  have u31 : p.F 2 2 1 true := p.own 2 2 1 (by decide) u14
  have u32 : Result p 1 3 0 2 := p.split 1 3 0 2 0 2 3 1 t13 f0231 u29 u11 u30 u31
  have u33 : p.H 3 0 := Classical.byContradiction (fun w => u32.1.elim u24 w)
  have u34 : p.U 3 2 0 := (u32.2.2.2 u33).2
  have u35 : p.U 2 2 1 := (u13.2.2.2 u1).2
  have u36 : ¬ p.U 0 2 3 := fun w => p.miss 3 2 0 1 2 0 1 3 f3201 f2013 u34 u35 w
  have u37 : ¬ p.U 0 2 1 := fun w => u36 (p.up 0 2 1 3 w u5)
  have u38 : ¬ p.U 0 2 0 := fun w => u37 (p.up 0 2 0 1 w u28)
  exact p.noH 0 2 0 1 3 f2013 u27 u38 u37 u36

private lemma derive18 (p : Data) :
    ¬ p.H 3 1 → p.H 2 2 → ¬ Result p 1 3 2 0 → ¬ Result p 1 3 1 2 → False := by
  intro u0 u1 u2 u3
  have u4 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u5 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u4
  have u6 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u7 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u6
  have u8 : p.F 3 1 2 false := p.other 3 1 2 (by decide) u0
  have u9 : p.L 2 1 2 := Classical.byContradiction (fun w => derive2 p w u3 u2)
  have u10 : p.F 2 1 2 true := p.via 2 1 2 true (by decide) u9
  have u11 : p.H 2 1 := Classical.byContradiction (fun w => derive16 p w u0 u1 u3 u8 u10)
  have u12 : ¬ p.F 3 2 0 true := fun w => derive17 p w u11 u0 u9 u3
  have u13 : p.L 3 0 2 := Classical.byContradiction (fun w => u12 (p.via 3 2 0 true (by decide) ((p.rev 3 2 0 (by decide)).mpr w)))
  have u14 : p.F 3 0 2 true := p.via 3 0 2 true (by decide) u13
  have u15 : Result p 1 2 1 0 := p.split 1 2 0 3 1 0 3 2 t12 f1032 u5 u7 u8 u14
  have u16 : p.Q 2 0 := (u15.2.2.2 u11).1
  have u17 : Result p 1 3 1 0 := Classical.byContradiction (fun w => derive1 p u16 w u2)
  have u18 : ¬ p.H 1 0 := fun w => u15.2.1 w u11
  exact u17.1.elim u18 u0

private lemma derive19 (p : Data) :
    p.F 3 3 2 false → p.H 0 0 → ¬ p.H 1 0 → p.F 3 0 2 true → p.F 1 3 1 true → False := by
  intro u0 u1 u2 u3 u4
  have u5 : p.F 1 0 1 false := p.other 1 0 1 (by decide) u2
  have u6 : Result p 0 2 3 0 := p.split 0 2 1 3 3 0 1 2 t02 f3012 u4 u5 u0 u3
  have u7 : p.Q 0 3 := (u6.2.2.1 u1).1
  have u8 : p.L 0 0 1 := p.order 0 1 (by decide)
  have u9 : p.F 0 0 1 false := p.via 0 0 1 false (by decide) u8
  have u10 : ¬ p.H 2 3 := fun w => u6.2.1 u1 w
  have u11 : ¬ Result p 1 2 3 0 := fun w => w.1.elim u2 u10
  have u12 : ¬ p.F 0 3 1 true := fun w => u11 (p.split 1 2 0 3 3 0 1 2 t12 f3012 w u9 u0 u3)
  exact u12 (p.own 0 3 1 (by decide) u7)

private lemma derive20 (p : Data) :
    p.F 3 1 2 false → Result p 1 3 1 0 → p.H 2 2 → p.H 3 1 → p.H 2 1 → p.L 2 1 2 → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : ¬ p.H 1 0 := fun w => u1.2.1 w u3
  have u7 : p.F 1 0 1 false := p.other 1 0 1 (by decide) u6
  have u8 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u9 : p.U 3 0 1 := (u1.2.2.2 u3).2
  have u10 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u8
  have u11 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u12 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u11
  have u13 : p.Q 3 0 := (u1.2.2.2 u3).1
  have u14 : p.F 3 0 2 true := p.own 3 0 2 (by decide) u13
  have u15 : Result p 1 2 1 0 := p.split 1 2 0 3 1 0 3 2 t12 f1032 u10 u12 u0 u14
  have u16 : p.U 2 0 1 := (u15.2.2.2 u4).2
  have u17 : p.U 2 0 2 := p.up 2 0 1 2 u16 u5
  have u18 : ¬ p.U 0 0 3 := fun w => p.miss 3 2 0 1 0 1 2 3 f3201 f0123 u9 u17 w
  have u19 : ¬ p.U 0 0 1 := fun w => u18 (p.up 0 0 1 3 w u8)
  have u20 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u21 : ¬ p.U 0 0 2 := fun w => u18 (p.up 0 0 2 3 w u20)
  have u22 : p.H 0 0 := Classical.byContradiction (fun w => p.noH 0 0 1 2 3 f0123 w u19 u21 u18)
  have u23 : p.F 1 0 3 false := p.other 1 0 3 (by decide) u6
  have u24 : p.F 2 1 2 false := p.via 2 1 2 false (by decide) u5
  have u25 : p.Q 2 0 := Classical.byContradiction (fun w => derive11 p u3 w u0 u1)
  have u26 : p.F 2 0 2 true := p.own 2 0 2 (by decide) u25
  have u27 : ¬ Result p 0 3 1 0 := fun w => w.2.1 u22 u3
  have u28 : ¬ p.F 1 1 3 true := fun w => u27 (p.split 0 3 1 2 1 0 3 2 t03 f1032 w u23 u24 u26)
  have u29 : ¬ p.L 1 1 3 := fun w => u28 (p.via 1 1 3 true (by decide) w)
  have u30 : p.F 1 3 1 true := p.via 1 3 1 true (by decide) ((p.rev 1 3 1 (by decide)).mpr u29)
  have u31 : ¬ p.F 3 3 2 false := fun w => derive19 p w u22 u6 u14 u30
  have u32 : p.L 3 2 3 := Classical.byContradiction (fun w => u31 (p.via 3 3 2 false (by decide) ((p.rev 3 3 2 (by decide)).mpr w)))
  have u33 : p.F 3 2 3 false := p.via 3 2 3 false (by decide) u32
  have u34 : p.F 3 0 3 true := p.own 3 0 3 (by decide) u13
  have u35 : ¬ Result p 0 2 2 0 := fun w => w.2.1 u22 u2
  have u36 : ¬ p.F 1 2 1 true := fun w => u35 (p.split 0 2 1 3 2 0 1 3 t02 f2013 w u7 u33 u34)
  have u37 : p.L 1 1 2 := Classical.byContradiction (fun w => u36 (p.via 1 2 1 true (by decide) ((p.rev 1 2 1 (by decide)).mpr w)))
  have u38 : p.H 3 3 := Classical.byContradiction (fun w => u31 (p.other 3 3 2 (by decide) w))
  have u39 : ¬ Result p 0 3 3 0 := fun w => w.2.1 u22 u38
  have u40 : ¬ p.F 2 3 2 false := fun w => u39 (p.split 0 3 1 2 3 0 1 2 t03 f3012 u30 u7 w u26)
  have u41 : p.L 2 2 3 := Classical.byContradiction (fun w => u40 (p.via 2 3 2 false (by decide) ((p.rev 2 3 2 (by decide)).mpr w)))
  have u42 : p.U 2 0 3 := p.up 2 0 2 3 u17 u41
  have u43 : ¬ p.U 1 0 2 := fun w => p.miss 3 1 2 0 0 1 2 3 f3120 f0123 u9 w u42
  have u44 : ¬ p.U 1 0 1 := fun w => u43 (p.up 1 0 1 2 w u37)
  have u45 : ¬ p.U 1 0 3 := fun w => p.miss 3 2 1 0 0 1 2 3 f3210 f0123 u9 u17 w
  exact p.noH 1 0 1 2 3 f0123 u6 u44 u43 u45

private lemma derive21 (p : Data) :
    Result p 1 3 1 0 → p.H 2 1 → p.H 2 2 → p.H 3 1 → p.F 2 0 1 true → p.L 2 1 2 → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : ¬ p.H 1 0 := fun w => u0.2.1 w u3
  have u7 : p.F 1 0 1 false := p.other 1 0 1 (by decide) u6
  have u8 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u9 : p.U 3 0 1 := (u0.2.2.2 u3).2
  have u10 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u11 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u10
  have u12 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u13 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u12
  have u14 : ¬ p.F 3 1 2 false := fun w => derive20 p w u0 u2 u3 u1 u5
  have u15 : ¬ p.L 3 1 2 := fun w => u14 (p.via 3 1 2 false (by decide) w)
  have u16 : p.F 3 2 1 false := p.via 3 2 1 false (by decide) ((p.rev 3 2 1 (by decide)).mpr u15)
  have u17 : p.Q 3 0 := (u0.2.2.2 u3).1
  have u18 : p.F 3 0 1 true := p.own 3 0 1 (by decide) u17
  have u19 : Result p 1 2 2 0 := p.split 1 2 0 3 2 0 3 1 t12 f2031 u11 u13 u16 u18
  have u20 : p.U 2 0 2 := (u19.2.2.2 u2).2
  have u21 : ¬ p.U 0 0 3 := fun w => p.miss 3 2 0 1 0 1 2 3 f3201 f0123 u9 u20 w
  have u22 : ¬ p.U 0 0 1 := fun w => u21 (p.up 0 0 1 3 w u8)
  have u23 : ¬ p.U 0 0 2 := fun w => u21 (p.up 0 0 2 3 w u10)
  have u24 : p.H 0 0 := Classical.byContradiction (fun w => p.noH 0 0 1 2 3 f0123 w u22 u23 u21)
  have u25 : p.F 3 0 2 true := p.own 3 0 2 (by decide) u17
  have u26 : p.F 1 0 3 false := p.other 1 0 3 (by decide) u6
  have u27 : p.F 2 1 2 false := p.via 2 1 2 false (by decide) u5
  have u28 : p.Q 2 0 := (u19.2.2.2 u2).1
  have u29 : p.F 2 0 2 true := p.own 2 0 2 (by decide) u28
  have u30 : ¬ Result p 0 3 1 0 := fun w => w.2.1 u24 u3
  have u31 : ¬ p.F 1 1 3 true := fun w => u30 (p.split 0 3 1 2 1 0 3 2 t03 f1032 w u26 u27 u29)
  have u32 : ¬ p.L 1 1 3 := fun w => u31 (p.via 1 1 3 true (by decide) w)
  have u33 : p.F 1 3 1 true := p.via 1 3 1 true (by decide) ((p.rev 1 3 1 (by decide)).mpr u32)
  have u34 : ¬ p.F 3 3 2 false := fun w => derive19 p w u24 u6 u25 u33
  have u35 : p.L 3 2 3 := Classical.byContradiction (fun w => u34 (p.via 3 3 2 false (by decide) ((p.rev 3 3 2 (by decide)).mpr w)))
  have u36 : p.F 3 2 3 false := p.via 3 2 3 false (by decide) u35
  have u37 : p.F 3 0 3 true := p.own 3 0 3 (by decide) u17
  have u38 : ¬ Result p 0 2 2 0 := fun w => w.2.1 u24 u2
  have u39 : ¬ p.F 1 2 1 true := fun w => u38 (p.split 0 2 1 3 2 0 1 3 t02 f2013 w u7 u36 u37)
  have u40 : p.L 1 1 2 := Classical.byContradiction (fun w => u39 (p.via 1 2 1 true (by decide) ((p.rev 1 2 1 (by decide)).mpr w)))
  have u41 : p.F 1 0 2 false := p.other 1 0 2 (by decide) u6
  have u42 : ¬ Result p 0 2 2 0 := fun w => w.2.1 u24 u2
  have u43 : ¬ p.F 1 2 3 true := fun w => u42 (p.split 0 2 1 3 2 0 3 1 t02 f2031 w u26 u16 u18)
  have u44 : ¬ p.L 1 2 3 := fun w => u43 (p.via 1 2 3 true (by decide) w)
  have u45 : p.F 1 3 2 true := p.via 1 3 2 true (by decide) ((p.rev 1 3 2 (by decide)).mpr u44)
  have u46 : p.H 3 3 := Classical.byContradiction (fun w => u34 (p.other 3 3 2 (by decide) w))
  have u47 : ¬ Result p 0 3 3 0 := fun w => w.2.1 u24 u46
  have u48 : ¬ p.F 2 3 1 false := fun w => u47 (p.split 0 3 1 2 3 0 2 1 t03 f3021 u45 u41 w u4)
  have u49 : p.L 2 1 3 := Classical.byContradiction (fun w => u48 (p.via 2 3 1 false (by decide) ((p.rev 2 3 1 (by decide)).mpr w)))
  have u50 : p.F 2 1 3 false := p.via 2 1 3 false (by decide) u49
  have u51 : p.F 2 0 3 true := p.own 2 0 3 (by decide) u28
  have u52 : ¬ Result p 0 3 1 0 := fun w => w.2.1 u24 u3
  have u53 : ¬ p.F 1 1 2 true := fun w => u52 (p.split 0 3 1 2 1 0 2 3 t03 f1023 w u41 u50 u51)
  exact u53 (p.via 1 1 2 true (by decide) u40)

private lemma derive22 (p : Data) :
    ¬ p.L 2 0 2 → ¬ Result p 1 3 1 2 → p.L 2 1 2 → False := by
  intro u0 u1 u2
  have u3 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u4 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u3
  have u5 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u6 : p.F 0 2 3 false := p.via 0 2 3 false (by decide) u5
  have u7 : ¬ p.L 2 0 1 := fun w => u0 (p.trans 2 0 1 2 w u2)
  have u8 : p.F 2 1 0 false := p.via 2 1 0 false (by decide) ((p.rev 2 1 0 (by decide)).mpr u7)
  have u9 : p.F 2 2 0 true := p.via 2 2 0 true (by decide) ((p.rev 2 2 0 (by decide)).mpr u0)
  exact u1 (p.split 1 3 0 2 1 2 3 0 t13 f1230 u4 u6 u8 u9)

private lemma derive23 (p : Data) :
    ¬ Result p 1 3 1 2 → ¬ Result p 1 3 2 0 → ¬ Result p 1 3 2 1 → False := by
  intro u0 u1 u2
  have u3 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u4 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u3
  have u5 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u6 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u5
  have u7 : p.L 2 1 2 := Classical.byContradiction (fun w => derive2 p w u0 u1)
  have u8 : p.F 2 1 2 false := p.via 2 1 2 false (by decide) u7
  have u9 : p.L 2 0 2 := Classical.byContradiction (fun w => derive22 p w u0 u7)
  have u10 : p.F 2 0 2 true := p.via 2 0 2 true (by decide) u9
  have u11 : Result p 1 3 1 0 := p.split 1 3 0 2 1 0 3 2 t13 f1032 u4 u6 u8 u10
  have u12 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u13 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u12
  have u14 : p.F 2 1 2 true := p.via 2 1 2 true (by decide) u7
  have u15 : p.F 2 0 1 true := Classical.byContradiction (fun w => derive13 p w u8 u14 u2 u0)
  have u16 : ¬ p.F 2 2 1 false := fun w => u1 (p.split 1 3 0 2 2 0 3 1 t13 f2031 u13 u6 w u15)
  have u17 : p.H 2 2 := Classical.byContradiction (fun w => u16 (p.other 2 2 1 (by decide) w))
  have u18 : p.H 3 1 := Classical.byContradiction (fun w => derive18 p w u17 u1 u0)
  have u19 : ¬ p.H 1 0 := fun w => u11.2.1 w u18
  have u20 : p.F 1 0 2 false := p.other 1 0 2 (by decide) u19
  have u21 : ¬ p.H 2 1 := fun w => derive21 p u11 w u17 u18 u15 u7
  have u22 : p.F 2 1 3 false := p.other 2 1 3 (by decide) u21
  have u23 : p.Q 3 0 := (u11.2.2.2 u18).1
  have u24 : p.F 3 0 2 true := p.own 3 0 2 (by decide) u23
  have u25 : ¬ Result p 1 2 1 0 := fun w => w.1.elim u19 u21
  have u26 : ¬ p.F 3 1 2 false := fun w => u25 (p.split 1 2 0 3 1 0 3 2 t12 f1032 u4 u6 w u24)
  have u27 : Result p 1 2 2 0 := Classical.byContradiction (fun w => derive10 p u26 w u11)
  have u28 : p.Q 2 0 := (u27.2.2.2 u17).1
  have u29 : p.F 2 0 3 true := p.own 2 0 3 (by decide) u28
  have u30 : p.U 3 0 1 := (u11.2.2.2 u18).2
  have u31 : p.U 2 0 2 := (u27.2.2.2 u17).2
  have u32 : ¬ p.U 0 0 3 := fun w => p.miss 3 2 0 1 0 1 2 3 f3201 f0123 u30 u31 w
  have u33 : ¬ p.U 0 0 1 := fun w => u32 (p.up 0 0 1 3 w u3)
  have u34 : ¬ p.U 0 0 2 := fun w => u32 (p.up 0 0 2 3 w u12)
  have u35 : p.H 0 0 := Classical.byContradiction (fun w => p.noH 0 0 1 2 3 f0123 w u33 u34 u32)
  have u36 : ¬ Result p 0 3 1 0 := fun w => w.2.1 u35 u18
  have u37 : ¬ p.F 1 1 2 true := fun w => u36 (p.split 0 3 1 2 1 0 2 3 t03 f1023 w u20 u22 u29)
  have u38 : ¬ p.L 1 1 2 := fun w => u37 (p.via 1 1 2 true (by decide) w)
  have u39 : p.F 1 2 1 true := p.via 1 2 1 true (by decide) ((p.rev 1 2 1 (by decide)).mpr u38)
  have u40 : p.F 1 0 1 false := p.other 1 0 1 (by decide) u19
  have u41 : p.F 3 0 3 true := p.own 3 0 3 (by decide) u23
  have u42 : ¬ Result p 0 2 2 0 := fun w => w.2.1 u35 u17
  have u43 : ¬ p.F 3 2 3 false := fun w => u42 (p.split 0 2 1 3 2 0 1 3 t02 f2013 u39 u40 w u41)
  have u44 : ¬ p.L 3 2 3 := fun w => u43 (p.via 3 2 3 false (by decide) w)
  have u45 : p.F 1 0 3 false := p.other 1 0 3 (by decide) u19
  have u46 : ¬ Result p 0 3 1 0 := fun w => w.2.1 u35 u18
  have u47 : ¬ p.F 1 1 3 true := fun w => u46 (p.split 0 3 1 2 1 0 3 2 t03 f1032 w u45 u8 u10)
  have u48 : ¬ p.L 1 1 3 := fun w => u47 (p.via 1 1 3 true (by decide) w)
  have u49 : p.F 1 3 1 true := p.via 1 3 1 true (by decide) ((p.rev 1 3 1 (by decide)).mpr u48)
  have u50 : ¬ p.F 3 3 2 false := fun w => derive19 p w u35 u19 u24 u49
  exact u50 (p.via 3 3 2 false (by decide) ((p.rev 3 3 2 (by decide)).mpr u44))

private lemma derive24 (p : Data) :
    ¬ p.H 1 0 → Result p 1 2 2 0 → p.F 2 1 3 false → p.F 3 2 3 false → Result p 1 3 1 0 → False := by
  intro u0 u1 u2 u3 u4
  have u5 : p.F 1 0 2 false := p.other 1 0 2 (by decide) u0
  have u6 : p.H 2 2 := Classical.byContradiction (fun w => u1.1.elim u0 w)
  have u7 : p.Q 2 0 := (u1.2.2.2 u6).1
  have u8 : p.F 2 0 3 true := p.own 2 0 3 (by decide) u7
  have u9 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u10 : p.H 3 1 := Classical.byContradiction (fun w => u4.1.elim u0 w)
  have u11 : p.U 3 0 1 := (u4.2.2.2 u10).2
  have u12 : p.U 2 0 2 := (u1.2.2.2 u6).2
  have u13 : ¬ p.U 0 0 3 := fun w => p.miss 3 2 0 1 0 1 2 3 f3201 f0123 u11 u12 w
  have u14 : ¬ p.U 0 0 1 := fun w => u13 (p.up 0 0 1 3 w u9)
  have u15 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u16 : ¬ p.U 0 0 2 := fun w => u13 (p.up 0 0 2 3 w u15)
  have u17 : p.H 0 0 := Classical.byContradiction (fun w => p.noH 0 0 1 2 3 f0123 w u14 u16 u13)
  have u18 : ¬ Result p 0 3 1 0 := fun w => w.2.1 u17 u10
  have u19 : ¬ p.F 1 1 2 true := fun w => u18 (p.split 0 3 1 2 1 0 2 3 t03 f1023 w u5 u2 u8)
  have u20 : ¬ p.L 1 1 2 := fun w => u19 (p.via 1 1 2 true (by decide) w)
  have u21 : p.F 1 0 1 false := p.other 1 0 1 (by decide) u0
  have u22 : p.Q 3 0 := (u4.2.2.2 u10).1
  have u23 : p.F 3 0 3 true := p.own 3 0 3 (by decide) u22
  have u24 : ¬ Result p 0 2 2 0 := fun w => w.2.1 u17 u6
  have u25 : ¬ p.F 1 2 1 true := fun w => u24 (p.split 0 2 1 3 2 0 1 3 t02 f2013 w u21 u3 u23)
  exact u25 (p.via 1 2 1 true (by decide) ((p.rev 1 2 1 (by decide)).mpr u20))

private lemma derive25 (p : Data) :
    ¬ p.H 2 2 → ¬ Result p 1 3 2 0 → ¬ Result p 1 3 2 1 → False := by
  intro u0 u1 u2
  have u3 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u4 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u3
  have u5 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u6 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u5
  have u7 : p.F 2 2 0 false := p.other 2 2 0 (by decide) u0
  have u8 : ¬ p.F 2 1 0 true := fun w => u2 (p.split 1 3 0 2 2 1 3 0 t13 f2130 u4 u6 u7 w)
  have u9 : p.L 2 0 1 := Classical.byContradiction (fun w => u8 (p.via 2 1 0 true (by decide) ((p.rev 2 1 0 (by decide)).mpr w)))
  have u10 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u11 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u10
  have u12 : p.F 2 2 1 false := p.other 2 2 1 (by decide) u0
  have u13 : ¬ p.F 2 0 1 true := fun w => u1 (p.split 1 3 0 2 2 0 3 1 t13 f2031 u4 u11 u12 w)
  exact u13 (p.via 2 0 1 true (by decide) u9)

private lemma derive26 (p : Data) :
    Result p 1 2 2 0 → p.F 3 2 3 false → p.H 2 2 → ¬ Result p 1 3 2 0 → False := by
  intro u0 u1 u2 u3
  have u4 : p.Q 2 0 := (u0.2.2.2 u2).1
  have u5 : Result p 1 3 1 0 := Classical.byContradiction (fun w => derive1 p u4 w u3)
  have u6 : ¬ p.H 1 0 := fun w => u0.2.1 w u2
  have u7 : ¬ p.F 2 1 3 false := fun w => derive24 p u6 u0 w u1 u5
  have u8 : p.H 2 1 := Classical.byContradiction (fun w => u7 (p.other 2 1 3 (by decide) w))
  have u9 : p.H 3 1 := Classical.byContradiction (fun w => u5.1.elim u6 w)
  have u10 : p.F 2 0 1 true := p.own 2 0 1 (by decide) u4
  have u11 : ¬ p.L 2 1 2 := fun w => derive21 p u5 u8 u2 u9 u10 w
  have u12 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u13 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u12
  have u14 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u15 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u14
  have u16 : ¬ p.F 2 2 1 false := fun w => u3 (p.split 1 3 0 2 2 0 3 1 t13 f2031 u13 u15 w u10)
  exact u16 (p.via 2 2 1 false (by decide) ((p.rev 2 2 1 (by decide)).mpr u11))

private lemma derive27 (p : Data) :
    ¬ p.L 2 0 2 → ¬ Result p 1 3 2 0 → ¬ Result p 1 3 2 1 → False := by
  intro u0 u1 u2
  have u3 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u4 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u3
  have u5 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u6 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u5
  have u7 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u8 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u7
  have u9 : p.F 2 2 0 false := p.via 2 2 0 false (by decide) ((p.rev 2 2 0 (by decide)).mpr u0)
  have u10 : ¬ p.F 2 1 0 true := fun w => u2 (p.split 1 3 0 2 2 1 3 0 t13 f2130 u4 u8 u9 w)
  have u11 : p.L 2 0 1 := Classical.byContradiction (fun w => u10 (p.via 2 1 0 true (by decide) ((p.rev 2 1 0 (by decide)).mpr w)))
  have u12 : ¬ p.L 2 1 2 := fun w => u0 (p.trans 2 0 1 2 u11 w)
  have u13 : p.F 2 2 1 false := p.via 2 2 1 false (by decide) ((p.rev 2 2 1 (by decide)).mpr u12)
  have u14 : p.F 2 0 1 true := p.via 2 0 1 true (by decide) u11
  exact u1 (p.split 1 3 0 2 2 0 3 1 t13 f2031 u4 u6 u13 u14)

private lemma derive28 (p : Data) :
    ¬ p.L 2 1 2 → ¬ Result p 1 3 2 0 → p.L 2 0 2 → False := by
  intro u0 u1 u2
  have u3 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u4 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u3
  have u5 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u6 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u5
  have u7 : p.F 2 2 1 false := p.via 2 2 1 false (by decide) ((p.rev 2 2 1 (by decide)).mpr u0)
  have u8 : p.L 2 0 1 := p.trans 2 0 2 1 u2 ((p.rev 2 2 1 (by decide)).mpr u0)
  have u9 : p.F 2 0 1 true := p.via 2 0 1 true (by decide) u8
  exact u1 (p.split 1 3 0 2 2 0 3 1 t13 f2031 u4 u6 u7 u9)

private lemma derive29 (p : Data) :
    ¬ p.H 2 1 → ¬ p.H 3 1 → p.L 2 0 2 → p.H 2 2 → p.F 3 1 2 false → Result p 1 3 0 1 → p.U 1 1 2 → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : p.F 3 1 0 false := p.other 3 1 0 (by decide) u1
  have u8 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u9 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u8
  have u10 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u11 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u10
  have u12 : p.F 2 1 2 false := p.other 2 1 2 (by decide) u0
  have u13 : p.F 2 0 2 true := p.via 2 0 2 true (by decide) u2
  have u14 : Result p 1 3 1 0 := p.split 1 3 0 2 1 0 3 2 t13 f1032 u9 u11 u12 u13
  have u15 : p.H 1 0 := Classical.byContradiction (fun w => u14.1.elim w u1)
  have u16 : p.Q 1 1 := (u14.2.2.1 u15).1
  have u17 : p.F 1 1 2 true := p.own 1 1 2 (by decide) u16
  have u18 : p.U 1 1 0 := (u14.2.2.1 u15).2
  have u19 : ¬ Result p 1 2 2 1 := fun w => derive12 p w u0 u7 u17 u6 u5 u18 u3
  have u20 : ¬ Result p 1 2 2 0 := fun w => w.2.1 u15 u3
  have u21 : p.L 3 0 2 := Classical.byContradiction (fun w => derive14 p w u19 u20)
  have u22 : p.F 1 1 0 true := p.own 1 1 0 (by decide) u16
  exact derive15 p u21 u0 u17 u22 u18 u1 u2 u12 u4

private lemma derive30 (p : Data) :
    ¬ p.H 3 1 → Result p 1 3 1 0 → p.L 2 0 2 → p.H 2 2 → Result p 1 3 0 1 → Result p 1 3 1 2 → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u7 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u6
  have u8 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u9 : p.F 0 2 3 false := p.via 0 2 3 false (by decide) u8
  have u10 : p.F 3 1 0 false := p.other 3 1 0 (by decide) u0
  have u11 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u12 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u11
  have u13 : p.F 3 1 2 false := p.other 3 1 2 (by decide) u0
  have u14 : p.H 1 0 := Classical.byContradiction (fun w => u1.1.elim w u0)
  have u15 : p.H 1 2 := Classical.byContradiction (fun w => u5.1.elim w u0)
  have u16 : p.U 1 1 2 := (u5.2.2.1 u15).2
  have u17 : p.H 2 1 := Classical.byContradiction (fun w => derive29 p w u0 u2 u3 u13 u4 u16)
  have u18 : ¬ Result p 1 2 1 0 := fun w => w.2.1 u14 u17
  have u19 : ¬ p.F 3 0 2 true := fun w => u18 (p.split 1 2 0 3 1 0 3 2 t12 f1032 u7 u12 u13 w)
  have u20 : ¬ p.L 3 0 2 := fun w => u19 (p.via 3 0 2 true (by decide) w)
  have u21 : p.F 3 2 0 true := p.via 3 2 0 true (by decide) ((p.rev 3 2 0 (by decide)).mpr u20)
  have u22 : ¬ Result p 1 2 1 2 := fun w => w.2.1 u15 u17
  exact u22 (p.split 1 2 0 3 1 2 3 0 t12 f1230 u7 u9 u10 u21)

private lemma derive31 (p : Data) :
    p.F 3 1 2 false → p.H 2 2 → p.H 3 1 → Result p 1 3 1 0 → p.L 2 1 2 → False := by
  intro u0 u1 u2 u3 u4
  have u5 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u6 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u5
  have u7 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u8 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u7
  have u9 : p.Q 3 0 := (u3.2.2.2 u2).1
  have u10 : p.F 3 0 2 true := p.own 3 0 2 (by decide) u9
  have u11 : ¬ p.H 1 0 := fun w => u3.2.1 w u2
  have u12 : ¬ p.H 2 1 := fun w => derive20 p u0 u3 u1 u2 w u4
  have u13 : ¬ Result p 1 2 1 0 := fun w => w.1.elim u11 u12
  exact u13 (p.split 1 2 0 3 1 0 3 2 t12 f1032 u6 u8 u0 u10)

private lemma derive32 (p : Data) :
    ¬ Result p 1 3 2 0 → ¬ Result p 1 3 2 1 → False := by
  intro u0 u1
  have u2 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u3 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u2
  have u4 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u5 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u4
  have u6 : p.H 2 2 := Classical.byContradiction (fun w => derive25 p w u0 u1)
  have u7 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u8 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u7
  have u9 : p.L 2 0 2 := Classical.byContradiction (fun w => derive27 p w u0 u1)
  have u10 : p.L 2 1 2 := Classical.byContradiction (fun w => derive28 p w u0 u9)
  have u11 : p.F 2 1 2 false := p.via 2 1 2 false (by decide) u10
  have u12 : p.F 2 0 2 true := p.via 2 0 2 true (by decide) u9
  have u13 : Result p 1 3 1 0 := p.split 1 3 0 2 1 0 3 2 t13 f1032 u8 u5 u11 u12
  have u14 : p.F 0 0 3 true := p.via 0 0 3 true (by decide) u4
  have u15 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u7
  have u16 : p.F 2 0 2 false := p.via 2 0 2 false (by decide) u9
  have u17 : p.F 2 1 2 true := p.via 2 1 2 true (by decide) u10
  have u18 : Result p 1 3 0 1 := p.split 1 3 0 2 0 1 3 2 t13 f0132 u14 u15 u16 u17
  have u19 : Result p 1 3 1 2 := Classical.byContradiction (fun w => derive23 p w u0 u1)
  have u20 : p.H 3 1 := Classical.byContradiction (fun w => derive30 p w u13 u9 u6 u18 u19)
  have u21 : ¬ p.F 3 1 2 false := fun w => derive31 p w u6 u20 u13 u10
  have u22 : ¬ p.L 3 1 2 := fun w => u21 (p.via 3 1 2 false (by decide) w)
  have u23 : p.F 3 2 1 false := p.via 3 2 1 false (by decide) ((p.rev 3 2 1 (by decide)).mpr u22)
  have u24 : p.Q 3 0 := (u13.2.2.2 u20).1
  have u25 : p.F 3 0 1 true := p.own 3 0 1 (by decide) u24
  have u26 : Result p 1 2 2 0 := p.split 1 2 0 3 2 0 3 1 t12 f2031 u3 u5 u23 u25
  have u27 : ¬ p.F 3 2 3 false := fun w => derive26 p u26 w u6 u0
  have u28 : ¬ p.L 3 2 3 := fun w => u27 (p.via 3 2 3 false (by decide) w)
  have u29 : p.F 3 3 2 false := p.via 3 3 2 false (by decide) ((p.rev 3 3 2 (by decide)).mpr u28)
  have u30 : p.U 3 0 1 := (u13.2.2.2 u20).2
  have u31 : p.U 2 0 2 := (u26.2.2.2 u6).2
  have u32 : ¬ p.U 0 0 3 := fun w => p.miss 3 2 0 1 0 1 2 3 f3201 f0123 u30 u31 w
  have u33 : ¬ p.U 0 0 1 := fun w => u32 (p.up 0 0 1 3 w u7)
  have u34 : ¬ p.U 0 0 2 := fun w => u32 (p.up 0 0 2 3 w u2)
  have u35 : p.H 0 0 := Classical.byContradiction (fun w => p.noH 0 0 1 2 3 f0123 w u33 u34 u32)
  have u36 : ¬ p.H 1 0 := fun w => u13.2.1 w u20
  have u37 : p.F 3 0 2 true := p.own 3 0 2 (by decide) u24
  have u38 : ¬ p.F 1 3 1 true := fun w => derive19 p u29 u35 u36 u37 w
  have u39 : p.L 1 1 3 := Classical.byContradiction (fun w => u38 (p.via 1 3 1 true (by decide) ((p.rev 1 3 1 (by decide)).mpr w)))
  have u40 : p.F 1 0 3 false := p.other 1 0 3 (by decide) u36
  have u41 : ¬ Result p 0 3 1 0 := fun w => w.2.1 u35 u20
  have u42 : ¬ p.F 1 1 3 true := fun w => u41 (p.split 0 3 1 2 1 0 3 2 t03 f1032 w u40 u11 u12)
  exact u42 (p.via 1 1 3 true (by decide) u39)

private lemma derive33 (p : Data) :
    ¬ p.H 2 1 → ¬ p.H 1 0 → p.F 3 0 2 true → p.H 0 0 → ¬ Result p 0 3 1 0 → p.F 2 0 2 true → Result p 1 3 1 0 → Result p 1 2 2 0 → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : p.F 1 0 3 false := p.other 1 0 3 (by decide) u1
  have u9 : p.F 2 1 2 false := p.other 2 1 2 (by decide) u0
  have u10 : ¬ p.F 1 1 3 true := fun w => u4 (p.split 0 3 1 2 1 0 3 2 t03 f1032 w u8 u9 u5)
  have u11 : ¬ p.L 1 1 3 := fun w => u10 (p.via 1 1 3 true (by decide) w)
  have u12 : p.F 2 1 3 false := p.other 2 1 3 (by decide) u0
  have u13 : ¬ p.F 3 2 3 false := fun w => derive24 p u1 u7 u12 w u6
  have u14 : ¬ p.L 3 2 3 := fun w => u13 (p.via 3 2 3 false (by decide) w)
  have u15 : p.F 3 3 2 false := p.via 3 3 2 false (by decide) ((p.rev 3 3 2 (by decide)).mpr u14)
  have u16 : ¬ p.F 1 3 1 true := fun w => derive19 p u15 u3 u1 u2 w
  exact u16 (p.via 1 3 1 true (by decide) ((p.rev 1 3 1 (by decide)).mpr u11))

private lemma derive34 (p : Data) :
    ¬ p.L 3 2 3 → p.F 3 0 2 true → ¬ p.H 1 0 → p.H 0 0 → p.F 3 0 1 true → p.F 1 3 2 true → ¬ p.L 3 1 2 → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : p.F 1 0 2 false := p.other 1 0 2 (by decide) u2
  have u8 : ¬ p.L 3 1 3 := fun w => u6 (p.trans 3 1 3 2 w ((p.rev 3 3 2 (by decide)).mpr u0))
  have u9 : p.F 3 3 1 false := p.via 3 3 1 false (by decide) ((p.rev 3 3 1 (by decide)).mpr u8)
  have u10 : Result p 0 2 3 0 := p.split 0 2 1 3 3 0 2 1 t02 f3021 u5 u7 u9 u4
  have u11 : p.Q 0 3 := (u10.2.2.1 u3).1
  have u12 : p.F 0 3 1 true := p.own 0 3 1 (by decide) u11
  have u13 : p.L 0 0 1 := p.order 0 1 (by decide)
  have u14 : p.F 0 0 1 false := p.via 0 0 1 false (by decide) u13
  have u15 : p.F 3 3 2 false := p.via 3 3 2 false (by decide) ((p.rev 3 3 2 (by decide)).mpr u0)
  have u16 : ¬ p.H 2 3 := fun w => u10.2.1 u3 w
  have u17 : ¬ Result p 1 2 3 0 := fun w => w.1.elim u2 u16
  exact u17 (p.split 1 2 0 3 3 0 1 2 t12 f3012 u12 u14 u15 u1)

private lemma derive35 (p : Data) :
    Result p 1 3 1 0 → p.H 2 2 → p.H 3 1 → Result p 1 3 2 0 → ¬ p.F 3 1 2 false → False := by
  intro u0 u1 u2 u3 u4
  have u5 : Result p 1 2 2 0 := Classical.byContradiction (fun w => derive10 p u4 w u0)
  have u6 : p.U 2 0 2 := (u5.2.2.2 u1).2
  have u7 : ¬ p.H 1 0 := fun w => u0.2.1 w u2
  have u8 : p.Q 3 0 := (u0.2.2.2 u2).1
  have u9 : p.F 3 0 2 true := p.own 3 0 2 (by decide) u8
  have u10 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u11 : p.U 3 0 1 := (u0.2.2.2 u2).2
  have u12 : ¬ p.U 0 0 3 := fun w => p.miss 3 2 0 1 0 1 2 3 f3201 f0123 u11 u6 w
  have u13 : ¬ p.U 0 0 1 := fun w => u12 (p.up 0 0 1 3 w u10)
  have u14 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u15 : ¬ p.U 0 0 2 := fun w => u12 (p.up 0 0 2 3 w u14)
  have u16 : p.H 0 0 := Classical.byContradiction (fun w => p.noH 0 0 1 2 3 f0123 w u13 u15 u12)
  have u17 : ¬ Result p 0 3 1 0 := fun w => w.2.1 u16 u2
  have u18 : p.Q 2 0 := (u5.2.2.2 u1).1
  have u19 : p.F 2 0 2 true := p.own 2 0 2 (by decide) u18
  have u20 : p.H 2 1 := Classical.byContradiction (fun w => derive33 p w u7 u9 u16 u17 u19 u0 u5)
  have u21 : p.F 2 0 1 true := p.own 2 0 1 (by decide) u18
  have u22 : ¬ p.L 2 1 2 := fun w => derive21 p u0 u20 u1 u2 u21 w
  have u23 : p.U 2 0 1 := p.up 2 0 2 1 u6 ((p.rev 2 2 1 (by decide)).mpr u22)
  have u24 : p.H 3 2 := Classical.byContradiction (fun w => u3.1.elim u7 w)
  have u25 : p.U 3 0 2 := (u3.2.2.2 u24).2
  have u26 : p.F 3 0 1 true := p.own 3 0 1 (by decide) u8
  have u27 : p.F 1 0 3 false := p.other 1 0 3 (by decide) u7
  have u28 : ¬ p.L 3 1 2 := fun w => u4 (p.via 3 1 2 false (by decide) w)
  have u29 : p.F 3 2 1 false := p.via 3 2 1 false (by decide) ((p.rev 3 2 1 (by decide)).mpr u28)
  have u30 : ¬ Result p 0 2 2 0 := fun w => w.2.1 u16 u1
  have u31 : ¬ p.F 1 2 3 true := fun w => u30 (p.split 0 2 1 3 2 0 3 1 t02 f2031 w u27 u29 u26)
  have u32 : ¬ p.L 1 2 3 := fun w => u31 (p.via 1 2 3 true (by decide) w)
  have u33 : p.F 1 3 2 true := p.via 1 3 2 true (by decide) ((p.rev 1 3 2 (by decide)).mpr u32)
  have u34 : p.L 3 2 3 := Classical.byContradiction (fun w => derive34 p w u9 u7 u16 u26 u33 u28)
  have u35 : p.U 3 0 3 := p.up 3 0 2 3 u25 u34
  have u36 : ¬ p.U 1 0 1 := fun w => p.miss 1 2 3 0 0 1 2 3 f1230 f0123 w u6 u35
  have u37 : ¬ p.U 1 0 3 := fun w => p.miss 3 2 1 0 0 1 2 3 f3210 f0123 u11 u6 w
  have u38 : p.U 1 0 2 := Classical.byContradiction (fun w => p.noH 1 0 1 2 3 f0123 u7 u36 w u37)
  exact p.miss 2 1 3 0 0 1 2 3 f2130 f0123 u23 u38 u35

private lemma derive36 (p : Data) :
    ¬ p.H 1 0 → p.H 2 2 → ¬ p.L 3 1 2 → ¬ Result p 1 3 1 0 → Result p 1 3 2 0 → False := by
  intro u0 u1 u2 u3 u4
  have u5 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u6 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u5
  have u7 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u8 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u7
  have u9 : p.F 3 2 1 false := p.via 3 2 1 false (by decide) ((p.rev 3 2 1 (by decide)).mpr u2)
  have u10 : p.H 3 2 := Classical.byContradiction (fun w => u4.1.elim u0 w)
  have u11 : p.Q 3 0 := (u4.2.2.2 u10).1
  have u12 : p.F 3 0 1 true := p.own 3 0 1 (by decide) u11
  have u13 : Result p 1 2 2 0 := p.split 1 2 0 3 2 0 3 1 t12 f2031 u6 u8 u9 u12
  have u14 : p.U 2 0 2 := (u13.2.2.2 u1).2
  have u15 : p.U 3 0 2 := (u4.2.2.2 u10).2
  have u16 : p.F 3 0 2 true := p.own 3 0 2 (by decide) u11
  have u17 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u18 : p.U 3 0 1 := p.up 3 0 2 1 u15 ((p.rev 3 2 1 (by decide)).mpr u2)
  have u19 : ¬ p.U 0 0 3 := fun w => p.miss 3 2 0 1 0 1 2 3 f3201 f0123 u18 u14 w
  have u20 : ¬ p.U 0 0 1 := fun w => u19 (p.up 0 0 1 3 w u17)
  have u21 : ¬ p.U 0 0 2 := fun w => u19 (p.up 0 0 2 3 w u5)
  have u22 : p.H 0 0 := Classical.byContradiction (fun w => p.noH 0 0 1 2 3 f0123 w u20 u21 u19)
  have u23 : p.F 1 0 3 false := p.other 1 0 3 (by decide) u0
  have u24 : ¬ Result p 0 2 2 0 := fun w => w.2.1 u22 u1
  have u25 : ¬ p.F 1 2 3 true := fun w => u24 (p.split 0 2 1 3 2 0 3 1 t02 f2031 w u23 u9 u12)
  have u26 : ¬ p.L 1 2 3 := fun w => u25 (p.via 1 2 3 true (by decide) w)
  have u27 : p.F 1 3 2 true := p.via 1 3 2 true (by decide) ((p.rev 1 3 2 (by decide)).mpr u26)
  have u28 : p.L 3 2 3 := Classical.byContradiction (fun w => derive34 p w u16 u0 u22 u12 u27 u2)
  have u29 : p.U 3 0 3 := p.up 3 0 2 3 u15 u28
  have u30 : ¬ p.U 1 0 1 := fun w => p.miss 1 2 3 0 0 1 2 3 f1230 f0123 w u14 u29
  have u31 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u17
  have u32 : p.Q 2 0 := (u13.2.2.2 u1).1
  have u33 : p.F 2 0 2 true := p.own 2 0 2 (by decide) u32
  have u34 : ¬ p.F 2 1 2 false := fun w => u3 (p.split 1 3 0 2 1 0 3 2 t13 f1032 u31 u8 w u33)
  have u35 : ¬ p.L 2 1 2 := fun w => u34 (p.via 2 1 2 false (by decide) w)
  have u36 : p.U 2 0 1 := p.up 2 0 2 1 u14 ((p.rev 2 2 1 (by decide)).mpr u35)
  have u37 : ¬ p.U 1 0 2 := fun w => p.miss 2 1 3 0 0 1 2 3 f2130 f0123 u36 w u29
  have u38 : ¬ p.U 1 0 3 := fun w => p.miss 3 2 1 0 0 1 2 3 f3210 f0123 u18 u14 w
  exact p.noH 1 0 1 2 3 f0123 u0 u30 u37 u38

private lemma derive37 (p : Data) :
    p.H 2 2 → ¬ p.F 3 1 2 false → p.H 3 1 → ¬ Result p 1 3 2 1 → False := by
  intro u0 u1 u2 u3
  have u4 : Result p 1 3 2 0 := Classical.byContradiction (fun w => derive32 p w u3)
  have u5 : ¬ p.L 3 1 2 := fun w => u1 (p.via 3 1 2 false (by decide) w)
  have u6 : ¬ Result p 1 3 1 0 := fun w => derive35 p w u0 u2 u4 u1
  have u7 : p.H 1 0 := Classical.byContradiction (fun w => derive36 p w u0 u5 u6 u4)
  have u8 : p.Q 1 2 := (u4.2.2.1 u7).1
  have u9 : p.F 1 2 3 true := p.own 1 2 3 (by decide) u8
  have u10 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u11 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u10
  have u12 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u13 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u12
  have u14 : ¬ p.H 3 2 := fun w => u4.2.1 u7 w
  have u15 : p.F 3 2 0 false := p.other 3 2 0 (by decide) u14
  have u16 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u17 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u16
  have u18 : p.F 3 2 1 false := p.via 3 2 1 false (by decide) ((p.rev 3 2 1 (by decide)).mpr u5)
  have u19 : ¬ Result p 1 2 2 0 := fun w => w.2.1 u7 u0
  have u20 : ¬ p.F 3 0 1 true := fun w => u19 (p.split 1 2 0 3 2 0 3 1 t12 f2031 u11 u17 u18 w)
  have u21 : ¬ p.L 3 0 1 := fun w => u20 (p.via 3 0 1 true (by decide) w)
  have u22 : p.F 3 1 0 true := p.via 3 1 0 true (by decide) ((p.rev 3 1 0 (by decide)).mpr u21)
  have u23 : Result p 1 2 2 1 := p.split 1 2 0 3 2 1 3 0 t12 f2130 u11 u13 u15 u22
  have u24 : ¬ p.H 1 1 := fun w => u23.2.1 w u0
  have u25 : p.F 1 1 3 false := p.other 1 1 3 (by decide) u24
  have u26 : Result p 0 2 2 1 := p.split 0 2 1 3 2 1 3 0 t02 f2130 u9 u25 u15 u22
  have u27 : ¬ p.H 0 1 := fun w => u26.2.1 w u0
  have u28 : p.F 0 0 3 true := p.via 0 0 3 true (by decide) u16
  have u29 : p.Q 2 1 := (u23.2.2.2 u0).1
  have u30 : p.F 2 1 0 true := p.own 2 1 0 (by decide) u29
  have u31 : ¬ p.F 2 2 0 false := fun w => u3 (p.split 1 3 0 2 2 1 3 0 t13 f2130 u11 u13 w u30)
  have u32 : p.L 2 0 2 := Classical.byContradiction (fun w => u31 (p.via 2 2 0 false (by decide) ((p.rev 2 2 0 (by decide)).mpr w)))
  have u33 : p.F 2 0 2 false := p.via 2 0 2 false (by decide) u32
  have u34 : p.F 2 1 2 true := p.own 2 1 2 (by decide) u29
  have u35 : Result p 1 3 0 1 := p.split 1 3 0 2 0 1 3 2 t13 f0132 u28 u13 u33 u34
  have u36 : p.H 3 0 := Classical.byContradiction (fun w => u35.1.elim u24 w)
  have u37 : p.U 3 1 0 := (u35.2.2.2 u36).2
  have u38 : p.U 2 1 2 := (u23.2.2.2 u0).2
  have u39 : ¬ p.U 0 1 3 := fun w => p.miss 3 2 0 1 1 0 2 3 f3201 f1023 u37 u38 w
  have u40 : ¬ p.U 0 1 0 := fun w => u39 (p.up 0 1 0 3 w u16)
  have u41 : p.U 0 1 2 := Classical.byContradiction (fun w => p.noH 0 1 0 2 3 f1023 u27 u40 w u39)
  exact u39 (p.up 0 1 2 3 u41 u10)

private lemma derive38 (p : Data) :
    Result p 0 3 2 3 → ¬ p.U 0 2 3 → ¬ p.H 3 2 → False := by
  intro u0 u1 u2
  have u3 : p.H 0 3 := Classical.byContradiction (fun w => u0.1.elim w u2)
  exact u1 ((u0.2.2.1 u3).2)

private lemma derive39 (p : Data) :
    Result p 0 2 2 0 → ¬ p.U 0 2 0 → ¬ p.H 2 2 → False := by
  intro u0 u1 u2
  have u3 : ¬ p.H 0 0 := fun w => u1 ((u0.2.2.1 w).2)
  exact u0.1.elim u3 u2

private lemma derive40 (p : Data) :
    p.L 2 1 3 → ¬ Result p 1 3 1 0 → p.L 2 0 1 → False := by
  intro u0 u1 u2
  have u3 : p.L 0 1 2 := p.order 1 2 (by decide)
  have u4 : p.F 0 1 2 true := p.via 0 1 2 true (by decide) u3
  have u5 : p.L 0 0 2 := p.order 0 2 (by decide)
  have u6 : p.F 0 0 2 false := p.via 0 0 2 false (by decide) u5
  have u7 : p.F 2 1 3 false := p.via 2 1 3 false (by decide) u0
  have u8 : p.L 2 0 3 := p.trans 2 0 1 3 u2 u0
  have u9 : p.F 2 0 3 true := p.via 2 0 3 true (by decide) u8
  exact u1 (p.split 1 3 0 2 1 0 2 3 t13 f1023 u4 u6 u7 u9)

private lemma derive41 (p : Data) :
    ¬ p.U 0 2 3 → ¬ p.H 3 2 → p.F 2 0 1 true → p.F 2 2 1 false → p.F 1 2 3 true → p.F 1 2 0 true → p.F 2 3 1 true → False := by
  intro u0 u1 u2 u3 u4 u5 u6
  have u7 : ¬ Result p 0 3 2 3 := fun w => derive38 p w u0 u1
  have u8 : ¬ p.F 1 3 0 false := fun w => u7 (p.split 0 3 1 2 2 3 0 1 t03 f2301 u5 w u3 u6)
  have u9 : p.L 1 0 3 := Classical.byContradiction (fun w => u8 (p.via 1 3 0 false (by decide) ((p.rev 1 3 0 (by decide)).mpr w)))
  have u10 : p.F 1 0 3 false := p.via 1 0 3 false (by decide) u9
  have u11 : Result p 0 3 2 0 := p.split 0 3 1 2 2 0 3 1 t03 f2031 u4 u10 u3 u2
  have u12 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u13 : ¬ p.U 0 2 0 := fun w => u0 (p.up 0 2 0 3 w u12)
  have u14 : ¬ p.H 0 0 := fun w => u13 ((u11.2.2.1 w).2)
  exact u11.1.elim u14 u1

private lemma derive42 (p : Data) :
    p.H 1 0 → ¬ p.H 2 2 → p.L 2 0 1 → Result p 1 3 2 0 → p.H 3 1 → False := by
  intro u0 u1 u2 u3 u4
  have u5 : p.U 1 2 0 := (u3.2.2.1 u0).2
  have u6 : ¬ p.H 3 2 := fun w => u3.2.1 u0 w
  have u7 : p.F 2 0 1 true := p.via 2 0 1 true (by decide) u2
  have u8 : p.F 2 2 1 false := p.other 2 2 1 (by decide) u1
  have u9 : p.Q 1 2 := (u3.2.2.1 u0).1
  have u10 : p.F 1 2 3 true := p.own 1 2 3 (by decide) u9
  have u11 : p.F 1 2 0 true := p.own 1 2 0 (by decide) u9
  have u12 : ¬ Result p 1 3 1 0 := fun w => w.2.1 u0 u4
  have u13 : ¬ p.L 2 1 3 := fun w => derive40 p w u12 u2
  have u14 : p.F 2 3 1 true := p.via 2 3 1 true (by decide) ((p.rev 2 3 1 (by decide)).mpr u13)
  have u15 : p.U 0 2 3 := Classical.byContradiction (fun w => derive41 p w u6 u7 u8 u10 u11 u14)
  have u16 : ¬ p.U 2 2 1 := fun w => p.miss 1 2 0 3 2 0 1 3 f1203 f2013 u5 w u15
  have u17 : ¬ p.U 2 2 0 := fun w => u16 (p.up 2 2 0 1 w u2)
  have u18 : ¬ p.U 2 2 3 := fun w => u16 (p.up 2 2 3 1 w ((p.rev 2 3 1 (by decide)).mpr u13))
  exact p.noH 2 2 0 1 3 f2013 u1 u17 u16 u18

private lemma derive43 (p : Data) :
    ¬ p.F 3 1 2 false → ¬ Result p 1 3 2 1 → False := by
  intro u0 u1
  have u2 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u3 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u2
  have u4 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u5 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u4
  have u6 : ¬ p.L 3 1 2 := fun w => u0 (p.via 3 1 2 false (by decide) w)
  have u7 : p.F 3 2 1 false := p.via 3 2 1 false (by decide) ((p.rev 3 2 1 (by decide)).mpr u6)
  have u8 : Result p 1 3 2 0 := Classical.byContradiction (fun w => derive32 p w u1)
  have u9 : p.H 3 1 := Classical.byContradiction (fun w => u0 (p.other 3 1 2 (by decide) w))
  have u10 : ¬ p.H 2 2 := fun w => derive37 p w u0 u9 u1
  have u11 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u12 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u11
  have u13 : p.F 2 2 0 false := p.other 2 2 0 (by decide) u10
  have u14 : ¬ p.F 2 1 0 true := fun w => u1 (p.split 1 3 0 2 2 1 3 0 t13 f2130 u3 u12 u13 w)
  have u15 : p.L 2 0 1 := Classical.byContradiction (fun w => u14 (p.via 2 1 0 true (by decide) ((p.rev 2 1 0 (by decide)).mpr w)))
  have u16 : ¬ p.H 1 0 := fun w => derive42 p w u10 u15 u8 u9
  have u17 : p.H 3 2 := Classical.byContradiction (fun w => u8.1.elim u16 w)
  have u18 : p.Q 3 0 := (u8.2.2.2 u17).1
  have u19 : p.F 3 0 1 true := p.own 3 0 1 (by decide) u18
  have u20 : ¬ Result p 1 2 2 0 := fun w => w.1.elim u16 u10
  exact u20 (p.split 1 2 0 3 2 0 3 1 t12 f2031 u3 u5 u7 u19)

private lemma derive44 (p : Data) :
    p.H 3 2 → ¬ p.H 2 2 → p.F 3 1 2 false → Result p 1 3 2 0 → False := by
  intro u0 u1 u2 u3
  have u4 : ¬ p.H 1 0 := fun w => u3.2.1 w u0
  have u5 : p.F 1 0 1 false := p.other 1 0 1 (by decide) u4
  have u6 : p.F 2 2 3 false := p.other 2 2 3 (by decide) u1
  have u7 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u8 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u7
  have u9 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u10 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u9
  have u11 : p.Q 3 0 := (u3.2.2.2 u0).1
  have u12 : p.F 3 0 2 true := p.own 3 0 2 (by decide) u11
  have u13 : Result p 1 2 1 0 := p.split 1 2 0 3 1 0 3 2 t12 f1032 u8 u10 u2 u12
  have u14 : p.H 2 1 := Classical.byContradiction (fun w => u13.1.elim u4 w)
  have u15 : p.Q 2 0 := (u13.2.2.2 u14).1
  have u16 : p.F 2 0 3 true := p.own 2 0 3 (by decide) u15
  have u17 : p.U 2 0 1 := (u13.2.2.2 u14).2
  have u18 : p.U 3 0 2 := (u3.2.2.2 u0).2
  have u19 : ¬ p.U 0 0 3 := fun w => p.miss 2 3 0 1 0 1 2 3 f2301 f0123 u17 u18 w
  have u20 : ¬ p.U 0 0 1 := fun w => u19 (p.up 0 0 1 3 w u7)
  have u21 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u22 : ¬ p.U 0 0 2 := fun w => u19 (p.up 0 0 2 3 w u21)
  have u23 : p.H 0 0 := Classical.byContradiction (fun w => p.noH 0 0 1 2 3 f0123 w u20 u22 u19)
  have u24 : ¬ Result p 0 3 2 0 := fun w => w.2.1 u23 u0
  have u25 : ¬ p.F 1 2 1 true := fun w => u24 (p.split 0 3 1 2 2 0 1 3 t03 f2013 w u5 u6 u16)
  have u26 : p.L 1 1 2 := Classical.byContradiction (fun w => u25 (p.via 1 2 1 true (by decide) ((p.rev 1 2 1 (by decide)).mpr w)))
  have u27 : p.F 1 1 2 true := p.via 1 1 2 true (by decide) u26
  have u28 : p.F 1 0 2 false := p.other 1 0 2 (by decide) u4
  have u29 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u21
  have u30 : p.F 3 0 1 true := p.own 3 0 1 (by decide) u11
  have u31 : ¬ Result p 1 2 2 0 := fun w => w.1.elim u4 u1
  have u32 : ¬ p.F 3 2 1 false := fun w => u31 (p.split 1 2 0 3 2 0 3 1 t12 f2031 u29 u10 w u30)
  have u33 : p.L 3 1 2 := Classical.byContradiction (fun w => u32 (p.via 3 2 1 false (by decide) ((p.rev 3 2 1 (by decide)).mpr w)))
  have u34 : p.F 1 0 3 false := p.other 1 0 3 (by decide) u4
  have u35 : ¬ Result p 0 2 1 0 := fun w => w.2.1 u23 u14
  have u36 : ¬ p.F 1 1 3 true := fun w => u35 (p.split 0 2 1 3 1 0 3 2 t02 f1032 w u34 u2 u12)
  have u37 : ¬ p.L 1 1 3 := fun w => u36 (p.via 1 1 3 true (by decide) w)
  have u38 : p.F 1 3 1 true := p.via 1 3 1 true (by decide) ((p.rev 1 3 1 (by decide)).mpr u37)
  have u39 : ¬ p.F 3 3 2 false := fun w => derive19 p w u23 u4 u12 u38
  have u40 : p.L 3 2 3 := Classical.byContradiction (fun w => u39 (p.via 3 3 2 false (by decide) ((p.rev 3 3 2 (by decide)).mpr w)))
  have u41 : p.L 3 1 3 := p.trans 3 1 2 3 u33 u40
  have u42 : p.F 3 1 3 false := p.via 3 1 3 false (by decide) u41
  have u43 : p.F 3 0 3 true := p.own 3 0 3 (by decide) u11
  have u44 : ¬ Result p 0 2 1 0 := fun w => w.2.1 u23 u14
  exact u44 (p.split 0 2 1 3 1 0 2 3 t02 f1023 u27 u28 u42 u43)

private lemma derive45 (p : Data) :
    Result p 0 3 2 1 → ¬ p.H 3 2 → ¬ p.U 0 2 1 → False := by
  intro u0 u1 u2
  have u3 : ¬ p.H 0 1 := fun w => u2 ((u0.2.2.1 w).2)
  exact u0.1.elim u3 u1

private lemma derive46 (p : Data) :
    ¬ p.H 2 2 → p.U 0 2 3 → ¬ Result p 1 3 2 1 → False := by
  intro u0 u1 u2
  have u3 : Result p 1 3 2 0 := Classical.byContradiction (fun w => derive25 p u0 w u2)
  have u4 : p.F 3 1 2 false := Classical.byContradiction (fun w => derive43 p w u2)
  have u5 : ¬ p.H 3 2 := fun w => derive44 p w u0 u4 u3
  have u6 : p.H 1 0 := Classical.byContradiction (fun w => u3.1.elim w u5)
  have u7 : p.Q 1 2 := (u3.2.2.1 u6).1
  have u8 : p.F 1 2 1 true := p.own 1 2 1 (by decide) u7
  have u9 : p.F 1 2 0 true := p.own 1 2 0 (by decide) u7
  have u10 : p.F 2 2 3 false := p.other 2 2 3 (by decide) u0
  have u11 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u12 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u11
  have u13 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u14 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u13
  have u15 : p.F 2 2 0 false := p.other 2 2 0 (by decide) u0
  have u16 : ¬ p.F 2 1 0 true := fun w => u2 (p.split 1 3 0 2 2 1 3 0 t13 f2130 u12 u14 u15 w)
  have u17 : p.L 2 0 1 := Classical.byContradiction (fun w => u16 (p.via 2 1 0 true (by decide) ((p.rev 2 1 0 (by decide)).mpr w)))
  have u18 : p.U 1 2 0 := (u3.2.2.1 u6).2
  have u19 : ¬ p.U 2 2 1 := fun w => p.miss 1 2 0 3 2 0 1 3 f1203 f2013 u18 w u1
  have u20 : ¬ p.U 2 2 0 := fun w => u19 (p.up 2 2 0 1 w u17)
  have u21 : p.U 2 2 3 := Classical.byContradiction (fun w => p.noH 2 2 0 1 3 f2013 u0 u20 u19 w)
  have u22 : p.L 2 1 3 := Classical.byContradiction (fun w => u19 (p.up 2 2 3 1 u21 ((p.rev 2 3 1 (by decide)).mpr w)))
  have u23 : p.F 2 1 3 true := p.via 2 1 3 true (by decide) u22
  have u24 : ¬ p.U 0 2 1 := fun w => p.miss 1 0 2 3 2 0 1 3 f1023 f2013 u18 w u21
  have u25 : ¬ Result p 0 3 2 1 := fun w => derive45 p w u5 u24
  have u26 : ¬ p.F 1 1 0 false := fun w => u25 (p.split 0 3 1 2 2 1 0 3 t03 f2103 u9 w u10 u23)
  have u27 : p.L 1 0 1 := Classical.byContradiction (fun w => u26 (p.via 1 1 0 false (by decide) ((p.rev 1 1 0 (by decide)).mpr w)))
  have u28 : p.F 1 0 1 false := p.via 1 0 1 false (by decide) u27
  have u29 : p.L 2 0 3 := Classical.byContradiction (fun w => u20 (p.up 2 2 3 0 u21 ((p.rev 2 3 0 (by decide)).mpr w)))
  have u30 : p.F 2 0 3 true := p.via 2 0 3 true (by decide) u29
  have u31 : Result p 0 3 2 0 := p.split 0 3 1 2 2 0 1 3 t03 f2013 u8 u28 u10 u30
  have u32 : p.L 0 0 1 := p.order 0 1 (by decide)
  have u33 : ¬ p.U 0 2 0 := fun w => u24 (p.up 0 2 0 1 w u32)
  have u34 : ¬ p.H 0 0 := fun w => u33 ((u31.2.2.1 w).2)
  exact u31.1.elim u34 u5

private lemma derive47 (p : Data) :
    ¬ p.H 3 2 → p.H 2 2 → ¬ Result p 1 3 2 1 → False := by
  intro u0 u1 u2
  have u3 : Result p 1 3 2 0 := Classical.byContradiction (fun w => derive32 p w u2)
  have u4 : p.H 1 0 := Classical.byContradiction (fun w => u3.1.elim w u0)
  have u5 : p.Q 1 2 := (u3.2.2.1 u4).1
  have u6 : p.F 1 2 3 true := p.own 1 2 3 (by decide) u5
  have u7 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u8 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u7
  have u9 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u10 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u9
  have u11 : p.F 3 2 0 false := p.other 3 2 0 (by decide) u0
  have u12 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u13 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u12
  have u14 : p.F 3 2 1 false := p.other 3 2 1 (by decide) u0
  have u15 : ¬ Result p 1 2 2 0 := fun w => w.2.1 u4 u1
  have u16 : ¬ p.F 3 0 1 true := fun w => u15 (p.split 1 2 0 3 2 0 3 1 t12 f2031 u8 u13 u14 w)
  have u17 : ¬ p.L 3 0 1 := fun w => u16 (p.via 3 0 1 true (by decide) w)
  have u18 : p.F 3 1 0 true := p.via 3 1 0 true (by decide) ((p.rev 3 1 0 (by decide)).mpr u17)
  have u19 : Result p 1 2 2 1 := p.split 1 2 0 3 2 1 3 0 t12 f2130 u8 u10 u11 u18
  have u20 : ¬ p.H 1 1 := fun w => u19.2.1 w u1
  have u21 : p.F 1 1 3 false := p.other 1 1 3 (by decide) u20
  have u22 : Result p 0 2 2 1 := p.split 0 2 1 3 2 1 3 0 t02 f2130 u6 u21 u11 u18
  have u23 : ¬ p.H 0 1 := fun w => u22.2.1 w u1
  have u24 : p.F 0 0 3 true := p.via 0 0 3 true (by decide) u12
  have u25 : p.Q 2 1 := (u19.2.2.2 u1).1
  have u26 : p.F 2 1 0 true := p.own 2 1 0 (by decide) u25
  have u27 : ¬ p.F 2 2 0 false := fun w => u2 (p.split 1 3 0 2 2 1 3 0 t13 f2130 u8 u10 w u26)
  have u28 : p.L 2 0 2 := Classical.byContradiction (fun w => u27 (p.via 2 2 0 false (by decide) ((p.rev 2 2 0 (by decide)).mpr w)))
  have u29 : p.F 2 0 2 false := p.via 2 0 2 false (by decide) u28
  have u30 : p.F 2 1 2 true := p.own 2 1 2 (by decide) u25
  have u31 : Result p 1 3 0 1 := p.split 1 3 0 2 0 1 3 2 t13 f0132 u24 u10 u29 u30
  have u32 : p.H 3 0 := Classical.byContradiction (fun w => u31.1.elim u20 w)
  have u33 : p.U 3 1 0 := (u31.2.2.2 u32).2
  have u34 : p.U 2 1 2 := (u19.2.2.2 u1).2
  have u35 : ¬ p.U 0 1 3 := fun w => p.miss 3 2 0 1 1 0 2 3 f3201 f1023 u33 u34 w
  have u36 : ¬ p.U 0 1 0 := fun w => u35 (p.up 0 1 0 3 w u12)
  have u37 : p.U 0 1 2 := Classical.byContradiction (fun w => p.noH 0 1 0 2 3 f1023 u23 u36 w u35)
  exact u35 (p.up 0 1 2 3 u37 u7)

private lemma derive48 (p : Data) :
    p.H 2 2 → ¬ Result p 1 3 2 1 → False := by
  intro u0 u1
  have u2 : Result p 1 3 2 0 := Classical.byContradiction (fun w => derive32 p w u1)
  have u3 : p.H 3 2 := Classical.byContradiction (fun w => derive47 p w u0 u1)
  have u4 : ¬ p.H 1 0 := fun w => u2.2.1 w u3
  have u5 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u6 : p.F 0 1 3 true := p.via 0 1 3 true (by decide) u5
  have u7 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u8 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u7
  have u9 : p.F 3 1 2 false := Classical.byContradiction (fun w => derive43 p w u1)
  have u10 : p.Q 3 0 := (u2.2.2.2 u3).1
  have u11 : p.F 3 0 2 true := p.own 3 0 2 (by decide) u10
  have u12 : Result p 1 2 1 0 := p.split 1 2 0 3 1 0 3 2 t12 f1032 u6 u8 u9 u11
  have u13 : p.H 2 1 := Classical.byContradiction (fun w => u12.1.elim u4 w)
  have u14 : p.U 2 0 1 := (u12.2.2.2 u13).2
  have u15 : p.U 3 0 2 := (u2.2.2.2 u3).2
  have u16 : ¬ p.U 0 0 3 := fun w => p.miss 2 3 0 1 0 1 2 3 f2301 f0123 u14 u15 w
  have u17 : ¬ p.U 0 0 1 := fun w => u16 (p.up 0 0 1 3 w u5)
  have u18 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u19 : ¬ p.U 0 0 2 := fun w => u16 (p.up 0 0 2 3 w u18)
  have u20 : p.H 0 0 := Classical.byContradiction (fun w => p.noH 0 0 1 2 3 f0123 w u17 u19 u16)
  have u21 : p.F 1 0 3 false := p.other 1 0 3 (by decide) u4
  have u22 : ¬ Result p 0 2 1 0 := fun w => w.2.1 u20 u13
  have u23 : ¬ p.F 1 1 3 true := fun w => u22 (p.split 0 2 1 3 1 0 3 2 t02 f1032 w u21 u9 u11)
  have u24 : ¬ p.L 1 1 3 := fun w => u23 (p.via 1 1 3 true (by decide) w)
  have u25 : p.F 1 3 1 true := p.via 1 3 1 true (by decide) ((p.rev 1 3 1 (by decide)).mpr u24)
  have u26 : ¬ p.F 3 3 2 false := fun w => derive19 p w u20 u4 u11 u25
  have u27 : p.L 3 2 3 := Classical.byContradiction (fun w => u26 (p.via 3 3 2 false (by decide) ((p.rev 3 3 2 (by decide)).mpr w)))
  have u28 : p.U 3 0 3 := p.up 3 0 2 3 u15 u27
  have u29 : ¬ p.U 1 0 2 := fun w => p.miss 2 1 3 0 0 1 2 3 f2130 f0123 u14 w u28
  have u30 : ¬ p.U 1 0 3 := fun w => p.miss 2 3 1 0 0 1 2 3 f2310 f0123 u14 u15 w
  have u31 : p.U 1 0 1 := Classical.byContradiction (fun w => p.noH 1 0 1 2 3 f0123 u4 w u29 u30)
  have u32 : ¬ p.L 1 1 2 := fun w => u29 (p.up 1 0 1 2 u31 w)
  have u33 : p.F 1 0 1 false := p.other 1 0 1 (by decide) u4
  have u34 : p.F 3 2 3 false := p.via 3 2 3 false (by decide) u27
  have u35 : p.F 3 0 3 true := p.own 3 0 3 (by decide) u10
  have u36 : ¬ Result p 0 2 2 0 := fun w => w.2.1 u20 u0
  have u37 : ¬ p.F 1 2 1 true := fun w => u36 (p.split 0 2 1 3 2 0 1 3 t02 f2013 w u33 u34 u35)
  exact u37 (p.via 1 2 1 true (by decide) ((p.rev 1 2 1 (by decide)).mpr u32))

private lemma derive49 (p : Data) :
    ¬ Result p 1 3 2 1 → False := by
  intro u0
  have u1 : Result p 1 3 2 0 := Classical.byContradiction (fun w => derive32 p w u0)
  have u2 : ¬ p.H 2 2 := fun w => derive48 p w u0
  have u3 : p.F 3 1 2 false := Classical.byContradiction (fun w => derive43 p w u0)
  have u4 : ¬ p.H 3 2 := fun w => derive44 p w u2 u3 u1
  have u5 : p.H 1 0 := Classical.byContradiction (fun w => u1.1.elim w u4)
  have u6 : p.Q 1 2 := (u1.2.2.1 u5).1
  have u7 : p.F 1 2 1 true := p.own 1 2 1 (by decide) u6
  have u8 : p.F 1 2 0 true := p.own 1 2 0 (by decide) u6
  have u9 : p.F 2 2 3 false := p.other 2 2 3 (by decide) u2
  have u10 : ¬ p.U 0 2 3 := fun w => derive46 p u2 w u0
  have u11 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u12 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u11
  have u13 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u14 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u13
  have u15 : p.F 2 2 0 false := p.other 2 2 0 (by decide) u2
  have u16 : ¬ p.F 2 1 0 true := fun w => u0 (p.split 1 3 0 2 2 1 3 0 t13 f2130 u12 u14 u15 w)
  have u17 : p.L 2 0 1 := Classical.byContradiction (fun w => u16 (p.via 2 1 0 true (by decide) ((p.rev 2 1 0 (by decide)).mpr w)))
  have u18 : p.F 2 0 1 true := p.via 2 0 1 true (by decide) u17
  have u19 : p.F 2 2 1 false := p.other 2 2 1 (by decide) u2
  have u20 : p.F 1 2 3 true := p.own 1 2 3 (by decide) u6
  have u21 : ¬ p.F 2 3 1 true := fun w => derive41 p u10 u4 u18 u19 u20 u8 w
  have u22 : p.L 2 1 3 := Classical.byContradiction (fun w => u21 (p.via 2 3 1 true (by decide) ((p.rev 2 3 1 (by decide)).mpr w)))
  have u23 : p.F 2 1 3 true := p.via 2 1 3 true (by decide) u22
  have u24 : ¬ p.U 0 2 1 := fun w => u10 (p.up 0 2 1 3 w u13)
  have u25 : ¬ Result p 0 3 2 1 := fun w => derive45 p w u4 u24
  have u26 : ¬ p.F 1 1 0 false := fun w => u25 (p.split 0 3 1 2 2 1 0 3 t03 f2103 u8 w u9 u23)
  have u27 : p.L 1 0 1 := Classical.byContradiction (fun w => u26 (p.via 1 1 0 false (by decide) ((p.rev 1 1 0 (by decide)).mpr w)))
  have u28 : p.F 1 0 1 false := p.via 1 0 1 false (by decide) u27
  have u29 : p.L 2 0 3 := p.trans 2 0 1 3 u17 u22
  have u30 : p.F 2 0 3 true := p.via 2 0 3 true (by decide) u29
  have u31 : Result p 0 3 2 0 := p.split 0 3 1 2 2 0 1 3 t03 f2013 u7 u28 u9 u30
  have u32 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u33 : ¬ p.U 0 2 0 := fun w => u10 (p.up 0 2 0 3 w u32)
  have u34 : ¬ p.H 0 0 := fun w => u33 ((u31.2.2.1 w).2)
  exact u31.1.elim u34 u4

private lemma derive50 (p : Data) :
    p.U 0 2 3 → ¬ p.L 3 0 3 → ¬ p.H 3 2 → p.U 1 2 0 → False := by
  intro u0 u1 u2 u3
  have u4 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u5 : p.H 1 1 := Classical.byContradiction (fun w => u4.1.elim w u2)
  have u6 : p.U 1 2 1 := (u4.2.2.1 u5).2
  have u7 : ¬ p.U 3 2 0 := fun w => p.miss 3 1 0 2 2 0 1 3 f3102 f2013 w u6 u0
  have u8 : ¬ p.U 3 2 1 := fun w => p.miss 1 3 0 2 2 0 1 3 f1302 f2013 u3 w u0
  have u9 : ¬ p.U 3 2 3 := fun w => u7 (p.up 3 2 3 0 w ((p.rev 3 3 0 (by decide)).mpr u1))
  exact p.noH 3 2 0 1 3 f2013 u2 u7 u8 u9

private lemma derive51 (p : Data) :
    p.L 2 0 1 → ¬ p.U 0 2 3 → p.F 2 2 1 false → ¬ p.H 3 2 → ¬ p.L 2 0 3 → False := by
  intro u0 u1 u2 u3 u4
  have u5 : p.F 2 0 1 true := p.via 2 0 1 true (by decide) u0
  have u6 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u7 : p.H 1 1 := Classical.byContradiction (fun w => u6.1.elim w u3)
  have u8 : p.Q 1 2 := (u6.2.2.1 u7).1
  have u9 : p.F 1 2 3 true := p.own 1 2 3 (by decide) u8
  have u10 : p.F 1 2 0 true := p.own 1 2 0 (by decide) u8
  have u11 : ¬ p.L 2 1 3 := fun w => u4 (p.trans 2 0 1 3 u0 w)
  have u12 : p.F 2 3 1 true := p.via 2 3 1 true (by decide) ((p.rev 2 3 1 (by decide)).mpr u11)
  exact derive41 p u1 u3 u5 u2 u9 u10 u12

private lemma derive52 (p : Data) :
    Result p 0 2 2 3 → ¬ p.U 0 2 3 → ¬ p.H 2 2 → False := by
  intro u0 u1 u2
  have u3 : p.H 0 3 := Classical.byContradiction (fun w => u0.1.elim w u2)
  exact u1 ((u0.2.2.1 u3).2)

private lemma derive53 (p : Data) :
    p.F 1 0 1 false → ¬ Result p 0 2 2 0 → ¬ p.H 2 2 → p.U 1 2 0 → ¬ p.H 3 2 → ¬ Result p 0 3 2 0 → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u7 : p.H 1 1 := Classical.byContradiction (fun w => u6.1.elim w u4)
  have u8 : p.Q 1 2 := (u6.2.2.1 u7).1
  have u9 : p.F 1 2 3 true := p.own 1 2 3 (by decide) u8
  have u10 : p.F 1 2 1 true := p.own 1 2 1 (by decide) u8
  have u11 : p.F 3 2 0 false := p.other 3 2 0 (by decide) u4
  have u12 : p.F 3 2 3 false := p.other 3 2 3 (by decide) u4
  have u13 : ¬ p.F 3 0 3 true := fun w => u1 (p.split 0 2 1 3 2 0 1 3 t02 f2013 u10 u0 u12 w)
  have u14 : ¬ p.L 3 0 3 := fun w => u13 (p.via 3 0 3 true (by decide) w)
  have u15 : p.F 3 3 0 true := p.via 3 3 0 true (by decide) ((p.rev 3 3 0 (by decide)).mpr u14)
  have u16 : ¬ p.U 0 2 3 := fun w => derive50 p w u14 u4 u3
  have u17 : ¬ Result p 0 2 2 3 := fun w => derive52 p w u16 u2
  have u18 : ¬ p.F 1 3 1 false := fun w => u17 (p.split 0 2 1 3 2 3 1 0 t02 f2310 u10 w u11 u15)
  have u19 : p.L 1 1 3 := Classical.byContradiction (fun w => u18 (p.via 1 3 1 false (by decide) ((p.rev 1 3 1 (by decide)).mpr w)))
  have u20 : p.F 1 1 3 false := p.via 1 1 3 false (by decide) u19
  have u21 : p.F 2 2 0 false := p.other 2 2 0 (by decide) u2
  have u22 : p.F 2 2 1 false := p.other 2 2 1 (by decide) u2
  have u23 : p.F 2 2 3 false := p.other 2 2 3 (by decide) u2
  have u24 : ¬ p.F 2 0 3 true := fun w => u5 (p.split 0 3 1 2 2 0 1 3 t03 f2013 u10 u0 u23 w)
  have u25 : ¬ p.L 2 0 3 := fun w => u24 (p.via 2 0 3 true (by decide) w)
  have u26 : ¬ p.L 2 0 1 := fun w => derive51 p w u16 u22 u4 u25
  have u27 : p.F 2 1 0 true := p.via 2 1 0 true (by decide) ((p.rev 2 1 0 (by decide)).mpr u26)
  have u28 : Result p 0 3 2 1 := p.split 0 3 1 2 2 1 3 0 t03 f2130 u9 u20 u21 u27
  have u29 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u30 : ¬ p.U 0 2 1 := fun w => u16 (p.up 0 2 1 3 w u29)
  have u31 : ¬ p.H 0 1 := fun w => u30 ((u28.2.2.1 w).2)
  exact u28.1.elim u31 u4

private lemma derive54 (p : Data) :
    ¬ p.U 0 2 3 → ¬ p.L 1 0 1 → p.F 2 2 0 false → ¬ p.H 3 2 → p.F 2 2 1 false → p.F 2 2 3 false → False := by
  intro u0 u1 u2 u3 u4 u5
  have u6 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u7 : p.H 1 1 := Classical.byContradiction (fun w => u6.1.elim w u3)
  have u8 : p.Q 1 2 := (u6.2.2.1 u7).1
  have u9 : p.F 1 2 3 true := p.own 1 2 3 (by decide) u8
  have u10 : p.F 1 2 0 true := p.own 1 2 0 (by decide) u8
  have u11 : p.F 1 1 0 false := p.via 1 1 0 false (by decide) ((p.rev 1 1 0 (by decide)).mpr u1)
  have u12 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u13 : ¬ p.U 0 2 1 := fun w => u0 (p.up 0 2 1 3 w u12)
  have u14 : ¬ Result p 0 3 2 1 := fun w => derive45 p w u3 u13
  have u15 : ¬ p.F 2 1 3 true := fun w => u14 (p.split 0 3 1 2 2 1 0 3 t03 f2103 u10 u11 u5 w)
  have u16 : ¬ p.L 2 1 3 := fun w => u15 (p.via 2 1 3 true (by decide) w)
  have u17 : p.F 2 3 1 true := p.via 2 3 1 true (by decide) ((p.rev 2 3 1 (by decide)).mpr u16)
  have u18 : ¬ Result p 0 3 2 3 := fun w => derive38 p w u0 u3
  have u19 : ¬ p.F 1 3 0 false := fun w => u18 (p.split 0 3 1 2 2 3 0 1 t03 f2301 u10 w u4 u17)
  have u20 : p.L 1 0 3 := Classical.byContradiction (fun w => u19 (p.via 1 3 0 false (by decide) ((p.rev 1 3 0 (by decide)).mpr w)))
  have u21 : p.L 1 1 3 := Classical.byContradiction (fun w => u1 (p.trans 1 0 3 1 u20 ((p.rev 1 3 1 (by decide)).mpr w)))
  have u22 : p.F 1 1 3 false := p.via 1 1 3 false (by decide) u21
  have u23 : ¬ p.F 2 0 1 true := fun w => derive41 p u0 u3 w u4 u9 u10 u17
  have u24 : ¬ p.L 2 0 1 := fun w => u23 (p.via 2 0 1 true (by decide) w)
  have u25 : p.F 2 1 0 true := p.via 2 1 0 true (by decide) ((p.rev 2 1 0 (by decide)).mpr u24)
  have u26 : Result p 0 3 2 1 := p.split 0 3 1 2 2 1 3 0 t03 f2130 u9 u22 u2 u25
  have u27 : ¬ p.H 0 1 := fun w => u13 ((u26.2.2.1 w).2)
  exact u26.1.elim u27 u3

private lemma derive55 (p : Data) :
    ¬ p.L 1 0 1 → p.U 1 2 0 → ¬ p.H 3 2 → ¬ p.H 2 2 → False := by
  intro u0 u1 u2 u3
  have u4 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u5 : p.H 1 1 := Classical.byContradiction (fun w => u4.1.elim w u2)
  have u6 : p.Q 1 2 := (u4.2.2.1 u5).1
  have u7 : p.F 1 2 0 true := p.own 1 2 0 (by decide) u6
  have u8 : p.F 1 1 0 false := p.via 1 1 0 false (by decide) ((p.rev 1 1 0 (by decide)).mpr u0)
  have u9 : p.F 2 2 3 false := p.other 2 2 3 (by decide) u3
  have u10 : p.U 1 2 1 := (u4.2.2.1 u5).2
  have u11 : p.F 2 2 0 false := p.other 2 2 0 (by decide) u3
  have u12 : p.F 2 2 1 false := p.other 2 2 1 (by decide) u3
  have u13 : p.U 0 2 3 := Classical.byContradiction (fun w => derive54 p w u0 u11 u2 u12 u9)
  have u14 : ¬ p.U 2 2 0 := fun w => p.miss 2 1 0 3 2 0 1 3 f2103 f2013 w u10 u13
  have u15 : ¬ p.U 2 2 1 := fun w => p.miss 1 2 0 3 2 0 1 3 f1203 f2013 u1 w u13
  have u16 : p.U 2 2 3 := Classical.byContradiction (fun w => p.noH 2 2 0 1 3 f2013 u3 u14 u15 w)
  have u17 : p.L 2 1 3 := Classical.byContradiction (fun w => u15 (p.up 2 2 3 1 u16 ((p.rev 2 3 1 (by decide)).mpr w)))
  have u18 : p.F 2 1 3 true := p.via 2 1 3 true (by decide) u17
  have u19 : ¬ p.U 3 2 0 := fun w => p.miss 3 1 0 2 2 0 1 3 f3102 f2013 w u10 u13
  have u20 : ¬ p.U 3 2 1 := fun w => p.miss 1 3 0 2 2 0 1 3 f1302 f2013 u1 w u13
  have u21 : p.U 3 2 3 := Classical.byContradiction (fun w => p.noH 3 2 0 1 3 f2013 u2 u19 u20 w)
  have u22 : ¬ p.U 0 2 1 := fun w => p.miss 1 0 3 2 2 0 1 3 f1032 f2013 u1 w u21
  have u23 : ¬ Result p 0 3 2 1 := fun w => derive45 p w u2 u22
  exact u23 (p.split 0 3 1 2 2 1 0 3 t03 f2103 u7 u8 u9 u18)

private lemma derive56 (p : Data) :
    p.U 0 2 3 → p.U 1 2 0 → ¬ p.H 3 2 → ¬ p.H 2 2 → False := by
  intro u0 u1 u2 u3
  have u4 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive46 p u3 u0 w)
  have u5 : p.H 1 1 := Classical.byContradiction (fun w => u4.1.elim w u2)
  have u6 : p.Q 1 2 := (u4.2.2.1 u5).1
  have u7 : p.F 1 2 1 true := p.own 1 2 1 (by decide) u6
  have u8 : p.L 1 0 1 := Classical.byContradiction (fun w => derive55 p w u1 u2 u3)
  have u9 : p.F 1 0 1 false := p.via 1 0 1 false (by decide) u8
  have u10 : p.F 3 2 3 false := p.other 3 2 3 (by decide) u2
  have u11 : p.L 3 0 3 := Classical.byContradiction (fun w => derive50 p u0 w u2 u1)
  have u12 : p.F 3 0 3 true := p.via 3 0 3 true (by decide) u11
  have u13 : Result p 0 2 2 0 := p.split 0 2 1 3 2 0 1 3 t02 f2013 u7 u9 u10 u12
  have u14 : p.H 0 0 := Classical.byContradiction (fun w => u13.1.elim w u3)
  have u15 : p.U 1 2 1 := p.up 1 2 0 1 u1 u8
  have u16 : ¬ p.U 3 2 0 := fun w => p.miss 3 1 0 2 2 0 1 3 f3102 f2013 w u15 u0
  have u17 : ¬ p.U 3 2 1 := fun w => p.miss 1 3 0 2 2 0 1 3 f1302 f2013 u1 w u0
  have u18 : p.U 3 2 3 := Classical.byContradiction (fun w => p.noH 3 2 0 1 3 f2013 u2 u16 u17 w)
  have u19 : ¬ p.U 0 2 0 := fun w => p.miss 0 1 3 2 2 0 1 3 f0132 f2013 w u15 u18
  exact u19 ((u13.2.2.1 u14).2)

private lemma derive57 (p : Data) :
    Result p 0 2 2 0 → ¬ p.U 0 2 0 → ¬ p.H 2 2 → False := by
  intro u0 u1 u2
  have u3 : p.H 0 0 := Classical.byContradiction (fun w => u0.1.elim w u2)
  exact u1 ((u0.2.2.1 u3).2)

private lemma derive58 (p : Data) :
    p.U 1 2 0 → ¬ p.H 2 2 → ¬ p.H 3 2 → False := by
  intro u0 u1 u2
  have u3 : p.L 1 0 1 := Classical.byContradiction (fun w => derive55 p w u0 u2 u1)
  have u4 : p.F 1 0 1 false := p.via 1 0 1 false (by decide) u3
  have u5 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u6 : ¬ p.U 0 2 3 := fun w => derive56 p w u0 u2 u1
  have u7 : ¬ p.U 0 2 0 := fun w => u6 (p.up 0 2 0 3 w u5)
  have u8 : ¬ Result p 0 2 2 0 := fun w => derive57 p w u7 u1
  have u9 : Result p 0 3 2 0 := Classical.byContradiction (fun w => derive53 p u4 u8 u1 u0 u2 w)
  have u10 : ¬ p.H 0 0 := fun w => u7 ((u9.2.2.1 w).2)
  exact u9.1.elim u10 u2

private lemma derive59 (p : Data) :
    ¬ p.U 0 2 3 → ¬ p.H 2 2 → p.F 3 2 0 false → p.F 1 2 3 true → p.F 3 2 1 false → p.L 1 0 1 → p.F 1 2 1 true → p.F 3 2 3 false → False := by
  intro u0 u1 u2 u3 u4 u5 u6 u7
  have u8 : p.F 1 0 1 false := p.via 1 0 1 false (by decide) u5
  have u9 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u10 : ¬ p.U 0 2 0 := fun w => u0 (p.up 0 2 0 3 w u9)
  have u11 : ¬ Result p 0 2 2 0 := fun w => derive57 p w u10 u1
  have u12 : ¬ p.F 3 0 3 true := fun w => u11 (p.split 0 2 1 3 2 0 1 3 t02 f2013 u6 u8 u7 w)
  have u13 : ¬ p.L 3 0 3 := fun w => u12 (p.via 3 0 3 true (by decide) w)
  have u14 : p.F 3 3 0 true := p.via 3 3 0 true (by decide) ((p.rev 3 3 0 (by decide)).mpr u13)
  have u15 : ¬ Result p 0 2 2 3 := fun w => derive52 p w u0 u1
  have u16 : ¬ p.F 1 3 1 false := fun w => u15 (p.split 0 2 1 3 2 3 1 0 t02 f2310 u6 w u2 u14)
  have u17 : p.L 1 1 3 := Classical.byContradiction (fun w => u16 (p.via 1 3 1 false (by decide) ((p.rev 1 3 1 (by decide)).mpr w)))
  have u18 : p.F 1 1 3 false := p.via 1 1 3 false (by decide) u17
  have u19 : p.L 1 0 3 := p.trans 1 0 1 3 u5 u17
  have u20 : p.F 1 0 3 false := p.via 1 0 3 false (by decide) u19
  have u21 : ¬ Result p 0 2 2 0 := fun w => derive39 p w u10 u1
  have u22 : ¬ p.F 3 0 1 true := fun w => u21 (p.split 0 2 1 3 2 0 3 1 t02 f2031 u3 u20 u4 w)
  have u23 : ¬ p.L 3 0 1 := fun w => u22 (p.via 3 0 1 true (by decide) w)
  have u24 : p.F 3 1 0 true := p.via 3 1 0 true (by decide) ((p.rev 3 1 0 (by decide)).mpr u23)
  have u25 : Result p 0 2 2 1 := p.split 0 2 1 3 2 1 3 0 t02 f2130 u3 u18 u2 u24
  have u26 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u27 : ¬ p.U 0 2 1 := fun w => u0 (p.up 0 2 1 3 w u26)
  have u28 : ¬ p.H 0 1 := fun w => u27 ((u25.2.2.1 w).2)
  exact u25.1.elim u28 u1

private lemma derive60 (p : Data) :
    Result p 1 2 2 0 → ¬ p.H 2 2 → ¬ p.U 1 2 0 → False := by
  intro u0 u1 u2
  have u3 : p.H 1 0 := Classical.byContradiction (fun w => u0.1.elim w u1)
  exact u2 ((u0.2.2.1 u3).2)

private lemma derive61 (p : Data) :
    ¬ p.H 2 2 → ¬ p.H 3 2 → False := by
  intro u0 u1
  have u2 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u3 : p.H 1 1 := Classical.byContradiction (fun w => u2.1.elim w u1)
  have u4 : p.Q 1 2 := (u2.2.2.1 u3).1
  have u5 : p.F 1 2 1 true := p.own 1 2 1 (by decide) u4
  have u6 : p.U 1 2 1 := (u2.2.2.1 u3).2
  have u7 : ¬ p.U 1 2 0 := fun w => derive58 p w u0 u1
  have u8 : p.L 1 0 1 := Classical.byContradiction (fun w => u7 (p.up 1 2 1 0 u6 ((p.rev 1 1 0 (by decide)).mpr w)))
  have u9 : p.F 1 0 1 false := p.via 1 0 1 false (by decide) u8
  have u10 : p.F 3 2 3 false := p.other 3 2 3 (by decide) u1
  have u11 : p.F 3 2 0 false := p.other 3 2 0 (by decide) u1
  have u12 : p.F 1 2 3 true := p.own 1 2 3 (by decide) u4
  have u13 : p.F 3 2 1 false := p.other 3 2 1 (by decide) u1
  have u14 : p.U 0 2 3 := Classical.byContradiction (fun w => derive59 p w u0 u11 u12 u13 u8 u5 u10)
  have u15 : ¬ p.U 3 2 0 := fun w => p.miss 3 1 0 2 2 0 1 3 f3102 f2013 w u6 u14
  have u16 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u17 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u16
  have u18 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u19 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u18
  have u20 : ¬ Result p 1 2 2 0 := fun w => derive60 p w u0 u7
  have u21 : ¬ p.F 3 0 1 true := fun w => u20 (p.split 1 2 0 3 2 0 3 1 t12 f2031 u17 u19 u13 w)
  have u22 : ¬ p.L 3 0 1 := fun w => u21 (p.via 3 0 1 true (by decide) w)
  have u23 : ¬ p.U 3 2 1 := fun w => u15 (p.up 3 2 1 0 w ((p.rev 3 1 0 (by decide)).mpr u22))
  have u24 : p.U 3 2 3 := Classical.byContradiction (fun w => p.noH 3 2 0 1 3 f2013 u1 u15 u23 w)
  have u25 : p.L 3 0 3 := Classical.byContradiction (fun w => u15 (p.up 3 2 3 0 u24 ((p.rev 3 3 0 (by decide)).mpr w)))
  have u26 : p.F 3 0 3 true := p.via 3 0 3 true (by decide) u25
  have u27 : ¬ p.U 0 2 0 := fun w => p.miss 0 1 3 2 2 0 1 3 f0132 f2013 w u6 u24
  have u28 : ¬ Result p 0 2 2 0 := fun w => derive57 p w u27 u0
  exact u28 (p.split 0 2 1 3 2 0 1 3 t02 f2013 u5 u9 u10 u26)

private lemma derive62 (p : Data) :
    ¬ p.H 3 2 → False := by
  intro u0
  have u1 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u2 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u1
  have u3 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u4 : p.F 0 0 3 false := p.via 0 0 3 false (by decide) u3
  have u5 : p.F 3 2 1 false := p.other 3 2 1 (by decide) u0
  have u6 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u7 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u6
  have u8 : p.F 3 2 0 false := p.other 3 2 0 (by decide) u0
  have u9 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u10 : p.H 1 1 := Classical.byContradiction (fun w => u9.1.elim w u0)
  have u11 : p.H 2 2 := Classical.byContradiction (fun w => derive61 p w u0)
  have u12 : ¬ Result p 1 2 2 1 := fun w => w.2.1 u10 u11
  have u13 : ¬ p.F 3 1 0 true := fun w => u12 (p.split 1 2 0 3 2 1 3 0 t12 f2130 u2 u7 u8 w)
  have u14 : p.L 3 0 1 := Classical.byContradiction (fun w => u13 (p.via 3 1 0 true (by decide) ((p.rev 3 1 0 (by decide)).mpr w)))
  have u15 : p.F 3 0 1 true := p.via 3 0 1 true (by decide) u14
  have u16 : Result p 1 2 2 0 := p.split 1 2 0 3 2 0 3 1 t12 f2031 u2 u4 u5 u15
  have u17 : p.F 3 2 3 false := p.other 3 2 3 (by decide) u0
  have u18 : Result p 1 3 2 0 := Classical.byContradiction (fun w => derive26 p u16 u17 u11 w)
  have u19 : p.H 1 0 := Classical.byContradiction (fun w => u18.1.elim w u0)
  exact u16.2.1 u19 u11

private lemma derive63 (p : Data) :
    ¬ p.U 0 1 3 → ¬ p.H 0 1 → False := by
  intro u0 u1
  have u2 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u3 : ¬ p.U 0 1 0 := fun w => u0 (p.up 0 1 0 3 w u2)
  have u4 : p.U 0 1 2 := Classical.byContradiction (fun w => p.noH 0 1 0 2 3 f1023 u1 u3 w u0)
  have u5 : p.L 0 2 3 := p.order 2 3 (by decide)
  exact u0 (p.up 0 1 2 3 u4 u5)

private lemma derive64 (p : Data) :
    p.U 0 1 3 → p.F 2 1 2 true → p.U 2 1 2 → False := by
  intro u0 u1 u2
  have u3 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u4 : p.F 0 0 3 true := p.via 0 0 3 true (by decide) u3
  have u5 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u6 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u5
  have u7 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u8 : p.H 3 2 := Classical.byContradiction (fun w => derive62 p w)
  have u9 : p.U 3 1 2 := (u7.2.2.2 u8).2
  have u10 : ¬ p.U 2 1 0 := fun w => p.miss 2 3 0 1 1 0 2 3 f2301 f1023 w u9 u0
  have u11 : p.L 2 0 2 := Classical.byContradiction (fun w => u10 (p.up 2 1 2 0 u2 ((p.rev 2 2 0 (by decide)).mpr w)))
  have u12 : p.F 2 0 2 false := p.via 2 0 2 false (by decide) u11
  have u13 : Result p 1 3 0 1 := p.split 1 3 0 2 0 1 3 2 t13 f0132 u4 u6 u12 u1
  have u14 : ¬ p.H 1 1 := fun w => u7.2.1 w u8
  have u15 : p.H 3 0 := Classical.byContradiction (fun w => u13.1.elim u14 w)
  have u16 : ¬ p.U 3 1 0 := fun w => p.miss 3 2 0 1 1 0 2 3 f3201 f1023 w u2 u0
  exact u16 ((u13.2.2.2 u15).2)

private lemma derive65 (p : Data) :
    p.F 3 0 3 false → p.H 0 1 → p.F 1 0 2 true → False := by
  intro u0 u1 u2
  have u3 : p.L 0 0 2 := p.order 0 2 (by decide)
  have u4 : p.F 0 0 2 true := p.via 0 0 2 true (by decide) u3
  have u5 : p.L 0 1 2 := p.order 1 2 (by decide)
  have u6 : p.F 0 1 2 false := p.via 0 1 2 false (by decide) u5
  have u7 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u8 : p.H 3 2 := Classical.byContradiction (fun w => derive62 p w)
  have u9 : p.Q 3 1 := (u7.2.2.2 u8).1
  have u10 : p.F 3 1 3 true := p.own 3 1 3 (by decide) u9
  have u11 : Result p 1 2 0 1 := p.split 1 2 0 3 0 1 2 3 t12 f0123 u4 u6 u0 u10
  have u12 : ¬ p.H 1 1 := fun w => u7.2.1 w u8
  have u13 : p.F 1 1 2 false := p.other 1 1 2 (by decide) u12
  have u14 : Result p 0 2 0 1 := p.split 0 2 1 3 0 1 2 3 t02 f0123 u2 u13 u0 u10
  have u15 : ¬ p.H 2 0 := fun w => u14.2.1 u1 w
  exact u11.1.elim u12 u15

private lemma derive66 (p : Data) :
    p.F 3 2 0 false → p.F 3 2 3 false → p.H 2 2 → False := by
  intro u0 u1 u2
  have u3 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive48 p u2 w)
  have u4 : p.H 3 2 := Classical.byContradiction (fun w => derive62 p w)
  have u5 : ¬ p.H 1 1 := fun w => u3.2.1 w u4
  have u6 : p.F 1 1 3 false := p.other 1 1 3 (by decide) u5
  have u7 : p.Q 3 1 := (u3.2.2.2 u4).1
  have u8 : p.F 3 1 0 true := p.own 3 1 0 (by decide) u7
  have u9 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u10 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u9
  have u11 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u12 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u11
  have u13 : Result p 1 2 2 1 := p.split 1 2 0 3 2 1 3 0 t12 f2130 u10 u12 u0 u8
  have u14 : p.Q 2 1 := (u13.2.2.2 u2).1
  have u15 : p.F 2 1 2 true := p.own 2 1 2 (by decide) u14
  have u16 : p.U 2 1 2 := (u13.2.2.2 u2).2
  have u17 : ¬ p.U 0 1 3 := fun w => derive64 p w u15 u16
  have u18 : p.H 0 1 := Classical.byContradiction (fun w => derive63 p u17 w)
  have u19 : ¬ Result p 0 2 2 1 := fun w => w.2.1 u18 u2
  have u20 : ¬ p.F 1 2 3 true := fun w => u19 (p.split 0 2 1 3 2 1 3 0 t02 f2130 w u6 u0 u8)
  have u21 : ¬ p.L 1 2 3 := fun w => u20 (p.via 1 2 3 true (by decide) w)
  have u22 : p.F 1 3 2 true := p.via 1 3 2 true (by decide) ((p.rev 1 3 2 (by decide)).mpr u21)
  have u23 : p.F 1 1 2 false := p.other 1 1 2 (by decide) u5
  have u24 : p.F 1 1 0 false := p.other 1 1 0 (by decide) u5
  have u25 : p.F 3 1 3 true := p.own 3 1 3 (by decide) u7
  have u26 : ¬ Result p 0 2 2 1 := fun w => w.2.1 u18 u2
  have u27 : ¬ p.F 1 2 0 true := fun w => u26 (p.split 0 2 1 3 2 1 0 3 t02 f2103 w u24 u1 u25)
  have u28 : p.L 1 0 2 := Classical.byContradiction (fun w => u27 (p.via 1 2 0 true (by decide) ((p.rev 1 2 0 (by decide)).mpr w)))
  have u29 : p.F 1 0 2 true := p.via 1 0 2 true (by decide) u28
  have u30 : ¬ p.F 3 0 3 false := fun w => derive65 p w u18 u29
  have u31 : ¬ p.L 3 0 3 := fun w => u30 (p.via 3 0 3 false (by decide) w)
  have u32 : p.F 3 3 0 false := p.via 3 3 0 false (by decide) ((p.rev 3 3 0 (by decide)).mpr u31)
  have u33 : Result p 0 2 3 1 := p.split 0 2 1 3 3 1 2 0 t02 f3120 u22 u23 u32 u8
  have u34 : p.Q 0 3 := (u33.2.2.1 u18).1
  have u35 : p.F 0 3 2 true := p.own 0 3 2 (by decide) u34
  have u36 : p.L 0 1 2 := p.order 1 2 (by decide)
  have u37 : p.F 0 1 2 false := p.via 0 1 2 false (by decide) u36
  have u38 : ¬ p.H 2 3 := fun w => u33.2.1 u18 w
  have u39 : ¬ Result p 1 2 3 1 := fun w => w.1.elim u5 u38
  exact u39 (p.split 1 2 0 3 3 1 2 0 t12 f3120 u35 u37 u32 u8)

private lemma derive67 (p : Data) :
    p.F 3 2 3 false → p.H 2 2 → False := by
  intro u0 u1
  have u2 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive48 p u1 w)
  have u3 : p.H 3 2 := Classical.byContradiction (fun w => derive62 p w)
  have u4 : ¬ p.H 1 1 := fun w => u2.2.1 w u3
  have u5 : p.F 1 1 0 false := p.other 1 1 0 (by decide) u4
  have u6 : p.Q 3 1 := (u2.2.2.2 u3).1
  have u7 : p.F 3 1 3 true := p.own 3 1 3 (by decide) u6
  have u8 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u9 : p.F 0 0 3 true := p.via 0 0 3 true (by decide) u8
  have u10 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u11 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u10
  have u12 : ¬ p.F 3 2 0 false := fun w => derive66 p w u0 u1
  have u13 : p.L 3 0 2 := Classical.byContradiction (fun w => u12 (p.via 3 2 0 false (by decide) ((p.rev 3 2 0 (by decide)).mpr w)))
  have u14 : p.F 3 0 2 false := p.via 3 0 2 false (by decide) u13
  have u15 : p.F 3 1 2 true := p.own 3 1 2 (by decide) u6
  have u16 : Result p 1 2 0 1 := p.split 1 2 0 3 0 1 3 2 t12 f0132 u9 u11 u14 u15
  have u17 : p.H 2 0 := Classical.byContradiction (fun w => u16.1.elim u4 w)
  have u18 : p.U 2 1 0 := (u16.2.2.2 u17).2
  have u19 : p.U 3 1 2 := (u2.2.2.2 u3).2
  have u20 : ¬ p.U 0 1 3 := fun w => p.miss 2 3 0 1 1 0 2 3 f2301 f1023 u18 u19 w
  have u21 : p.H 0 1 := Classical.byContradiction (fun w => derive63 p u20 w)
  have u22 : ¬ Result p 0 2 2 1 := fun w => w.2.1 u21 u1
  have u23 : ¬ p.F 1 2 0 true := fun w => u22 (p.split 0 2 1 3 2 1 0 3 t02 f2103 w u5 u0 u7)
  have u24 : p.L 1 0 2 := Classical.byContradiction (fun w => u23 (p.via 1 2 0 true (by decide) ((p.rev 1 2 0 (by decide)).mpr w)))
  have u25 : p.F 1 1 3 false := p.other 1 1 3 (by decide) u4
  have u26 : ¬ Result p 0 2 0 1 := fun w => w.2.1 u21 u17
  have u27 : ¬ p.F 1 0 3 true := fun w => u26 (p.split 0 2 1 3 0 1 3 2 t02 f0132 w u25 u14 u15)
  have u28 : ¬ p.L 1 0 3 := fun w => u27 (p.via 1 0 3 true (by decide) w)
  have u29 : ¬ p.L 1 2 3 := fun w => u28 (p.trans 1 0 2 3 u24 w)
  have u30 : p.F 1 3 2 true := p.via 1 3 2 true (by decide) ((p.rev 1 3 2 (by decide)).mpr u29)
  have u31 : p.F 1 1 2 false := p.other 1 1 2 (by decide) u4
  have u32 : p.F 1 0 2 true := p.via 1 0 2 true (by decide) u24
  have u33 : ¬ p.F 3 0 3 false := fun w => derive65 p w u21 u32
  have u34 : ¬ p.L 3 0 3 := fun w => u33 (p.via 3 0 3 false (by decide) w)
  have u35 : p.F 3 3 0 false := p.via 3 3 0 false (by decide) ((p.rev 3 3 0 (by decide)).mpr u34)
  have u36 : p.F 3 1 0 true := p.own 3 1 0 (by decide) u6
  have u37 : Result p 0 2 3 1 := p.split 0 2 1 3 3 1 2 0 t02 f3120 u30 u31 u35 u36
  have u38 : p.Q 0 3 := (u37.2.2.1 u21).1
  have u39 : p.F 0 3 2 true := p.own 0 3 2 (by decide) u38
  have u40 : p.L 0 1 2 := p.order 1 2 (by decide)
  have u41 : p.F 0 1 2 false := p.via 0 1 2 false (by decide) u40
  have u42 : ¬ p.H 2 3 := fun w => u37.2.1 u21 w
  have u43 : ¬ Result p 1 2 3 1 := fun w => w.1.elim u4 u42
  exact u43 (p.split 1 2 0 3 3 1 2 0 t12 f3120 u39 u41 u35 u36)

private lemma derive68 (p : Data) :
    Result p 0 2 3 1 → p.F 3 3 0 false → p.H 0 1 → False := by
  intro u0 u1 u2
  have u3 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u4 : p.H 3 2 := Classical.byContradiction (fun w => derive62 p w)
  have u5 : p.Q 3 1 := (u3.2.2.2 u4).1
  have u6 : p.Q 0 3 := (u0.2.2.1 u2).1
  have u7 : p.F 0 3 2 true := p.own 0 3 2 (by decide) u6
  have u8 : p.L 0 1 2 := p.order 1 2 (by decide)
  have u9 : p.F 0 1 2 false := p.via 0 1 2 false (by decide) u8
  have u10 : ¬ p.H 1 1 := fun w => u3.2.1 w u4
  have u11 : ¬ p.H 2 3 := fun w => u0.2.1 u2 w
  have u12 : ¬ Result p 1 2 3 1 := fun w => w.1.elim u10 u11
  have u13 : ¬ p.F 3 1 0 true := fun w => u12 (p.split 1 2 0 3 3 1 2 0 t12 f3120 u7 u9 u1 w)
  exact u13 (p.own 3 1 0 (by decide) u5)

private lemma derive69 (p : Data) :
    Result p 1 2 3 1 → p.F 1 0 3 true → ¬ Result p 0 3 0 1 → p.F 3 3 0 false → p.H 0 1 → False := by
  intro u0 u1 u2 u3 u4
  have u5 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u6 : p.H 3 2 := Classical.byContradiction (fun w => derive62 p w)
  have u7 : ¬ p.H 1 1 := fun w => u5.2.1 w u6
  have u8 : p.F 1 1 2 false := p.other 1 1 2 (by decide) u7
  have u9 : p.Q 3 1 := (u5.2.2.2 u6).1
  have u10 : p.F 3 1 0 true := p.own 3 1 0 (by decide) u9
  have u11 : p.H 2 3 := Classical.byContradiction (fun w => u0.1.elim u7 w)
  have u12 : ¬ Result p 0 2 3 1 := fun w => w.2.1 u4 u11
  have u13 : ¬ p.F 1 3 2 true := fun w => u12 (p.split 0 2 1 3 3 1 2 0 t02 f3120 w u8 u3 u10)
  have u14 : p.L 1 2 3 := Classical.byContradiction (fun w => u13 (p.via 1 3 2 true (by decide) ((p.rev 1 3 2 (by decide)).mpr w)))
  have u15 : p.F 1 2 3 true := p.via 1 2 3 true (by decide) u14
  have u16 : p.F 1 1 3 false := p.other 1 1 3 (by decide) u7
  have u17 : p.Q 2 1 := (u0.2.2.2 u11).1
  have u18 : p.F 2 1 2 true := p.own 2 1 2 (by decide) u17
  have u19 : ¬ p.F 2 0 2 false := fun w => u2 (p.split 0 3 1 2 0 1 3 2 t03 f0132 u1 u16 w u18)
  have u20 : ¬ p.L 2 0 2 := fun w => u19 (p.via 2 0 2 false (by decide) w)
  have u21 : p.F 2 2 0 false := p.via 2 2 0 false (by decide) ((p.rev 2 2 0 (by decide)).mpr u20)
  have u22 : p.F 2 1 0 true := p.own 2 1 0 (by decide) u17
  have u23 : ¬ Result p 0 3 2 1 := fun w => w.2.1 u4 u6
  exact u23 (p.split 0 3 1 2 2 1 3 0 t03 f2130 u15 u16 u21 u22)

private lemma derive70 (p : Data) :
    ¬ p.F 3 0 3 false → p.H 0 1 → ¬ Result p 0 2 2 1 → p.F 3 3 2 false → False := by
  intro u0 u1 u2 u3
  have u4 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u5 : p.H 3 2 := Classical.byContradiction (fun w => derive62 p w)
  have u6 : ¬ p.H 1 1 := fun w => u4.2.1 w u5
  have u7 : p.F 1 1 0 false := p.other 1 1 0 (by decide) u6
  have u8 : p.Q 3 1 := (u4.2.2.2 u5).1
  have u9 : p.F 3 1 2 true := p.own 3 1 2 (by decide) u8
  have u10 : ¬ p.L 3 0 3 := fun w => u0 (p.via 3 0 3 false (by decide) w)
  have u11 : p.F 3 3 0 false := p.via 3 3 0 false (by decide) ((p.rev 3 3 0 (by decide)).mpr u10)
  have u12 : ¬ Result p 0 2 3 1 := fun w => derive68 p w u11 u1
  have u13 : ¬ p.F 1 3 0 true := fun w => u12 (p.split 0 2 1 3 3 1 0 2 t02 f3102 w u7 u3 u9)
  have u14 : p.L 1 0 3 := Classical.byContradiction (fun w => u13 (p.via 1 3 0 true (by decide) ((p.rev 1 3 0 (by decide)).mpr w)))
  have u15 : p.F 1 0 3 true := p.via 1 0 3 true (by decide) u14
  have u16 : p.F 1 1 3 false := p.other 1 1 3 (by decide) u6
  have u17 : p.F 1 1 2 false := p.other 1 1 2 (by decide) u6
  have u18 : p.F 3 1 0 true := p.own 3 1 0 (by decide) u8
  have u19 : p.L 0 1 2 := p.order 1 2 (by decide)
  have u20 : p.F 0 1 2 false := p.via 0 1 2 false (by decide) u19
  have u21 : p.H 3 0 := Classical.byContradiction (fun w => u0 (p.other 3 0 3 (by decide) w))
  have u22 : ¬ Result p 0 3 0 1 := fun w => w.2.1 u1 u21
  have u23 : ¬ Result p 1 2 3 1 := fun w => derive69 p w u15 u22 u11 u1
  have u24 : ¬ p.F 0 3 2 true := fun w => u23 (p.split 1 2 0 3 3 1 2 0 t12 f3120 w u20 u11 u18)
  have u25 : ¬ p.Q 0 3 := fun w => u24 (p.own 0 3 2 (by decide) w)
  have u26 : ¬ Result p 0 2 3 1 := fun w => u25 ((w.2.2.1 u1).1)
  have u27 : ¬ p.F 1 3 2 true := fun w => u26 (p.split 0 2 1 3 3 1 2 0 t02 f3120 w u17 u11 u18)
  have u28 : p.L 1 2 3 := Classical.byContradiction (fun w => u27 (p.via 1 3 2 true (by decide) ((p.rev 1 3 2 (by decide)).mpr w)))
  have u29 : p.F 1 2 3 true := p.via 1 2 3 true (by decide) u28
  have u30 : ¬ p.F 3 2 0 false := fun w => u2 (p.split 0 2 1 3 2 1 3 0 t02 f2130 u29 u16 w u18)
  have u31 : p.L 3 0 2 := Classical.byContradiction (fun w => u30 (p.via 3 2 0 false (by decide) ((p.rev 3 2 0 (by decide)).mpr w)))
  have u32 : p.F 3 0 2 false := p.via 3 0 2 false (by decide) u31
  have u33 : Result p 0 2 0 1 := p.split 0 2 1 3 0 1 3 2 t02 f0132 u15 u16 u32 u9
  have u34 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u35 : p.F 0 0 3 true := p.via 0 0 3 true (by decide) u34
  have u36 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u37 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u36
  have u38 : Result p 1 2 0 1 := p.split 1 2 0 3 0 1 3 2 t12 f0132 u35 u37 u32 u9
  have u39 : p.H 2 0 := Classical.byContradiction (fun w => u38.1.elim u6 w)
  exact u33.2.1 u1 u39

private lemma derive71 (p : Data) :
    p.L 1 0 3 → ¬ p.U 1 1 3 → ¬ p.L 1 0 2 → False := by
  intro u0 u1 u2
  have u3 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u4 : ¬ p.U 1 1 0 := fun w => u1 (p.up 1 1 0 3 w u0)
  have u5 : p.L 1 2 3 := Classical.byContradiction (fun w => u2 (p.trans 1 0 3 2 u0 ((p.rev 1 3 2 (by decide)).mpr w)))
  have u6 : ¬ p.U 1 1 2 := fun w => u1 (p.up 1 1 2 3 w u5)
  have u7 : p.H 1 1 := Classical.byContradiction (fun w => p.noH 1 1 0 2 3 f1023 w u4 u6 u1)
  have u8 : p.H 3 2 := Classical.byContradiction (fun w => derive62 p w)
  exact u3.2.1 u7 u8

private lemma derive72 (p : Data) :
    p.H 0 1 → p.H 2 2 → False := by
  intro u0 u1
  have u2 : p.L 0 0 2 := p.order 0 2 (by decide)
  have u3 : p.F 0 0 2 true := p.via 0 0 2 true (by decide) u2
  have u4 : p.L 0 1 2 := p.order 1 2 (by decide)
  have u5 : p.F 0 1 2 false := p.via 0 1 2 false (by decide) u4
  have u6 : ¬ Result p 0 2 2 1 := fun w => w.2.1 u0 u1
  have u7 : ¬ p.F 3 2 3 false := fun w => derive67 p w u1
  have u8 : ¬ p.L 3 2 3 := fun w => u7 (p.via 3 2 3 false (by decide) w)
  have u9 : p.F 3 3 2 false := p.via 3 3 2 false (by decide) ((p.rev 3 3 2 (by decide)).mpr u8)
  have u10 : p.F 3 0 3 false := Classical.byContradiction (fun w => derive70 p w u0 u6 u9)
  have u11 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive48 p u1 w)
  have u12 : p.H 3 2 := Classical.byContradiction (fun w => derive62 p w)
  have u13 : p.Q 3 1 := (u11.2.2.2 u12).1
  have u14 : p.F 3 1 3 true := p.own 3 1 3 (by decide) u13
  have u15 : Result p 1 2 0 1 := p.split 1 2 0 3 0 1 2 3 t12 f0123 u3 u5 u10 u14
  have u16 : ¬ p.H 1 1 := fun w => u11.2.1 w u12
  have u17 : p.H 2 0 := Classical.byContradiction (fun w => u15.1.elim u16 w)
  have u18 : p.U 2 1 0 := (u15.2.2.2 u17).2
  have u19 : p.U 3 1 2 := (u11.2.2.2 u12).2
  have u20 : ¬ p.U 1 1 3 := fun w => p.miss 2 3 1 0 1 0 2 3 f2310 f1023 u18 u19 w
  have u21 : ¬ p.F 1 0 2 true := fun w => derive65 p u10 u0 w
  have u22 : ¬ p.L 1 0 2 := fun w => u21 (p.via 1 0 2 true (by decide) w)
  have u23 : ¬ p.L 1 0 3 := fun w => derive71 p w u20 u22
  have u24 : p.F 1 3 0 true := p.via 1 3 0 true (by decide) ((p.rev 1 3 0 (by decide)).mpr u23)
  have u25 : p.F 1 1 0 false := p.other 1 1 0 (by decide) u16
  have u26 : p.F 3 1 2 true := p.own 3 1 2 (by decide) u13
  have u27 : Result p 0 2 3 1 := p.split 0 2 1 3 3 1 0 2 t02 f3102 u24 u25 u9 u26
  have u28 : ¬ p.H 2 3 := fun w => u27.2.1 u0 w
  have u29 : p.F 2 3 2 false := p.other 2 3 2 (by decide) u28
  have u30 : p.Q 2 1 := (u15.2.2.2 u17).1
  have u31 : p.F 2 1 2 true := p.own 2 1 2 (by decide) u30
  have u32 : ¬ p.F 3 3 0 false := fun w => derive68 p u27 w u0
  have u33 : p.H 3 3 := Classical.byContradiction (fun w => u32 (p.other 3 3 0 (by decide) w))
  have u34 : ¬ Result p 0 3 3 1 := fun w => w.2.1 u0 u33
  exact u34 (p.split 0 3 1 2 3 1 0 2 t03 f3102 u24 u25 u29 u31)

private lemma derive73 (p : Data) :
    ¬ p.L 3 0 2 → p.H 2 2 → False := by
  intro u0 u1
  have u2 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u3 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u2
  have u4 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u5 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u4
  have u6 : p.F 3 2 0 false := p.via 3 2 0 false (by decide) ((p.rev 3 2 0 (by decide)).mpr u0)
  have u7 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive48 p u1 w)
  have u8 : p.H 3 2 := Classical.byContradiction (fun w => derive62 p w)
  have u9 : p.Q 3 1 := (u7.2.2.2 u8).1
  have u10 : p.F 3 1 0 true := p.own 3 1 0 (by decide) u9
  have u11 : Result p 1 2 2 1 := p.split 1 2 0 3 2 1 3 0 t12 f2130 u3 u5 u6 u10
  have u12 : p.U 3 1 2 := (u7.2.2.2 u8).2
  have u13 : p.U 3 1 0 := p.up 3 1 2 0 u12 ((p.rev 3 2 0 (by decide)).mpr u0)
  have u14 : ¬ p.H 0 1 := fun w => derive72 p w u1
  have u15 : p.U 0 1 3 := Classical.byContradiction (fun w => derive63 p w u14)
  have u16 : ¬ p.U 2 1 2 := fun w => p.miss 3 2 0 1 1 0 2 3 f3201 f1023 u13 w u15
  exact u16 ((u11.2.2.2 u1).2)

private lemma derive74 (p : Data) :
    p.H 2 2 → False := by
  intro u0
  have u1 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u2 : p.F 0 0 3 true := p.via 0 0 3 true (by decide) u1
  have u3 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u4 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u3
  have u5 : p.L 3 0 2 := Classical.byContradiction (fun w => derive73 p w u0)
  have u6 : p.F 3 0 2 false := p.via 3 0 2 false (by decide) u5
  have u7 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive48 p u0 w)
  have u8 : p.H 3 2 := Classical.byContradiction (fun w => derive62 p w)
  have u9 : p.Q 3 1 := (u7.2.2.2 u8).1
  have u10 : p.F 3 1 2 true := p.own 3 1 2 (by decide) u9
  have u11 : Result p 1 2 0 1 := p.split 1 2 0 3 0 1 3 2 t12 f0132 u2 u4 u6 u10
  have u12 : ¬ p.H 1 1 := fun w => u7.2.1 w u8
  have u13 : p.H 2 0 := Classical.byContradiction (fun w => u11.1.elim u12 w)
  have u14 : p.U 3 1 2 := (u7.2.2.2 u8).2
  have u15 : ¬ p.H 0 1 := fun w => derive72 p w u0
  have u16 : p.U 0 1 3 := Classical.byContradiction (fun w => derive63 p w u15)
  have u17 : ¬ p.U 2 1 0 := fun w => p.miss 2 3 0 1 1 0 2 3 f2301 f1023 w u14 u16
  exact u17 ((u11.2.2.2 u13).2)

end EfJoint

open EfJoint in
theorem ef1_four_joint_deficiency (p : Data) : False := by
  have u0 : Result p 1 3 2 1 := Classical.byContradiction (fun w => derive49 p w)
  have u1 : p.H 3 2 := Classical.byContradiction (fun w => derive62 p w)
  have u2 : ¬ p.H 1 1 := fun w => u0.2.1 w u1
  have u3 : p.F 1 1 3 false := p.other 1 1 3 (by decide) u2
  have u4 : p.L 0 2 3 := p.order 2 3 (by decide)
  have u5 : p.F 0 2 3 true := p.via 0 2 3 true (by decide) u4
  have u6 : p.L 0 1 3 := p.order 1 3 (by decide)
  have u7 : p.F 0 1 3 false := p.via 0 1 3 false (by decide) u6
  have u8 : p.Q 3 1 := (u0.2.2.2 u1).1
  have u9 : p.F 3 1 0 true := p.own 3 1 0 (by decide) u8
  have u10 : ¬ p.H 2 2 := fun w => derive74 p w
  have u11 : ¬ Result p 1 2 2 1 := fun w => w.1.elim u2 u10
  have u12 : ¬ p.F 3 2 0 false := fun w => u11 (p.split 1 2 0 3 2 1 3 0 t12 f2130 u5 u7 w u9)
  have u13 : p.L 3 0 2 := Classical.byContradiction (fun w => u12 (p.via 3 2 0 false (by decide) ((p.rev 3 2 0 (by decide)).mpr w)))
  have u14 : p.F 3 0 2 false := p.via 3 0 2 false (by decide) u13
  have u15 : p.F 3 1 2 true := p.own 3 1 2 (by decide) u8
  have u16 : p.L 0 0 3 := p.order 0 3 (by decide)
  have u17 : p.F 0 0 3 true := p.via 0 0 3 true (by decide) u16
  have u18 : Result p 1 2 0 1 := p.split 1 2 0 3 0 1 3 2 t12 f0132 u17 u7 u14 u15
  have u19 : p.H 2 0 := Classical.byContradiction (fun w => u18.1.elim u2 w)
  have u20 : p.U 2 1 0 := (u18.2.2.2 u19).2
  have u21 : p.U 3 1 2 := (u0.2.2.2 u1).2
  have u22 : ¬ p.U 0 1 3 := fun w => p.miss 2 3 0 1 1 0 2 3 f2301 f1023 u20 u21 w
  have u23 : p.H 0 1 := Classical.byContradiction (fun w => derive63 p u22 w)
  have u24 : ¬ Result p 0 2 0 1 := fun w => w.2.1 u23 u19
  have u25 : ¬ p.F 1 0 3 true := fun w => u24 (p.split 0 2 1 3 0 1 3 2 t02 f0132 w u3 u14 u15)
  have u26 : ¬ p.L 1 0 3 := fun w => u25 (p.via 1 0 3 true (by decide) w)
  have u27 : p.F 1 3 0 true := p.via 1 3 0 true (by decide) ((p.rev 1 3 0 (by decide)).mpr u26)
  have u28 : p.F 1 1 0 false := p.other 1 1 0 (by decide) u2
  have u29 : p.F 2 2 3 false := p.other 2 2 3 (by decide) u10
  have u30 : p.Q 2 1 := (u18.2.2.2 u19).1
  have u31 : p.F 2 1 3 true := p.own 2 1 3 (by decide) u30
  have u32 : ¬ Result p 0 3 2 1 := fun w => w.2.1 u23 u1
  have u33 : ¬ p.F 1 2 0 true := fun w => u32 (p.split 0 3 1 2 2 1 0 3 t03 f2103 w u28 u29 u31)
  have u34 : p.L 1 0 2 := Classical.byContradiction (fun w => u33 (p.via 1 2 0 true (by decide) ((p.rev 1 2 0 (by decide)).mpr w)))
  have u35 : p.F 1 0 2 true := p.via 1 0 2 true (by decide) u34
  have u36 : ¬ p.F 3 0 3 false := fun w => derive65 p w u23 u35
  have u37 : ¬ p.L 3 0 3 := fun w => u36 (p.via 3 0 3 false (by decide) w)
  have u38 : ¬ p.L 3 2 3 := fun w => u37 (p.trans 3 0 2 3 u13 w)
  have u39 : p.F 3 3 2 false := p.via 3 3 2 false (by decide) ((p.rev 3 3 2 (by decide)).mpr u38)
  have u40 : p.F 3 3 0 false := p.via 3 3 0 false (by decide) ((p.rev 3 3 0 (by decide)).mpr u37)
  have u41 : ¬ Result p 0 2 3 1 := fun w => derive68 p w u40 u23
  exact u41 (p.split 0 2 1 3 3 1 0 2 t02 f3102 u27 u28 u39 u15)
