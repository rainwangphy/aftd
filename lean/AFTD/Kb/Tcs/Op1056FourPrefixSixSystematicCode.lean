import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056FourthPrefixResidualChecks
import AFTD.Kb.Tcs.Op1056SixCoordinateCarryCode
import AFTD.Kb.Tcs.Op1056FourthPrefixParameterPartition
import AFTD.Kb.Tcs.Op1056SparseFourPrefixSixCode
import AFTD.Kb.Tcs.Op1056SignedCheckCertificateSuppliesCode
import AFTD.Kb.Tcs.F

/-!
# op1056_four_prefix_six_systematic_code

Topic: combinatorics   Node: 3cf570bf1267

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2, Lemma 5.10 and Proposition 5.11.

For every 2≤a≤b≤c≤d<a+b+c−2, write M=a+b+c+d−3. All information triples from alphabets of sizes a,b,c admit a systematic encoding of length six with the last three alphabets of sizes d,M,2M−1. All distinct encoded triples differ in at least four positions.
-/

namespace WCPFinalSix
private theorem binary :
    ∃ F : (Fin 2 × Fin 2 × Fin 2) → Fin 6 → ℕ,
      (∀ x,F x 0=x.1.val ∧ F x 1=x.2.1.val ∧ F x 2=x.2.2.val ∧
          F x 3<2 ∧ F x 4<5 ∧ F x 5<9) ∧
      ∀ x y,x≠y → 3 < hammingDist (F x) (F y) := by
  let F (p : Fin 2 × Fin 2 × Fin 2) : Fin 6 → ℕ :=
    let x:=p.1.val
    let y:=p.2.1.val
    let z:=p.2.2.val
    ![x,y,z,(x+y+z)%2,2*((x+z)%2)+(y+z)%2,4*x+2*y+z]
  refine ⟨F,?_,?_⟩ <;> dsimp only [F] <;> decide
end WCPFinalSix

theorem op1056_four_prefix_six_systematic_code (a b c d : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hfail : d < a+b+c-2) :
    let M := a+b+c+d-3
    ∃ F : (Fin a × Fin b × Fin c) → Fin 6 → ℕ,
      (∀ x,F x 0=x.1.val ∧ F x 1=x.2.1.val ∧ F x 2=x.2.2.val ∧
        F x 3 < d ∧ F x 4 < M ∧ F x 5 < 2*M-1) ∧
      ∀ x y,x≠y → 3 < hammingDist (F x) (F y) := by
  classical
  let M := a+b+c+d-3
  have fail : d≤(a-1)+(b-1)+(c-1) := by omega
  obtain fit|sparse|rem := op1056_fourth_prefix_parameter_partition (a-1) (b-1) (c-1) d
    (by omega) (by omega) (by omega) (by omega) fail
  · obtain ⟨m,lb,cop,room⟩ := fit
    have hm : 0< m := by omega
    have budget : 2*m≤M := by dsimp [M]; rcases room with h|h <;> omega
    let sizes : Fin 3 → ℕ := ![a,b,c]
    let w (x : Fin a × Fin b × Fin c) (i : Fin 3) : Fin (sizes i) :=
      ⟨(![x.1.val,x.2.1.val,x.2.2.val] : Fin 3 → ℕ) i,by
        fin_cases i <;> first | exact x.1.isLt | exact x.2.1.isLt | exact x.2.2.isLt⟩
    have inj : Function.Injective w := by
      intro x y eq
      apply Prod.ext
      · apply Fin.ext; exact congrArg Fin.val (congrFun eq 0)
      · apply Prod.ext
        · apply Fin.ext; exact congrArg Fin.val (congrFun eq 1)
        · apply Fin.ext; exact congrArg Fin.val (congrFun eq 2)
    obtain ⟨F,hp,hr,hs⟩ := op1056_six_coordinate_carry_code sizes d m (by omega) hm cop
      (by intro i; fin_cases i <;> dsimp [sizes] <;> omega)
      (by intro i; fin_cases i <;> dsimp [sizes] <;> omega)
    refine ⟨fun x => F (w x),?_,fun x y ne => hs _ _ (fun h => ne (inj h))⟩
    intro x; obtain ⟨d1,d2,d3⟩ := hr (w x)
    exact ⟨hp (w x) 0,hp (w x) 1,hp (w x) 2,d1,d2.trans_le budget,d3.trans_le (by change 3*m≤2*M-1; omega)⟩
  · exact op1056_sparse_four_prefix_six_code a b c d ha hab hbc hcd sparse
  · obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22⟩ := op1056_fourth_prefix_residual_checks
    simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at rem
    rcases rem with ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩ | ⟨eA,eB,eC,ed⟩
    · have ea : a=2 := by omega;
      have eb : b=2 := by omega;
      have ec : c=2 := by omega;
      subst a; subst b; subst c; subst d
      exact WCPFinalSix.binary
    · have ea : a=2 := by omega;
      have eb : b=2 := by omega;
      have ec : c=2 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 1 1 1 3 6 3 11 (1) (-2) (-1) (by decide) (by decide) (by decide) v0
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=2 := by omega;
      have eb : b=2 := by omega;
      have ec : c=3 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 1 1 2 3 7 4 13 (1) (-2) (-1) (by decide) (by decide) (by decide) v1
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=2 := by omega;
      have eb : b=2 := by omega;
      have ec : c=3 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 1 1 2 4 8 3 15 (1) (-2) (-1) (by decide) (by decide) (by decide) v2
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=2 := by omega;
      have eb : b=2 := by omega;
      have ec : c=4 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 1 1 3 4 9 4 17 (1) (-2) (-1) (by decide) (by decide) (by decide) v3
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=2 := by omega;
      have eb : b=3 := by omega;
      have ec : c=3 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 1 2 2 3 8 5 15 (1) (-1) (-2) (by decide) (by decide) (by decide) v4
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=2 := by omega;
      have eb : b=3 := by omega;
      have ec : c=3 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 1 2 2 4 9 3 17 (1) (-2) (-1) (by decide) (by decide) (by decide) v5
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=2 := by omega;
      have eb : b=4 := by omega;
      have ec : c=8 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 1 3 7 8 19 3 37 (1) (-2) (-1) (by decide) (by decide) (by decide) v6
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=2 := by omega;
      have eb : b=4 := by omega;
      have ec : c=8 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 1 3 7 9 20 3 39 (1) (-2) (-1) (by decide) (by decide) (by decide) v7
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=2 := by omega;
      have eb : b=4 := by omega;
      have ec : c=9 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 1 3 8 9 21 4 41 (1) (-2) (-1) (by decide) (by decide) (by decide) v8
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=2 := by omega;
      have eb : b=5 := by omega;
      have ec : c=8 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 1 4 7 8 19 4 39 (1) (-2) (-1) (by decide) (by decide) (by decide) v9
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=2 := by omega;
      have eb : b=5 := by omega;
      have ec : c=8 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 1 4 7 9 21 4 41 (1) (-2) (-1) (by decide) (by decide) (by decide) v10
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=2 := by omega;
      have eb : b=6 := by omega;
      have ec : c=8 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 1 5 7 8 21 4 41 (1) (-2) (-1) (by decide) (by decide) (by decide) v11
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=3 := by omega;
      have eb : b=3 := by omega;
      have ec : c=3 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 2 2 2 3 9 3 17 (1) (-3) (-1) (by decide) (by decide) (by decide) v12
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=3 := by omega;
      have eb : b=3 := by omega;
      have ec : c=8 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 2 2 7 8 19 3 37 (1) (-2) (-1) (by decide) (by decide) (by decide) v13
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=3 := by omega;
      have eb : b=3 := by omega;
      have ec : c=8 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 2 2 7 9 20 3 39 (1) (-2) (-1) (by decide) (by decide) (by decide) v14
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=3 := by omega;
      have eb : b=3 := by omega;
      have ec : c=8 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 2 2 7 10 21 4 41 (1) (-2) (-1) (by decide) (by decide) (by decide) v15
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=3 := by omega;
      have eb : b=3 := by omega;
      have ec : c=9 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 2 2 8 9 21 4 41 (1) (-2) (-1) (by decide) (by decide) (by decide) v16
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=3 := by omega;
      have eb : b=4 := by omega;
      have ec : c=8 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 2 3 7 8 19 4 39 (1) (-2) (-1) (by decide) (by decide) (by decide) v17
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=3 := by omega;
      have eb : b=4 := by omega;
      have ec : c=8 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 2 3 7 9 21 4 41 (1) (-2) (-1) (by decide) (by decide) (by decide) v18
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=3 := by omega;
      have eb : b=5 := by omega;
      have ec : c=8 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 2 4 7 8 21 4 41 (1) (-2) (-1) (by decide) (by decide) (by decide) v19
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=3 := by omega;
      have eb : b=5 := by omega;
      have ec : c=14 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 2 4 13 14 33 4 65 (1) (-2) (-1) (by decide) (by decide) (by decide) v20
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=4 := by omega;
      have eb : b=4 := by omega;
      have ec : c=8 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 3 3 7 8 21 4 41 (1) (-2) (-1) (by decide) (by decide) (by decide) v21
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
    · have ea : a=4 := by omega;
      have eb : b=4 := by omega;
      have ec : c=14 := by omega;
      subst a; subst b; subst c; subst d
      obtain ⟨F,hp,hs⟩ := op1056_signed_check_certificate_supplies_code 3 3 13 14 33 4 65 (1) (-2) (-1) (by decide) (by decide) (by decide) v22
      refine ⟨F,?_,hs⟩; intro x; obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hp x
      exact ⟨h0,h1,h2,h3,h4.trans_le (by decide),h5.trans_le (by decide)⟩
