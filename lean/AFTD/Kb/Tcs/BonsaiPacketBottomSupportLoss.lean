import AFTD.Prelude

/-!
# bonsai_packet_bottom_support_loss

Topic: combinatorics   Node: bc3dfa3c2ff9

Provenance: helper lemma. OP-3598, arXiv:2612.18870, IN-2386. Experiments 69965, 69967, 69969 and 69972. Diagnostic for the equal component count case of bonsai_terminal_packet_degree_gcd.

In the normalized forest recurrence M obtained by multiplication and adjoining a root by M↦q+vM, track the first three coefficients in v and the value at v=1. The displayed two pairs of products have the indicated equalities and differences in every commutative ring. The first gives a gap in the bottom nonzero Y row of (F_A−F_B)/(Y−X) at order fourteen. In the second pair at order forty-one the maximum X exponent is absent from this row.
-/

set_option maxHeartbeats 4300000 in
set_option maxRecDepth 4200 in
theorem bonsai_packet_bottom_support_loss {R : Type} [CommRing R] (q : R) :
    let empty : R × R × R × R := (1,0,0,1)
    let cap := fun (a : R × R × R × R) => (q,a.1,a.2.1,q+a.2.2.2)
    let join := fun (a b : R × R × R × R) =>
      (a.1*b.1,a.2.1*b.1+a.1*b.2.1,
        a.2.2.1*b.1+a.2.1*b.2.1+a.1*b.2.2.1,a.2.2.2*b.2.2.2)
    (let a0 := cap empty
     let a1 := cap a0
     let a2 := cap (join a0 a1)
     let a3 := cap a2
     let a4 := cap a3
     let a5 := cap (join (join a0 a3) a4)
     let a6 := cap (join a0 a0)
     let a7 := cap (join a0 a4)
     let a8 := cap (join a1 a7)
     let A := join a0 a5
     let B := join a6 a8
     A.1=B.1 ∧ A.2.2.2=B.2.2.2 ∧
      A.2.1-B.2.1=q*(q-1)*(q^2-q-1) ∧
      A.2.2.1-B.2.2.1=q*(q^3-q^2-2*q+1)-q*(q-1)*(q^2-q-1)) ∧
    (let a0 := cap empty
     let a1 := cap a0
     let a2 := cap a1
     let a3 := cap a2
     let a4 := cap (join a3 a3)
     let a5 := cap a4
     let a6 := cap (join a0 a3)
     let a7 := cap (join a1 a1)
     let a8 := cap (join a0 a7)
     let a9 := cap a6
     let a10 := cap (join a1 a3)
     let a11 := cap a10
     let a12 := cap a11
     let a13 := cap a7
     let a14 := cap (join (join a0 a0) a3)
     let a15 := cap a13
     let A := join (join (join (join (join (join (join (join (join a0 a5) a0) a6) a0) a6) a0) a8) a0) a9
     let B := join (join (join (join (join (join (join (join (join a1 a12) a0) a13) a0) a13) a0) a14) a0) a15
     A.1=B.1 ∧ A.2.2.2=B.2.2.2 ∧
      A.2.1-B.2.1= -q^9*(q-1)^3 ∧
      A.2.2.1-B.2.2.1= -q^8*(q-1)*(2*q^3-7*q+4)) := by
  intro empty cap join
  constructor
  · dsimp only [cap,join,empty]
    refine ⟨?_,?_,?_,?_⟩ <;> ring
  · dsimp only [cap,join,empty]
    refine ⟨?_,?_,?_,?_⟩ <;> ring
