import AFTD.Prelude

/-!
# wenger_boundary_size

Topic: graphs   Node: 85e7218048c8

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Used in the pruned forest construction for prime boundary dimensions.

For p at least seven and d+2=p, every k above (2p+1)p^d through p^p is p² times a row count p^(d−1)+(p−1)b, less a deficit r of at most p^(d−2). The count is greater than two and b lies in the admissible range of the pruned forest.
-/

theorem wenger_boundary_size (p d k : ℕ) (hp : 7 ≤ p) (hd : d+2=p)
    (hk : (2*p+1)*p^d < k) (hu : k ≤ p^p) :
    ∃ b, p*((p^(d-2)+p-2)/(p-1)) ≤ b ∧ b ≤ p^(d-1) ∧
      2 < p^(d-1)+(p-1)*b ∧
      ∃ r, r ≤ p^(d-2) ∧ 2 ≤ k ∧ k+r=p*((p^(d-1)+(p-1)*b)*p) := by
  let P := p^(d-2)
  let X := p^(d-1)
  let L (a : ℕ) := p*((X+(p-1)*a)*p)
  have hX : X = p*P := by
    unfold X P
    rw [← pow_succ',show d-2+1=d-1 by omega]
  have hD : p^d = p^2*P := by
    unfold P
    rw [← pow_add,show 2+(d-2)=d by omega]
  have top : L X = p^p := by
    have h : X+(p-1)*X = p^d := by
      calc
        _ = X*(p-1+1) := by ring
        _ = p^d := by
          unfold X
          rw [show p-1+1=p by omega,← pow_succ,show d-1+1=d by omega]
    calc
      L X = p^d*p^2 := by unfold L; rw [h]; ring
      _ = p^p := by rw [← pow_add,hd]
  have hex : ∃ a, k ≤ L a := ⟨X,hu.trans_eq top.symm⟩
  let b := Nat.find hex
  have hb : k ≤ L b := Nat.find_spec hex
  have hu' : b ≤ X := Nat.find_min' hex (hu.trans_eq top.symm)
  have pp : p^2 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have pc : p^3 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  let q := (P+p-2)/(p-1)
  have cost : (p-1)*(p*q) ≤ (p+1)*P := by
    calc
      _ = p*(q*(p-1)) := by ring
      _ ≤ p*(P+p-2) := Nat.mul_le_mul_left p (Nat.div_mul_le_self _ _)
      _ ≤ p*(P+p) := Nat.mul_le_mul_left p (Nat.sub_le _ _)
      _ = p*P+p^2 := by ring
      _ ≤ p*P+P := Nat.add_le_add_left pp _
      _ = (p+1)*P := by ring
  have hlo : p*q < b := by
    by_contra! bad
    have h := (Nat.mul_le_mul_left (p-1) bad).trans cost
    apply hk.not_ge
    calc
      k ≤ L b := hb
      _ ≤ p*((X+(p+1)*P)*p) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left h _))
      _ = (2*p+1)*p^d := by rw [hX,hD]; ring
  have hprev : L (b-1) < k := lt_of_not_ge (Nat.find_min hex (show b-1 < b by omega))
  have step : L b = L (b-1)+p^2*(p-1) := by
    calc
      L b = L (b-1+1) := congrArg L (show b=b-1+1 by omega)
      _ = _ := by unfold L; ring
  have small : L b - k ≤ P := by
    have h : p^2*(p-1) ≤ P := by
      calc
        _ ≤ p^2*p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = p^3 := by ring
        _ ≤ P := pc
    omega
  have hx : p ≤ X := Nat.le_self_pow (by omega) p
  have ht : p ≤ p^d := Nat.le_self_pow (by omega) p
  have htot : p^d ≤ (2*p+1)*p^d := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨b,hlo.le,hu',?_,L b-k,small,?_,Nat.add_sub_of_le hb⟩
  · change 2 < X+(p-1)*b
    omega
  · omega
