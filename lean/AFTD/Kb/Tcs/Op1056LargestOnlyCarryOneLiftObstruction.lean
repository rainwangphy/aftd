import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056AdditiveTwoCheckPenultimateObstruction
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op1056TightPenultimateSquareCriterion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C

/-!
# op1056_largest_only_carry_one_lift_obstruction

Topic: combinatorics   Node: 98f2cef4cb5a

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Use the unweighted checksum modulo d and descending weights n-i modulo B+d. For equal first differences the signed representatives either agree or differ by d. A carry can involve only the largest coordinate, whose weight is one.

For a sorted information prefix with each size a(i) at least two, put B=sum(a(i)-1). Suppose the penultimate size d is positive, at least every information size and at most B, and the final size is at least B+d. If the deficits of every two different information coordinates other than the last sum to less than d, the graph square is not well-covered.
-/

namespace WCPCarrySquare

def residue {b m : ℕ} (bound : b ≤ m) : Fin b ↪ ZMod m where
  toFun x := (x.val : ZMod m)
  inj' := by
    intro x y eq
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (x.isLt.trans_le bound)).symm.trans
      (((ZMod.natCast_eq_natCast_iff' ..).mp eq).trans (Nat.mod_eq_of_lt (y.isLt.trans_le bound)))

end WCPCarrySquare

namespace WCPCyclic

private theorem small_multiple {M z : ℤ} (lo : -M  <  z) (hi : z  <  M) (dvd : M ∣ z) : z=0 := by
  by_cases h : 0  ≤  z
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt h hi dvd
  · have q := Int.eq_zero_of_dvd_of_nonneg_of_lt (m := -z) (by omega) (by omega : -z < M) (dvd_neg.mpr dvd)
    omega

theorem no_collision {d m p h v w x y : ℤ}
    (dpos : 0 < d) (wpos : 0 < w) (wv : w < v) (belowp : p < d) (belowh : h < d)
    (px : -p  ≤  x) (xp : x  ≤  p) (hy : -h  ≤  y) (yh : y  ≤  h) (xn : x ≠ 0) (yn : y ≠ 0)
    (vp : v*p < m) (wh : w*h < m) (cross : d  ≤  p+h → (v-w)*p+w*d < m) :
    ¬(d ∣ x-y ∧ m ∣ v*x-w*y) := by
  have one (x y : ℤ) (xx : 0 < x) (xp : x ≤ p) (yy : y ≠ 0) (yl : -h ≤ y) (yh : y ≤ h)
      (first : d∣x-y) (second : m∣v*x-w*y) : False := by
    by_cases yp : 0 < y
    · have e : x-y=0 := small_multiple (by omega) (by omega) first
      have same : x=y := by omega
      subst y
      have vpos : 0 < v := by omega
      have z : v*x-w*x=0 := small_multiple (by
        have := mul_pos (sub_pos.mpr wv) xx
        have := mul_le_mul_of_nonneg_left xp vpos.le
        nlinarith) (by
        have := mul_le_mul_of_nonneg_left xp vpos.le
        have := mul_pos wpos xx
        nlinarith) second
      nlinarith [mul_pos (sub_pos.mpr wv) xx]
    · have low : 0 < x-y := by omega
      have high : x-y  <  2*d := by omega
      have dm : d∣(x-y)-d := dvd_sub first (dvd_refl _)
      have mul : (x-y)-d=0 := small_multiple (by omega) (by omega) dm
      have al := cross (by omega)
      have mx := mul_le_mul_of_nonneg_left xp (sub_nonneg.mpr wv.le)
      have nn : 0 < v*x-w*y := by nlinarith [mul_pos (show 0 < v by omega) xx,mul_nonpos_of_nonneg_of_nonpos wpos.le (by omega : y ≤ 0)]
      have eq : v*x-w*y=(v-w)*x+w*d := by
        have dxy : d=x-y := by omega
        rw [dxy]; ring
      have le : v*x-w*y < m := by rw [eq]; linarith
      have zero := Int.eq_zero_of_dvd_of_nonneg_of_lt nn.le le second
      omega
  rintro ⟨a,b⟩
  by_cases pos : 0 < x
  · exact one x y pos xp yn hy yh a b
  · exact one (-x) (-y) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [show -x - -y = -(x-y) by ring]; exact dvd_neg.mpr a)
      (by rw [show v*(-x)-w*(-y)= -(v*x-w*y) by ring]; exact dvd_neg.mpr b)

end WCPCyclic

namespace WCPReverseSquare

theorem tail_bound {n : ℕ} (b : Fin n → ℕ) (mono : Monotone b) (i : Fin n) :
    (n-i.val)*b i  ≤  ∑ j,b j := by
  calc
    (n-i.val)*b i = ∑ _∈Finset.Ici i,b i := by simp [Fin.card_Ici]
    _  ≤  ∑ j∈Finset.Ici i,b j := Finset.sum_le_sum (fun j h => mono (Finset.mem_Ici.mp h))
    _  ≤  ∑ j,b j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

def tag {n : ℕ} (b : Fin n → ℕ) (i : Fin n) (m : ℕ)
    (bound : (n-i.val)*(b i-1) < m) : Fin (b i) ↪ ZMod m where
  toFun x := (((n-i.val)*x.val : ℕ) : ZMod m)
  inj' := by
    intro x y h
    have hx : x.val ≤ b i-1 := by have := x.isLt; omega
    have hy : y.val ≤ b i-1 := by have := y.isLt; omega
    have xp := (Nat.mul_le_mul_left (n-i.val) hx).trans_lt bound
    have yp := (Nat.mul_le_mul_left (n-i.val) hy).trans_lt bound
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt xp,Nat.mod_eq_of_lt yp] at h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by have := i.isLt; omega) h)

theorem distinct {n : ℕ} (b : Fin n → ℕ) (d m : ℕ) (before : ∀ i,b i ≤ d)
    (bound : ∀ i : Fin n,(n-i.val)*(b i-1) < m)
    (carry : ∀ i j : Fin n,i < j → d ≤ (b i-1)+(b j-1) →
      (j.val-i.val)*(b i-1)+(n-j.val)*d < m)
    (i j : Fin n) (ij : i < j) (x y : Fin (b i)) (xy : x ≠ y)
    (z t : Fin (b j)) (zt : z ≠ t) :
    WCPCarrySquare.residue (before i) x-WCPCarrySquare.residue (before i) y ≠ 
      WCPCarrySquare.residue (before j) z-WCPCarrySquare.residue (before j) t ∨
      tag b i m (bound i) x-tag b i m (bound i) y ≠ tag b j m (bound j) z-tag b j m (bound j) t := by
  by_contra! eqs
  let X : ℤ := x.val-y.val
  let Y : ℤ := z.val-t.val
  let V : ℤ := (n-i.val : ℕ)
  let W : ℤ := (n-j.val : ℕ)
  have bi:=before i; have bj:=before j
  have hx:=x.isLt; have hy:=y.isLt; have hz:=z.isLt; have ht:=t.isLt
  have ii:=i.isLt; have jj:=j.isLt; have ijv : i.val < j.val:=ij
  have vEq : V-W=(j.val-i.val : ℕ) := by dsimp [V,W]; omega
  have xx : X ≠ 0 := by dsimp [X]; intro h; apply xy; exact Fin.ext (by omega)
  have yy : Y ≠ 0 := by dsimp [Y]; intro h; apply zt; exact Fin.ext (by omega)
  have a : (X : ZMod d)=(Y : ZMod d) := by
    have e : (x.val : ZMod d)-y.val=(z.val : ZMod d)-t.val := eqs.1
    simpa [X,Y] using e
  have c : ((V*X : ℤ) : ZMod m)=((W*Y : ℤ) : ZMod m) := by
    have e : (((n-i.val)*x.val : ℕ) : ZMod m)-(((n-i.val)*y.val : ℕ) : ZMod m)=(((n-j.val)*z.val : ℕ) : ZMod m)-(((n-j.val)*t.val : ℕ) : ZMod m) := eqs.2
    simpa [X,Y,V,W,mul_sub] using e
  have first := (ZMod.intCast_eq_intCast_iff_dvd_sub Y X d).mp a.symm
  have second := (ZMod.intCast_eq_intCast_iff_dvd_sub (W*Y) (V*X) m).mp c.symm
  apply WCPCyclic.no_collision (d:=(d:ℤ)) (m:=(m:ℤ)) (p:=((b i-1:ℕ):ℤ))
    (h:=((b j-1:ℕ):ℤ)) (v:=V) (w:=W) (x:=X) (y:=Y)
    (by omega) (by dsimp [W]; omega) (by dsimp [V,W]; omega) (by omega) (by omega)
    (by dsimp [X]; omega) (by dsimp [X]; omega) (by dsimp [Y]; omega) (by dsimp [Y]; omega)
    xx yy (by dsimp [V]; exact_mod_cast bound i) (by dsimp [W]; exact_mod_cast bound j) _ ⟨first,second⟩
  intro cover
  have h := carry i j ij (by exact_mod_cast cover)
  rw [vEq]
  dsimp [W]
  exact_mod_cast h

end WCPReverseSquare

open WCPSquare WCPReverseSquare in
theorem op1056_reverse_weight_penultimate_obstruction (n : ℕ) (a : Fin (n+2) → ℕ)
    (lo : ∀ i,2 ≤ info a i) (mono : Monotone (info a)) (before : ∀ i,info a i ≤ check₁ a)
    (fail : check₁ a  ≤  ∑ i,(info a i-1))
    (last : (∑ i,(info a i-1))+check₁ a  ≤  check₂ a) (pos : 0 < check₁ a)
    (carry : ∀ i j : Fin n,i < j → check₁ a ≤ (info a i-1)+(info a j-1) →
      (j.val-i.val)*(info a i-1)+(n-j.val)*check₁ a < (∑ k,(info a k-1))+check₁ a) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  classical
  let b:=info a
  let d:=check₁ a
  let B:=∑ i,(b i-1)
  let m:=B+d
  have hD : NeZero d := ⟨Nat.ne_of_gt pos⟩
  have hM : NeZero m := ⟨by dsimp [m,d]; omega⟩
  letI := hD
  letI := hM
  have bound (i : Fin n) : (n-i.val)*(b i-1) < m :=
    lt_of_le_of_lt (tail_bound (fun k => b k-1) (fun _ _ ij => Nat.sub_le_sub_right (mono ij) 1) i)
      (by dsimp [B,m,d]; omega)
  apply op1056_additive_two_check_penultimate_obstruction n a lo fail (by omega) (ZMod d) (ZMod m)
    (by simp [d]) (by simpa [m,B,b,d] using last) (fun i => WCPCarrySquare.residue (before i))
      (fun i => tag b i m (bound i))
  intro i j ij x y xy z t zt
  rcases lt_or_gt_of_ne ij with lt|gt
  · exact distinct b d m before bound carry i j lt x y xy z t zt
  · exact (distinct b d m before bound carry j i gt z t zt x y xy).imp Ne.symm Ne.symm

open WCPSquare

theorem op1056_largest_only_carry_one_lift_obstruction (n : ℕ) (a : Fin (n+2) → ℕ)
    (lo : ∀ i,2 ≤ info a i) (mono : Monotone (info a)) (before : ∀ i,info a i ≤ check₁ a)
    (fail : check₁ a  ≤  ∑ i,(info a i-1)) (pos : 0 < check₁ a)
    (last : (∑ i,(info a i-1))+check₁ a  ≤  check₂ a)
    (sparse : ∀ i j : Fin n,i < j → j.val+1 < n → (info a i-1)+(info a j-1) < check₁ a) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  apply op1056_reverse_weight_penultimate_obstruction n a lo mono before fail last pos
  intro i j ij bad
  have jj:=j.isLt
  have final : j.val+1=n := by
    by_contra! h
    exact (sparse i j ij (by omega)).not_ge bad
  have weight := WCPReverseSquare.tail_bound (fun k => info a k-1)
    (fun _ _ le => Nat.sub_le_sub_right (mono le) 1) i
  have ii : i.val < j.val:=ij
  have posb : 0 < info a i-1 := by have:=lo i; omega
  have h : (j.val-i.val)*(info a i-1) < (n-i.val)*(info a i-1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) posb
  rw [show n-j.val=1 by omega,one_mul]
  omega
