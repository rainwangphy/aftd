import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergMarkRigidity
import AFTD.Kb.Tcs.AlternatingTverbergTransfer
import AFTD.Kb.Tcs.AlternatingTverbergExtraRise

/-!
# alternating_tverberg_no_period

Topic: combinatorics   Node: b924cbff09a8

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Testing equality in the cyclic variation argument by transferring a separating test.

In dimension 2D, when s≥3 divides r−1, a strict separator of negative total on Dsr labels contradicts tolerance zero at Dsr+s+1 labels.
-/

open scoped Fin.CommRing
set_option maxHeartbeats 3000000

/-- In dimension 2D, when s≥3 divides r−1, a strict separator of negative total on Dsr labels contradicts tolerance zero at Dsr+s+1 labels. -/
theorem alternating_tverberg_no_period {D n r s : ℕ} [NeZero n] [NeZero r]
    (hd : 2*D+1 ≤ n) (hdv : r ∣ n) (hs : 3 ≤ s)
    (hsr : s < r) (div : s ∣ r-1) (hn : n = D*(s*r))
    (ht : alternating_tverberg_tolerant (2*D) r 0 (n+s+1))
    (p : Fin n → Fin (2*D) → ℝ) (hp : is_order_type_homogeneous (2*D) n p)
    (L : Fin r → (Fin (2*D) → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (hsum : ∀ x, ∑ i, (L i x - b i) < 0)
    (hg : ∀ j : Fin n, b (j.val : Fin r) < L (j.val : Fin r) (p j)) : False := by
  classical
  have : NeZero s := ⟨by omega⟩
  have heven : Even (2*D) := ⟨_,two_mul D⟩
  have hn' : n = s*(r*(2*D/2)) := by
    rw [show 2*D/2 = D by omega,hn]; ring
  have emp (x) : ∃ i, L i x ≤ b i := by
    by_contra! h
    exact (hsum x).not_ge (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (h i).le)
  obtain ⟨S,mem,per,_⟩ := alternating_tverberg_mark_rigidity heven hd hdv
    (by omega : 0 < s) hsr div hn' ht p hp L b emp hg
  have two : (0:Fin r) ≠ 2 := by
    intro eq
    have h : ((2:ℕ):Fin r) = 0 := by rw [Nat.cast_ofNat]; exact eq.symm
    have := Nat.le_of_dvd (show 0 < 2 by omega) (Fin.natCast_eq_zero.mp h)
    omega
  obtain ⟨t,j,pt,cj,neg,zero,force⟩ := alternating_tverberg_transfer heven hd hdv
    (by omega : 0 < s) hsr div hn' ht p hp L b hsum hg 0 2 two
  let x := j-2
  have xj : x+2 = j := sub_add_cancel _ _
  have col (u : Fin n) (a : ℕ) :
      (((u+a).val:ℕ):Fin r) = (u.val:Fin r) + a := by
    rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_mod_of_dvd _ hdv,← Nat.cast_add,Fin.val_natCast]
  have cx : (x.val:Fin r) = 0 := by
    have eq := col x 2
    norm_num only [Nat.cast_ofNat] at eq
    rw [xj,cj] at eq
    exact add_right_cancel (eq.symm.trans (zero_add _).symm)
  have atx (a : ℕ) : (((x+a).val:ℕ):Fin r) = (a:Fin r) := by rw [col,cx,zero_add]
  have marked : x + r ∈ S := by
    apply (mem _).mpr
    refine ⟨r-2,by omega,by omega,?_⟩
    have eq : x + r - ↑(r-2) = j := by
      apply sub_eq_iff_eq_add.mpr
      have e : (2:Fin n)+↑(r-2) = (r:Fin n) := by
        simpa using congrArg (fun a : ℕ => (a : Fin n)) (Nat.add_sub_cancel' (show 2 ≤ r by omega))
      rw [← xj,add_assoc,e]
    rw [eq,atx,show (r:Fin r) = 0 by simp]
    exact neg.not_gt
  have rr : (r:Fin s) = 1 := by
    have h := (Fin.natCast_eq_zero (a := r-1) (n := s)).mpr div
    have eq := congrArg (fun z : Fin s => z+1) h
    change ((r-1:ℕ):Fin s)+1=0+1 at eq
    rw [← Nat.cast_one (R := Fin s),← Nat.cast_add,Nat.sub_add_cancel (by omega)] at eq
    simpa using eq
  have residue (w : ℕ) (h : r ≤ w) (hw : x + w ∈ S) : (w:Fin s) = 1 := by
    have eq : x + r + ↑(w-r) = x + w := by rw [add_assoc,← Nat.cast_add,Nat.add_sub_cancel' h]
    have he : ((w-r:ℕ):Fin s) = 0 :=
      Fin.natCast_eq_zero.mpr ((per _ marked _).mp (eq.symm ▸ hw))
    calc
      _ = ((w-r:ℕ):Fin s) + r := by rw [← Nat.cast_add,Nat.sub_add_cancel h]
      _ = _ := by rw [he,rr,zero_add]
  have pass (u a : ℕ) (ha : 0 < a) (ha' : a < r) (h : r ≤ u+a)
      (off : ((u+a:ℕ):Fin s) ≠ 1) (z : Fin r) (e : ((u+a:ℕ):Fin r) = z) :
      b z < L z (p (x+u)) := by
    by_contra no
    apply off
    apply residue _ h
    apply (mem _).mpr
    refine ⟨a,ha,ha',?_⟩
    rw [atx,e,Nat.cast_add,← add_assoc,add_sub_cancel_right]
    exact no
  let G := L 2 + t • L 0
  let a := b 2 + t*b 0
  have ev (w) : G w - a = (L 2 w - b 2) + t*(L 0 w - b 0) := by
    simp [G,a]; ring
  have high (u : ℕ) (hu : r ≤ u) (u0 : (u:Fin r) = 0) (hu' : (u:Fin s) ≠ -1) :
      a < G (p (x+u)) := by
    have hp0 := hg (x+u)
    rw [atx,u0] at hp0
    have off : ((u+2:ℕ):Fin s) ≠ 1 := by
      push_cast
      intro h
      apply hu'
      exact add_right_cancel (h.trans (show (1:Fin s) = -1+2 by ring))
    have hp2 := pass u 2 (by omega) (by omega) (by omega) off 2 (by push_cast; rw [u0,zero_add])
    rw [← sub_pos,ev]
    exact add_pos (sub_pos.mpr hp2) (mul_pos pt (sub_pos.mpr hp0))
  have one : (1:Fin s) ≠ -1 := by
    intro eq
    have hh : ((2:ℕ):Fin s) = 0 := by norm_num; linear_combination eq
    have := Nat.le_of_dvd (show 0 < 2 by omega) (Fin.natCast_eq_zero.mp hh)
    omega
  have up : a < G (p (x+r)) := high r le_rfl (by simp) (by rw [rr]; exact one)
  have down (k : Fin D) : G (p (x + ↑(k.val*(s*r)+(s-1)*r+1))) ≤ a := by
    let u := k.val*(s*r)+(s-1)*r+1
    have big : r ≤ u := by
      have : r ≤ (s-1)*r := Nat.le_mul_of_pos_left _ (by omega)
      unfold u
      omega
    have ur : (u:Fin r) = 1 := by simp [u]
    have us : (u:Fin s) = 0 := by
      have ee : ((s-1:ℕ):Fin s) + 1 = 0 := by
        rw [← Nat.cast_one (R := Fin s),← Nat.cast_add,Nat.sub_add_cancel (by omega)]
        simp
      simpa [u,rr] using ee
    have h : ((x+u).val:Fin r)+1 = 2 := by rw [atx,ur]; ring
    rw [← sub_nonpos,ev]
    apply le_of_lt
    apply force _ h
    intro l hl z hz
    rw [atx] at hz
    by_cases e : l = 0
    · simp only [e,Nat.cast_zero,add_zero] at hz
      rw [hz,← atx u]
      exact (hg _).le
    have off : ((u+(r-l):ℕ):Fin s) ≠ 1 := by
      intro H
      have eq : ((r-l:ℕ):Fin s) + l = 1 := by
        rw [← Nat.cast_add,Nat.sub_add_cancel (by omega),rr]
      rw [Nat.cast_add u (r-l),us,zero_add] at H
      rw [H] at eq
      have dd : s ∣ l := Fin.natCast_eq_zero.mp (add_left_cancel (eq.trans (add_zero _).symm))
      have := Nat.le_of_dvd (show 0 < l by omega) dd
      omega
    refine (pass u (r-l) (by omega) (by omega) (by omega) off z ?_).le
    suffices ((u+(r-l):ℕ):Fin r)+l = z + l from add_right_cancel this
    rw [hz,← Nat.cast_add,Nat.add_assoc,Nat.sub_add_cancel (by omega),Nat.cast_add]
    simp
  have pos (k : Fin D) : a < G (p (x + ↑((k.val+1)*(s*r)))) := by
    refine high _ ?_ (by simp) (by simp; omega)
    have h := Nat.le_mul_of_pos_left (s*r) (Nat.succ_pos k.val)
    exact (Nat.le_mul_of_pos_left _ (show 0 < s by omega)).trans h
  have end' := alternating_tverberg_extra_rise hn (by omega) hs p hp G a x up down pos
  rw [xj,← sub_pos,ev,zero] at end'
  exact lt_irrefl _ end'
