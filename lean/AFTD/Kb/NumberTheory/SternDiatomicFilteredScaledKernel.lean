import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicFilteredTwoLifts
import AFTD.Kb.NumberTheory.SternDiatomicCubicFilterLift
import AFTD.Kb.NumberTheory.SternDiatomicPrimitiveRectangular
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.C

/-!
# stern_diatomic_filtered_scaled_kernel

Topic: elementary_number_theory   Node: daf62e62cd27

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

For m=4k+3 there exists an integral vector p of length m with last entry odd. At shift two its image under the half-filter Hankel matrix is divisible by four in every coordinate. All its ordinary diatomic moments are even. Its quadratic forms for the ordinary Hankel matrices at shifts two and three are respectively four modulo eight and zero modulo four.
-/

namespace DiatomicCentral
open DiatomicLift DiatomicSecond DiatomicPair
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2600
variable {m n k : ℕ} {u v : List ℕ}

lemma residueA (hm : m%4=3) (f : Fin (m+1) → ℤ) (hf : null m f)
    (pf : primitive f) : (8:ℤ) ∣ dot a f f - 4 := by
  let k:=m/4
  have hk : m=4*k+3 := by unfold k;omega
  obtain ⟨u,v,p,_,he⟩ := stern_diatomic_filtered_two_lifts k
  have hn : 4*k+3 < m+1 := by omega
  have hr : regular 1 m := regular0 _ _ (by decide) (.inl (by omega))
  have hf' : rows m f := fun i hi => by rw [hf i hi];exact dvd_zero _
  have hq := qzero p (by omega) hf
  obtain ⟨z,rfl⟩ := unique (.inl hr) f _ hf' (Wrows p hk) pf (primW p hn)
  rw [qadd] at hq
  have h1:=diagA z
  have h2:=qmod p (by omega) z
  rw [expand,symm a (W _ _) z,Wdot p hn z,Wdot p hn (W _ _)]
  have h3:=Wtest p hn
  omega

lemma triple (p : Pair k u v) (hn : 4*k+3<n) :
    2*dot t (W n v) (W n v)=
      DiatomicOrigin.M v v 2 + 3*DiatomicOrigin.M v v 3 + 6*DiatomicOrigin.M v v 4 +
        7*DiatomicOrigin.M v v 5 + 6*DiatomicOrigin.M v v 6 + 3*DiatomicOrigin.M v v 7 +
        DiatomicOrigin.M v v 8 := by
  have e (i : ℕ) : 2*(ev t (W n v) (i+1)+ev t (W n v) (i+2)+ev t (W n v) (i+3)) =
      S v (fun j => s (i+j+2)+3*s (i+j+3)+6*s (i+j+4)+7*s (i+j+5)+
        6*s (i+j+6)+3*s (i+j+7)+s (i+j+8)) := by
    have f (r : ℕ) : ev t (W n v) (i+r) =
        S v (fun j => t (i+j+r+1)+t (i+j+r+2)+t (i+j+r+3)) := by
      unfold ev
      rw [Wev p hn (fun j => t (j+(i+r)))]
      congr 1
      funext j
      rw [show j+1+(i+r)=i+j+r+1 by omega,show j+2+(i+r)=i+j+r+2 by omega,
        show j+3+(i+r)=i+j+r+3 by omega]
    rw [f,f,f,←S_add,←S_add,←S_mul]
    congr 1
    funext j
    have h2:=DiatomicLift.two (i+j+2)
    have h3:=DiatomicLift.two (i+j+3)
    have h4:=DiatomicLift.two (i+j+4)
    have h5:=DiatomicLift.two (i+j+5)
    have h6:=DiatomicLift.two (i+j+6)
    simp only [Nat.add_assoc,Nat.reduceAdd] at h2 h3 h4 h5 h6 ⊢
    linear_combination -h2 - 2*h3 - 3*h4 - 2*h5 - h6
  rw [dot,Wev p hn (ev t _),←S_mul]
  simp only [e,S_add,S_mul,DiatomicOrigin.M,DiatomicPair.L]

lemma axis (f : Fin (m+1) → ℤ) (hf : null m f) :
    dot t f f=ev t f 0*f 0 := by
  rw [dot,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,hf _ (Fin.isLt _),zero_mul,Finset.sum_const_zero,add_zero]

lemma starts (hm : m%4=3) (f : Fin (m+1) → ℤ) (hf : null m f) (pf : primitive f)
    (ht : (4:ℤ) ∣ dot t f f) : (4:ℤ) ∣ f 0 := by
  have hr : regular 0 (m+1) := regular0 _ _ (by decide) (.inr (by omega))
  have h0 : ¬(2:ℤ) ∣ ev t f 0 := by
    intro h
    obtain ⟨j,hj⟩:=pf
    apply hj
    apply divVec f _ hr
    intro i
    refine Fin.cases h (fun l => ?_) i
    change (2:ℤ) ∣ ev t f (l.val+1)
    rw [hf _ l.isLt]
    exact dvd_zero _
  rw [axis _ hf] at ht
  have pr : Prime (2:ℤ):=by norm_num
  exact (show (2:ℤ)^2 ∣ f 0 from pr.pow_dvd_of_dvd_mul_left 2 h0 (by norm_num;exact ht))

lemma evenS (p : Pair k u v) (hn : 4*k+3<n) (i : ℕ) : (2:ℤ) ∣ ev s (W n v) i := by
  unfold ev
  rw [Wev p hn (fun j => s (j+i))]
  apply modZero
  intro j
  rw [show j+2+i=j+1+i+1 by omega,show j+3+i=j+1+i+2 by omega,DiatomicLift.two]
  exact dvd_mul_right _ _

lemma dform (p : Pair k u v) (hm : m=4*k+3) (f : Fin (m+1) → ℤ)
    (hf : null m f) (pf : primitive f) :
    (4:ℤ) ∣ dot (fun j => s (j+1)) f f := by
  have hn : 4*k+3 < m+1 := by omega
  have hr : regular 1 m := regular0 _ _ (by decide) (.inl (by omega))
  have hf' : rows m f := fun i hi => by rw [hf i hi]; exact dvd_zero _
  have se (i : ℕ) : (2:ℤ) ∣ ev s f i := by
    obtain ⟨z,h⟩:=unique (.inl hr) f _ hf' (Wrows p hm) pf (primW p hn)
    rw [h,evadd]
    exact dvd_add (evenS p hn i) (dvd_mul_right _ _)
  let g:=fun j => s (j+1)
  have we : dot g f (W (m+1) v)=0 := by
    have e (i : ℕ) : ev g f (i+1)+ev g f (i+2)+ev g f (i+3) = 2 * ev t f (i+2) := by
      simp only [g,ev,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Nat.add_assoc,Nat.reduceAdd]
      have he:=DiatomicLift.two (j.val+(i+2))
      simp only [Nat.add_assoc,Nat.reduceAdd] at he
      linear_combination (f j)*he
    rw [dot,Wev p hn (ev g f)]
    simp only [e]
    rw [DiatomicPair.support p.2.1.1 _ (fun _ => 0) (by
      intro j hj
      rw [show j+2=j+1+1 by omega,hf _ (by omega),mul_zero])]
    simp [S]
  obtain ⟨z,h⟩:=unique (.inl hr) f _ hf' (Wrows p hm) pf (primW p hn)
  have se' : (2:ℤ) ∣ dot g f z := by
    apply Finset.dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    simpa only [g,ev,Nat.add_assoc] using se (i.val+1)
  have e : dot g f f=dot g f (W _ v)+2*dot g f z := by
    conv => lhs;arg 3;rw [h]
    simp only [dot,Pi.add_apply,two_smul,mul_add,Finset.sum_add_distrib,two_mul]
  change (4:ℤ) ∣ dot g f f
  rw [e,we]
  omega

lemma taildot (g : ℕ → ℤ) (f : Fin (m+1) → ℤ) (h : (4:ℤ) ∣ f 0) :
    (8:ℤ) ∣ dot g f f - dot (fun j => g (j+2)) (fun j : Fin m => f j.succ)
      (fun j : Fin m => f j.succ) := by
  have shape : dot g f f = g 0*f 0*f 0 + 2*(∑ j : Fin m, g j.succ.val*f j.succ)*f 0 +
      dot (fun j => g (j+2)) (fun j : Fin m => f j.succ) (fun j : Fin m => f j.succ) := by
    have a0 : ev g f 0=g 0*f 0 + ∑ j : Fin m,g j.succ.val*f j.succ := by
      rw [ev,Fin.sum_univ_succ]
      simp
    have ex (i : Fin m) : ev g f i.succ.val * f i.succ =
        g i.succ.val*f i.succ*f 0 +
        ev (fun j => g (j+2)) (fun j : Fin m => f j.succ) i.val * f i.succ := by
      rw [ev,Fin.sum_univ_succ]
      simp only [Fin.val_zero,zero_add,ev,show ∀ j : Fin m, j.succ.val+i.succ.val=j.val+i.val+2 by
        intro j; simp;omega]
      ring
    rw [dot,Fin.sum_univ_succ]
    simp only [Fin.val_zero,a0,ex,Finset.sum_add_distrib,←Finset.sum_mul,dot]
    ring
  obtain ⟨y,hy⟩:=h
  rw [shape,add_sub_cancel_right,hy]
  refine ⟨g 0*2*y*y+(∑ j : Fin m,g j.succ.val*f j.succ)*y,?_⟩
  ring


lemma main (k : ℕ)
    (cubic : ∃ u v : List ℕ, DiatomicPair.Pair k u v ∧
      (8:ℤ) ∣ DiatomicOrigin.M v v 2 + 3*DiatomicOrigin.M v v 3 + 6*DiatomicOrigin.M v v 4 +
        7*DiatomicOrigin.M v v 5 + 6*DiatomicOrigin.M v v 6 + 3*DiatomicOrigin.M v v 7 +
        DiatomicOrigin.M v v 8)
    (rect : ∃ f : Fin (4*k+3+1) → ℤ, primitive f ∧ null (4*k+3) f) :
    ∃ p : Fin (4*k+3) → ℤ, ¬ (2:ℤ) ∣ p (Fin.last (4*k+2)) ∧
      (∀ i : Fin (4*k+3), (4:ℤ) ∣ ev t p (i.val+2)) ∧
      (∀ i : ℕ, (2:ℤ) ∣ ev s p i) ∧
      (8:ℤ) ∣ dot (fun i => s (i+2)) p p - 4 ∧
      (4:ℤ) ∣ dot (fun i => s (i+3)) p p := by
  let m:=4*k+3
  obtain ⟨u,v,hp,hc⟩:=cubic
  obtain ⟨f,pf,hf⟩:=rect
  have hn : 4*k+3 < m+1 := by unfold m;omega
  have hr : regular 1 m := regular0 _ _ (by decide) (.inl (by unfold m;omega))
  have hf' : rows m f := fun i hi => by rw [hf i hi];exact dvd_zero _
  obtain ⟨z,hz⟩:=unique (.inl hr) f _ hf' (Wrows hp rfl) pf (primW hp hn)
  have ht : (4:ℤ) ∣ dot t f f := by
    have e:=triple hp hn
    rw [hz,expand]
    omega
  have hf0 := starts (by omega) f hf pf ht
  let p : Fin m → ℤ := fun j => f j.succ
  have row (g : ℕ → ℤ) (i : ℕ) :
      ev g f i=g i*f 0+ev g p (i+1) := by
    rw [ev,Fin.sum_univ_succ]
    simp only [ev,p,Fin.val_zero,zero_add,Fin.val_succ,
      show ∀ j : ℕ,j+1+i=j+(i+1) by intro;omega]
    rfl
  refine ⟨p,?_,?_,?_,?_,?_⟩
  · have ho : ¬(2:ℤ) ∣ W (m+1) v (Fin.last m) := by
      simp only [W,Pi.add_apply]
      rw [colTop hp.2.1.1 _ (by simp [m];omega),colTop hp.2.1.1 _ (by simp [m];omega),
        colTop hp.2.1.1 _ (by simp [m];omega)]
      simp only [Fin.val_last,m]
      split_ifs <;> omega
    change ¬(2:ℤ) ∣ f (Fin.last m)
    rw [hz,Pi.add_apply,two_smul,Pi.add_apply]
    omega
  · intro i
    have e:=hf i.val i.isLt
    rw [row] at e
    have hx:=dvd_mul_of_dvd_right hf0 (t (i.val+1))
    exact (dvd_add_right hx).mp (e.symm ▸ dvd_zero _)
  · have even (i : ℕ) : (2:ℤ) ∣ ev s p (i+1) := by
      have c : (2:ℤ) ∣ ev s f i := by
        rw [hz,evadd]
        exact dvd_add (evenS hp hn i) (dvd_mul_right _ _)
      rw [row] at c
      exact (dvd_add_right (dvd_mul_of_dvd_right (dvd_trans (by decide : (2:ℤ) ∣ 4) hf0) _)).mp c
    rintro (_|i)
    · have e : (2:ℤ) ∣ ev s p 3-ev s p 0 := by
        rw [ev,ev,←Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro i _
        rw [←sub_mul,Nat.add_zero]
        exact dvd_mul_of_dvd_left (period i.val 1) _
      have hh := even 2
      exact (dvd_sub_right hh).mp e
    exact even i
  · have e : dot s f f+dot a f f=2*dot t f f := by
      simp only [dot,ev,Finset.mul_sum,←Finset.sum_add_distrib,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold a
      linear_combination (f i*f j)*DiatomicLift.two (j.val+i.val)
    have a1:=residueA (by omega) f hf pf
    have a2:=taildot s f hf0
    unfold p
    dsimp only [m] at *
    omega
  · have e:=taildot (fun i => s (i+1)) f hf0
    have a1:=dform hp rfl f hf pf
    exact (dvd_sub_right a1).mp (dvd_trans (by decide : (4:ℤ) ∣ 8) e)

end
end DiatomicCentral

theorem stern_diatomic_filtered_scaled_kernel (k : ℕ) :
    ∃ p : Fin (4*k+3) → ℤ, ¬ (2:ℤ) ∣ p (Fin.last (4*k+2)) ∧
      (∀ i : Fin (4*k+3), (4:ℤ) ∣ DiatomicSecond.ev DiatomicLift.t p (i.val+2)) ∧
      (∀ i : ℕ, (2:ℤ) ∣ DiatomicSecond.ev DiatomicLift.s p i) ∧
      (8:ℤ) ∣ DiatomicSecond.dot (fun i => DiatomicLift.s (i+2)) p p - 4 ∧
      (4:ℤ) ∣ DiatomicSecond.dot (fun i => DiatomicLift.s (i+3)) p p := by
  exact DiatomicCentral.main k (stern_diatomic_cubic_filter_lift k)
    (stern_diatomic_primitive_rectangular (4*k+3))
