import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredScaledKernel
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGapCenters
import AFTD.Kb.NumberTheory.SternDiatomicFilteredHalfGrid
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicFourCoordinateTransfer
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F

/-!
# stern_diatomic_quarter_gap_test

Topic: elementary_number_theory   Node: 213ad82a1625

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

For any pair u,v of lists satisfying the diatomic binary lift conditions at k, let Mᵢ be the sum of s(a+b+i) over a and b in v with multiplicities. If −M₂−M₃+3M₅+4M₆+3M₇+M₈ is divisible by sixteen, the rational Hankel determinant on the three-term diatomic sum at shift four and order 8k+6 is nonzero.
-/

namespace DiatomicQuarter
open DiatomicLift DiatomicSecond DiatomicPair
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 2500
variable {k m n : ℕ} {u v : List ℕ}

def residue (v : List ℕ) : ℤ :=
  -DiatomicOrigin.M v v 2 - DiatomicOrigin.M v v 3 + 3*DiatomicOrigin.M v v 5 +
    4*DiatomicOrigin.M v v 6 + 3*DiatomicOrigin.M v v 7 + DiatomicOrigin.M v v 8

lemma readout (p : Pair k u v) (hn : 4*k+3<n) :
    residue v=2*dot t (W n v) (W n v)-4*qev v (W n v) 0 := by
  have r : 2*qev v (W n v) 0 = DiatomicOrigin.M v v 2 + 2*DiatomicOrigin.M v v 3 +
      3*DiatomicOrigin.M v v 4 + 2*DiatomicOrigin.M v v 5 + DiatomicOrigin.M v v 6 := by
    have e (i : ℕ) : 2*ev t (W n v) (i+1+0) =
        S v (fun j => s (i+j+2)+2*s (i+j+3)+3*s (i+j+4)+2*s (i+j+5)+s (i+j+6)) := by
      unfold ev
      rw [Wev p hn (fun j => t (j+(i+1+0))),← S_mul]
      congr 1
      funext j
      rw [show j+1+(i+1+0)=i+j+2 by omega,show j+2+(i+1+0)=i+j+3 by omega,
        show j+3+(i+1+0)=i+j+4 by omega]
      have h1:=DiatomicLift.two (i+j+2)
      have h2:=DiatomicLift.two (i+j+3)
      have h3:=DiatomicLift.two (i+j+4)
      simp only [Nat.add_assoc,Nat.reduceAdd] at h1 h2 h3 ⊢
      linear_combination -h1-h2-h3
    rw [qev,← S_mul]
    simp only [e,S_add,S_mul,DiatomicOrigin.M,L]
  rw [DiatomicCentral.triple p hn]
  unfold residue
  linear_combination 2*r

lemma diagonal (f : Fin n → ℤ) : (2:ℤ) ∣ dot t f f - ev s f 2 := by
  suffices h : ∀ U : Finset (Fin n),
      (2:ℤ) ∣ (∑ i ∈ U, ∑ j ∈ U, t (j.val+i.val)*f j * f i) - ∑ i ∈ U, s (i.val+2) * f i by
    simpa only [dot,ev,Finset.sum_mul] using h Finset.univ
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    have h : (2:ℤ) ∣ t (i.val+i.val)*f i*f i - s (i.val+2)*f i := by
      have hp : (2:ℤ) ∣ f i * (f i+1) := by
        rcases (show 2 ∣ f i ∨ 2 ∣ f i+1 by omega) with p|p
        · exact dvd_mul_of_dvd_left p _
        · exact dvd_mul_of_dvd_right p _
      have e:=DiatomicLift.two i.val
      rw [← two_mul,t_even,show s i.val+s (i.val+1)=2*t i.val-s (i.val+2) by omega]
      rw [show (2*t i.val-s (i.val+2))*f i*f i - s (i.val+2)*f i =
        2*(t i.val*f i*f i) - s (i.val+2)*(f i*(f i+1)) by ring]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hp _)
    have e : ∑ j ∈ U, t (j.val+i.val)*f j*f i = ∑ j ∈ U, t (i.val+j.val)*f i*f j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.add_comm]
      ring
    simp only [Finset.sum_insert hi,Finset.sum_add_distrib]
    rw [e]
    omega

lemma testDiag (p : Pair k u v) (hm : m=4*k+3) (z : Fin (m+1) → ℤ)
    (hz : (2:ℤ) ∣ z 0) : (2:ℤ) ∣ qev v z 0 - dot t z z := by
  have eq (l : List ℕ) : qev l z 0 = ∑ i : Fin (m+1), T l (i.val+1) * z i := by
    induction l with
    | nil => simp [qev,T]
    | cons j l ih =>
      simp only [qev,T,ev,S_cons,add_mul,Finset.sum_add_distrib] at ih ⊢
      rw [ih]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show i.val+(j+1+0)=j+(i.val+1) by omega]
  have hd:=diagonal z
  suffices e : (2:ℤ) ∣ qev v z 0-ev s z 2 by omega
  rw [eq,ev,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← sub_mul]
  by_cases hi : i=0
  · subst i
    exact dvd_mul_of_dvd_right hz _
  have h0 : i.val≠0 := fun h => hi (Fin.ext h)
  exact dvd_mul_of_dvd_left (p.2.1.2.2 (i.val+1) (by omega) (by omega)) _

lemma diagonalBit (p : Pair k u v) (hm : m=4*k+3) (f : Fin (m+1) → ℤ)
    (h0 : f 0=0) (pf : primitive f) (hf : ∀ i < m, (4:ℤ) ∣ ev t f (i+1)) :
    (16:ℤ) ∣ residue v-2*dot t f f := by
  have hn : 4*k+3 < m+1 := by omega
  have hr : regular 1 m:=regular0 _ _ (by decide) (.inl (by omega))
  have rw0:=Wrows p hm
  have hf' : rows m f := fun i hi => dvd_trans (by decide : (2:ℤ) ∣ 4) (hf i hi)
  obtain ⟨z,hz⟩:=unique (.inl hr) f _ hf' rw0 pf (primW p hn)
  have z0 : (2:ℤ) ∣ z 0 := by
    have row0 (l : List ℕ) (d : ℕ) : col (m+1) l (d+1) 0=0 := by
      induction l with
      | nil => simp [col]
      | cons i l ih => simpa [col] using ih
    rw [hz,Pi.add_apply,two_smul,Pi.add_apply,W,Pi.add_apply,Pi.add_apply,
      row0 _ 0,row0 _ 1,row0 _ 2] at h0
    omega
  have odd0 : (2:ℤ) ∣ dot t (W (m+1) v) z := by
    rw [dot,Fin.sum_univ_succ]
    refine dvd_add (dvd_mul_of_dvd_right z0 _) (Finset.dvd_sum ?_)
    intro i _
    exact dvd_mul_of_dvd_left (rw0 i.val i.isLt) _
  have hc : (4:ℤ) ∣ qev v f 0 := by
    rw [qev,DiatomicPair.support p.2.1.1 _
      (fun i => if i+1 ≤ m then ev t f (i+1) else 0) (by
        intro i hi
        rw [if_pos (by omega)])]
    apply modZero
    intro i
    split_ifs <;> first | exact hf _ (by omega) | exact dvd_zero _
  have d:=testDiag p hm z z0
  rw [hz,qadd] at hc
  rw [hz,expand,readout p hn]
  omega

lemma paramExact (p : Pair k u v) (hm : m=4*k+3)
    (g : Fin m → ℤ) (pg : primitive g)
    (hg : ∀ i : Fin m, (4:ℤ) ∣ ev t g (i.val+2)) :
    (16:ℤ) ∣ residue v - 2*dot (fun i => t (i+2)) g g := by
  let f : Fin (m+1) → ℤ := Fin.cons 0 g
  have h0 : f 0=0 := by simp [f]
  have hf : ∀ i < m, (4:ℤ) ∣ ev t f (i+1) := by
    intro i hi
    rw [ev,Fin.sum_univ_succ]
    simpa only [f,Fin.cons_zero,Fin.cons_succ,Fin.val_succ,mul_zero,zero_add,
      show ∀ j : ℕ, j+1+(i+1)=j+(i+2) by intro;omega,ev] using hg ⟨i,hi⟩
  have pf : primitive f := by
    obtain ⟨i,hi⟩:=pg
    exact ⟨i.succ,by simpa [f] using hi⟩
  have e:=diagonalBit p hm f h0 pf hf
  have r:=DiatomicCentral.taildot t f (by rw [h0];exact dvd_zero _)
  simp only [f,Fin.cons_succ] at r e
  obtain ⟨a,ha⟩:=e
  obtain ⟨b,hb⟩:=r
  change dot t (Fin.cons 0 g) (Fin.cons 0 g)-dot (fun i => t (i+2)) g g=8*b at hb
  exact ⟨a+b,by omega⟩

lemma param (p : Pair k u v) (h : (16:ℤ) ∣ residue v) (hm : m=4*k+3)
    (g : Fin m → ℤ) (pg : primitive g)
    (hg : ∀ i : Fin m, (4:ℤ) ∣ ev t g (i.val+2)) :
    (8:ℤ) ∣ dot (fun i => t (i+2)) g g := by
  have r:=paramExact p hm g pg hg
  omega

lemma always (p : Pair k u v) : (8:ℤ) ∣ residue v := by
  obtain ⟨g,ho,hg,_⟩:=stern_diatomic_filtered_scaled_kernel k
  have e:=paramExact p rfl g ⟨_,ho⟩ hg
  have hd : (4:ℤ) ∣ dot (fun i => t (i+2)) g g := by
    apply Finset.dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    simpa only [ev,Nat.add_assoc] using hg i
  omega
end
end DiatomicQuarter

namespace DiatomicEarly
open DiatomicResponse DiatomicRep DiatomicBase
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 2600
set_option linter.unusedSimpArgs false
variable {n : ℕ}

lemma zeroComm (hr : DiatomicSecond.regular 2 n) (hd : DiatomicSecond.regular 4 (2*n))
    (x y : Z n) (u : V) (hx : Test 2 0 x u) (hy : Test 2 0 y (E u)) :
    E (profile 0 x)+profile 0 y=0 := by
  obtain ⟨d,h⟩:=comm 0 hr
  rw [h _ _ _ hx hy]
  rcases bits d with h0|h1
  · rw [h0,zero_smul]
  exfalso
  let v : V:=((1,1),0)
  obtain ⟨f,hf⟩:=solve 0 hr v
  obtain ⟨g,hg⟩:=solve 0 hr (E v)
  have hv : E (profile 0 f)+profile 0 g=v := by
    rw [h _ _ _ hf hg,h1,one_smul]
    rfl
  have hz : Test 4 0 (zip f g) 0 := by
    intro z
    let p : Z n:= fun i => z (DiatomicBlocks.perm n (.inl i))
    let q : Z n:= fun i => z (DiatomicBlocks.perm n (.inr i))
    have he : z=zip p q := by
      funext i
      obtain ⟨j,rfl⟩:=(DiatomicBlocks.perm n).surjective i
      cases j <;> simp [zip,p,q]
    rw [he,ip0]
    change (form (B (2*2)) (zip f g) (zip p q):F)=0
    rw [(blocks _ _ _ _ _).2.2]
    unfold Test at hf hg
    simp only [Int.cast_add,Int.cast_sub,Int.cast_neg,cancel,sub_eq_add_neg,fneg,zero_add,hf,hg,
      (formA 2 0 0 rfl _ _).1,show 2+1=3 by rfl,(formA 2 0 0 rfl _ _).2]
    rw [←hv,ea,rot,ipadd,ipadd,ipadd]
    grind
  have hz' := clean hd _ hz
  have de (z : Z n) (dz : ∀ i, (2:ℤ) ∣ z i) : profile 0 z=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [DiatomicLift.residue_zero (dz i),zero_smul]
  have a : profile 0 f=0 := de _ fun i => by simpa [zip] using hz' (DiatomicBlocks.perm n (.inl i))
  have b : profile 0 g=0 := de _ fun i => by simpa [zip] using hz' (DiatomicBlocks.perm n (.inr i))
  rw [a,b,E0,add_zero] at hv
  exact (by decide : (0:V)≠((1,1),0)) hv

lemma clearLine (w t : V) (hw : ip w w=1) (r s : F)
    (h : ip w t=0) (g : ip w (E t)=0) (he : t=r • E w+s • w) : t=0 := by
  subst t
  rw [ipr,ipm',ipm',hw] at h
  rw [ea,Esm,Esm,rot,ipr,ipm',ipr,hw,ipm'] at g
  rcases bits r with rfl|rfl <;> rcases bits s with rfl|rfl <;> simp_all

lemma valid (hr : DiatomicSecond.regular 2 n) (hd : DiatomicSecond.regular 4 (2*n))
    (w : V) (hw : ip w w=1) : Valid 1 (base n w 0) := by
  intro x sol
  obtain ⟨t,f,g,h⟩:=DiatomicResponse.split _ sol
  have he := congrArg H h
  rw [(invol _).1] at he
  have e : t=link (base n w 0) x := by
    have he' : (0:V)=t+link (base n w 0) x := he
    exact (show t=t+link (base n w 0) x+link (base n w 0) x from (erase _ _).symm).trans
      (by rw [←he',zero_add])
  obtain ⟨hx,p⟩:=DiatomicBase.read f
  obtain ⟨hy,q⟩:=DiatomicBase.read g
  rw [zero_mul] at p q
  have z0:=zeroComm hr hd _ _ _ hx hy
  have ht : t=0 := by
    apply clearLine w t hw (x.1.2:F) (x.2.2:F) p q
    rw [e]
    change E (profile 0 x.1.1+(x.1.2:F) • w)+(profile 0 x.2.1+(x.2.2:F) • w)=_
    rw [ea,Esm,add_add_add_comm,z0,zero_add]
  obtain ⟨d,hi⟩:=init hr w hw 0
  exact (hi _ _ f g).2 (e.symm.trans ht) ht

lemma early (k : ℕ) (p : Z (4*k+3)) (ho : ¬(2:ℤ) ∣ p (Fin.last (4*k+2)))
    (hp : ready p) (he : ∀ i, (2:ℤ) ∣ DiatomicSecond.ev s p i)
    (h2 : (8:ℤ) ∣ DiatomicSecond.dot (A 2) p p - 4)
    (h3 : (4:ℤ) ∣ DiatomicSecond.dot (A 3) p p)
    (hz : (8:ℤ) ∣ DiatomicSecond.dot (B 2) p p) :
    (LUMoment.hankel b 4 (8*k+6)).det≠0 := by
  obtain ⟨w,l,hw,m⟩:=build p hp he (by rw [formDot];exact h2) (by rw [formDot];exact h3)
  have zl : l=0 := by
    let o : Z (4*k+2) × ℤ:=(0,1)
    have e : transform p o=p := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [transform,o,pad]
    obtain ⟨z,g,hl⟩:=m.t0 o o
    rw [e,formDot] at g
    have z0 : (z:F)=0 := DiatomicLift.residue_zero (by omega)
    simpa [base,o,form] using hl.symm.trans z0
  subst l
  have hr : DiatomicSecond.regular 2 (4*k+2) :=
    DiatomicSecond.regular0 _ _ (by decide) (.inl (by omega))
  have hd : DiatomicSecond.regular 4 (2*(4*k+2)) :=
    DiatomicBinary.regularG 1 (k+1) (by omega) _ _ (by decide) (.inl (by omega))
  have hn : p (Fin.last (4*k+2))≠0 := fun e => ho (e.symm ▸ dvd_zero _)
  rw [show 8*k+6=2^1*(4*k+3) by omega]
  exact m.nonzero (mul_ne_zero (by decide) hn) 1 (valid hr hd w hw)

end
end DiatomicEarly

theorem stern_diatomic_quarter_gap_test (k : ℕ) (u v : List ℕ) (hp : DiatomicPair.Pair k u v)
    (h : (16:ℤ) ∣ DiatomicQuarter.residue v) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ) + sternDiatomic (j+1) +
      sternDiatomic (j+2)) 4 (8*k+6)).det ≠ 0 := by
  obtain ⟨p,ho,hp',he,h2,h3⟩:=stern_diatomic_filtered_scaled_kernel k
  have hz:=DiatomicQuarter.param hp h rfl p ⟨_,ho⟩ hp'
  exact DiatomicHalf.transfer _ _ (DiatomicEarly.early k p ho hp' he h2 h3 hz)
