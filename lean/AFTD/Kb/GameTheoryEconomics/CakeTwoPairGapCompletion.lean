import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_two_pair_gap_completion

Topic: fair_division   Node: ebadf4fbd35e

Provenance: original. Related work: OP-4191, IN-2644. An equal-main allocation for two known pairs can be completed over arbitrary ordered fields if both types have already received two full shares and the residue is one interval. Related to the core step at https://www.cs.cmu.edu/~cpsomas/envy_free.pdf and to the campaign's cake_two_pair_field_allocation. Experiment 76137 tests a method to find suitable mains.

Let K be any linearly ordered field, E an order automorphism of K, and q,a0,a1,b0,b1,l,r elements of K with l ≤ r. Suppose a0+a1+(r−l) = 2q and b0+b1+(E r−E l) = 2q, and each of a0,a1,b0,b1 is at most q. Define A = (q,q,a0,a1) and B = (b0,b1,q,q). Then there exist l ≤ x ≤ m ≤ z ≤ r and a bijection σ on the four indices 0,1,2,3 such that the following holds. Put X = (x−l,m−x,z−m,r−z) and Y = (E x−E l,E m−E x,E z−E m,E r−E z). For any indices i,j, if i < 2 then A j + X (σ j) ≤ A i + X (σ i), and otherwise B j + Y (σ j) ≤ B i + Y (σ i).
-/

namespace CakeMedian
noncomputable section
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma fit (a b q u ρ : K) (w : Fin 4 → K) (i j : Fin 4)
    (ha : a ≤ q) (hb : b ≤ q) (_hu : 0 ≤ u) (hr : a+b+ρ = 2*q)
    (hi : 0 ≤ w i) (hj : 0 ≤ w j) (hs : w i+w j ≤ 2*u) (ht : 2*(w i+w j) ≤ ρ) :
    ∃ c d, ((c=i ∧ d=j) ∨ (c=j ∧ d=i)) ∧ a+w c ≤ q+u ∧ b+w d ≤ q+u := by
  rcases le_total a b with h|h <;> rcases le_total (w i) (w j) with g|g
  · exact ⟨j,i,.inr ⟨rfl,rfl⟩,by linarith,by linarith⟩
  · exact ⟨i,j,.inl ⟨rfl,rfl⟩,by linarith,by linarith⟩
  · exact ⟨i,j,.inl ⟨rfl,rfl⟩,by linarith,by linarith⟩
  · exact ⟨j,i,.inr ⟨rfl,rfl⟩,by linarith,by linarith⟩

lemma finish (s q a0 a1 b0 b1 gapA gapB : K)
    (sa : a0+a1+gapA=2*q) (sb : b0+b1+gapB=2*q)
    (p0 : b0 ≤ q) (p1 : b1 ≤ q) (p2 : a0 ≤ q) (p3 : a1 ≤ q)
    (X Y : Fin 4 → K) (a b c d : Fin 4)
    (bij : ∀ u v i j : Fin 4, ((u=a ∧ v=b) ∨ (u=b ∧ v=a)) →
      ((i=c ∧ j=d) ∨ (i=d ∧ j=c)) → Function.Bijective (![u,v,i,j] : Fin 4 → Fin 4))
    (xa : X a=s) (xb : X b=s) (hs : 0 ≤ s)
    (xc : 0 ≤ X c) (xd : 0 ≤ X d)
    (xs : X c+X d ≤ 2*s) (xr : 2*(X c+X d) ≤ gapA)
    (ya : 0 ≤ Y a) (yb : 0 ≤ Y b) (yc : Y c=Y d) (hy : 0 ≤ Y c)
    (ys : Y a+Y b ≤ 2*Y c) (yr : 2*(Y a+Y b) ≤ gapB) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧
      let A : Fin 4 → K := ![q,q,a0,a1]
      let B : Fin 4 → K := ![b0,b1,q,q]
      ∀ i j, if i.val < 2 then A j+X (σ j) ≤ A i+X (σ i)
        else B j+Y (σ j) ≤ B i+Y (σ i) := by
  obtain ⟨u,v,p,f,g⟩ := fit b0 b1 q (Y c) gapB Y a b p0 p1 hy sb ya yb ys yr
  obtain ⟨i,j,z,k,m⟩ := fit a0 a1 q s gapA X c d p2 p3 hs sa xc xd xs xr
  have au : X u=s ∧ X v=s := by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨xa,xb⟩
    exact ⟨xb,xa⟩
  have bi : Y i=Y c ∧ Y j=Y c := by
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,yc.symm⟩
    exact ⟨yc.symm,rfl⟩
  refine ⟨_,bij u v i j p z,?_⟩
  intro A B h l
  fin_cases h <;> fin_cases l <;>
    simp [A,B,au.1,au.2,bi.1,bi.2] <;> assumption

lemma perm1 : ∀ u v i j : Fin 4, ((u=0 ∧ v=1) ∨ (u=1 ∧ v=0)) →
      ((i=2 ∧ j=3) ∨ (i=3 ∧ j=2)) → Function.Bijective (![u,v,i,j] : Fin 4 → Fin 4) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel
lemma perm2 : ∀ u v i j : Fin 4, ((u=2 ∧ v=3) ∨ (u=3 ∧ v=2)) →
      ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) → Function.Bijective (![u,v,i,j] : Fin 4 → Fin 4) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel
end
end CakeMedian

theorem cake_two_pair_gap_completion (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E : K ≃o K) (q a0 a1 b0 b1 l r : K) (lr : l ≤ r)
    (sa : a0+a1+(r-l)=2*q) (sb : b0+b1+(E r-E l)=2*q)
    (p0 : b0 ≤ q) (p1 : b1 ≤ q) (p2 : a0 ≤ q) (p3 : a1 ≤ q) :
    ∃ x m z : K, l ≤ x ∧ x ≤ m ∧ m ≤ z ∧ z ≤ r ∧
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧
      let A : Fin 4 → K := ![q,q,a0,a1]
      let B : Fin 4 → K := ![b0,b1,q,q]
      let X : Fin 4 → K := ![x-l,m-x,z-m,r-z]
      let Y : Fin 4 → K := ![E x-E l,E m-E x,E z-E m,E r-E z]
      ∀ i j, if i.val < 2 then A j+X (σ j) ≤ A i+X (σ i)
        else B j+Y (σ j) ≤ B i+Y (σ i) := by
  let m := (l+r)/2
  let s := (r-l)/4
  have hm : 2*m = l+r := by unfold m; ring
  have hs : 4*s = r-l := by unfold s; ring
  have su : 0 ≤ s := by linarith
  have lm : l ≤ m := by linarith
  have mr : m ≤ r := by linarith
  have el := E.monotone lm
  have em := E.monotone mr
  rcases le_total (E m-E l) (E r-E m) with h|h
  · let x := (l+m)/2
    let z := E.symm ((E m+E r)/2)
    have hx : 2*x = l+m := by unfold x; ring
    have hz : 2*E z = E m+E r := by unfold z; rw [E.apply_symm_apply]; ring
    have lx : l ≤ x := by linarith
    have xm : x ≤ m := by linarith
    have mz : m ≤ z := E.le_iff_le.mp (by linarith)
    have zr : z ≤ r := E.le_iff_le.mp (by linarith)
    have ew := E.monotone lx
    have ev := E.monotone xm
    refine ⟨x,m,z,lx,xm,mz,zr,?_⟩
    exact CakeMedian.finish s q a0 a1 b0 b1 (r-l) (E r-E l) sa sb p0 p1 p2 p3
      ![x-l,m-x,z-m,r-z] ![E x-E l,E m-E x,E z-E m,E r-E z] 0 1 2 3 CakeMedian.perm1
      (by change x-l=s; linarith) (by change m-x=s; linarith) su
      (sub_nonneg.mpr mz) (sub_nonneg.mpr zr)
      (by change z-m+(r-z) ≤ 2*s; linarith)
      (by change 2*(z-m+(r-z)) ≤ r-l; linarith)
      (sub_nonneg.mpr ew) (sub_nonneg.mpr ev)
      (by change E z-E m=E r-E z; linarith)
      (by change 0 ≤ E z-E m; linarith)
      (by change E x-E l+(E m-E x) ≤ 2*(E z-E m); linarith)
      (by change 2*(E x-E l+(E m-E x)) ≤ E r-E l; linarith)
  let x := E.symm ((E l+E m)/2)
  let z := (m+r)/2
  have hx : 2*E x = E l+E m := by unfold x; rw [E.apply_symm_apply]; ring
  have hz : 2*z = m+r := by unfold z; ring
  have lx : l ≤ x := E.le_iff_le.mp (by linarith)
  have xm : x ≤ m := E.le_iff_le.mp (by linarith)
  have mz : m ≤ z := by linarith
  have zr : z ≤ r := by linarith
  have ew := E.monotone mz
  have ev := E.monotone zr
  refine ⟨x,m,z,lx,xm,mz,zr,?_⟩
  exact CakeMedian.finish s q a0 a1 b0 b1 (r-l) (E r-E l) sa sb p0 p1 p2 p3
    ![x-l,m-x,z-m,r-z] ![E x-E l,E m-E x,E z-E m,E r-E z] 2 3 0 1 CakeMedian.perm2
    (by change z-m=s; linarith) (by change r-z=s; linarith) su
    (sub_nonneg.mpr lx) (sub_nonneg.mpr xm)
    (by change x-l+(m-x) ≤ 2*s; linarith)
    (by change 2*(x-l+(m-x)) ≤ r-l; linarith)
    (sub_nonneg.mpr ew) (sub_nonneg.mpr ev)
    (by change E x-E l=E m-E x; linarith)
    (by change 0 ≤ E x-E l; linarith)
    (by change E z-E m+(E r-E z) ≤ 2*(E x-E l); linarith)
    (by change 2*(E z-E m+(E r-E z)) ≤ E r-E l; linarith)
