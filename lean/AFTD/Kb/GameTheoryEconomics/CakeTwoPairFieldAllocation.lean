import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeCountableOrderAutomorphismCriterion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_two_pair_field_allocation

Topic: fair_division   Node: 4a1a5bcdcd31

Provenance: original. Related work: OP-4191, IN-2644. Necessary subproblem of the four-agent field criterion cake_countable_order_automorphism_criterion. The question is whether the repeated valuations that obstruct one-slot approaches can be handled by changing two slots together. The connected obstruction and the general cut bound leave two intervals per agent open. See https://www.cs.toronto.edu/~nisarg/publication.html for the two-interval goal. Tools cake_pair_transfer and cake_trim_search.

Over any countable linearly ordered field K, let E be an order automorphism of K that fixes 0 and 1. Let V i be the identity when i is agent 0 or 1, and E when i is agent 2 or 3. There are a natural number m, marks t indexed by the natural numbers and an owner map o from Fin m to Fin 4, with t(0)=0, t(m)=1 and t(l) ≤ t(l+1) for l<m. Each agent owns at most two indices. For all agents i and j, the sum of V i (t(l+1)) minus V i (t(l)) over all indices l owned by j is at most that sum over the indices owned by i.
-/

namespace CakeDuet
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3000
abbrev A := Fin 4
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Sol (E : K ≃o K) : Prop :=
    let V : Fin 4 → K → K := fun i z => if i.val < 2 then z else E z
    ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin 4), t 0 = 0 ∧ t m = 1 ∧
      (∀ l < m, t l ≤ t (l+1)) ∧
      (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
      ∀ i j, (∑ l : Fin m, if o l = j then V i (t (l.val+1)) - V i (t l.val) else 0) ≤
        ∑ l : Fin m, if o l = i then V i (t (l.val+1)) - V i (t l.val) else 0

def Tiles (l r : K) (m : Multiset (A × (K × K))) : Prop :=
  ∃ (k : ℕ) (t : ℕ → K) (o : Fin k → A), t 0 = l ∧ t k = r ∧
    (∀ i < k, t i ≤ t (i+1)) ∧
    ∀ (R : Type) [AddCommMonoid R] (f : A × (K × K) → R),
      (∑ i : Fin k, f (o i, t i, t (i.val+1))) = (m.map f).sum

lemma tileOne (p : (K × K)) (i : A) (hp : p.1 ≤ p.2) :
    Tiles p.1 p.2 { (i,p) } := by
  refine ⟨1,fun j => if j=0 then p.1 else p.2,fun _ => i,by simp,by simp,?_,?_⟩
  · intro j hj
    have : j=0 := by omega
    simpa [this] using hp
  · intro R _ f
    simp

lemma Tiles.join {x y z : K} {m m' : Multiset (A × (K × K))}
    (h : Tiles x y m) (g : Tiles y z m') : Tiles x z (m+m') := by
  obtain ⟨k,t,o,h0,h1,ht,hf⟩ := h
  obtain ⟨l,u,q,g0,g1,gu,gf⟩ := g
  let v (i : ℕ) := if i ≤ k then t i else u (i-k)
  have L (i) (e : i ≤ k) : v i = t i := if_pos e
  have U (i : ℕ) : v (k+i) = u i := by
    cases i with
    | zero => simp [v,h1,g0]
    | succ i => simp [v]
  refine ⟨k+l,v,Fin.addCases o q,(L _ (Nat.zero_le _)).trans h0,(U l).trans g1,?_,?_⟩
  · intro i hi
    by_cases e : i < k
    · rw [L _ e.le,L _ e]
      exact ht i e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
    rw [U, Nat.add_assoc, U]
    exact gu j (by omega)
  · intro R inst f
    rw [Fin.sum_univ_add, Multiset.map_add,Multiset.sum_add,←hf R f,←gf R f]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.addCases_left,Fin.val_castAdd,L _ i.isLt.le,L _ i.isLt]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.addCases_right,Fin.val_natAdd,Nat.add_assoc,U]

def box (p : A → K × K) (o : A → A) : Multiset (A × K × K) :=
  ∑ i, ({(o i,p i)} : Multiset (A × K × K))

lemma pack (p : A → K × K) (e : A ≃ A) :
    box p e.symm = box (fun i => p (e i)) id := by
  unfold box
  rw [←Equiv.sum_comp e (fun i => ({(e.symm i,p i)} : Multiset (A × K × K)))]
  simp

def value (E : K ≃o K) (i : A) (x : K) := if i.val < 2 then x else E x
def pair (E : K ≃o K) (i : A) (p q : K × K) :=
  value E i p.2 - value E i p.1 + (value E i q.2 - value E i q.1)

lemma solve (E : K ≃o K) (p q : A → K × K)
    (tile : Tiles 0 1 (box p id + box q id))
    (fair : ∀ i j, pair E i (p j) (q j) ≤ pair E i (p i) (q i)) : Sol E := by
  obtain ⟨k,t,o,h0,h1,ht,hf⟩ := tile
  refine ⟨k,t,o,h0,h1,ht,?_,?_⟩
  · intro i
    have w := hf ℕ (fun p => if p.1=i then 1 else 0)
    have e : ((box p id + box q id).map (fun p => if p.1=i then 1 else 0 : A × K × K → ℕ)).sum = 2 := by
      fin_cases i <;> simp [box,Fin.sum_univ_four]
    rw [e] at w
    exact le_of_eq (by simpa using w)
  have eq (i j : A) : (∑ l : Fin k, if o l = j then
      value E i (t (l.val+1)) - value E i (t l.val) else 0) = pair E i (p j) (q j) := by
    have w := hf K (fun z => if z.1 = j then value E i z.2.2 - value E i z.2.1 else 0)
    refine w.trans ?_
    fin_cases j <;> simp [box,Fin.sum_univ_four,pair,add_comm]
  exact fun i j => (eq i j).trans_le ((fair i j).trans_eq (eq i i).symm)

lemma chain (l a b c r : K) (o : A → A)
    (w : l ≤ a) (x : a ≤ b) (y : b ≤ c) (z : c ≤ r) :
    Tiles l r (box ![(l,a),(a,b),(b,c),(c,r)] o) := by
  simp only [box,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three]
  exact (((tileOne (l,a) (o 0) w).join (tileOne (a,b) (o 1) x)).join
    (tileOne (b,c) (o 2) y)).join (tileOne (c,r) (o 3) z)

lemma paste (s : Fin 5 → K) (L : A → K) (o : A → A) (h : A)
    (hb : ∀ j, s j.castSucc ≤ L j)
    (he : ∀ j, j ≠ h → L j = s j.succ)
    {m : Multiset (A × K × K)} (g : Tiles (L h) (s h.succ) m) :
    Tiles (s 0) (s 4) (box (fun i => (s i.castSucc,L i)) o + m) := by
  have t (i : A) := tileOne (s i.castSucc,L i) (o i) (hb i)
  have f (i : A) (e : i ≠ h) :
      Tiles (s i.castSucc) (s i.succ) {(o i,s i.castSucc,L i)} := by
    have u := t i
    change Tiles (s i.castSucc) (L i) _ at u
    rw [← he i e]; exact u
  simp only [box,Fin.sum_univ_four]
  fin_cases h
  · have u := ((((t 0).join g).join (f 1 (by decide))).join (f 2 (by decide))).join (f 3 (by decide))
    convert u using 1 <;> abel
  · have u := ((((f 0 (by decide)).join (t 1)).join g).join (f 2 (by decide))).join (f 3 (by decide))
    convert u using 1 <;> abel
  · have u := ((((f 0 (by decide)).join (f 1 (by decide))).join (t 2)).join g).join (f 3 (by decide))
    convert u using 1 <;> abel
  exact ((((f 0 (by decide)).join (f 1 (by decide))).join (f 2 (by decide))).join (t 3)).join g
end
end CakeDuet

namespace CakeFlex
noncomputable section
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma fit (a b q u ρ : K) (w : Fin 4 → K) (i j : Fin 4)
    (ha : a ≤ q) (hb : b ≤ q) (_hu : 0 ≤ u) (hr : 4*(q-a) ≥ ρ ∨ 4*(q-b) ≥ ρ)
    (hi : 0 ≤ w i) (hj : 0 ≤ w j) (hs : w i+w j ≤ 2*u) (ht : 2*(w i+w j) ≤ ρ) :
    ∃ c d, ((c=i ∧ d=j) ∨ (c=j ∧ d=i)) ∧ a+w c ≤ q+u ∧ b+w d ≤ q+u := by
  have disc : a ≤ b → 4*(q-a) ≥ ρ := by intro h; rcases hr with h|h <;> linarith
  have disc' : b ≤ a → 4*(q-b) ≥ ρ := by intro h; rcases hr with h|h <;> linarith
  rcases le_total a b with h|h <;> rcases le_total (w i) (w j) with g|g
  · exact ⟨j,i,.inr ⟨rfl,rfl⟩,by linarith [disc h],by linarith⟩
  · exact ⟨i,j,.inl ⟨rfl,rfl⟩,by linarith [disc h],by linarith⟩
  · exact ⟨i,j,.inl ⟨rfl,rfl⟩,by linarith,by linarith [disc' h]⟩
  · exact ⟨j,i,.inr ⟨rfl,rfl⟩,by linarith,by linarith [disc' h]⟩

lemma finish (s q w a0 a1 b0 b1 gapA gapB : K)
    (sa : a0+a1+gapA=2*q) (sb : 4*(w-b0) ≥ gapB)
    (p0 : b0 ≤ w) (p1 : b1 ≤ w) (p2 : a0 ≤ q) (p3 : a1 ≤ q)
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
      let B : Fin 4 → K := ![b0,b1,w,w]
      ∀ i j, if i.val < 2 then A j+X (σ j) ≤ A i+X (σ i)
        else B j+Y (σ j) ≤ B i+Y (σ i) := by
  obtain ⟨u,v,p,f,g⟩ := fit b0 b1 w (Y c) gapB Y a b p0 p1 hy (.inl sb) ya yb ys yr
  obtain ⟨i,j,z,k,m⟩ := fit a0 a1 q s gapA X c d p2 p3 hs (by rcases le_total a0 a1 with hh|hh; exact .inl (by linarith); exact .inr (by linarith)) xc xd xs xr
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
end CakeFlex

theorem duetGap (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E : K ≃o K) (q w a0 a1 b0 b1 l r : K) (lr : l ≤ r)
    (sa : a0+a1+(r-l)=2*q) (sb : 4*(w-b0) ≥ E r-E l)
    (p0 : b0 ≤ w) (p1 : b1 ≤ w) (p2 : a0 ≤ q) (p3 : a1 ≤ q) :
    ∃ x m z : K, l ≤ x ∧ x ≤ m ∧ m ≤ z ∧ z ≤ r ∧
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧
      let A : Fin 4 → K := ![q,q,a0,a1]
      let B : Fin 4 → K := ![b0,b1,w,w]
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
    exact CakeFlex.finish s q w a0 a1 b0 b1 (r-l) (E r-E l) sa sb p0 p1 p2 p3
      ![x-l,m-x,z-m,r-z] ![E x-E l,E m-E x,E z-E m,E r-E z] 0 1 2 3 CakeFlex.perm1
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
  exact CakeFlex.finish s q w a0 a1 b0 b1 (r-l) (E r-E l) sa sb p0 p1 p2 p3
    ![x-l,m-x,z-m,r-z] ![E x-E l,E m-E x,E z-E m,E r-E z] 2 3 0 1 CakeFlex.perm2
    (by change z-m=s; linarith) (by change r-z=s; linarith) su
    (sub_nonneg.mpr lx) (sub_nonneg.mpr xm)
    (by change x-l+(m-x) ≤ 2*s; linarith)
    (by change 2*(x-l+(m-x)) ≤ r-l; linarith)
    (sub_nonneg.mpr ew) (sub_nonneg.mpr ev)
    (by change E x-E l=E m-E x; linarith)
    (by change 0 ≤ E x-E l; linarith)
    (by change E z-E m+(E r-E z) ≤ 2*(E x-E l); linarith)
    (by change 2*(E z-E m+(E r-E z)) ≤ E r-E l; linarith)

namespace CakeDuet
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3200
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma swapBack (E : K ≃o K) (l : E 0=0) (r : E 1=1) (g : Sol E.symm) : Sol E := by
  obtain ⟨m,t,o,z,u,w,b,ef⟩ := g
  have re (a b : A) : a.rev = b ↔ a = b.rev := by revert a b; decide +kernel
  refine ⟨m,fun k => E.symm (t k),fun i => (o i).rev,?_,?_,?_,?_,?_⟩
  · change E.symm (t 0) = 0; rw [z,←l,E.symm_apply_apply,l]
  · change E.symm (t m) = 1; rw [u,←r,E.symm_apply_apply,r]
  · intro k h; exact E.symm.monotone (w k h)
  · intro i
    simpa only [re] using b i.rev
  intro i j
  have e := ef i.rev j.rev
  simp only [re (o _) j,re (o _) i]
  by_cases h : i.val < 2
  · have a : ¬ i.rev.val < 2 := (show ∀ i : A, i.val < 2 → ¬ i.rev.val < 2 by decide +kernel) i h
    simpa only [if_pos h,if_neg a] using e
  have a : i.rev.val < 2 := (show ∀ i : A, ¬ i.val < 2 → i.rev.val < 2 by decide +kernel) i h
  simpa only [if_neg h,if_pos a,E.apply_symm_apply] using e

def marks (q : K) : Fin 5 → K := ![0,q,2*q,3*q,1]
def cost (E : K ≃o K) (q : K) (i : A) :=
  E (marks q i.succ) - E (marks q i.castSucc)

lemma basic (E : K ≃o K) (u : E 0 = 0) (v : E 1=1) {q : K} (e : 4*q=1) :
    (∀ i : A, marks q i.succ - marks q i.castSucc = q) ∧
    (∀ i : A, 0 ≤ cost E q i) ∧
    ∑ i, cost E q i = 4*q := by
  have h : ∀ i : A, marks q i.succ - marks q i.castSucc = q := by
    intro i
    fin_cases i
    · change q-0=q; ring
    · change 2*q-q=q; ring
    · change 3*q-2*q=q; ring
    change 1-3*q=q; linarith
  refine ⟨h,?_,?_⟩
  · intro i
    exact sub_nonneg.mpr (E.monotone (by linarith [h i] : marks q i.castSucc ≤ marks q i.succ))
  rw [Fin.sum_univ_four]
  change (E q - E 0) + (E (2*q)-E q) + (E (3*q)-E (2*q)) + (E 1-E (3*q)) = 4*q
  linarith

lemma simple (E : K ≃o K) (u : E 0=0) (v : E 1=1) {q : K} (e : 4*q=1)
    (p : A ≃ A) (ord : Monotone (cost E q ∘ p))
    (slack : cost E q (p 3) - cost E q (p 2) ≤
      4 * (cost E q (p 2)-cost E q (p 0))) : Sol E := by
  let s := marks q
  let h := p 3
  let w := cost E q (p 2)
  let y := E.symm (E (s h.castSucc)+w)
  let r := s h.succ
  have w0 : 0 ≤ w := (basic E u v e).2.1 _
  have w1 : w ≤ E r-E (s h.castSucc) := ord (show (2:A) ≤ 3 by decide)
  have eq : E y = E (s h.castSucc)+w := E.apply_symm_apply _
  have ly : s h.castSucc ≤ y := E.le_iff_le.mp (by linarith)
  have yr : y ≤ r := E.le_iff_le.mp (by linarith)
  have hs : ∀ i : A, s i.succ-s i.castSucc=q := (basic E u v e).1
  have hq : 0 < q := by linarith
  have g : 4*(w-cost E q (p 0)) ≥ E r-E y := by
    change E r-E (s h.castSucc)-w ≤ 4*(w-cost E q (p 0)) at slack
    linarith
  obtain ⟨x,m,z,yx,xm,mz,zr,σ,b,win⟩ := duetGap K E q w q (y-s h.castSucc)
    (cost E q (p 0)) (cost E q (p 1)) y r yr
    (by change _ + (s h.succ-y) = _; linarith [hs h]) g
    (ord (show (0:A) ≤ 2 by decide)) (ord (show (1:A) ≤ 2 by decide))
    le_rfl (by change y ≤ s h.succ at yr; linarith [hs h])
  let d : A ≃ A := Equiv.ofBijective σ b
  let P : A → K × K := ![(y,x),(x,m),(m,z),(z,r)]
  have tt : Tiles y r (box (fun i => P (d i)) id) := by
    rw [←pack]; exact chain y x m z r _ yx xm mz zr
  let L (j : A) := if j=h then y else s j.succ
  let R (j : A) := (s j.castSucc,L j)
  have main : Tiles 0 1 (box (fun i => R (p i)) id + box (fun i => P (d i)) id) := by
    rw [←pack]
    apply paste s L p.symm h
    · intro j
      by_cases hj : j=h
      · subst j; simpa [L] using ly
      rw [show L j = s j.succ from if_neg hj]
      linarith [hs j]
    · exact fun j hj => if_neg hj
    · rw [show L h = y from if_pos rfl]
      exact tt
  apply solve E _ _ main
  let a : A → K := ![q,q,q,y-s h.castSucc]
  let b' : A → K := ![cost E q (p 0),cost E q (p 1),w,w]
  let X : A → K := ![x-y,m-x,z-m,r-z]
  let Y : A → K := ![E x-E y,E m-E x,E z-E m,E r-E z]
  have av (i : A) : (R (p i)).2-(R (p i)).1 = a i := by
    by_cases hi : i=3
    · subst i; change L (p 3)-_ = y-_; rw [show L (p 3)=y from if_pos rfl]
    have ne : p i ≠ h := fun e => hi (p.injective e)
    change L (p i)-_ = _
    rw [show L (p i)=s (p i).succ from if_neg ne,hs]
    fin_cases i <;> first | rfl | contradiction
  have bv (i : A) : E (R (p i)).2-E (R (p i)).1 = b' i := by
    by_cases hi : i=3
    · subst i; change E (L h)-E (s h.castSucc) = w
      rw [show L h=y from if_pos rfl,eq]; ring
    have ne : p i ≠ h := fun e => hi (p.injective e)
    change E (L (p i))-_ = _
    rw [show L (p i)=s (p i).succ from if_neg ne]
    fin_cases i <;> first | rfl | exact (hi rfl).elim
  have ax (i : A) : (P i).2-(P i).1 = X i := by fin_cases i <;> rfl
  have by' (i : A) : E (P i).2-E (P i).1 = Y i := by fin_cases i <;> rfl
  intro i j
  have z' : if i.val < 2 then a j+X (d j) ≤ a i+X (d i)
      else b' j+Y (d j) ≤ b' i+Y (d i) := win i j
  by_cases k : i.val < 2
  · simpa only [pair,value,if_pos k,av,ax] using z'
  simpa only [pair,value,if_neg k,bv,by'] using z'

end
end CakeDuet

namespace CakeDuet
noncomputable section
set_option maxHeartbeats 3200000
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
structure Hard (E : K ≃o K) (q : K) (h : A) : Prop where
  big : q < cost E q h
  low : ∀ i, i ≠ h → cost E q i < q
  ratio : ∀ i j, i ≠ h → j ≠ h → q - cost E q i < 3*(q-cost E q j)

lemma pressure (E : K ≃o K) (u : E 0=0) (v : E 1=1) {q : K} (e : 4*q=1)
    (bad : ¬ Sol E) : ∃ h, Hard E q h := by
  let f := cost E q
  let p := Tuple.sort f
  have g : Monotone (f ∘ p) := Tuple.monotone_sort f
  have ord (i j : A) (le : i ≤ j) : f (p i) ≤ f (p j) := g le
  have fail : 4*(f (p 2)-f (p 0)) < f (p 3)-f (p 2) :=
    lt_of_not_ge (fun s => bad (simple E u v e p g s))
  have total : ∑ i, f (p i) = 4*q := (Equiv.sum_comp p f).trans (basic E u v e).2.2
  rw [Fin.sum_univ_four] at total
  have a := ord 0 1 (by decide)
  have b := ord 1 2 (by decide)
  have rat : q-f (p 0) < 3*(q-f (p 2)) := by linarith only [fail,total,a]
  have bounds (i) (ne : i ≠ p 3) : f (p 0) ≤ f i ∧ f i ≤ f (p 2) := by
    obtain ⟨j,rfl⟩ := p.surjective i
    have h : j ≠ 3 := fun h => ne (congrArg p h)
    have u : ∀ k : A, k ≠ 3 → (0:A) ≤ k ∧ k ≤ 2 := by decide +kernel
    exact ⟨ord 0 j (u j h).1,ord j 2 (u j h).2⟩
  refine ⟨p 3,?_,?_,?_⟩
  · change q < f (p 3)
    linarith only [total,rat,a,b]
  · intro i hi
    change f i < q
    linarith only [(bounds i hi).2,a,b,rat]
  intro i j hi hj
  change q-f i < 3*(q-f j)
  linarith only [(bounds i hi).1,(bounds j hj).2,rat]

lemma opposite (E : K ≃o K) (u : E 0=0) (v : E 1=1) {q : K} (e : 4*q=1)
    {i j : A} (h : Hard E q i) (g : Hard E.symm q j) :
    (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) := by
  have x : E.symm 0 = 0 := by rw [← u,E.symm_apply_apply,u]
  have y : E.symm 1 = 1 := by rw [← v,E.symm_apply_apply,v]
  have a : i ≠ 0 → j=0 := by
    intro l
    by_contra k
    have r : E q-E 0 < q := h.low 0 (Ne.symm l)
    have t : E.symm q-E.symm 0 < q := g.low 0 (Ne.symm k)
    have p := E.symm.strictMono (show E q < q by linarith)
    rw [E.symm_apply_apply] at p
    linarith
  have b : i ≠ 3 → j=3 := by
    intro l
    by_contra k
    have r : E 1-E (3*q) < q := h.low 3 (Ne.symm l)
    have t : E.symm 1-E.symm (3*q) < q := g.low 3 (Ne.symm k)
    have p := E.symm.strictMono (show 3*q < E (3*q) by linarith)
    rw [E.symm_apply_apply] at p
    linarith
  have w : ∀ i j : A, (i ≠ 0 → j=0) → (i ≠ 3 → j=3) →
      (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) := by decide +kernel
  exact w i j a b
end
end CakeDuet

namespace CakeDuet
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma place (q l a b : K) (ll : 0 ≤ l) (lq : l ≤ q) (q2 : q ≤ 2*q)
    (aa : 2*q ≤ a) (ab : a ≤ b) (b3 : b ≤ 3*q) (r : 3*q ≤ 1) (d : Bool) :
    Tiles 0 1 (box ![(q,2*q),(3*q,1),(0,l),(2*q,a)] id +
      box ![if d then (a,b) else (b,3*q),if d then (b,3*q) else (a,b),(0,0),(l,q)] id) := by
  have u := (((((tileOne (0,(0:K)) (2:A) le_rfl).join
    (tileOne (0,l) 2 ll)).join (tileOne (l,q) 3 lq)).join (tileOne (q,2*q) 0 q2)).join
    (tileOne (2*q,a) 3 aa))
  cases d
  · have p := ((u.join (tileOne (a,b) 1 ab)).join (tileOne (b,3*q) 0 b3)).join
      (tileOne (3*q,1) 1 r)
    simp only [box,Fin.sum_univ_four]
    change Tiles (0:K) 1
      ((({((0:A),q,2*q)} : Multiset (A × K × K)) + {(1,3*q,1)} + {(2,0,l)} + {(3,2*q,a)}) +
        ({(0,b,3*q)} + {(1,a,b)} + {(2,0,0)} + {(3,l,q)}))
    convert p using 1 <;> abel
  have p := ((u.join (tileOne (a,b) 0 ab)).join (tileOne (b,3*q) 1 b3)).join
    (tileOne (3*q,1) 1 r)
  simp only [box,Fin.sum_univ_four]
  change Tiles (0:K) 1
    ((({((0:A),q,2*q)} : Multiset (A × K × K)) + {(1,3*q,1)} + {(2,0,l)} + {(3,2*q,a)}) +
      ({(0,a,b)} + {(1,b,3*q)} + {(2,0,0)} + {(3,l,q)}))
  convert p using 1 <;> abel

lemma repair (E : K ≃o K) (u : E 0=0) (v : E 1=1) {q : K} (e : 4*q=1)
    (h : Hard E q 0) (g : Hard E.symm q 3) : Sol E := by
  have p : 0 < q := by linarith
  have hi : q < E q-E 0 := h.big
  have low : E (2*q)-E q < q := h.low 1 (by decide)
  have rat : q-(E 1-E (3*q)) < 3*(q-(E (2*q)-E q)) := h.ratio 3 1 (by decide) (by decide)
  have t1 : E.symm (2*q)-E.symm q < q := g.low 1 (by decide)
  have t2 : E.symm (3*q)-E.symm (2*q) < q := g.low 2 (by decide)
  have pos : 0 ≤ E.symm q := by
    apply E.le_iff_le.mp
    rw [E.apply_symm_apply,u]
    exact p.le
  have small : E.symm q < q := by
    apply E.lt_iff_lt.mp
    rw [E.apply_symm_apply]
    linarith
  let t := (q-E.symm q)/3
  let a := 3*q-2*t
  let b := 3*q-t
  have tt : 3*t = q-E.symm q := by unfold t; ring
  have tp : 0 < t := by linarith
  have ax : a=3*q-2*t := rfl
  have bx : b=3*q-t := rfl
  have aa : 2*q ≤ a := by linarith only [pos,p,tt,ax]
  have ab : a ≤ b := by linarith only [ax,bx,tp]
  have b3 : b ≤ 3*q := by linarith only [bx,tp]
  have ae : 3*q ≤ E a := by
    apply E.symm.le_iff_le.mp
    rw [E.symm_apply_apply]
    linarith only [t1,t2,ax,tt,tp]
  have a2 := E.monotone aa
  have a3 := E.monotone ab
  have b4 := E.monotone b3
  have q3 : E (3*q) < 1 := by
    rw [←v]; exact E.strictMono (by linarith only [p,e])
  let l := E.symm ((E q + E a - E (2*q))/2)
  have eq : 2*E l = E q + E a - E (2*q) := by unfold l; rw [E.apply_symm_apply]; ring
  have ll : q ≤ E l := by linarith only [low,ae,eq]
  have llo : E.symm q ≤ l := by simpa using E.symm.monotone ll
  have lq : l ≤ q := by
    apply E.le_iff_le.mp
    have t : E (3*q)-E (2*q) < q := h.low 2 (by decide)
    linarith only [eq,t,ae,q3,a3,b4,hi,u,p,e]
  let d : Bool := decide (E b-E a ≤ E (3*q)-E b)
  let X := if d then (a,b) else (b,3*q)
  let Y := if d then (b,3*q) else (a,b)
  have xp : X.2-X.1=t ∧ Y.2-Y.1=t := by
    dsimp only [X,Y]
    split <;> constructor <;> dsimp <;> linarith only [ax,bx]
  have xp0 : E X.2-E X.1 ≤ E Y.2-E Y.1 ∧ 0 ≤ E X.2-E X.1 ∧
      E X.2-E X.1+(E Y.2-E Y.1)=E (3*q)-E a := by
    by_cases j : E b-E a ≤ E (3*q)-E b <;>
      simp [X,Y,d,j] <;> (repeat' apply And.intro) <;> linarith
  have z1 : E (2*q)-E q+(E X.2-E X.1) ≤ E l := by
    linarith only [xp0.1,xp0.2.2,ae,rat,eq,v,e]
  have z2 : E 1-E (3*q)+(E Y.2-E Y.1) ≤ E l := by
    linarith only [xp0.2.1,xp0.2.2,ae,eq,v,e,ll]
  have pt := place q l a b (pos.trans llo) lq (by linarith) aa ab b3 (by linarith) d
  refine solve E ![(q,2*q),(3*q,1),(0,l),(2*q,a)] ![X,Y,(0,0),(l,q)] pt ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pair,value] <;>
    linarith only [z1,z2,eq,u,v,ax,xp.1,xp.2,e,lq,tp,tt,llo]
end
end CakeDuet

theorem cake_two_pair_field_allocation (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Countable K] (E : K ≃o K) (left : E 0 = 0) (right : E 1 = 1) :
    let V : Fin 4 → K → K := fun i z => if i.val < 2 then z else E z
    ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin 4), t 0 = 0 ∧ t m = 1 ∧
      (∀ l < m, t l ≤ t (l+1)) ∧
      (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
      ∀ i j, (∑ l : Fin m, if o l = j then V i (t (l.val+1)) - V i (t l.val) else 0) ≤
        ∑ l : Fin m, if o l = i then V i (t (l.val+1)) - V i (t l.val) else 0 := by
  change CakeDuet.Sol E
  by_contra bad
  have other : ¬ CakeDuet.Sol E.symm := fun ok => bad (CakeDuet.swapBack E left right ok)
  have l : E.symm 0=0 := by rw [←left,E.symm_apply_apply,left]
  have r : E.symm 1=1 := by rw [←right,E.symm_apply_apply,right]
  let q : K := 1/4
  have eq : 4*q=1 := by unfold q; ring
  obtain ⟨i,h⟩ := CakeDuet.pressure E left right eq bad
  obtain ⟨j,g⟩ := CakeDuet.pressure E.symm l r eq other
  rcases CakeDuet.opposite E left right eq h g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bad (CakeDuet.repair E left right eq h g)
  exact other (CakeDuet.repair E.symm l r eq g h)
