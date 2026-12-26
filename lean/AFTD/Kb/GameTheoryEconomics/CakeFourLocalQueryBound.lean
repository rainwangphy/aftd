import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoPairFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeFourAffineLineQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeCountableFieldReduction
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# cake_four_local_query_bound

Topic: fair_division   Node: 5aad385ba94d

Provenance: original. Related work: OP-4191 session 9, IN-2731. Toward cake_four_one_pair_query_bound. Adds room for independent errors to the ordered affine extrapolation in cake_four_affine_line_query_bound via strict cross preferences. Uses CakeWindow.strictPair and the hyperreal argument of cake_countable_field_reduction. Compare the project goal https://www.cs.toronto.edu/~nisarg/publication.html and the few-type approximation https://arxiv.org/abs/2208.08670. Experiments with cake_pair_window on 77499. The strict two-pair field construction is CakeWindow.strictPair here. It reuses the tilings of cake_two_pair_field_allocation.

There are a natural number T and a deterministic four-agent cake protocol p using at most T queries on every path with this guarantee. Let f and g be order automorphisms of the real line fixing 0 and 1 and equal to the identity outside [0,1]. For every real order automorphism F equal to g composed with the inverse of f or f composed with the inverse of g, suppose the four differences F((i+1)/4) minus F(i/4), for i=0,1,2,3, are pairwise distinct within that row. There is some ε>0 depending on f,g with the following property for every cake profile μ of four atomless probability measures on the unit interval. Write V_i(x,y) for the real measure of [x,y] in row i. Require f(x)=V_1(0,x) and g(x)=V_2(0,x) throughout [0,1]. Suppose for some real a≥0, on every interval [x,y] with 0≤x≤y≤1, V_0 differs from (1+a)V_1 minus aV_2 by at most ε in absolute value. Also suppose for some real b≥0, on every such interval V_3 differs from (1+b)V_2 minus bV_1 by at most ε in absolute value. Then every legal run of p on μ yields a complete envy-free division with at most two intervals per agent. The protocol and T are the same for all f,g and all coefficients. The conclusion states the full quantifiers and interval comparisons explicitly, with no extra auxiliary predicates.
-/

namespace CakeWindow
open CakeDuet
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def fee (d : K) (i j : A) : K :=
  if i.val < 2 then (if j.val < 2 then 0 else d)
  else (if j.val < 2 then d else 0)

def Strong (E : K ≃o K) : Prop :=
    let V : Fin 4 → K → K := fun i z => if i.val < 2 then z else E z
    ∃ (d : K), 0 < d ∧ ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin 4), t 0 = 0 ∧ t m = 1 ∧
      (∀ l < m, t l ≤ t (l+1)) ∧
      (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
      ∀ i j, fee d i j + (∑ l : Fin m, if o l = j then V i (t (l.val+1)) - V i (t l.val) else 0) ≤
        ∑ l : Fin m, if o l = i then V i (t (l.val+1)) - V i (t l.val) else 0

lemma assemble (d : K) (hd : 0 < d) (E : K ≃o K) (p q : A → K × K)
    (tile : Tiles 0 1 (CakeDuet.box p id + CakeDuet.box q id))
    (fair : ∀ i j, fee d i j + pair E i (p j) (q j) ≤ pair E i (p i) (q i)) : Strong E := by
  obtain ⟨k,t,o,h0,h1,ht,hf⟩ := tile
  refine ⟨d,hd,k,t,o,h0,h1,ht,?_,?_⟩
  · intro i
    have w := hf ℕ (fun p => if p.1=i then 1 else 0)
    have e : ((CakeDuet.box p id + CakeDuet.box q id).map (fun p => if p.1=i then 1 else 0 : A × K × K → ℕ)).sum = 2 := by
      fin_cases i <;> simp [CakeDuet.box,Fin.sum_univ_four]
    rw [e] at w
    exact le_of_eq (by simpa using w)
  have eq (i j : A) : (∑ l : Fin k, if o l = j then
      value E i (t (l.val+1)) - value E i (t l.val) else 0) = pair E i (p j) (q j) := by
    have w := hf K (fun z => if z.1 = j then value E i z.2.2 - value E i z.2.1 else 0)
    refine w.trans ?_
    fin_cases j <;> simp [CakeDuet.box,Fin.sum_univ_four,pair,add_comm]
  exact fun i j => (congrArg (fee d i j + ·) (eq i j)).trans_le ((fair i j).trans_eq (eq i i).symm)

lemma exchange (E : K ≃o K) (l : E 0=0) (r : E 1=1) (g : Strong E.symm) : Strong E := by
  obtain ⟨d,hd,m,t,o,z,u,w,b,ef⟩ := g
  have re (a b : A) : a.rev = b ↔ a = b.rev := by revert a b; decide +kernel
  refine ⟨d,hd,m,fun k => E.symm (t k),fun i => (o i).rev,?_,?_,?_,?_,?_⟩
  · change E.symm (t 0) = 0; rw [z,←l,E.symm_apply_apply,l]
  · change E.symm (t m) = 1; rw [u,←r,E.symm_apply_apply,r]
  · intro k h; exact E.symm.monotone (w k h)
  · intro i
    simpa only [re] using b i.rev
  intro i j
  have e := ef i.rev j.rev
  have revfee : fee d i.rev j.rev = fee d i j := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [revfee] at e
  simp only [re (o _) j,re (o _) i]
  by_cases h : i.val < 2
  · have a : ¬ i.rev.val < 2 := (show ∀ i : A, i.val < 2 → ¬ i.rev.val < 2 by decide +kernel) i h
    simpa only [if_pos h,if_neg a] using e
  have a : i.rev.val < 2 := (show ∀ i : A, ¬ i.val < 2 → i.rev.val < 2 by decide +kernel) i h
  simpa only [if_neg h,if_pos a,E.apply_symm_apply] using e


lemma spare {a b c d : K} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    ∃ δ : K, 0 < δ ∧ δ ≤ a ∧ δ ≤ b ∧ δ ≤ c ∧ δ ≤ d := by
  let δ := min (min a b) (min c d)
  have h : 0 < δ := lt_min (lt_min ha hb) (lt_min hc hd)
  have g : δ ≤ min a b := min_le_left _ _
  have f : δ ≤ min c d := min_le_right _ _
  exact ⟨δ,h,g.trans (min_le_left _ _),g.trans (min_le_right _ _),
    f.trans (min_le_left _ _),f.trans (min_le_right _ _)⟩

lemma shift (E : K ≃o K) (u : E 0=0) (v : E 1=1) {q : K} (e : 4*q=1)
    (h : Hard E q 0) (g : Hard E.symm q 3) : Strong E := by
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
  have ll : q < E l := by linarith only [low,ae,eq]
  have llo : E.symm q < l := by simpa using E.symm.strictMono ll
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
  have z1 : E (2*q)-E q+(E X.2-E X.1) < E l := by
    linarith only [xp0.1,xp0.2.2,ae,rat,eq,v,e]
  have z2 : E 1-E (3*q)+(E Y.2-E Y.1) < E l := by
    linarith only [xp0.2.1,xp0.2.2,ae,eq,v,e,ll]
  have pt := place q l a b (pos.trans llo.le) lq (by linarith) aa ab b3 (by linarith) d
  obtain ⟨δ,hδ,d1,d2,d3,d4⟩ := spare tp (sub_pos.mpr llo) (sub_pos.mpr z1) (sub_pos.mpr z2)
  refine assemble δ hδ E ![(q,2*q),(3*q,1),(0,l),(2*q,a)] ![X,Y,(0,0),(l,q)] pt ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pair,value,fee] <;>
    linarith only [eq,u,v,ax,xp.1,xp.2,e,lq,tt,d1,d2,d3,d4]
end
end CakeWindow
namespace CakeWindow
open CakeDuet
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma deal (s q w a b t g : K) (X Y : A → K) (i j k l : A)
    (bij : ∀ u v h m : A, ((u=i ∧ v=j) ∨ (u=j ∧ v=i)) →
      ((h=k ∧ m=l) ∨ (h=l ∧ m=k)) → Function.Bijective (![u,v,h,m] : A → A))
    (x0 : X i=s) (x1 : X j=s) (xp : 0 < s) (nk : 0 ≤ X k) (nl : 0 ≤ X l) (xa : X k + X l < 2*s)
    (y0 : Y k=t) (y1 : Y l=t) (yg : Y i + Y j = g-2*t)
    (yp : 0 ≤ Y i) (yq : 0 ≤ Y j)
    (lo : a+g-2*t < w+t) (hi : 2*b+g-2*t < 2*(w+t)) :
    ∃ σ : A → A, Function.Bijective σ ∧ ∃ δ : K, 0 < δ ∧
      let U : A → K := ![q,q,q,q-(2*s+X k+X l)]
      let V : A → K := ![a,b,w,w]
      ∀ h m, if h.val < 2 then fee δ h m + (U m+X (σ m)) ≤ U h+X (σ h)
        else fee δ h m + (V m+Y (σ m)) ≤ V h+Y (σ h) := by
  obtain ⟨u,v,st,au,av,bu,bv⟩ : ∃ u v,
      ((u=i ∧ v=j) ∨ (u=j ∧ v=i)) ∧ X u=s ∧ X v=s ∧
      a+Y u < w+t ∧ b+Y v < w+t := by
    rcases le_total (Y i) (Y j) with h|h
    · exact ⟨j,i,.inr ⟨rfl,rfl⟩,x1,x0,by linarith,by linarith⟩
    exact ⟨i,j,.inl ⟨rfl,rfl⟩,x0,x1,by linarith,by linarith⟩
  obtain ⟨o,p,op,yo,zz,co,cp⟩ : ∃ o p, ((o=k ∧ p=l) ∨ (o=l ∧ p=k)) ∧
      Y o=t ∧ Y p=t ∧ X o < s ∧ X p-(2*s+X k+X l) < s := by
    rcases le_total (X k) (X l) with h|h
    · refine ⟨k,l,.inl ⟨rfl,rfl⟩,y0,y1,by linarith,?_⟩
      -- The last comparison uses nonnegativity of the other cell.
      linarith
    exact ⟨l,k,.inr ⟨rfl,rfl⟩,y1,y0,by linarith,by linarith⟩
  obtain ⟨δ,hδ,d1,d2,d3,d4⟩ := spare (sub_pos.mpr bu) (sub_pos.mpr bv)
    (sub_pos.mpr co) (sub_pos.mpr cp)
  refine ⟨_,bij u v o p st op,δ,hδ,?_⟩
  intro U V r z
  fin_cases r <;> fin_cases z <;> norm_num [U,V,fee,au,av,yo,zz] <;>
    linarith only [d1,d2,d3,d4]

lemma gap (E : K ≃o K) (q w a b l r : K)
    (gpos : 0 < E r-E l) (lo : E r-E l < 4*(w-a)) (hi : b < w) :
    ∃ x m z : K, l ≤ x ∧ x ≤ m ∧ m ≤ z ∧ z ≤ r ∧
    ∃ σ : A → A, Function.Bijective σ ∧ ∃ δ : K, 0 < δ ∧
      let U : A → K := ![q,q,q,q-(r-l)]
      let V : A → K := ![a,b,w,w]
      let X : A → K := ![x-l,m-x,z-m,r-z]
      let Y : A → K := ![E x-E l,E m-E x,E z-E m,E r-E z]
      ∀ h n, if h.val < 2 then fee δ h n + (U n+X (σ n)) ≤ U h+X (σ h)
        else fee δ h n + (V n+Y (σ n)) ≤ V h+Y (σ h) := by
  let g := E r-E l
  have eqg : g = E r-E l := rfl
  obtain ⟨t,t0,tc,ta,tb⟩ : ∃ t : K, 0 < t ∧ 4*t < g ∧ a+g-2*t < w+t ∧
      2*b+g-2*t < 2*(w+t) := by
    obtain ⟨d,dp,df,dg,dh,_⟩ := spare gpos (sub_pos.mpr lo) (sub_pos.mpr hi) gpos
    exact ⟨(g-d/4)/4,by linarith,by linarith,by linarith,by linarith⟩
  let h := E.symm (E l+2*t)
  let k := E.symm (E r-2*t)
  have hE : E h = E l+2*t := E.apply_symm_apply _
  have kE : E k = E r-2*t := E.apply_symm_apply _
  have hl : l < h := E.lt_iff_lt.mp (by linarith)
  have kh : h < k := E.lt_iff_lt.mp (by linarith)
  have kr : k < r := E.lt_iff_lt.mp (by linarith)
  by_cases left : r-k < k-l
  · let x := (l+k)/2
    let z := E.symm ((E k+E r)/2)
    have hx : 2*x=l+k := by unfold x; ring
    have hz : 2*E z=E k+E r := by unfold z; rw [E.apply_symm_apply]; ring
    have lx : l ≤ x := by linarith
    have xk : x ≤ k := by linarith
    have kz : k ≤ z := E.le_iff_le.mp (by linarith)
    have zr : z ≤ r := E.le_iff_le.mp (by linarith)
    refine ⟨x,k,z,lx,xk,kz,zr,?_⟩
    have D := deal (x-l) q w a b t g ![x-l,k-x,z-k,r-z]
      ![E x-E l,E k-E x,E z-E k,E r-E z] 0 1 2 3 CakeFlex.perm1 rfl
      (by change k-x=x-l; linarith) (by linarith) (sub_nonneg.mpr kz) (sub_nonneg.mpr zr)
      (by change z-k+(r-z)<2*(x-l); linarith)
      (by change E z-E k=t; linarith) (by change E r-E z=t; linarith)
      (by change E x-E l+(E k-E x)=g-2*t; linarith)
      (sub_nonneg.mpr (E.monotone lx)) (sub_nonneg.mpr (E.monotone xk)) ta tb
    have e : 2*(x-l)+(z-k)+(r-z) = r-l := by linarith
    rw [←e]
    exact D
  let x := E.symm ((E l+E h)/2)
  let z := (h+r)/2
  have hx : 2*E x=E l+E h := by unfold x; rw [E.apply_symm_apply]; ring
  have hz : 2*z=h+r := by unfold z; ring
  have lx : l ≤ x := E.le_iff_le.mp (by linarith)
  have xh : x ≤ h := E.le_iff_le.mp (by linarith)
  have hz' : h ≤ z := by linarith
  have zr : z ≤ r := by linarith
  refine ⟨x,h,z,lx,xh,hz',zr,?_⟩
  have D := deal (z-h) q w a b t g ![x-l,h-x,z-h,r-z]
    ![E x-E l,E h-E x,E z-E h,E r-E z] 2 3 0 1 CakeFlex.perm2 rfl
    (by change r-z=z-h; linarith) (by linarith) (sub_nonneg.mpr lx) (sub_nonneg.mpr xh)
    (by change x-l+(h-x)<2*(z-h); linarith)
    (by change E x-E l=t; linarith) (by change E h-E x=t; linarith)
    (by change E z-E h+(E r-E z)=g-2*t; linarith)
    (sub_nonneg.mpr (E.monotone hz')) (sub_nonneg.mpr (E.monotone zr)) ta tb
  have e : 2*(z-h)+(x-l)+(h-x) = r-l := by linarith
  rw [←e]
  exact D

lemma trim (E : K ≃o K) (u : E 0=0) (v : E 1=1) {q : K} (e : 4*q=1)
    (p : A ≃ A) (ord : Monotone (cost E q ∘ p))
    (strict : Function.Injective (cost E q))
    (slack : cost E q (p 3) - cost E q (p 2) <
      4 * (cost E q (p 2)-cost E q (p 0))) : Strong E := by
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
  have step (i j : A) (lt : i < j) : cost E q (p i) < cost E q (p j) :=
    lt_of_le_of_ne (ord lt.le) (fun l => (ne_of_lt lt) (p.injective (strict l)))
  have gs : 0 < E r - E y := by
    have k : w < E r - E (s h.castSucc) := step 2 3 (by decide)
    linarith only [k,eq]
  have g : E r-E y < 4*(w-cost E q (p 0)) := by
    change E r-E (s h.castSucc)-w < 4*(w-cost E q (p 0)) at slack
    linarith only [slack,eq]
  obtain ⟨x,m,z,yx,xm,mz,zr,σ,b,δ,hδ,win⟩ := gap E q w (cost E q (p 0))
    (cost E q (p 1)) y r gs g (step 1 2 (by decide))
  let d : A ≃ A := Equiv.ofBijective σ b
  let P : A → K × K := ![(y,x),(x,m),(m,z),(z,r)]
  have tt : Tiles y r (CakeDuet.box (fun i => P (d i)) id) := by
    rw [←pack]; exact chain y x m z r _ yx xm mz zr
  let L (j : A) := if j=h then y else s j.succ
  let R (j : A) := (s j.castSucc,L j)
  have main : Tiles 0 1 (CakeDuet.box (fun i => R (p i)) id + CakeDuet.box (fun i => P (d i)) id) := by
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
  apply assemble δ hδ E _ _ main
  let a : A → K := ![q,q,q,q-(r-y)]
  let b' : A → K := ![cost E q (p 0),cost E q (p 1),w,w]
  let X : A → K := ![x-y,m-x,z-m,r-z]
  let Y : A → K := ![E x-E y,E m-E x,E z-E m,E r-E z]
  have av (i : A) : (R (p i)).2-(R (p i)).1 = a i := by
    by_cases hi : i=3
    · subst i
      change L (p 3)-s (p 3).castSucc = q-(s (p 3).succ-y)
      rw [show L (p 3)=y from if_pos rfl]
      linarith only [hs (p 3)]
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
  have z' : if i.val < 2 then fee δ i j + (a j+X (d j)) ≤ a i+X (d i)
      else fee δ i j + (b' j+Y (d j)) ≤ b' i+Y (d i) := win i j
  by_cases k : i.val < 2
  · simpa only [pair,value,if_pos k,av,ax] using z'
  simpa only [pair,value,if_neg k,bv,by'] using z'

lemma unripe (E : K ≃o K) (u : E 0=0) (v : E 1=1) {q : K} (e : 4*q=1)
    (strict : Function.Injective (cost E q)) (bad : ¬ Strong E) : ∃ h, Hard E q h := by
  let f := cost E q
  let p := Tuple.sort f
  have g : Monotone (f ∘ p) := Tuple.monotone_sort f
  have ord (i j : A) (le : i ≤ j) : f (p i) ≤ f (p j) := g le
  have fail : 4*(f (p 2)-f (p 0)) ≤ f (p 3)-f (p 2) :=
    le_of_not_gt (fun s => bad (trim E u v e p g strict s))
  have total : ∑ i, f (p i) = 4*q := (Equiv.sum_comp p f).trans (basic E u v e).2.2
  rw [Fin.sum_univ_four] at total
  have a : f (p 0) < f (p 1) := lt_of_le_of_ne (ord 0 1 (by decide))
    (fun l => (by decide : (0:A) ≠ 1) (p.injective (strict l)))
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


end
end CakeWindow

theorem CakeWindow.strictPair (K : Type) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (E : K ≃o K) (left : E 0=0) (right : E 1=1)
    (regular : ∀ F : K ≃o K, F=E ∨ F=E.symm →
      Function.Injective (fun i : Fin 4 =>
        F (((i.val+1 : ℕ) : K)/4) - F ((i.val:K)/4))) :
    let V : Fin 4 → K → K := fun i z => if i.val < 2 then z else E z
    ∃ (d : K), 0 < d ∧ ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin 4), t 0 = 0 ∧ t m = 1 ∧
      (∀ l < m, t l ≤ t (l+1)) ∧
      (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
      ∀ i j : Fin 4, (if i.val < 2 then (if j.val < 2 then 0 else d)
                  else (if j.val < 2 then d else 0)) +
        (∑ l : Fin m, if o l = j then V i (t (l.val+1)) - V i (t l.val) else 0) ≤
        ∑ l : Fin m, if o l = i then V i (t (l.val+1)) - V i (t l.val) else 0 := by
  change CakeWindow.Strong E
  by_contra bad
  have other : ¬ CakeWindow.Strong E.symm := fun ok => bad (CakeWindow.exchange E left right ok)
  have l : E.symm 0=0 := by rw [←left,E.symm_apply_apply,left]
  have r : E.symm 1=1 := by rw [←right,E.symm_apply_apply,right]
  let q : K := 1/4
  have eq : 4*q=1 := by unfold q; ring
  have cut (i : Fin 5) : CakeDuet.marks q i = (i.val:K)/4 := by
    fin_cases i <;> norm_num [CakeDuet.marks,q]
  have inj (F : K ≃o K) (h : F=E ∨ F=E.symm) : Function.Injective (CakeDuet.cost F q) := by
    intro i j e
    apply regular F h
    simp only [CakeDuet.cost,cut,Fin.val_succ,Fin.val_castSucc] at e
    exact e
  obtain ⟨i,h⟩ := CakeWindow.unripe E left right eq (inj E (.inl rfl)) bad
  obtain ⟨j,g⟩ := CakeWindow.unripe E.symm l r eq (inj E.symm (.inr rfl)) other
  rcases CakeDuet.opposite E left right eq h g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bad (CakeWindow.shift E left right eq h g)
  exact other (CakeWindow.shift E.symm l r eq g h)

namespace CakeLocal
open CakeField Filter TwoIntervals
noncomputable section
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 3600
abbrev A := Fin 4
abbrev Iso := ℝ ≃o ℝ

inductive Code
  | zero | one
  | neg (x : Code) | inv (x : Code)
  | add (x y : Code) | mul (x y : Code)
  | go (x : Code) | back (x : Code)
  deriving Countable, Inhabited

def run (E : Iso) : Code → ℝ
  | .zero => 0
  | .one => 1
  | .neg x => -run E x
  | .inv x => (run E x)⁻¹
  | .add x y => run E x + run E y
  | .mul x y => run E x * run E y
  | .go x => E (run E x)
  | .back x => E.symm (run E x)

def word (p : ℕ → Iso) (x : Code) : CakeField.Seq := fun k => run (p k) x

def hull (p : ℕ → Iso) : Subfield Hyperreal where
  carrier := Set.range (fun e => H (word p e))
  zero_mem' := ⟨.zero,rfl⟩
  one_mem' := ⟨.one,rfl⟩
  add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨.add a b,rfl⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨.mul a b,rfl⟩
  neg_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨.neg a,rfl⟩
  inv_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨.inv a,rfl⟩

def term (p : ℕ → Iso) (x : hull p) : Code := Classical.choose
  (show ∃ a, H (word p a) = x.val from x.property)
lemma spec (p : ℕ → Iso) (x : hull p) : H (word p (term p x)) = x.val :=
  Classical.choose_spec (show ∃ a, H (word p a) = x.val from x.property)

def act (p : ℕ → Iso) (x : hull p) : hull p :=
  ⟨H (word p (.go (term p x))),⟨.go (term p x),rfl⟩⟩

lemma move (p : ℕ → Iso) {x : hull p} {u : CakeField.Seq} (hx : H u=x.val) :
    H (fun k => p k (u k)) = (act p x).val := by
  apply eqv.mpr
  filter_upwards [eqv.mp (hx.trans (spec p x).symm)] with k h
  exact congrArg (p k) h

def lift (p : ℕ → Iso) : hull p ≃o hull p := by
  have cmp (x y : hull p) : act p x ≤ act p y ↔ x ≤ y := by
    change (act p x).val ≤ (act p y).val ↔ x.val ≤ y.val
    rw [←move p (spec p x),←move p (spec p y),←spec p x,←spec p y,lev,lev]
    simp only [OrderIso.le_iff_le]
  have inj : Function.Injective (act p) := by
    intro x y e
    exact le_antisymm ((cmp x y).mp e.le) ((cmp y x).mp e.ge)
  have sur : Function.Surjective (act p) := by
    intro y
    let x : hull p := ⟨H (word p (.back (term p y))),⟨.back (term p y),rfl⟩⟩
    refine ⟨x,Subtype.ext ?_⟩
    rw [←move p (x:=x) (u:=word p (.back (term p y))) rfl,←spec p y]
    apply eqv.mpr
    exact Eventually.of_forall fun k => (p k).apply_symm_apply _
  exact ⟨Equiv.ofBijective _ ⟨inj,sur⟩,cmp _ _⟩

lemma back (p : ℕ → Iso) {x : hull p} {u : CakeField.Seq} (hx : H u=x.val) :
    H (fun k => (p k).symm (u k)) = ((lift p).symm x).val := by
  let y := (lift p).symm x
  have eq : act p y=x := (lift p).apply_symm_apply _
  apply Eq.trans _ (spec p y)
  have e := move p (spec p y)
  rw [eq] at e
  apply eqv.mpr
  filter_upwards [eqv.mp (hx.trans e.symm)] with k h
  exact (p k).symm_apply_eq.mpr h

def Smooth (E : Iso) : Prop :=
  E 0 = 0 ∧ E 1 = 1 ∧ ∀ F : Iso, F=E ∨ F=E.symm →
    Function.Injective (fun i : A => F (((i.val+1 : ℕ):ℝ)/4) - F ((i.val:ℝ)/4))

lemma distinct (p : ℕ → Iso) (s : ∀ k, Smooth (p k)) (F : hull p ≃o hull p)
    (h : F=lift p ∨ F=(lift p).symm) :
    Function.Injective (fun i : A =>
      F (((i.val+1 : ℕ) : hull p)/4) - F ((i.val:hull p)/4)) := by
  obtain ⟨f,hf,app⟩ : ∃ f : ℕ → Iso, (∀ k, f k=p k ∨ f k=(p k).symm) ∧
      ∀ (x : hull p) (u : CakeField.Seq), H u=x.val → H (fun k => f k (u k))=(F x).val := by
    rcases h with rfl|rfl
    · exact ⟨p,fun _ => .inl rfl,fun _ _ h => move p h⟩
    exact ⟨fun k => (p k).symm,fun _ => .inr rfl,fun _ _ h => back p h⟩
  have point (n : ℕ) : H (fun k => f k ((n:ℝ)/4)) = (F ((n:hull p)/4)).val := by
    apply app _ (fun _ => (n:ℝ)/4)
    have cast (a : ℕ) : ((a:ℝ):Hyperreal) = a := by
      induction a with
      | zero => simp
      | succ b ih => simp [Nat.cast_succ,ih]
    change (((n:ℝ)/4):Hyperreal) = (hull p).subtype ((n:hull p)/4)
    rw [map_div₀,map_natCast,map_ofNat,cast]
  intro i j e
  have diff (z : A) : H (fun k => f k (((z.val+1 : ℕ):ℝ)/4)-f k ((z.val:ℝ)/4)) =
      (hull p).subtype (F (((z.val+1 : ℕ):hull p)/4)-F ((z.val:hull p)/4)) := by
    rw [map_sub]
    exact congrArg₂ (· - ·) (point (z.val+1)) (point z.val)
  obtain ⟨k,hk⟩ := (eqv.mp ((diff i).trans ((congrArg (hull p).subtype e).trans (diff j).symm))).exists
  exact (s k).2.2 (f k) (hf k) hk

def Ready (E : Iso) (T : Finset Code) : Prop :=
    ∃ (d : ℝ), 0 < d ∧ ∃ (m : ℕ) (t : ℕ → ℝ) (o : Fin m → A), t 0=0 ∧ t m=1 ∧
    (∀ l < m, t l ≤ t (l+1)) ∧ (∀ l ≤ m, ∃ a ∈ T, run E a=t l) ∧
    (∀ i, (Finset.univ.filter fun l => o l=i).card ≤ 2) ∧
    ∀ i j : A, CakeWindow.fee d i j +
      (∑ l : Fin m, if o l=j then (if i.val<2 then t (l.val+1) else E (t (l.val+1))) -
        (if i.val<2 then t l.val else E (t l.val)) else 0) ≤
      (∑ l : Fin m, if o l=i then (if i.val<2 then t (l.val+1) else E (t (l.val+1))) -
        (if i.val<2 then t l.val else E (t l.val)) else 0)

theorem uniform : ∃ T : Finset Code, ∀ E : Iso, Smooth E → Ready E T := by
  by_contra! fail
  obtain ⟨g,hg⟩ := exists_surjective_nat Code
  let T (k : ℕ) := (Finset.range k).image g
  choose p hp bad using fun k => fail (T k)
  let E := lift p
  have e0 : E 0=0 := by
    apply Subtype.ext
    change (act p 0).val = _
    rw [←move p (x:=0) (u:=0) rfl]
    apply eqv.mpr
    exact Eventually.of_forall fun k => (hp k).1
  have e1 : E 1=1 := by
    apply Subtype.ext
    change (act p 1).val = _
    rw [←move p (x:=1) (u:=1) rfl]
    apply eqv.mpr
    exact Eventually.of_forall fun k => (hp k).2.1
  obtain ⟨d,pos,m,t,o,z,r,inc,cnt,ef⟩ :=
    CakeWindow.strictPair (hull p) E e0 e1 (distinct p hp)
  let x (l : ℕ) := word p (term p (t l))
  let y := word p (term p d)
  have hx (l : ℕ) : H (x l)=(t l).val := spec p _
  have hy : H y=d.val := spec p _
  have ep : ∀ᶠ k in U, 0 < y k := by
    have he : ¬ ∀ᶠ k in U, y k ≤ 0 := by
      intro h
      have w : H y ≤ H 0 := lev.mpr h
      rw [hy] at w
      exact pos.not_ge w
    exact (Ultrafilter.eventually_not.mpr he).mono fun k h => lt_of_not_ge h
  have ez : H (x 0) = H 0 := (hx _).trans (by rw [z]; rfl)
  have er : H (x m) = H 1 := (hx _).trans (by rw [r]; rfl)
  have einc : ∀ᶠ k in U, ∀ l : Fin m, x l.val k ≤ x (l.val+1) k := by
    rw [eventually_all]
    intro l
    exact lev.mp (by rw [hx,hx]; exact inc _ l.isLt)
  have et : ∀ᶠ k in U, ∀ l : Fin (m+1), term p (t l.val) ∈ T k := by
    rw [eventually_all]
    intro l
    obtain ⟨i,hi⟩ := hg (term p (t l.val))
    filter_upwards [(eventually_gt_atTop i).filter_mono Nat.hyperfilter_le_atTop] with k hk
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hk,hi⟩
  let a (i : A) (l : ℕ) : CakeField.Seq := fun k =>
    if i.val<2 then x l k else p k (x l k)
  let b (i : A) (l : ℕ) : hull p := if i.val<2 then t l else E (t l)
  have hb (i : A) (l : ℕ) : H (a i l)=(b i l).val := by
    by_cases h : i.val<2
    · simpa only [a,b,if_pos h] using hx l
    simp only [a,b,if_neg h]
    exact move p (hx l)
  have cross : ∀ᶠ k in U, ∀ i j : A, CakeWindow.fee (y k) i j + pay o (a i) j k ≤
      pay o (a i) i k := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    have fees : H (fun k => CakeWindow.fee (y k) i j) =
        (hull p).subtype (CakeWindow.fee d i j) := by
      unfold CakeWindow.fee
      by_cases vi : i.val<2 <;> by_cases vj : j.val<2 <;>
        simp only [vi,vj,↓reduceIte] <;> first | exact hy | rfl
    apply (lev (x:= (fun k => CakeWindow.fee (y k) i j) + pay o (a i) j)
      (y:=pay o (a i) i)).mp
    change H (fun k => CakeWindow.fee (y k) i j) + H (pay o (a i) j) ≤ _
    rw [fees,pay_eq o _ _ (hb i),pay_eq o _ _ (hb i)]
    exact ef i j
  obtain ⟨k,h0,h1,hd,he,ht,w⟩ :=
    ((eqv.mp ez).and ((eqv.mp er).and (ep.and (einc.and (et.and cross))))).exists
  apply bad k
  exact ⟨y k,hd,m,fun l => x l k,o,h0,h1,fun l hl => he ⟨l,hl⟩,
    fun l hl => ⟨term p (t l),ht ⟨l,by omega⟩,rfl⟩,cnt,w⟩

abbrev M := Profile 4

def Ext (F : Iso) (μ : M) (i : A) : Prop :=
  (∀ x : ℝ, 0 ≤ x → x ≤ 1 → F x = val μ i (0,x)) ∧
  ∀ x : ℝ, ¬ (0 ≤ x ∧ x ≤ 1) → F x = x

structure Data where
  μ : M
  f : Iso
  g : Iso
  ok : is_cake_profile μ
  left : Ext f μ 1
  right : Ext g μ 2

def Plan (P : Data → Prop) (n : ℕ) :=
  Win (fun μ => ∃ u : Data, u.μ = μ ∧ P u) n

lemma plan_relax {P Q : Data → Prop} {n : ℕ} (h : Plan P n)
    (incl : ∀ w, Q w → P w) : Plan Q n := by
  apply relax h
  rintro μ _ ⟨a,rfl,t⟩
  exact ⟨a,rfl,incl a t⟩

def Reads {α : Type} (f : Data → α) (n : ℕ) : Prop :=
  ∀ (P : Data → Prop) (d : ℕ),
    (∀ y, Plan (fun a => P a ∧ f a=y) d) → Plan P (d+n)

lemma constant {α : Type} (c : α) : Reads (fun _ => c) 0 :=
  fun _ _ h => plan_relax (h c) fun _ p => ⟨p,rfl⟩

lemma Reads.bind {α β : Type} {f : Data → α} {k j : ℕ}
    (r : Reads f k) (w : α → Data → β) (s : ∀ x, Reads (w x) j) :
    Reads (fun u => w (f u) u) (j+k) := by
  intro P n h
  rw [←Nat.add_assoc]
  apply r P
  intro x
  apply s x
  intro y
  apply plan_relax (h y)
  exact fun u z => ⟨z.1.1,by change w (f u) u = y; rw [z.1.2]; exact z.2⟩

lemma Reads.map {α β : Type} {f : Data → α} {k : ℕ}
    (r : Reads f k) (v : α → β) : Reads (fun u => v (f u)) k := by
  intro P d h
  apply r P
  intro a
  exact plan_relax (h (v a)) fun u z => ⟨z.1,congrArg v z.2⟩

lemma Reads.join {α β γ : Type} {f : Data → α} {g : Data → β} {k j : ℕ}
    (r : Reads f k) (s : Reads g j) (v : α → β → γ) :
    Reads (fun u => v (f u) (g u)) (j+k) :=
  r.bind (fun x u => v x (g u)) fun x => s.map (v x)

lemma query (i : A) (p : Part) : Reads (fun u => val u.μ i p) 1 := by
  intro P d h
  apply ask i p
  intro a
  apply relax (h a)
  rintro μ _ ⟨⟨u,rfl,w⟩,e⟩
  exact ⟨u,rfl,w,e⟩

lemma readMap (f : Data → Iso) (i : A) (h : ∀ u, Ext (f u) u.μ i) (x : ℝ) :
    Reads (fun u => f u x) 1 := by
  intro P d step
  apply query i (0,x)
  intro y
  apply plan_relax (step (if 0 ≤ x ∧ x ≤ 1 then y else x))
  intro u g
  refine ⟨g.1,?_⟩
  split
  · next z => exact ((h u).1 x z.1 z.2).trans g.2
  · next z => exact (h u).2 x z

lemma cutMap (f : Data → Iso) (i : A) (h : ∀ u, Ext (f u) u.μ i) (x : ℝ) :
    Reads (fun u => (f u).symm x) 1 := by
  intro P d step
  by_cases b : 0 ≤ x ∧ x ≤ 1
  · apply mark i (show (0:ℝ) ≤ 1 by norm_num) le_rfl x
    · intro μ hm _
      rwa [whole μ hm i]
    intro y ly yr
    apply relax (step y)
    rintro μ _ ⟨⟨u,rfl,g⟩,e⟩
    exact ⟨u,rfl,g,(f u).symm_apply_eq.mpr ((h u).1 y ly yr |>.trans e).symm⟩
  apply query i (0,x)
  intro y
  exact plan_relax (step x) fun u w => ⟨w.1,(f u).symm_apply_eq.mpr ((h u).2 x b).symm⟩

def Data.E (u : Data) := u.f.symm.trans u.g
def cost : Code → ℕ
  | .one | .zero => 0
  | .neg a | .inv a => cost a
  | .add a b | .mul a b => cost b + cost a
  | .go a | .back a => (1+1) + cost a

lemma code (e : Code) : Reads (fun u => run u.E e) (cost e) := by
  induction e with
  | zero => exact constant (0:ℝ)
  | one => exact constant (1:ℝ)
  | neg x ih => exact ih.map (-·)
  | inv x ih => exact ih.map (·⁻¹)
  | add a b x y => exact x.join y (· + ·)
  | mul a b x y => exact x.join y (· * ·)
  | go a ih =>
    exact ih.bind (fun x u => u.g (u.f.symm x)) fun x =>
      (cutMap Data.f 1 Data.left x).bind (fun z u => u.g z) (readMap Data.g 2 Data.right)
  | back a ih =>
    exact ih.bind (fun x u => u.f (u.g.symm x)) fun x =>
      (cutMap Data.g 2 Data.right x).bind (fun z u => u.f z) (readMap Data.f 1 Data.left)

def pos (e : Code) (u : Data) := u.f.symm (run u.E e)
lemma readPos (e : Code) : Reads (pos e) (1+cost e) :=
  (code e).bind (fun z u => u.f.symm z) (cutMap Data.f 1 Data.left)

lemma collect {α : Type} (v : α → Data → ℝ) (n : α → ℕ) (r : ∀ a, Reads (v a) (n a))
    (T : Finset α) : Reads (fun u (a : T) => v a.val u) (∑ a ∈ T, n a) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro P d h
    exact plan_relax (h (fun _ => 0)) fun u p => ⟨p,by funext z; exact (Finset.notMem_empty z.val z.property).elim⟩
  | @insert a t e ih =>
    rw [Finset.sum_insert e,Nat.add_comm]
    intro P d h
    rw [←Nat.add_assoc]
    apply r a P
    intro y
    apply ih
    intro z
    apply plan_relax (h (fun b => if g : b.val=a then y else
      z ⟨b.val,(Finset.mem_insert.mp b.property).resolve_left g⟩))
    intro u p
    refine ⟨p.1.1,?_⟩
    funext b
    split
    · next g => change v b.val u=y; rw [g,p.1.2]
    · next g => exact congrFun p.2 ⟨b.val,(Finset.mem_insert.mp b.property).resolve_left g⟩

def Admits (T : Finset Code) (u : Data) : Prop :=
  ∃ (m : ℕ) (t : ℕ → ℝ) (o : Fin m → A), (∀ l ≤ m, ∃ e ∈ T, pos e u = t l) ∧
    rw_cake_envy_free_intervals 2 u.μ (.leaf m t o)

abbrev Edge := A × Code × Code
def get (e : Edge) (u : Data) := val u.μ e.1 (pos e.2.1 u,pos e.2.2 u)
def count (e : Edge) := (1+(1+cost e.2.2))+(1+cost e.2.1)
lemma readGet (e : Edge) : Reads (get e) (count e) :=
  (readPos e.2.1).bind (fun x u => val u.μ e.1 (x,pos e.2.2 u)) fun x =>
    (readPos e.2.2).bind (fun y u => val u.μ e.1 (x,y)) fun y => query e.1 (x,y)

lemma table (T : Finset Code) : ∃ n, Plan (Admits T) n := by
  let J : Finset Edge := Finset.univ ×ˢ (T ×ˢ T)
  refine ⟨0+(∑ e ∈ J, count e)+(∑ a ∈ T, (1+cost a)),?_⟩
  apply collect pos (fun a => 1+cost a) readPos T
  intro h
  apply collect get count readGet J
  intro g
  let P (u : Data) := (Admits T u ∧ (fun a : T => pos a.val u)=h) ∧
                       (fun a : J => get a.val u)=g
  change Plan P 0
  by_cases yes : ∃ u, P u
  · obtain ⟨u,⟨⟨m,t,o,mark,win⟩,ph⟩,pg⟩ := yes
    obtain ⟨z,r,inc,cnt,ef⟩ := win
    refine ⟨.leaf m t o,by simp [rw_cake_queries_le],?_⟩
    rintro μ hm ⟨w,rfl,⟨_,qh⟩,qg⟩
    have loc (e) (he : e ∈ T) : pos e w = pos e u :=
      congrFun (qh.trans ph.symm) ⟨e,he⟩
    have same (i j : A) : cake_piece_value w.μ m t o i j = cake_piece_value u.μ m t o i j := by
      apply Finset.sum_congr rfl
      intro l hl
      obtain ⟨a,ha,ea⟩ := mark l.val l.isLt.le
      obtain ⟨b,hb,eb⟩ := mark (l.val+1) l.isLt
      have e := congrFun (qg.trans pg.symm) ⟨(i,a,b),Finset.mem_product.mpr
        ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨ha,hb⟩⟩⟩
      change val w.μ i (pos a w,pos b w) = val u.μ i (pos a u,pos b u) at e
      rw [loc a ha,loc b hb,ea,eb] at e
      split
      · exact e
      rfl
    exact ⟨z,r,inc,cnt,fun i j => by rw [same,same]; exact ef i j⟩
  refine ⟨.leaf 0 (fun _ => 0) Fin.elim0,by simp [rw_cake_queries_le],?_⟩
  rintro μ hm ⟨w,_,p⟩
  exact (yes ⟨w,p⟩).elim

def Near (μ : M) (i a b : A) (ε : ℝ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 →
    |val μ i (x,y) - ((1+r)*val μ a (x,y) - r*val μ b (x,y))| ≤ ε

lemma total {m : ℕ} {μ : M} {i a b : A} {ε : ℝ} (e : 0 < ε)
    (h : Near μ i a b ε) (o : Fin m → A) (t : ℕ → ℝ)
    (inside : ∀ l : Fin m, 0 ≤ t l.val ∧ t l.val ≤ t (l.val+1) ∧ t (l.val+1) ≤ 1) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ j,
      |cake_piece_value μ m t o i j - ((1+r)*cake_piece_value μ m t o a j -
        r*cake_piece_value μ m t o b j)| ≤ m*ε := by
  obtain ⟨r,rp,h⟩ := h
  refine ⟨r,rp,fun j => ?_⟩
  unfold cake_piece_value
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have eq : (∑ _ : Fin m, ε) = m*ε := by simp
  rw [←eq]
  apply Finset.sum_le_sum
  intro l _
  split
  · exact h _ _ (inside l).1 (inside l).2.1 (inside l).2.2
  · simp [e.le]

lemma transfer (T : Finset Code) (f g : Iso)
    (fl : f 0=0) (fr : f 1=1) (ready : Ready (f.symm.trans g) T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : Data, u.f=f → u.g=g →
      Near u.μ 0 1 2 ε → Near u.μ 3 2 1 ε → Admits T u := by
  obtain ⟨d,dp,m,x,o,x0,x1,inc,reach,cap,fair⟩ := ready
  let ε := d/(2*((m:ℝ)+1))
  have ep : 0 < ε := by unfold ε; positivity
  have bound : 2*((m:ℝ)*ε) ≤ d := by
    have e : ε * (2*((m:ℝ)+1))=d := div_mul_cancel₀ d (by positivity)
    linarith
  refine ⟨ε,ep,?_⟩
  intro u uf ug first last
  let t (i : ℕ) := f.symm (x i)
  have z : t 0=0 := by unfold t; rw [x0,←fl,f.symm_apply_apply,fl]
  have r : t m=1 := by unfold t; rw [x1,←fr,f.symm_apply_apply,fr]
  have sorted (l) (hl : l < m) : t l ≤ t (l+1) := f.symm.monotone (inc l hl)
  have lo (l) (hl : l ≤ m) : 0 ≤ t l := by
    induction l with
    | zero => exact z.ge
    | succ l ih => exact (ih (by omega)).trans (sorted l hl)
  have hi (l) (hl : l ≤ m) : t l ≤ 1 := by
    induction hl using Nat.decreasingInduction with
    | self => exact r.le
    | of_succ l h ih => exact (sorted l h).trans ih
  have inside (l : Fin m) : 0 ≤ t l.val ∧ t l.val ≤ t (l.val+1) ∧ t (l.val+1) ≤ 1 :=
    ⟨lo _ l.isLt.le,sorted _ l.isLt,hi _ l.isLt⟩
  let W := cake_piece_value u.μ m t o
  have pay (i : A) (F : Iso) (h : Ext F u.μ i) (j : A) :
      W i j = ∑ l : Fin m, if o l=j then F (t (l.val+1)) - F (t l.val) else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    split
    · rw [h.1 _ (lo _ l.isLt) (hi _ l.isLt),h.1 _ (lo _ l.isLt.le) (hi _ l.isLt.le)]
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
        (splitval u.ok i (inside l).1 (inside l).2.1))
    rfl
  have p (i j : A) (il : i.val<2) :
      CakeWindow.fee d i j + W 1 j ≤ W 1 i := by
    have a : Ext f u.μ 1 := uf ▸ u.left
    rw [pay 1 f a,pay 1 f a]
    simpa only [if_pos il,t,OrderIso.apply_symm_apply] using fair i j
  have q (i j : A) (il : ¬ i.val<2) :
      CakeWindow.fee d i j + W 2 j ≤ W 2 i := by
    have a : Ext g u.μ 2 := ug ▸ u.right
    rw [pay 2 g a,pay 2 g a]
    simpa only [if_neg il,t,OrderIso.trans_apply] using fair i j
  have top : CakeLine.TwoTop W := by
    have nn (i j : A) : 0 ≤ CakeWindow.fee d i j := by
      unfold CakeWindow.fee
      split <;> split <;> first | exact dp.le | exact le_rfl
    exact ⟨fun j => by linarith only [p 0 j (by decide),nn 0 j],
      fun j => by linarith only [p 1 j (by decide),nn 1 j],
      fun j => by linarith only [q 2 j (by decide),nn 2 j],
      fun j => by linarith only [q 3 j (by decide),nn 3 j]⟩
  obtain ⟨a,ap,ha⟩ := total ep first o t inside
  obtain ⟨b,bp,hb⟩ := total ep last o t inside
  have prefer (i j : A) (il : i.val<2) (jl : 2 ≤ j.val) : W 0 j ≤ W 0 i ∧ W 3 i ≤ W 3 j := by
    have c : d + W 1 j ≤ W 1 i := by simpa [CakeWindow.fee,il,not_lt.mpr jl] using p i j il
    have e : d + W 2 i ≤ W 2 j := by simpa [CakeWindow.fee,il,not_lt.mpr jl] using q j i (not_lt.mpr jl)
    have x : 0 ≤ W 1 i-W 1 j + (W 2 j-W 2 i) := by linarith only [dp,c,e]
    change ∀ k, |W 0 k - ((1+a)*W 1 k-a*W 2 k)| ≤ (m:ℝ)*ε at ha
    change ∀ k, |W 3 k - ((1+b)*W 2 k-b*W 1 k)| ≤ (m:ℝ)*ε at hb
    constructor
    · linarith only [(abs_le.mp (ha j)).2,(abs_le.mp (ha i)).1,c,bound,mul_nonneg ap x]
    linarith only [(abs_le.mp (hb i)).2,(abs_le.mp (hb j)).1,e,bound,mul_nonneg bp x]
  obtain ⟨s,win⟩ := CakeLine.opposite W prefer top
  refine ⟨m,t,s.symm ∘ o,?_,z,r,sorted,?_,?_⟩
  · intro l hl
    obtain ⟨a,ha,e⟩ := reach l hl
    refine ⟨a,ha,?_⟩
    unfold pos Data.E
    rw [uf,ug,e]
  · intro i
    simpa only [Function.comp_apply,Equiv.symm_apply_eq] using cap (s i)
  intro i j
  rw [CakeLine.relabel,CakeLine.relabel]
  exact win i _

end
end CakeLocal

theorem cake_four_local_query_bound :
    ∃ (T : ℕ) (p : RwCakeProtocol 4), rw_cake_queries_le T p ∧
    ∀ f g : ℝ ≃o ℝ, f 0=0 → f 1=1 → g 0=0 → g 1=1 →
      (∀ x, ¬ (0 ≤ x ∧ x ≤ 1) → f x=x ∧ g x=x) →
      (∀ F : ℝ ≃o ℝ, F=f.symm.trans g ∨ F=g.symm.trans f →
        Function.Injective (fun i : Fin 4 =>
          F (((i.val+1 : ℕ):ℝ)/4) - F ((i.val:ℝ)/4))) →
      ∃ ε : ℝ, 0 < ε ∧
      ∀ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ →
        let V (i : Fin 4) (x y : ℝ) := (μ i).real (Set.Icc x y)
        (∀ x : ℝ, 0 ≤ x → x ≤ 1 → f x=V 1 0 x ∧ g x=V 2 0 x) →
        (∃ a : ℝ, 0 ≤ a ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 →
          |V 0 x y - ((1+a)*V 1 x y - a*V 2 x y)| ≤ ε) →
        (∃ b : ℝ, 0 ≤ b ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 →
          |V 3 x y - ((1+b)*V 2 x y - b*V 1 x y)| ≤ ε) →
        rw_cake_envy_free_intervals 2 μ p := by
  obtain ⟨T,h⟩ := CakeLocal.uniform
  obtain ⟨d,p,b,w⟩ := CakeLocal.table T
  refine ⟨d,p,b,?_⟩
  intro f g f0 f1 g0 g1 tails distinct
  have good : CakeLocal.Smooth (f.symm.trans g) := by
    refine ⟨?_,?_,distinct⟩
    · have e : f.symm 0 = 0 := f.symm_apply_eq.mpr f0.symm
      simp [e,g0]
    have e : f.symm 1 = 1 := f.symm_apply_eq.mpr f1.symm
    simp [e,g1]
  obtain ⟨ε,e,m⟩ := CakeLocal.transfer T f g f0 f1 (h _ good)
  refine ⟨ε,e,?_⟩
  intro μ hm V live a c
  let u : CakeLocal.Data := ⟨μ,f,g,hm,
    ⟨fun x l r => (live x l r).1,fun x t => (tails x t).1⟩,
    ⟨fun x l r => (live x l r).2,fun x t => (tails x t).2⟩⟩
  exact w μ hm ⟨u,rfl,m u rfl rfl a c⟩
