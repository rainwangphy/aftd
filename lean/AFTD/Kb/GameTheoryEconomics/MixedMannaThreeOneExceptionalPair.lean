import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceAlternative
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceRegular
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceColoring
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_three_one_exceptional_pair

Topic: fair_division   Node: ce668338482d

Provenance: original. Related work: OP-13, arXiv:1807.10684. Compare the fractional-efficiency counterexample in arXiv:2607.17811, Theorem 4.3, the two weaker criteria in arXiv:2509.18673 and EF[1,1] in https://www.cs.toronto.edu/~nisarg/papers/balanced-ef1-fpo.pdf .

For every m and every three-agent table of additive real values on m items, there exist a strictly positive weight vector w for the three agents, two complete allocations A and B, and four agent indices s,t,i,j with all of the following properties at once. In A and in B each item goes to an agent maximizing its value multiplied by its own agent weight from the same w. Both A and B are Pareto efficient among complete assignments. Either A equals B, or there exist two items c,g such that the assignments agree on every item outside {c,g}. We have s ≠ t, i ≠ j, s ≠ i and t ≠ j. A comparison fails if the source strictly envies the target before deletion and after every deletion of one item from either bundle. Every failure in A has source s and target t. Every failure in B has source i and target j and can be repaired by simultaneously deleting one item from the source bundle valued negatively by the source and one item from the target bundle valued positively by the source. Neither allocation is required to have a failure.
-/

set_option maxHeartbeats 2400000
namespace MannaPairBound
open MixedManna MannaSplit MannaMesh MannaPrice MannaWindow Finset
variable {m : ℕ}

def narrow (x y p q : ℝ) :=
  x < y ∧ q < x ∧ y < p ∧ 0 < x+p ∧ y+q < 0 ∧ y+q < x ∧ y < x+p

theorem fromCell (v : Table m) (g c : Fin m) (A : Corners m) (hc : cell v g c A)
    (hp : 0 < v 2 g) (hq : v 2 c < 0) (ht : pattern v A) :
    ∃ x y z : ℝ, narrow x y (v 2 g) (v 2 c) ∧
      (∀ a b i, value v (A a b) i i = load x y (v 2 g) (v 2 c) a b i + z) ∧
      (∀ a b i j, fails v (A a b) i j → MannaPrice.loss x y (v 2 g) (v 2 c) a b i j) := by
  obtain ⟨x,y,z,eq⟩ := MannaWindow.price v g c A hc
  have ord : v 2 c ≤ v 2 g := (hq.trans hp).le
  have move (a b : Bool) (i j : I) (h : fails v (A a b) i j) :
      MannaPrice.loss x y (v 2 g) (v 2 c) a b i j := by
    obtain ⟨_,gg,cc,_,top⟩ := hc
    have base : value v (A a b) i i < value v (A a b) j j :=
      h.1.trans_le (sum_le_sum fun u hu => by
        have hj : A a b u = j := (mem_filter.mp hu).2
        simpa only [hj] using top a b u i)
    have eqg : v (A a b g) g = v 2 g := le_antisymm
      (by simpa [gg] using top false false g (A a b g)) (top a b g _)
    have eqc : v (A a b c) c = v 2 c := le_antisymm
      (by simpa [cc] using top false false c (A a b c)) (top a b c _)
    have ag := MannaWindow.cut _ _ _ _ h g (top a b)
    have ac := MannaWindow.cut _ _ _ _ h c (top a b)
    simp only [@eq_comm _ (A a b g) i,@eq_comm _ (A a b g) j] at ag
    simp only [@eq_comm _ (A a b c) i,@eq_comm _ (A a b c) j] at ac
    rw [eqg,gg,eq,eq] at ag
    rw [eqc,cc,eq,eq] at ac
    rw [eq,eq] at base
    unfold MannaPrice.loss
    exact ⟨by linarith only [base], by linarith only [ag], by linarith only [ac]⟩
  refine ⟨x,y,z,?_,eq,move⟩
  obtain ⟨a,b,d,e⟩ := ht
  have xy : x < y := by simpa using at00 (move _ _ _ _ a)
  have ls : x < 0 ∨ (y < v 2 g ∧ y + v 2 c < 0) := by
    rcases b with b|b
    · have h := at01 (move _ _ _ _ b)
      simp at h
      exact Or.inl h.1
    right
    simpa using at01 (move _ _ _ _ b)
  have rs : (v 2 c < x ∧ 0 < x + v 2 g) ∨ 0 < y := by
    rcases d with d|d
    · left
      simpa using at10 (move _ _ _ _ d)
    have h := at10 (move _ _ _ _ d)
    simp at h
    exact Or.inr h.1
  unfold narrow
  rcases e with e|⟨e,d⟩|⟨e,b⟩
  · have t : y + v 2 c < x ∧ y < x + v 2 g := by simpa using at11 ord (move _ _ _ _ e)
    grind
  · have t := at11 ord (move _ _ _ _ e)
    have u := at10 (move _ _ _ _ d)
    simp at t u
    grind
  have t := at11 ord (move _ _ _ _ e)
  have u := at01 (move _ _ _ _ b)
  simp at t u
  grind

theorem corners (x y p q : ℝ) (hp : 0 < p) (hq : q < 0) (h : narrow x y p q) :
    (∀ i j, MannaPrice.loss x y p q false false i j → i = 0 ∧ j = 1) ∧
    ∃ (a b : Bool) (l r : I), l ≠ 0 ∧ r ≠ 1 ∧ l ≠ r ∧
      l = (if b then 1 else 2) ∧ r = (if a then 0 else 2) ∧
      load x y p q a b r - p ≤ load x y p q a b l - q ∧
      ∀ i j, MannaPrice.loss x y p q a b i j → i = l ∧ j = r := by
  unfold narrow at h
  constructor
  · intro i j u
    have t := at00 u
    grind
  by_cases hx : 0 < x
  · refine ⟨false,true,1,2,by decide,by decide,by decide,rfl,rfl,?_,?_⟩
    · simp [load]
      linarith
    intro i j u
    have t := at01 u
    grind
  by_cases hy : y < 0
  · refine ⟨true,false,2,0,by decide,by decide,by decide,rfl,rfl,?_,?_⟩
    · simp [load]
      linarith
    intro i j u
    have t := at10 u
    grind
  refine ⟨true,true,1,0,by decide,by decide,by decide,rfl,rfl,?_,?_⟩
  · simp [load]
    linarith
  intro i j u
  have t := at11 (hq.trans hp).le u
  grind

def twice (v : Table m) (A : Alloc m) (i j : I) : Prop :=
  ∃ c g, A c = i ∧ A g = j ∧ v i c < 0 ∧ 0 < v i g ∧
    (∑ x ∈ (allocation_bundle A j).erase g, v i x) ≤
      ∑ x ∈ (allocation_bundle A i).erase c, v i x

theorem sameCut (v : Table m) (g c : Fin m) (A : Corners m) (hc : cell v g c A)
    (a b : Bool) (l r : I) (lr : l ≠ r)
    (hl : l = (if b then 1 else 2)) (hr : r = (if a then 0 else 2))
    (h : value v (A a b) r r - v 2 g ≤ value v (A a b) l l - v 2 c)
    (bad : fails v (A a b) l r) : twice v (A a b) l r := by
  obtain ⟨gc,gg,cc,_,top⟩ := hc
  have lg := (gg a b).trans hr.symm
  have lc := (cc a b).trans hl.symm
  have eqg : v r g = v 2 g := le_antisymm
    (by simpa [gg] using top false false g r) (by simpa only [lg] using top a b g 2)
  have eqc : v l c = v 2 c := le_antisymm
    (by simpa [cc] using top false false c l) (by simpa only [lc] using top a b c 2)
  have le : (∑ x ∈ (allocation_bundle (A a b) r).erase g, v l x) ≤
      ∑ x ∈ (allocation_bundle (A a b) l).erase c, v l x := by
    refine le_trans (b := ∑ x ∈ (allocation_bundle (A a b) r).erase g, v r x) ?_ ?_
    · apply sum_le_sum
      intro x hx
      have t : A a b x = r := (mem_filter.mp (mem_of_mem_erase hx)).2
      simpa only [t] using top a b x l
    rw [erase_value,erase_value,lg,lc,if_pos rfl,if_pos rfl,eqg,eqc]
    exact h
  have h1 := bad.2 c (mem_union_left _ (by simp [allocation_bundle,lc]))
  have h2 := bad.2 g (mem_union_right _ (by simp [allocation_bundle,lg]))
  refine ⟨c,g,lc,lg,?_,?_,le⟩
  all_goals
    simp only [erase_value,lc,lg,lr,Ne.symm lr,↓reduceIte] at le h1 h2
    linarith only [le,h1,h2]

theorem liftTwice (v : Table m) (w : Point) (e : Equiv.Perm I) (hw : ∀ i, 0 < w i)
    (A : Alloc m) (i j : I)
    (h : twice (rescale v w e) (pull e A) (e.symm i) (e.symm j)) : twice v A i j := by
  obtain ⟨c,g,hc,hg,h1,h2,le⟩ := h
  simp only [pull,Function.comp_apply,Equiv.symm_apply_eq,Equiv.apply_symm_apply] at hc hg
  simp only [rescale,Equiv.apply_symm_apply] at h1 h2
  simp only [pull_set,rescale,Equiv.apply_symm_apply,← mul_sum] at le
  refine ⟨c,g,hc,hg,?_,?_,(mul_le_mul_iff_right₀ (hw i)).mp le⟩
  · exact lt_of_not_ge fun hn => h1.not_ge (mul_nonneg (hw i).le hn)
  exact lt_of_not_ge fun hn => h2.not_ge (mul_nonpos_of_nonneg_of_nonpos (hw i).le hn)

def linked (v : Table m) (w : Point) (A : Alloc m) :=
  ∀ x i, w i * v i x ≤ w (A x) * v (A x) x

def couple (v : Table m) (w : Point) (A B : Alloc m) (s t i j : I) :=
  (∀ r, 0 < w r) ∧ linked v w A ∧ linked v w B ∧
  efficient v A ∧ efficient v B ∧
  (A = B ∨ ∃ c g, ∀ x, x ≠ c → x ≠ g → A x = B x) ∧
  s ≠ t ∧ i ≠ j ∧ s ≠ i ∧ t ≠ j ∧
  (∀ r k, fails v A r k → r = s ∧ k = t) ∧
  (∀ r k, fails v B r k → r = i ∧ k = j ∧ twice v B r k)

theorem pairOfSquare (v : Table m) (h : mixedSquare v) :
    ∃ w A B s t i j, couple v w A B s t i j := by
  obtain ⟨w,e,g,c,X,hw,hcell,hp,hq,hpat⟩ := h
  let u := rescale v w e
  let Y := fun a b => e ∘ X a b
  have back (a b : Bool) : pull e (Y a b) = X a b := by ext x; simp [pull,Y]
  obtain ⟨x,y,z,hn,total,move⟩ := fromCell u g c X hcell hp hq hpat
  obtain ⟨first,a,b,l,r,l0,r1,lr,hl,hr,le,last⟩ :=
    corners x y (u 2 g) (u 2 c) hp hq hn
  have link (d f : Bool) : linked v w (Y d f) := by
    intro k i
    have t := hcell.2.2.2.2 d f k (e.symm i)
    simpa only [rescale,Equiv.apply_symm_apply,Y,Function.comp_apply] using t
  have po (d f : Bool) : efficient v (Y d f) := weightsEff v _ ⟨w,hw,link d f⟩
  refine ⟨w,Y false false,Y a b,e 0,e 1,e l,e r,hw,link _ _,link _ _,po _ _,po _ _,
    Or.inr ⟨c,g,?_⟩,e.injective.ne (by decide),e.injective.ne lr,e.injective.ne l0.symm,
    e.injective.ne r1.symm,?_,?_⟩
  · intro k kc kg
    simp only [Y,Function.comp_apply,hcell.2.2.2.1 a b k kg kc]
  · intro i j hi
    have hy := pull_bad v w e hw _ _ _ hi
    rw [back] at hy
    obtain ⟨h1,h2⟩ := first _ _ (move _ _ _ _ hy)
    exact ⟨e.symm_apply_eq.mp h1,e.symm_apply_eq.mp h2⟩
  intro i j hi
  have hy := pull_bad v w e hw _ _ _ hi
  rw [back] at hy
  obtain ⟨h1,h2⟩ := last _ _ (move _ _ _ _ hy)
  refine ⟨e.symm_apply_eq.mp h1,e.symm_apply_eq.mp h2,liftTwice v w e hw _ _ _ ?_⟩
  rw [back,h1,h2]
  rw [h1,h2] at hy
  apply sameCut u g c X hcell a b l r lr hl hr _ hy
  rw [total,total]
  linarith only [le]
end MannaPairBound

theorem mixed_manna_three_one_exceptional_pair (m : ℕ) (v : Fin 3 → Fin m → ℝ) :
    ∃ (w : Fin 3 → ℝ) (A B : Fin m → Fin 3) (s t i j : Fin 3),
      MannaPairBound.couple v w A B s t i j := by
  rcases mixed_manna_price_alternative m v with ⟨A,hf,hs⟩ | h
  · have hp := MannaMesh.weightsEff v A hs
    obtain ⟨w,hw,opt⟩ := hs
    have ok (i j) (h : MannaSplit.fails v A i j) : False := by
      rcases hf i j with f|⟨x,hx,f⟩
      · exact h.1.not_ge f
      exact (h.2 x hx).not_ge f
    exact ⟨w,A,A,0,1,1,0,hw,opt,opt,hp,hp,Or.inl rfl,by decide,by decide,
      by decide,by decide,fun i j h => (ok i j h).elim,fun i j h => (ok i j h).elim⟩
  exact MannaPairBound.pairOfSquare v h
