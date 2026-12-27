import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_price_cell_reduction

Topic: fair_division   Node: 1192a8ab1182

Provenance: original. Related work: OP-13, arXiv:1807.10684. From the two-tie price square analysis in 82799 and 82808.

Consider three real additive utility rows and four complete assignments indexed by two bits a,b. Two distinct items g,c go respectively to agent 0 when a=1 and 1 when b=1, otherwise to 2. Each remaining item has the same owner throughout. At each assignment every item goes to an agent valuing it most. Write i to j for a failure of EF1, meaning strict envy by i toward j persisting after each single deletion from their two bundles. Suppose agent 2 values g at least as much as c. Select one failure per assignment so that for each diagonal its two endpoints and some other corner have three different targets. Conclude jointly that agent 2 values g positively and c negatively and that there is a failure 0 to 1 in 00, one toward 2 in 01, one from 2 in 10, and in addition that at least one of the following three alternatives holds. In 11 there is a failure 1 to 0, or there are failures 1 to 2 in 11 and 2 to 0 in 10, or there are failures 2 to 0 in 11 and 1 to 2 in 01.
-/

set_option maxHeartbeats 2400000
namespace MannaWindow
open MixedManna MannaPrice MannaSplit Finset
variable {m : ℕ}
abbrev Corners (m : ℕ) := Bool → Bool → Fin m → Fin 3
def cell (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : Corners m) : Prop :=
  g ≠ c ∧ (∀ a b, A a b g = (if a then 0 else 2)) ∧
  (∀ a b, A a b c = (if b then 1 else 2)) ∧
  (∀ a b x, x ≠ g → x ≠ c → A a b x = A false false x) ∧
  ∀ a b x i, v i x ≤ v (A a b x) x

def pattern (v : Fin 3 → Fin m → ℝ) (A : Corners m) : Prop :=
  fails v (A false false) 0 1 ∧
  (fails v (A false true) 0 2 ∨ fails v (A false true) 1 2) ∧
  (fails v (A true false) 2 0 ∨ fails v (A true false) 2 1) ∧
  (fails v (A true true) 1 0 ∨
   (fails v (A true true) 1 2 ∧ fails v (A true false) 2 0) ∨
   (fails v (A true true) 2 0 ∧ fails v (A false true) 1 2))

def rescue (v : Fin 3 → Fin m → ℝ) (A : Corners m) : Prop :=
  ∃ B, fair v B ∧ efficient v B ∧
    value v (A false false) 0 0 ≤ value v B 0 0 ∧
    value v (A true true) 1 1 ≤ value v B 1 1 ∧
    value v (A true false) 2 2 ≤ value v B 2 2

def rainbow (t : Bool → Bool → Fin 3) : Prop :=
  (tri (t false false) (t true true) (t false true) ∨
    tri (t false false) (t true true) (t true false)) ∧
  (tri (t false true) (t true false) (t false false) ∨
    tri (t false true) (t true false) (t true true))

theorem cut (v : Fin 3 → Fin m → ℝ) (A : Assignment m) (i j : Fin 3)
    (h : fails v A i j) (x : Fin m) (top : ∀ y r, v r y ≤ v (A y) y) :
    value v A i i - (if A x = i then v (A x) x else 0) <
    value v A j j - (if A x = j then v (A x) x else 0) := by
  have raw : (∑ y ∈ (allocation_bundle A i).erase x, v i y) <
      ∑ y ∈ (allocation_bundle A j).erase x, v i y := by
    by_cases hx : x ∈ allocation_bundle A i ∪ allocation_bundle A j
    · exact h.2 x hx
    simp only [mem_union,not_or] at hx
    rw [erase_eq_of_notMem hx.1,erase_eq_of_notMem hx.2]
    exact h.1
  have hi := raw.trans_le (show (∑ y ∈ (allocation_bundle A j).erase x, v i y) ≤
      ∑ y ∈ (allocation_bundle A j).erase x, v j y from
    sum_le_sum fun y hy => by
      have hj : A y = j := (mem_filter.mp (mem_of_mem_erase hy)).2
      simpa only [hj] using top y i)
  rw [erase_value,erase_value] at hi
  have ea : (if A x = i then v (A x) x else 0) = (if A x = i then v i x else 0) := by
    split <;> grind
  have eb : (if A x = j then v (A x) x else 0) = (if A x = j then v j x else 0) := by
    split <;> grind
  rwa [ea,eb]

theorem price (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : Corners m)
    (hc : cell v g c A) :
    ∃ x y z : ℝ, ∀ a b i, value v (A a b) i i =
      load x y (v 2 g) (v 2 c) a b i + z := by
  obtain ⟨ne,gg,cc,fixa,top⟩ := hc
  let r := mute (mute v g) c
  let w := fun i => value r (A false false) i i
  refine ⟨w 0 - w 2,w 1 - w 2,w 2,?_⟩
  intro a b i
  have constant : value r (A a b) i i = w i := by
    simp only [w,value,allocation_bundle,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases e : x = g
    · simp [r,mute,e]
    by_cases f : x = c
    · simp [r,mute,f]
    rw [fixa a b x e f]
  have eqg : v (A a b g) g = v 2 g := le_antisymm
    (by simpa [gg] using top false false g (A a b g)) (top a b g _)
  have eqc : v (A a b c) c = v 2 c := le_antisymm
    (by simpa [cc] using top false false c (A a b c)) (top a b c _)
  have w0 : w i = (if i = 0 then w 0 - w 2 else if i = 1 then w 1 - w 2 else 0) + w 2 := by
    fin_cases i <;> simp
  change value (mute (mute v g) c) (A a b) i i = w i at constant
  rw [mute_value,mute_value,show mute v g i c = v i c from if_neg ne.symm] at constant
  unfold load
  rw [← gg a b,← cc a b]
  by_cases e : A a b g = i
  · rw [e] at eqg
    by_cases f : A a b c = i
    · rw [f] at eqc
      simp only [if_pos e,if_pos f,if_pos e.symm,if_pos f.symm,eqg,eqc] at constant ⊢
      linarith only [constant,w0]
    simp only [if_pos e,if_neg f,if_pos e.symm,if_neg (Ne.symm f),eqg] at constant ⊢
    linarith only [constant,w0]
  by_cases f : A a b c = i
  · rw [f] at eqc
    simp only [if_neg e,if_pos f,if_neg (Ne.symm e),if_pos f.symm,eqc] at constant ⊢
    linarith only [constant,w0]
  simp only [if_neg e,if_neg f,if_neg (Ne.symm e),if_neg (Ne.symm f)] at constant ⊢
  linarith only [constant,w0]

theorem priceFailure (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : Corners m)
    (hc : cell v g c A) (s t : Bool → Bool → Fin 3)
    (bad : ∀ a b, fails v (A a b) (s a b) (t a b)) :
    ∃ x y, ∀ a b, MannaPrice.loss x y (v 2 g) (v 2 c) a b (s a b) (t a b) := by
  obtain ⟨x,y,z,eq⟩ := price v g c A hc
  obtain ⟨_,gg,cc,_,top⟩ := hc
  refine ⟨x,y,?_⟩
  intro a b
  have ie := bad a b
  have base : value v (A a b) (s a b) (s a b) < value v (A a b) (t a b) (t a b) :=
    ie.1.trans_le (sum_le_sum fun u hu => by
      have ht : A a b u = t a b := (mem_filter.mp hu).2
      simpa only [ht] using top a b u (s a b))
  have eqg : v (A a b g) g = v 2 g := le_antisymm
    (by simpa [gg] using top false false g (A a b g)) (top a b g _)
  have eqc : v (A a b c) c = v 2 c := le_antisymm
    (by simpa [cc] using top false false c (A a b c)) (top a b c _)
  have ag := cut _ _ _ _ ie g (top a b)
  have ac := cut _ _ _ _ ie c (top a b)
  simp only [@eq_comm _ (A a b g) (s a b),@eq_comm _ (A a b g) (t a b)] at ag
  simp only [@eq_comm _ (A a b c) (s a b),@eq_comm _ (A a b c) (t a b)] at ac
  rw [eqg,gg,eq,eq] at ag
  rw [eqc,cc,eq,eq] at ac
  rw [eq,eq] at base
  unfold MannaPrice.loss
  exact ⟨by linarith only [base], by linarith only [ag], by linarith only [ac]⟩

theorem classify (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : Corners m)
    (hc : cell v g c A) (s t : Bool → Bool → Fin 3)
    (bad : ∀ a b, fails v (A a b) (s a b) (t a b))
    (order : v 2 c ≤ v 2 g) (h : rainbow t) :
    0 < v 2 g ∧ v 2 c < 0 ∧ pattern v A := by
  obtain ⟨x,y,p⟩ := priceFailure v g c A hc s t bad
  obtain ⟨pg,pc,s0,t0,t1,s2,diag⟩ := mixed_manna_price_square x y _ _ s t order p h.1 h.2
  have a := bad false false
  have b := bad false true
  have d := bad true false
  have e := bad true true
  rw [s0,t0] at a
  rw [t1] at b
  rw [s2] at d
  have sb : s false true ≠ 2 := by
    intro he
    rw [he] at b
    exact (lt_irrefl _ b.1)
  have td : t true false ≠ 2 := by
    intro he
    rw [he] at d
    exact (lt_irrefl _ d.1)
  refine ⟨pg,pc,a,?_,?_,?_⟩
  · have r : s false true = 0 ∨ s false true = 1 := by omega
    rcases r with r|r
    · exact Or.inl (r ▸ b)
    exact Or.inr (r ▸ b)
  · have r : t true false = 0 ∨ t true false = 1 := by omega
    rcases r with r|r
    · exact Or.inl (r ▸ d)
    exact Or.inr (r ▸ d)
  rcases diag with ⟨u,w⟩|⟨u,w⟩|⟨u,w⟩
  · rw [u,w] at e
    exact Or.inl e
  · rw [u,w] at e
    have r : t true false = 0 := by
      have l := h.1
      unfold tri at l
      rw [t0,t1,w] at l
      omega
    exact Or.inr (Or.inl ⟨e,r ▸ d⟩)
  · rw [u,w] at e
    have guard := MannaPrice.at11 order (p true true)
    have guard' := MannaPrice.at01 (p false true)
    rw [u,w] at guard
    rw [t1] at guard'
    have r : s false true = 1 := by grind
    rw [r] at b
    exact Or.inr (Or.inr ⟨e,b⟩)
end MannaWindow

theorem mixed_manna_price_cell_reduction (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (g c : Fin m) (A : MannaWindow.Corners m) (h : MannaWindow.cell v g c A)
    (order : v 2 c ≤ v 2 g) (s t : Bool → Bool → Fin 3)
    (bad : ∀ a b, MannaSplit.fails v (A a b) (s a b) (t a b))
    (tri : MannaWindow.rainbow t) :
    0 < v 2 g ∧ v 2 c < 0 ∧ MannaWindow.pattern v A := by
  exact MannaWindow.classify v g c A h s t bad order tri
