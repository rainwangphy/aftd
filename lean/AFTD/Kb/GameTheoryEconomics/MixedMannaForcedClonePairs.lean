import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfClonePrices
import AFTD.Kb.GameTheoryEconomics.MixedMannaOwnerOrderTransfer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceAlternative
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaTwoOrderings
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_forced_clone_pairs

Topic: fair_division   Node: 79fe9ac031b3

Provenance: helper lemma. IN-3334, OP-13, arXiv:1807.10684. Combine mixed_manna_price_alternative with the comparison test in mixed_manna_owner_order_transfer. The row left unchanged is chosen at the price scale supplied by the square. The examples separate the two choices at the square scale and rule out retaining both pivots at the center.

Use three additive real rows v on m items with weakly common signs and no allocation giving all three agents nonnegative utility. A square consists of two distinct items g,c with v₂(g)>0 and v₂(c)<0 and four complete allocations indexed by bits a,b. Each allocation gives each item to a maximizing row. Item g goes to 0 if a=1 and 2 otherwise. Item c goes to 1 if b=1 and 2 otherwise. Each other item has a constant recipient. An arrow denotes strict envy persisting after any single deletion on either side. Require an arrow 0→1 in 00, one toward 2 in 01 and one from 2 in 10. In addition, require one of the following. There is 1→0 in 11, or both 1→2 in 11 and 2→0 in 10, or both 2→0 in 11 and 1→2 in 01. A choice k succeeds if replacing the two rows other than k by their itemwise maximum permits a complete allocation that is EF1 and Pareto efficient for the resulting profile and assigns each item to a recipient whose entry for that item was unchanged. EF1 permits deleting at most one item in total from the two bundles in each comparison. Efficiency is among integral assignments. On five items with g=0 and c=1 the following three examples exist, each with a square. In the first v₂(g)+v₂(c)<0 and only k=0 succeeds. In the second v₂(g)+v₂(c)>0 and only k=1 succeeds. In the third k=0 succeeds, but neither k=0 nor k=1 admits a witnessing allocation giving both g and c to agent 2. Furthermore, on six items there is a square with g=0 and c=1 and v₂(g)+v₂(c)<0 for which k=0 succeeds but every witnessing allocation for k=0 gives the pivot chore to agent 0.
-/

namespace MannaDuoCheck
open MannaDuo MannaBoundary MannaSplit MannaWindow MixedManna Finset
set_option maxHeartbeats 5500000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 480000
set_option synthInstance.maxSize 4000
abbrev I := Fin 3
abbrev G := Fin 5
abbrev Z := I → G → ℤ
abbrev Alloc := G → I
def rows : I → Z :=
  ![![![352,-392,-6,1,1],![335,-373,-127,39,36],![352,-373,-24,15,23]],
    ![![359,-354,-12,2,-3],![354,-326,-74,67,-99],![359,-326,-25,15,-36]],
    ![![83,-149,-35,35,-35],![83,-118,-38,43,-21],![83,-118,-36,15,-17]]]
def sq (r : I) : Corners 5 := fun a b =>
  ![if a then 0 else 2,if b then 1 else 2,0,1,![1,0,2] r]
def win : I → Alloc :=
  ![![2,2,2,1,0],![2,2,1,2,0],![2,1,2,1,2]]
def out : I → I := ![0,1,0]

section
variable {d : ℕ}
def pay (u : (I → Fin d → ℤ)) (B : (Fin d → I)) (i j : I) := ∑ t ∈ allocation_bundle B j, u i t
def w (u : (I → Fin d → ℤ)) (B : (Fin d → I)) (i : I) := pay u B i i
def bad (u : (I → Fin d → ℤ)) (B : (Fin d → I)) (i j : I) :=
  pay u B i i < pay u B i j ∧ ∀ t : Fin d,
    pay u B i i - (if B t = i then u i t else 0) <
    pay u B i j - (if B t = j then u i t else 0)
def dom (u : (I → Fin d → ℤ)) (B C : (Fin d → I)) := (∀ i, w u C i ≤ w u B i) ∧ ∃ i, w u C i < w u B i
noncomputable def cast (u : (I → Fin d → ℤ)) (i : I) (t : Fin d) : ℝ := u i t
theorem cv (u : (I → Fin d → ℤ)) (B : (Fin d → I)) (i j : I) :
    value (cast u) B i j = (pay u B i j : ℝ) := by simp [value,cast,pay]
theorem po (u : (I → Fin d → ℤ)) (B : (Fin d → I)) :
    efficient (cast u) B ↔ ∀ C, ¬ dom u C B := by
  simp only [efficient,dom,w,cv,Int.cast_lt,Int.cast_le,not_exists]
theorem bv (u : (I → Fin d → ℤ)) (B : (Fin d → I)) (i j : I) :
    fails (cast u) B i j ↔ bad u B i j := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · have e := h.1
      rw [cv,cv] at e
      exact_mod_cast e
    intro t
    by_cases e : t ∈ allocation_bundle B i ∪ allocation_bundle B j
    · have z := h.2 t e
      rw [erase_value,erase_value,cv,cv] at z
      unfold cast at z
      split_ifs at z ⊢ <;> exact_mod_cast z
    simp [allocation_bundle] at e
    have z := h.1
    rw [cv,cv] at z
    simp only [if_neg e.1,if_neg e.2,sub_zero]
    exact_mod_cast z
  intro h
  refine ⟨by rw [cv,cv]; exact_mod_cast h.1,?_⟩
  intro t _
  rw [erase_value,erase_value,cv,cv]
  unfold cast
  have z := h.2 t
  split_ifs at z ⊢ <;> exact_mod_cast z

theorem fv (u : (I → Fin d → ℤ)) (B : (Fin d → I)) :
    fair (cast u) B ↔ ¬ ∃ i j, bad u B i j := by
  constructor
  · rintro f ⟨i,j,h⟩
    have g := (bv u B i j).mpr h
    rcases f i j with a|⟨t,ht,a⟩
    · exact g.1.not_ge a
    exact (g.2 t ht).not_ge a
  intro nf i j
  by_contra! h
  exact nf ⟨i,j,(bv u B i j).mp h⟩

theorem cc (u : (I → Fin d → ℤ)) (k : I) : copyAt (cast u) k = cast (copyAt u k) := by
  funext i t
  simp only [copyAt,quoteAt,cast,apply_ite (Int.cast : ℤ → ℝ),Int.cast_max]

theorem fit (u : (I → Fin d → ℤ)) (B : (Fin d → I)) (k : I) : fits (cast u) k B ↔ fits u k B := by
  unfold fits
  rw [cc]
  simp only [cast,Int.cast_inj]

def loss (u : (I → Fin d → ℤ)) (k : I) (B : (Fin d → I)) (L : List (Fin d → I)) :=
  ¬ fits u k B ∨ (∃ i j, bad (copyAt u k) B i j) ∨ ∃ C ∈ L, dom (copyAt u k) C B
theorem impossible {u : (I → Fin d → ℤ)} {k : I} {B : (Fin d → I)} {L : List (Fin d → I)} (l : loss u k B L)
    (a : fits (cast u) k B) (b : fair (copyAt (cast u) k) B)
    (c : efficient (copyAt (cast u) k) B) : False := by
  rw [cc] at b c
  rcases l with h|h|⟨D,_,h⟩
  · exact h ((fit u B k).mp a)
  · exact (fv _ _).mp b h
  exact (po _ _).mp c D h

end

def test (r : I) (B : Alloc) :=
  (¬ ∀ i, 0 ≤ w (rows r) B i) ∧ ¬ dom (copyAt (rows r) (out r)) B (win r)

def block0 (B : Alloc) :=
  test 0 B ∧
  loss (rows 0) 1 B [![1,1,2,2,2],![2,2,0,1,2],![1,1,2,1,2]] ∧
  loss (rows 0) 2 B [![1,1,1,1,1],![1,1,1,1,2]]
def block1 (B : Alloc) :=
  test 1 B ∧
  loss (rows 1) 0 B [![0,0,2,2,2],![2,2,2,2,2],![2,2,2,1,0],![0,0,2,1,0]] ∧
  loss (rows 1) 2 B [![2,2,1,1,1],![1,1,2,1,1]]
def block2 (B : Alloc) :=
  test 2 B ∧ (B 0 = 2 → B 1 = 2 →
    loss (rows 2) 0 B [![1,1,0,1,2],![2,2,2,2,2]] ∧
    loss (rows 2) 1 B [![1,1,2,1,2],![1,1,2,1,1]])
theorem unpack (B : Alloc) :
    B = ![B 0,B 1,B 2,B 3,B 4] := by funext t; fin_cases t <;> rfl
theorem check0 (B : Alloc) : block0 B := by
  have h : ∀ a b c d e : I, block0 ![a,b,c,d,e] := by
    unfold block0 test loss fits dom bad
    decide +kernel
  rw [unpack B]
  exact h _ _ _ _ _
theorem check1 (B : Alloc) : block1 B := by
  have h : ∀ a b c d e : I, block1 ![a,b,c,d,e] := by
    unfold block1 test loss fits dom bad
    decide +kernel
  rw [unpack B]
  exact h _ _ _ _ _
theorem check2 (B : Alloc) : block2 B := by
  have h : ∀ a b c d e : I, block2 ![a,b,c,d,e] := by
    unfold block2 test loss fits dom bad
    decide +kernel
  rw [unpack B]
  exact h _ _ _ _ _

theorem every (r : I) (B : Alloc) : test r B := by
  fin_cases r
  · exact (check0 B).1
  · exact (check1 B).1
  exact (check2 B).1

theorem certified (r : I) : works (cast (rows r)) (out r) := by
  have chk : ∀ a, fits (rows a) (out a) (win a) ∧
      ¬ ∃ i j, bad (copyAt (rows a) (out a)) (win a) i j := by
    unfold fits bad
    decide +kernel
  refine ⟨win r,(fit _ _ _).mpr (chk r).1,?_⟩
  rw [cc]
  exact ⟨(fv _ _).mpr (chk r).2,(po _ _).mpr fun C => (every r C).2⟩

theorem actual (r : I) : square (cast (rows r)) 0 1 (sq r) := by
  have same : ∀ r : I, ∀ i t, if (![true,false,false,true,r == 0] : G → Bool) t then
      0 ≤ rows r i t else rows r i t ≤ 0 := by decide +kernel
  have bids : ∀ r : I, ∀ a b t i, rows r i t ≤ rows r (sq r a b t) t := by decide +kernel
  have f : ∀ r : I, bad (rows r) (sq r false false) 0 1 ∧
      bad (rows r) (sq r false true) 1 2 ∧ bad (rows r) (sq r true false) 2 0 ∧
      bad (rows r) (sq r true true) 1 0 := by unfold bad; decide +kernel
  have sign : ∀ r : I, 0 < rows r 2 0 ∧ rows r 2 1 < 0 := by decide +kernel
  refine ⟨⟨![true,false,false,true,r == 0],fun i t => by simpa [cast] using same r i t⟩,?_,
    ⟨by decide,fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩,
    by simpa [cast] using (sign r).1,by simpa [cast] using (sign r).2,?_⟩
  · rintro ⟨B,h⟩
    exact (every r B).1 fun i => by simpa [own,cv,w] using h i
  · intro a b t g c
    fin_cases t <;> first | rfl | exact (g rfl).elim | exact (c rfl).elim
  · intro a b t i
    simpa [cast] using bids r a b t i
  exact ⟨(bv _ _ _ _).mpr (f r).1,Or.inr ((bv _ _ _ _).mpr (f r).2.1),
    Or.inl ((bv _ _ _ _).mpr (f r).2.2.1),Or.inl ((bv _ _ _ _).mpr (f r).2.2.2)⟩

def forced (v : Profile 5) (k : I) :=
  works v k ∧ ∀ l, works v l → l = k
def keepBoth (v : Profile 5) (k : I) :=
  ∃ B, fits v k B ∧ fair (copyAt v k) B ∧ efficient (copyAt v k) B ∧ B 0 = 2 ∧ B 1 = 2
def six : I → Fin 6 → ℤ :=
  ![![81,-89,2,1,-185,93],![65,-89,5,18,-106,65],![81,-89,4,1,-105,93]]
def family : Corners 6 := fun a b =>
  ![if a then 0 else 2,if b then 1 else 2,1,1,2,2]
def chosen : Fin 6 → I := ![2,0,0,1,2,2]
def verdict (B : Fin 6 → I) : Prop :=
  (¬ ∀ i, 0 ≤ w six B i) ∧ ¬ dom (copyAt six 0) B chosen ∧
    (B 1 ≠ 0 → loss six 0 B [![2,0,1,1,2,2],![2,0,2,1,2,0]])
theorem check6 (B : Fin 6 → I) : verdict B := by
  have h : ∀ a b c d e f : I, verdict ![a,b,c,d,e,f] := by
    unfold verdict loss fits dom bad
    decide +kernel
  have eq : B = ![B 0,B 1,B 2,B 3,B 4,B 5] := by funext t; fin_cases t <;> rfl
  rw [eq]
  exact h _ _ _ _ _ _
theorem actual6 : square (cast six) 0 1 family := by
  have same : ∀ i t, if (![true,false,true,true,false,true] : Fin 6 → Bool) t then
      0 ≤ six i t else six i t ≤ 0 := by decide +kernel
  have bids : ∀ a b t i, six i t ≤ six (family a b t) t := by decide +kernel
  have f : bad six (family false false) 0 1 ∧
      bad six (family false true) 1 2 ∧ bad six (family true false) 2 0 ∧
      bad six (family true true) 1 0 := by unfold bad; decide +kernel
  refine ⟨⟨![true,false,true,true,false,true],fun i t => by simpa [cast] using same i t⟩,?_,
    ⟨by decide,fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩,
    by change (0 : ℝ) < ((81 : ℤ) : ℝ); norm_num,by change ((-89 : ℤ) : ℝ) < 0; norm_num,?_⟩
  · rintro ⟨B,h⟩
    exact (check6 B).1 fun i => by simpa [own,cv,w] using h i
  · intro a b t g c
    fin_cases t <;> first | rfl | exact (g rfl).elim | exact (c rfl).elim
  · intro a b t i
    simpa [cast] using bids a b t i
  exact ⟨(bv _ _ _ _).mpr f.1,Or.inr ((bv _ _ _ _).mpr f.2.1),
    Or.inl ((bv _ _ _ _).mpr f.2.2.1),Or.inl ((bv _ _ _ _).mpr f.2.2.2)⟩

theorem forced6 : works (cast six) 0 ∧
    ∀ B, fits (cast six) 0 B → fair (copyAt (cast six) 0) B →
      efficient (copyAt (cast six) 0) B → B 1 = 0 := by
  have chk : fits six 0 chosen ∧ ¬ ∃ i j, bad (copyAt six 0) chosen i j := by
    unfold fits bad
    decide +kernel
  constructor
  · refine ⟨chosen,(fit _ _ _).mpr chk.1,?_⟩
    rw [cc]
    exact ⟨(fv _ _).mpr chk.2,(po _ _).mpr fun B => (check6 B).2.1⟩
  intro B h f p
  by_contra h'
  exact impossible ((check6 B).2.2 h') h f p

end MannaDuoCheck

open MannaDuoCheck MannaDuo MannaBoundary MannaWindow

theorem mixed_manna_forced_clone_pairs :
    (∃ (v : Profile 5) (A : Corners 5), square v 0 1 A ∧ v 2 0 + v 2 1 < 0 ∧ forced v 0) ∧
    (∃ (v : Profile 5) (A : Corners 5), square v 0 1 A ∧ 0 < v 2 0 + v 2 1 ∧ forced v 1) ∧
    (∃ (v : Profile 5) (A : Corners 5), square v 0 1 A ∧ works v 0 ∧
        ¬ keepBoth v 0 ∧ ¬ keepBoth v 1) ∧
    (∃ (v : Profile 6) (A : Corners 6), square v 0 1 A ∧ v 2 0 + v 2 1 < 0 ∧ works v 0 ∧
      ∀ B, fits v 0 B → MixedManna.fair (copyAt v 0) B →
        MixedManna.efficient (copyAt v 0) B → B 1 = 0) := by
  refine ⟨⟨_,_,actual 0,?_,certified 0,?_⟩,⟨_,_,actual 1,?_,certified 1,?_⟩,
    ⟨_,_,actual 2,certified 2,?_,?_⟩,⟨_,_,actual6,?_,forced6⟩⟩
  · change ((352 : ℤ) : ℝ) + ((-373 : ℤ) : ℝ) < 0
    norm_num
  · rintro l ⟨B,h,f,p⟩
    fin_cases l
    · rfl
    · exact (impossible (check0 B).2.1 h f p).elim
    exact (impossible (check0 B).2.2 h f p).elim
  · change (0 : ℝ) < ((359 : ℤ) : ℝ) + ((-326 : ℤ) : ℝ)
    norm_num
  · rintro l ⟨B,h,f,p⟩
    fin_cases l
    · exact (impossible (check1 B).2.1 h f p).elim
    · rfl
    exact (impossible (check1 B).2.2 h f p).elim
  · rintro ⟨B,h,f,p,a,b⟩
    exact impossible ((check2 B).2 a b).1 h f p
  · rintro ⟨B,h,f,p,a,b⟩
    exact impossible ((check2 B).2 a b).2 h f p
  change ((81 : ℤ) : ℝ) + ((-89 : ℤ) : ℝ) < 0
  norm_num
