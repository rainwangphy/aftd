import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaEf1PairAtEveryFloor
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.MixedMannaPricePairBand

/-!
# mixed_manna_window_payer

Topic: fair_division   Node: 91f9f3d93883

Provenance: helper lemma. OP-13, arXiv:1807.10684. Step toward mixed_manna_price_window. Experiments 83133, 83240 and 83246 suggested allowing the identity of the losing agent to vary.

For any square satisfying the hypotheses of mixed_manna_price_window, there is a Pareto-efficient assignment B strictly improving agent 0 from its utility in corner 00 while leaving at least one other agent no worse off. Each of agents 1 and 2 loses strictly less than the smaller absolute price of the moving items at agent 2. In addition, if the comparison of 1 toward 0 fails EF1 in 11, then B is mutually EF1 for agents 0 and 1, keeps agent 2 at its 00 utility or higher, and neither leaf can improve while preserving the other and that utility floor for 2.
-/

set_option maxHeartbeats 2400000
namespace MannaPayer
open MixedManna Finset MannaWindow MannaSplit
variable {m : ℕ}

noncomputable def residual (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : Corners m) (i j : Fin 3) :=
  value (mute (mute v g) c) (A false false) i j

theorem restore (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : Corners m)
    (h : cell v g c A) (a b : Bool) (i j : Fin 3) :
    value v (A a b) i j = residual v g c A i j +
      (if (if a then 0 else 2 : Fin 3) = j then v i g else 0) +
      (if (if b then 1 else 2 : Fin 3) = j then v i c else 0) := by
  obtain ⟨ne,gg,cc,fixa,_⟩ := h
  have e : value (mute (mute v g) c) (A a b) i j = residual v g c A i j := by
    simp only [residual,value,allocation_bundle,sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases p : t = g
    · simp [mute,p]
    by_cases q : t = c
    · simp [mute,q]
    rw [fixa a b t p q]
  rw [mute_value,mute_value,show mute v g i c = v i c from if_neg ne.symm,gg,cc] at e
  linarith only [e]

theorem eraseFail (v : Fin 3 → Fin m → ℝ) (B : Assignment m) (i j : Fin 3)
    (h : fails v B i j) (t : Fin m) :
    value v B i i - (if B t = i then v i t else 0) <
    value v B i j - (if B t = j then v i t else 0) := by
  by_cases p : t ∈ allocation_bundle B i ∪ allocation_bundle B j
  · simpa only [erase_value] using h.2 t p
  simp [allocation_bundle] at p
  simpa [p.1,p.2] using h.1

def cycle (i : Fin 3) : Fin 3 := if i = 0 then 2 else if i = 1 then 0 else 1

theorem rotate (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : Corners m)
    (h : cell v g c A) :
    ∃ R : Assignment m, value v R 0 0 = residual v g c A 0 1 ∧
      value v R 1 1 = residual v g c A 1 2 ∧
      value v R 2 2 = residual v g c A 2 0 + v 2 g + v 2 c := by
  let R : Assignment m := fun x => if x = g ∨ x = c then 2 else cycle (A false false x)
  have inj : Function.Injective cycle := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [cycle]
  have move (i j : Fin 3) : value (mute (mute v g) c) R i (cycle j) = residual v g c A i j := by
    simp only [residual,value,allocation_bundle,sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases p : t = g
    · simp [R,mute,p]
    by_cases q : t = c
    · simp [R,mute,q]
    simp [R,p,q,inj.eq_iff]
  have r (i j) := move i j
  have p := r 0 1
  have q := r 1 2
  have t := r 2 0
  simp only [mute_value,show mute v g 0 c = v 0 c from if_neg h.1.symm,
    show mute v g 1 c = v 1 c from if_neg h.1.symm,show mute v g 2 c = v 2 c from if_neg h.1.symm,
    show R g = 2 by simp [R], show R c = 2 by simp [R]] at p q t
  simp [cycle] at p q t
  exact ⟨R,p,q,by linarith only [t]⟩

theorem compare (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : Corners m)
    (h : cell v g c A) (a b : Bool) (i j : Fin 3)
    (f : fails v (A a b) i j) :
    residual v g c A i i + (if (if b then 1 else 2 : Fin 3) = i then v i c else 0) <
    residual v g c A i j + (if (if b then 1 else 2 : Fin 3) = j then v i c else 0) ∧
    residual v g c A i i + (if (if a then 0 else 2 : Fin 3) = i then v i g else 0) <
    residual v g c A i j + (if (if a then 0 else 2 : Fin 3) = j then v i g else 0) := by
  have G := eraseFail _ _ _ _ f g
  have C := eraseFail _ _ _ _ f c
  rw [restore _ _ _ _ h,restore _ _ _ _ h,h.2.1] at G
  rw [restore _ _ _ _ h,restore _ _ _ _ h,h.2.2.1] at C
  constructor
  · linarith only [G]
  linarith only [C]

def pays (v : Fin 3 → Fin m → ℝ) (g c : Fin m) (D B : Assignment m) : Prop :=
  value v D 0 0 < value v B 0 0 ∧
  value v D 1 1 < value v B 1 1 + min (v 2 g) (-v 2 c) ∧
  value v D 2 2 < value v B 2 2 + min (v 2 g) (-v 2 c) ∧
  (value v D 1 1 ≤ value v B 1 1 ∨ value v D 2 2 ≤ value v B 2 2)

end MannaPayer
open MannaPayer MannaWindow MixedManna MannaSplit

theorem mixed_manna_window_payer (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (g c : Fin m) (A : Corners m) (hs : MannaCycle.same v)
    (h : cell v g c A) (pg : 0 < v 2 g) (qc : v 2 c < 0) (pat : pattern v A) :
    ∃ B, efficient v B ∧ pays v g c (A false false) B ∧
      (fails v (A true true) 1 0 →
        MannaFloor.front v (value v (A false false) 2 2) B ∧
        ¬ fails v B 0 1 ∧ ¬ fails v B 1 0) := by
  have eq := restore v g c A h false false
  have maxg := h.2.2.2.2 false false g 1
  have maxc := h.2.2.2.2 false true c 2
  simp [h.2.1,h.2.2.1] at maxg maxc
  have ltM : 0 < min (v 2 g) (-v 2 c) := lt_min pg (neg_pos.mpr qc)
  by_cases f : fails v (A true true) 1 0
  · obtain ⟨B,hb,b0,b1,t0,t1⟩ :=
      mixed_manna_price_pair_band m v _ hs (h.2.2.2.2 false false) pat.1
    have q := compare _ _ _ _ h _ _ _ _ f
    simp at q
    rw [eq] at b1
    simp at b1
    refine ⟨B,hb.2.1,⟨b0,?_,by linarith only [ltM,hb.1],Or.inr hb.1⟩,
      fun _ => ⟨hb,fun u => lt_irrefl _ (t0 _ hb.1 u),fun u => lt_irrefl _ (t1 _ hb.1 u)⟩⟩
    rw [eq]
    simp
    rw [← sub_lt_iff_lt_add',lt_min_iff]
    constructor <;> linarith only [q.1,q.2,b1,maxg,maxc]
  obtain ⟨R,r0,r1,r2⟩ := rotate _ _ _ _ h
  obtain ⟨B,po,reach⟩ := improve v R
  have b0 := reach 0
  have b1 := reach 1
  have b2 := reach 2
  rw [r0] at b0
  rw [r1] at b1
  rw [r2] at b2
  have gain := pat.1.1
  rw [eq,eq] at gain
  simp at gain
  refine ⟨B,po,?_,fun u => (f u).elim⟩
  unfold pays
  have zero : value v (A false false) 0 0 = residual v g c A 0 0 := by simp [eq]
  have one : value v (A false false) 1 1 = residual v g c A 1 1 := by simp [eq]
  have two : value v (A false false) 2 2 = residual v g c A 2 2 + v 2 g + v 2 c := by simp [eq]
  rw [zero,one,two]
  rcases pat.2.2.2.resolve_left f with ⟨a,b⟩|⟨a,b⟩
  · have p := compare _ _ _ _ h _ _ _ _ a
    have q := compare _ _ _ _ h _ _ _ _ b
    simp at p q
    refine ⟨gain.trans_le b0,?_,?_,Or.inl ?_⟩
    · linarith only [p.2,b1,ltM]
    · rw [← sub_lt_iff_lt_add',lt_min_iff]
      constructor <;> linarith only [q.1,q.2,b2]
    linarith only [p.2,b1,one]
  have p := compare _ _ _ _ h _ _ _ _ a
  have q := compare _ _ _ _ h _ _ _ _ b
  simp at p q
  refine ⟨gain.trans_le b0,?_,?_,Or.inr ?_⟩
  · rw [← sub_lt_iff_lt_add',lt_min_iff]
    constructor <;> linarith only [q.1,q.2,b1,maxg,maxc]
  · linarith only [p.1,b2,ltM]
  linarith only [p.1,b2,two]
