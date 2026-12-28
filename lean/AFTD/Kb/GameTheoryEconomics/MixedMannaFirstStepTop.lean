import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowOfSelectingBuyer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowOfRemaining
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallItems
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallResidual
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaPricePairBand
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare

/-!
# mixed_manna_first_step_top

Topic: fair_division   Node: f9b63916948a

Provenance: helper lemma. OP-13, IN-3265. A reduction of mixed_manna_first_step at the maximum possible center level. Uses the opposite failure crossing and the support inequalities in the original price square.

For any three-agent common-sign square with the prescribed pattern and positive pivot good, write F for the points where 0 strictly beats corner 00, 1 weakly beats corner 11, and 2 weakly beats corner 00. There is a maximum t of agent 2's utility in F, attained at an efficient point. Every efficient maximizer avoids EF1 failure from 2 to 0. Either all three utilities are strictly positive at corner 01 or every efficient maximizer also avoids failure from 2 to 1. Furthermore, either there is an efficient point in F with failures only toward 2, all efficient maximizers fail 0 to 1, all fail 1 to 0, or all three utilities are positive at 01.
-/

namespace MannaCrest
open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna MannaPayer
variable {m : ℕ}

def inside (v : Profile m) (A : Corners m) (D : Assignment m) : Prop :=
  own v 0 (A false false) < own v 0 D ∧ own v 1 (A true true) ≤ own v 1 D ∧
  own v 2 (A false false) ≤ own v 2 D

theorem flip (v : Profile m) (D : Assignment m) (i j k : Fin 3)
    (ij : i ≠ j) (_jk : j ≠ k) (ki : k ≠ i) (f : fails v D i j) :
    ∃ E, fails v E i k ∧ own v i E = own v i D ∧ own v j E = value v D j k := by
  let E := Equiv.swap j k ∘ D
  have a : allocation_bundle E i = allocation_bundle D i := by
    simpa only [Equiv.swap_apply_of_ne_of_ne ij ki.symm] using bundle_relabel (Equiv.swap j k) D i
  have b : allocation_bundle E j = allocation_bundle D k := by
    simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap j k) D k
  have d : allocation_bundle E k = allocation_bundle D j := by
    simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap j k) D j
  exact ⟨E,by simpa only [fails,value,a,d] using f,by simp only [own,value,a],
    by simp only [own,value,b]⟩

theorem seed (v : Profile m) (g c : Fin m) (A : Corners m) (hs : same v)
    (h : cell v g c A) (pat : pattern v A) : ∃ D, inside v A D := by
  have eq := restore v g c A h
  have cross (W : Assignment m) (f : fails v W 1 0)
      (one : own v 1 (A true true) ≤ own v 1 W) (two : own v 2 (A false false) ≤ own v 2 W) :
      ∃ D, inside v A D := by
    obtain ⟨D,d0,d1,d2⟩ := crossing v hs 0 1 2 (by decide) (by decide) (by decide)
      _ W pat.1 f
    exact ⟨D,d0,one.trans d1.le,(le_min le_rfl two).trans d2⟩
  rcases pat.2.2.2 with r|⟨r,s⟩|⟨r,s⟩
  · obtain ⟨W,w2,w1,f⟩ := MannaBand.reverseAt v _ (h.2.2.2.2 false false) pat.1
    apply cross W f _ w2.ge
    have p := (MannaPayer.compare _ _ _ _ h _ _ _ _ r).1
    simp only [own,w1,eq]
    simp at p ⊢
    exact p.le
  · obtain ⟨W,f,w1,w2⟩ := flip v _ 1 2 0 (by decide) (by decide) (by decide) r
    apply cross W f w1.ge
    have p := (MannaPayer.compare _ _ _ _ h _ _ _ _ s).1
    rw [w2]
    simp [own,eq] at p ⊢
    linarith
  obtain ⟨R,r0,r1,r2⟩ := rotate _ _ _ _ h
  have p := MannaPayer.compare _ _ _ _ h _ _ _ _ s
  have q := MannaPayer.compare _ _ _ _ h _ _ _ _ r
  have b := pat.1.1
  simp [eq] at b
  simp at p q
  refine ⟨R,?_⟩
  simp only [inside,own,r0,r1,r2]
  simp [eq]
  exact ⟨b,p.1.le,by linarith only [q.1]⟩

theorem topSafe (v : Profile m) (g c : Fin m) (A : Corners m) (hs : same v)
    (h : cell v g c A) (pg : 0 < v 2 g) (pat : pattern v A)
    (B : Assignment m) (b : inside v A B)
    (hi : ∀ D, inside v A D → own v 2 D ≤ own v 2 B) :
    ¬ fails v B 2 0 ∧ (fails v B 2 1 →
      fails v (A false true) 1 2 ∧ ¬ fails v (A true true) 1 2 ∧
      value v B 1 0 < own v 1 (A true true) ∧
      2 * own v 2 B < own v 1 (A false false) + own v 2 (A false false)) := by
  have eq := restore v g c A h
  have one : own v 1 (A true true) = own v 1 (A false true) := by simp [own,eq]
  have zero : own v 0 (A false false) = own v 0 (A false true) := by simp [own,eq]
  have ban0 (W : Assignment m) (f : fails v W 0 2)
      (w0 : own v 0 (A false false) ≤ own v 0 W) (w1 : own v 1 (A true true) ≤ own v 1 W) :
      ¬ fails v B 2 0 := by
    intro fail
    obtain ⟨D,d0,d2,d1⟩ := crossing v hs 0 2 1 (by decide) (by decide) (by decide) W B f fail
    exact d2.not_ge (hi D ⟨w0.trans_lt d0,(le_min w1 b.2.1).trans d1,b.2.2.trans d2.le⟩)
  have ban1 (W : Assignment m) (f : fails v W 1 2)
      (w0 : own v 0 (A false false) < own v 0 W) (w1 : own v 1 (A true true) ≤ own v 1 W) :
      ¬ fails v B 2 1 := by
    intro fail
    obtain ⟨D,d1,d2,d0⟩ := crossing v hs 1 2 0 (by decide) (by decide) (by decide) W B f fail
    exact d2.not_ge (hi D ⟨(lt_min w0 b.1).trans_le d0,w1.trans d1.le,b.2.2.trans d2.le⟩)
  have pos : own v 0 (A false false) < own v 0 (A true true) := by
    have k := h.2.2.2.2 true true g 2
    simp [h.2.1] at k
    simp [own,eq]
    linarith
  have ex : ∃ W, fails v W 0 2 ∧ own v 0 (A false false) ≤ own v 0 W ∧
      own v 1 (A true true) ≤ own v 1 W := by
    rcases pat.2.1 with q|p
    · exact ⟨_,q,zero.le,one.le⟩
    obtain ⟨W,f,w0,w1⟩ := flip v _ 0 1 2 (by decide) (by decide) (by decide) pat.1
    refine ⟨W,f,w0.ge,?_⟩
    rw [w1]
    have d := (MannaPayer.compare _ _ _ _ h _ _ _ _ p).2
    simp [own,eq] at d ⊢
    linarith
  obtain ⟨W,w,w0,w1⟩ := ex
  refine ⟨ban0 W w w0 w1,?_⟩
  intro f
  have no : ¬ fails v (A true true) 1 2 := fun r => ban1 _ r pos le_rfl f
  have p : fails v (A false true) 1 2 := by
    by_contra p
    have q := pat.2.1.resolve_right p
    rcases pat.2.2.2 with r|⟨r,_⟩|⟨_,r⟩
    · obtain ⟨U,s,u1,u0⟩ := flip v _ 1 0 2 (by decide) (by decide) (by decide) r
      apply ban1 U s _ u1.ge f
      rw [u0]
      have d := (MannaPayer.compare _ _ _ _ h _ _ _ _ q).1
      simpa [own,eq] using d
    · exact no r
    exact p r
  refine ⟨p,no,?_,?_⟩
  · by_contra! e
    obtain ⟨U,s,u2,u1⟩ := flip v _ 2 1 0 (by decide) (by decide) (by decide) f
    obtain ⟨D,d0,d2,d1⟩ := crossing v hs 0 2 1 (by decide) (by decide) (by decide) W U w s
    rw [u2] at d2
    rw [u1] at d1
    exact d2.not_ge (hi D ⟨w0.trans_lt d0,(le_min w1 e).trans d1,b.2.2.trans d2.le⟩)
  have d := MannaGuards.twice v _ B (h.2.2.2.2 false false)
    2 1 0 (by decide) (by decide) (by decide) f
  linarith only [b.1,d]
end MannaCrest

namespace MannaCrest
open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna MannaPayer Finset
variable {m : ℕ}
set_option maxHeartbeats 1800000

theorem total (v : Profile m) (D : Assignment m) (i : Fin 3) :
    value v D i 0 + value v D i 1 + value v D i 2 = ∑ t, v i t := by
  rw [← Fin.sum_univ_three (value v D i)]
  simp only [value,allocation_bundle,sum_filter]
  rw [sum_comm]; simp

theorem short (v : Profile m) (g c : Fin m) (A : Corners m) (hs : same v)
    (h : cell v g c A) (pg : 0 < v 2 g) (pat : pattern v A)
    (B : Assignment m) (b : inside v A B)
    (hi : ∀ D, inside v A D → own v 2 D ≤ own v 2 B) (f : fails v B 2 1) :
    value v (A false false) 1 0 < own v 1 (A true true) ∧
    (∀ d, A false false d = 0 → 0 ≤ v 0 d) := by
  obtain ⟨p,n,u,k⟩ := (topSafe v g c A hs h pg pat B b hi).2 f
  have eq := restore v g c A h
  have long : own v 1 (A true true) < value v (A false false) 1 2 := by
    have d := (MannaPayer.compare _ _ _ _ h _ _ _ _ p).2
    simp [own,eq] at d ⊢
    linarith
  have cap (D : Assignment m) (x : own v 0 (A false false) < own v 0 D)
      (l : own v 1 (A true true) ≤ own v 1 D) : own v 2 D ≤ own v 2 B := by
    by_cases z : own v 2 (A false false) ≤ own v 2 D
    · exact hi D ⟨x,l,z⟩
    exact (le_of_not_ge z).trans b.2.2
  have sm : value v B 1 2 < own v 1 (A true true) := by
    by_contra! r
    let D := Equiv.swap (1:Fin 3) 2 ∘ B
    have a : allocation_bundle D 0 = allocation_bundle B 0 := by
      simpa only [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2)]
        using bundle_relabel (Equiv.swap (1:Fin 3) 2) B 0
    have d : allocation_bundle D 1 = allocation_bundle B 2 := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap (1:Fin 3) 2) B 2
    have e : allocation_bundle D 2 = allocation_bundle B 1 := by
      simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap (1:Fin 3) 2) B 1
    have l := cap D (by simpa only [own,value,a] using b.1)
      (by simpa only [own,value,d] using r)
    exact f.1.not_ge (by simpa only [own,value,e] using l)
  have y : own v 1 B < own v 1 (A false false) := by
    have bound : (∑ r, own v r B) ≤ ∑ r, own v r (A false false) := by
      have conv (D : Assignment m) : (∑ r, own v r D) = ∑ t, v (D t) t := by
        simpa only [one_mul] using MannaMesh.weightTotal v (fun _ => 1) D
      rw [conv,conv]
      exact sum_le_sum fun t _ => h.2.2.2.2 false false t _
    rw [Fin.sum_univ_three,Fin.sum_univ_three] at bound
    linarith only [b.1,b.2.2,bound]
  have X : value v (A false false) 1 0 < own v 1 (A true true) := by
    unfold own at *
    linarith only [sm,u,long,y,total v B 1,total v (A false false) 1]
  refine ⟨X,?_⟩
  have q : fails v (A true true) 2 0 := by
    rcases pat.2.2.2 with r|⟨r,_⟩|⟨r,_⟩
    · have l := (MannaPayer.compare _ _ _ _ h _ _ _ _ r).1
      simp [own,eq] at X l
      exact (X.not_ge l.le).elim
    · exact (n r).elim
    exact r
  have x : own v 1 (A true true) < value v (A false false) 2 0 := by
    have a := (MannaPayer.compare _ _ _ _ h _ _ _ _ p).1
    have s := (MannaPayer.compare _ _ _ _ h _ _ _ _ q).1
    have z := cut v _ 1 2 p g (h.2.2.2.2 false true)
    simp [own,eq,h.2.1] at z s ⊢
    linarith
  intro d hd
  by_contra! neg
  have ndg : d ≠ g := by rintro rfl; simp [h.2.1] at hd
  have ndc : d ≠ c := by rintro rfl; simp [h.2.2.1] at hd
  have e : A false true d = 0 := (h.2.2.2.1 false true d ndg ndc).trans hd
  obtain ⟨P,p2,p0,p1⟩ := transfer v (A false true) 2 0 (by decide) {d}
    (singleton_subset_iff.mpr (by simp [allocation_bundle,e]))
  rw [sum_singleton] at p2 p0
  have firstBound := cap P (by
    simp only [own,p0,eq]
    simp
    linarith) (by simp [own,p1 1 (by decide) (by decide),eq])
  let R := (fun i : Fin 3 => if i = 0 then (2:Fin 3) else if i = 1 then 0 else 1) ∘ A false false
  have moves : ∀ i j : Fin 3, (if i = 0 then (2:Fin 3) else if i = 1 then 0 else 1) = j →
      allocation_bundle R j = allocation_bundle (A false false) i := by
    intro i j a
    subst j
    ext t
    simp only [R,allocation_bundle,mem_filter,mem_univ,true_and,Function.comp_apply]
    generalize A false false t = k
    fin_cases i <;> fin_cases k <;> decide
  have r0 : allocation_bundle R 0 = allocation_bundle (A false false) 1 := moves 1 0 (by decide)
  have r1 : allocation_bundle R 1 = allocation_bundle (A false false) 2 := moves 2 1 (by decide)
  have r2 : allocation_bundle R 2 = allocation_bundle (A false false) 0 := moves 0 2 (by decide)
  have md : d ∈ allocation_bundle R 2 := by rw [r2]; simp [allocation_bundle,hd]
  obtain ⟨D,d0,d2,d1⟩ := transfer v R 0 2 (by decide) {d} (singleton_subset_iff.mpr md)
  rw [sum_singleton] at d0 d2
  have gain : own v 0 (A false false) < own v 0 D := by
    have g0 := MannaPayer.eraseFail _ _ _ _ pat.1 d
    simp [hd] at g0
    simp only [own,d0,value,r0]
    unfold value at g0
    linarith
  have keep : own v 1 (A true true) ≤ own v 1 D := by
    simpa only [own,d1 1 (by decide) (by decide),value,r1] using long.le
  have secondBound := cap D gain keep
  have r2' : value v R 2 2 = value v (A false false) 2 0 := by simp [value,r2]
  simp only [own,d2,r2',p2] at firstBound secondBound
  have ec : v 1 c = v 2 c := by
    have a := h.2.2.2.2 false true c 2
    have z := h.2.2.2.2 false false c 1
    simp [h.2.2.1] at a z
    exact le_antisymm z a
  simp [own,eq,ec] at firstBound secondBound x k
  linarith only [firstBound,secondBound,x,k]
end MannaCrest

namespace MannaCrest
open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna MannaPayer Finset
variable {m : ℕ}
set_option maxHeartbeats 1800000

theorem positive (v : Profile m) (g c : Fin m) (A : Corners m) (hs : same v)
    (h : cell v g c A) (pg : 0 < v 2 g) (pat : pattern v A)
    (B : Assignment m) (b : inside v A B)
    (hi : ∀ D, inside v A D → own v 2 D ≤ own v 2 B) (f : fails v B 2 1) :
    ∀ i, 0 < own v i (A false true) := by
  obtain ⟨p,n,_,_⟩ := (topSafe v g c A hs h pg pat B b hi).2 f
  obtain ⟨x,good⟩ := short v g c A hs h pg pat B b hi f
  have eq := restore v g c A h
  have q : fails v (A true true) 2 0 := by
    rcases pat.2.2.2 with r|⟨r,_⟩|⟨r,_⟩
    · have l := (MannaPayer.compare _ _ _ _ h _ _ _ _ r).1
      simp [own,eq] at x l
      exact (x.not_ge l.le).elim
    · exact (n r).elim
    exact r
  let S := (allocation_bundle (A false false) 0).filter fun d => v 0 d = 0
  have prop (d) (hd : d ∈ S) : A false false d = 0 ∧ v 0 d = 0 := by
    simpa [S,allocation_bundle] using hd
  have fixed (d) (hd : d ∈ S) (a b) : A a b d = 0 := by
    have e := (prop d hd).1
    have ng : d ≠ g := by rintro rfl; simp [h.2.1] at e
    have nc : d ≠ c := by rintro rfl; simp [h.2.2.1] at e
    exact (h.2.2.2.1 a b d ng nc).trans e
  let w : Profile m := fun i d => if i = 1 ∧ d ∈ S then 0 else v i d
  have w0 : w 0 = v 0 := by funext; simp [w]
  have w2 : w 2 = v 2 := by funext; simp [w]
  have w1 (a b) : own w 1 (A a b) = own v 1 (A a b) := by
    apply sum_congr rfl
    intro d hd
    have nd : d ∉ S := fun t => by
      have e := (mem_filter.mp hd).2
      rw [fixed d t] at e
      contradiction
    simp [w,nd]
  have signs : same w := by
    obtain ⟨σ,s⟩ := hs
    refine ⟨σ,fun i d => ?_⟩
    have l := s i d
    unfold w
    split_ifs at l ⊢ <;> first | assumption | exact le_rfl
  have cellW : cell w g c A := by
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
    intro a b d i
    by_cases e : d ∈ S
    · have z := h.2.2.2.2 a b d i
      rw [fixed d e] at z ⊢
      rw [w0]
      by_cases l : i = 1
      · simp [w,l,e,(prop d e).2]
      simpa [w,l] using z
    simpa [w,e] using h.2.2.2.2 a b d i
  have pp : fails w (A false true) 1 2 := by
    have tw (j : Fin 3) (dj : j ≠ 0) (d) (hd : d ∈ allocation_bundle (A false true) j) :
        w 1 d = v 1 d := by
      have ns : d ∉ S := fun t => dj ((mem_filter.mp hd).2.symm.trans (fixed d t _ _))
      simp [w,ns]
    have val (j : Fin 3) (dj : j ≠ 0) :
        value w (A false true) 1 j = value v (A false true) 1 j :=
      sum_congr rfl (tw j dj)
    refine ⟨by rw [val 1 (by decide),val 2 (by decide)]; exact p.1,?_⟩
    intro t ht
    have er (j : Fin 3) (dj : j ≠ 0) :
        (∑ d ∈ (allocation_bundle (A false true) j).erase t, w 1 d) =
          ∑ d ∈ (allocation_bundle (A false true) j).erase t, v 1 d :=
      sum_congr rfl fun d hd => tw j dj d (mem_of_mem_erase hd)
    rw [er 1 (by decide),er 2 (by decide)]
    exact p.2 t ht
  have patW : pattern w A := by
    refine ⟨by simpa only [fails,value,w0] using pat.1,Or.inr pp,?_,
      Or.inr (Or.inr ⟨by simpa only [fails,value,w2] using q,pp⟩)⟩
    simpa only [fails,value,w2] using pat.2.2.1
  have bW : inside w A B := by
    refine ⟨by simpa only [own,value,w0] using b.1,?_,by simpa only [own,value,w2] using b.2.2⟩
    rw [w1]
    apply b.2.1.trans
    apply sum_le_sum
    intro d _
    by_cases e : d ∈ S
    · have z := h.2.2.2.2 false false d 1
      rw [(prop d e).1,(prop d e).2] at z
      simpa [w,e] using z
    simp [w,e]
  have high (D) (d : inside w A D) : own w 2 D ≤ own w 2 B := by
    let U := S ∩ allocation_bundle D 1
    obtain ⟨E,e0,e1,e2⟩ := transfer v D 0 1 (by decide) U inter_subset_right
    have z : (∑ t ∈ U, v 0 t) = 0 := sum_eq_zero fun t ht => (prop _ (mem_inter.mp ht).1).2
    have one : own v 1 E = own w 1 D := by
      change value v E 1 1 = value w D 1 1
      rw [e1,sub_eq_iff_eq_add]
      simp only [value,U,inter_comm S,← filter_mem_eq_inter]
      rw [sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      by_cases tS : t ∈ S <;> simp [w,tS]
    have v0 : own v 0 E = own w 0 D := by
      simp only [own,e0,z,add_zero,value,w0]
    have v2 : own v 2 E = own w 2 D := by
      simp only [own,e2 2 (by decide) (by decide),value,w2]
    have r : inside v A E := by
      unfold inside
      rw [one,v0,v2,← w1]
      simpa only [inside,own,value,w0,w2] using d
    have t := hi E r
    rw [v2] at t
    simpa only [own,value,w2] using t
  have left := (short w g c A signs cellW (by simpa only [w2] using pg) patW B bW high
    (by simpa only [fails,value,w2] using f)).1
  have nx : 0 ≤ value w (A false false) 1 0 := by
    apply sum_nonneg
    intro d hd
    have z := (mem_filter.mp hd).2
    have k := good d z
    by_cases he : v 0 d = 0
    · have mem : d ∈ S := mem_filter.mpr ⟨hd,he⟩
      simp [w,mem]
    obtain ⟨σ,s⟩ := hs
    have a := s 0 d
    have e := s 1 d
    split_ifs at a e
    · simp only [w]; split <;> first | exact le_rfl | exact e
    exact (he (le_antisymm a k)).elim
  rw [w1] at left
  have l : 0 < own v 1 (A true true) := nx.trans_lt left
  have lt := cut v _ 1 2 p g (h.2.2.2.2 false true)
  have lt' := (MannaPayer.compare _ _ _ _ h _ _ _ _ q).1
  have a : value v (A false false) 2 0 ≤ value v (A false false) 0 0 := by
    apply sum_le_sum
    intro d hd
    simpa [(mem_filter.mp hd).2] using h.2.2.2.2 false false d 2
  simp [own,eq,h.2.1] at lt lt' l a
  intro i
  fin_cases i <;> simp [own,eq] <;> linarith only [lt,lt',l,a,pg]
end MannaCrest

namespace MannaCrest
open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna
variable {m : ℕ}

def first (v : Profile m) (A : Corners m) : Prop :=
  ∃ B, efficient v B ∧ inside v A B ∧ ∀ i j, fails v B i j → j = 2

def above (v : Profile m) (A : Corners m) (t : ℝ) (D : Assignment m) : Prop :=
  efficient v D ∧ inside v A D ∧ t ≤ own v 2 D

theorem side (v : Profile m) (A : Corners m) (hs : same v) (t : ℝ)
    (_ne : ∃ D, above v A t D)
    (no : ¬ ∃ D, above v A t D ∧ ¬ fails v D 0 1 ∧ ¬ fails v D 1 0) :
    (∀ D, above v A t D → fails v D 0 1) ∨ (∀ D, above v A t D → fails v D 1 0) := by
  by_contra! h
  obtain ⟨⟨U,u,nu⟩,⟨V,w,nw⟩⟩ := h
  obtain ⟨L,⟨l,e⟩,left⟩ := chooseMax (fun D => above v A t D ∧ fails v D 0 1) (own v 0)
    ⟨V,w,by by_contra g; exact no ⟨V,w,g,nw⟩⟩
  obtain ⟨R,⟨r,f⟩,right⟩ := chooseMax (fun D => above v A t D ∧ fails v D 1 0) (own v 1)
    ⟨U,u,by by_contra g; exact no ⟨U,u,nu,g⟩⟩
  obtain ⟨C,c0,c1,c2⟩ := crossing v hs 0 1 2 (by decide) (by decide) (by decide) L R e f
  obtain ⟨B,po,be⟩ := improve v C
  have b0 : own v 0 L < own v 0 B := c0.trans_le (be 0)
  have b1 : own v 1 R < own v 1 B := c1.trans_le (be 1)
  have b2 : min (own v 2 L) (own v 2 R) ≤ own v 2 B := c2.trans (be 2)
  have b : above v A t B := ⟨po,⟨l.2.1.1.trans b0,r.2.1.2.1.trans b1.le,
    (le_min l.2.1.2.2 r.2.1.2.2).trans b2⟩,(le_min l.2.2 r.2.2).trans b2⟩
  exact no ⟨B,b,fun g => b0.not_ge (left B ⟨b,g⟩),fun g => b1.not_ge (right B ⟨b,g⟩)⟩
end MannaCrest

open MannaCrest MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna

theorem mixed_manna_first_step_top (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (g c : Fin m) (A : Corners m) (hs : same v)
    (h : cell v g c A) (pg : 0 < v 2 g) (pat : pattern v A) :
    ∃ t : ℝ, (∃ D, above v A t D) ∧ (∀ D, inside v A D → own v 2 D ≤ t) ∧
      (∀ D, above v A t D → ¬ fails v D 2 0) ∧
      ((∀ i, 0 < own v i (A false true)) ∨ (∀ D, above v A t D → ¬ fails v D 2 1)) ∧
      (first v A ∨ (∀ D, above v A t D → fails v D 0 1) ∨
        (∀ D, above v A t D → fails v D 1 0) ∨
        ∀ i, 0 < own v i (A false true)) := by
  obtain ⟨C,e,hi⟩ := chooseMax (inside v A) (own v 2) (MannaCrest.seed v g c A hs h pat)
  let t := own v 2 C
  obtain ⟨E,po,ee⟩ := improve v C
  have ne : ∃ D, above v A t D :=
    ⟨E,po,⟨e.1.trans_le (ee 0),e.2.1.trans (ee 1),e.2.2.trans (ee 2)⟩,ee 2⟩
  have safe (B) (b : above v A t B) := topSafe v g c A hs h pg pat B b.2.1
    (fun D d => (hi D d).trans b.2.2)
  refine ⟨t,ne,hi,fun D d => (safe D d).1,?_,?_⟩
  · by_cases a : ∀ i, 0 < own v i (A false true)
    · exact Or.inl a
    exact Or.inr (fun D d f => a (MannaCrest.positive v g c A hs h pg pat D d.2.1
      (fun E e' => (hi E e').trans d.2.2) f))
  by_cases q : ∃ B, above v A t B ∧ ¬ fails v B 0 1 ∧ ¬ fails v B 1 0
  · obtain ⟨B,b,l,r⟩ := q
    by_cases f : fails v B 2 1
    · exact Or.inr (Or.inr (Or.inr (MannaCrest.positive v g c A hs h pg pat B b.2.1
        (fun D d => (hi D d).trans b.2.2) f)))
    left
    refine ⟨B,b.1,b.2.1,?_⟩
    have n := (safe B b).1
    intro i j a
    have ij : i ≠ j := by rintro rfl; exact lt_irrefl _ a.1
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ij rfl).elim | exact (l a).elim | exact (r a).elim | exact (n a).elim | exact (f a).elim
  rcases MannaCrest.side v A hs t ne q with d|d
  · exact Or.inr (Or.inl d)
  exact Or.inr (Or.inr (Or.inl d))
