import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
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
# mixed_manna_center_safe

Topic: fair_division   Node: 1f4e8c6aea5a

Provenance: helper lemma. OP-13, IN-3265. Reduction of mixed_manna_first_step using the supported initial square and actual EF1 failures. Experiments 88075, 88076 and 88093.

For any three-agent common-sign supported price square with the required pattern and strictly positive good and strictly negative chore, put F equal to assignments improving 0 strictly over 00 and giving 1 at least its utility at 11 and 2 at least its utility at 00. The maximum t of the utility of 2 over F exists and is attained at an efficient point. Every maximizer, efficient or otherwise, satisfies EF1 from 2 toward every agent. In addition, either some efficient point of F has failures only toward 2, all the efficient maximizers fail from 0 toward 1, or all the efficient maximizers fail from 1 toward 0.
-/

namespace MannaCrest
open MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna MannaPayer Finset
variable {m : ℕ}
set_option maxHeartbeats 2000000

theorem splitBound (v : Profile m) (A : Corners m) (B : Assignment m) (b : inside v A B)
    (hi : ∀ D, inside v A D → own v 2 D ≤ own v 2 B)
    (S : Finset (Fin m)) (avoids : ∀ d ∈ S, B d ≠ 0)
    (one : own v 1 (A true true) ≤ ∑ d ∈ S, v 1 d) :
    value v B 2 1 ≤ ∑ d ∈ S, v 2 d := by
  by_contra! gain
  let D := fun d => if B d = 0 then (0 : Fin 3) else if d ∈ S then 1 else 2
  have d0 : allocation_bundle D 0 = allocation_bundle B 0 := by
    ext d
    by_cases h : B d = 0 <;> by_cases k : d ∈ S <;> simp [allocation_bundle,D,h,k]
  have d1 : allocation_bundle D 1 = S := by
    ext d
    by_cases k : d ∈ S
    · simp [allocation_bundle,D,k,avoids d k]
    by_cases h : B d = 0 <;> simp [allocation_bundle,D,k,h]
  have i0 : own v 0 D = own v 0 B := by simp only [own,value,d0]
  have i1 : own v 1 D = ∑ d ∈ S, v 1 d := by simp only [own,value,d1]
  have i2 : own v 2 B < own v 2 D := by
    have z := total v D 2
    have e := total v B 2
    simp only [own,value,d0,d1] at z e gain ⊢
    linarith
  exact i2.not_ge (hi D ⟨i0.symm ▸ b.1,i1.symm ▸ one,b.2.2.trans i2.le⟩)

theorem lastItem (v : Profile m) (A : Corners m) (B : Assignment m) (b : inside v A B)
    (hi : ∀ D, inside v A D → own v 2 D ≤ own v 2 B) (f : fails v B 2 1)
    (N : Finset (Fin m))
    (a : (∑ d ∈ allocation_bundle B 2 ∩ N, v 1 d) < own v 1 (A true true))
    (z : own v 1 (A true true) ≤ ∑ d ∈ (allocation_bundle B 1 ∪ allocation_bundle B 2) ∩ N, v 1 d)
    (loss : ∀ S ⊆ N, (∑ d ∈ S, v 2 d) - (∑ d ∈ S, v 1 d) ≤
      own v 2 (A false false) - own v 1 (A true true)) : False := by
  let R := allocation_bundle B 2 ∩ N
  let L := (allocation_bundle B 1 ∪ allocation_bundle B 2) ∩ N
  let F := L.powerset.filter fun S => R ⊆ S ∧ own v 1 (A true true) ≤ ∑ d ∈ S, v 1 d
  have i : R ⊆ L := inter_subset_inter subset_union_right (Subset.refl N)
  obtain ⟨S,u,lo⟩ := exists_min_image F Finset.card
    ⟨L,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl L),i,z⟩⟩
  obtain ⟨sub,rs,l⟩ := mem_filter.mp u
  have sl : S ⊆ L := mem_powerset.mp sub
  obtain ⟨d,ds,dr⟩ := Finset.not_subset.mp (show ¬ S ⊆ R by
    intro y
    rw [Subset.antisymm y rs] at l
    exact a.not_ge l)
  have ownL (t) (ht : t ∈ S) : B t = 1 ∨ B t = 2 := by
    simpa [allocation_bundle] using (mem_inter.mp (sl ht)).1
  have d1 := (ownL d ds).resolve_right (fun e => dr (mem_inter.mpr
    ⟨by simp [allocation_bundle,e],(mem_inter.mp (sl ds)).2⟩))
  have small : (∑ t ∈ S.erase d, v 1 t) < own v 1 (A true true) := by
    by_contra! k
    have bad := lo (S.erase d) (mem_filter.mpr ⟨mem_powerset.mpr
      ((erase_subset d S).trans sl),subset_erase.mpr ⟨rs,dr⟩,k⟩)
    exact (card_erase_lt_of_mem ds).not_ge bad
  have cap := splitBound v A B b hi S (by
    intro t ht
    rcases ownL t ht with k|k <;> simp [k]) l
  have cost := loss (S.erase d) ((erase_subset d S).trans (sl.trans inter_subset_right))
  have e := MannaPayer.eraseFail v B 2 1 f d
  simp [d1] at e
  have r := b.2.2
  unfold own at *
  linarith only [cost,small,cap,e,r,sum_erase_add _ (v 2) ds]

theorem restriction (v : Profile m) (D : Assignment m) (N : Finset (Fin m)) :
    (∑ d ∈ allocation_bundle D 0 ∩ N, v 1 d) +
    (∑ d ∈ (allocation_bundle D 1 ∪ allocation_bundle D 2) ∩ N, v 1 d) =
      ∑ d ∈ N, v 1 d := by
  have a : (allocation_bundle D 1 ∪ allocation_bundle D 2) ∩ N =
      N \ (allocation_bundle D 0 ∩ N) := by
    ext d
    simp only [allocation_bundle,mem_union,mem_sdiff,mem_inter,mem_filter,mem_univ,true_and]
    generalize D d = k
    fin_cases k <;> simp
  rw [a,add_comm,sum_sdiff inter_subset_right]

theorem exclude (v : Profile m) (g c : Fin m) (A : Corners m) (hs : same v)
    (h : cell v g c A) (pg : 0 < v 2 g) (qc : v 2 c < 0) (pat : pattern v A)
    (B : Assignment m) (b : inside v A B)
    (hi : ∀ D, inside v A D → own v 2 D ≤ own v 2 B) (f : fails v B 2 1)
    (nx : ∀ d ∈ allocation_bundle (A false false) 0, 0 ≤ v 1 d) : False := by
  obtain ⟨p,_,sm,_⟩ := (topSafe v g c A hs h pg pat B b hi).2 f
  let X := allocation_bundle (A false false) 0
  let N := univ \ X
  let r := fun d => v (A false false d) d
  have diff (w : Fin m → ℝ) : (∑ d ∈ N, w d) + (∑ d ∈ X, w d) = ∑ d, w d :=
    sum_sdiff (subset_univ X)
  have T : (∑ d ∈ N, r d) = own v 1 (A false false) + own v 2 (A false false) := by
    have conv : (∑ i, own v i (A false false)) = ∑ d, r d := by
      simpa only [one_mul] using MannaMesh.weightTotal v (fun _ => 1) (A false false)
    rw [Fin.sum_univ_three] at conv
    have x : (∑ d ∈ X, r d) = own v 0 (A false false) := by
      apply sum_congr rfl
      intro d hd
      simp only [r,(mem_filter.mp hd).2]
    linarith only [conv,x,diff r]
  have eq := restore v g c A h
  have high : own v 1 (A true true) < value v (A false false) 1 2 := by
    have d := (MannaPayer.compare _ _ _ _ h _ _ _ _ p).2
    simp [own,eq] at d ⊢
    linarith
  have low : own v 1 (A true true) < own v 1 (A false false) := by
    have d := h.2.2.2.2 false false c 1
    simp [h.2.2.1] at d
    simp [own,eq]
    linarith
  have R : own v 1 (A false false) + own v 1 (A true true) < ∑ d ∈ N, v 1 d := by
    have e : (∑ d ∈ X, v 1 d) = value v (A false false) 1 0 := rfl
    have e' := diff (v 1)
    rw [e] at e'
    unfold own at *
    linarith only [total v (A false false) 1,e',high]
  have rest (i : Fin 3) : (∑ d ∈ allocation_bundle B i ∩ N, v 1 d) ≤ value v B 1 i := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_left
    intro d hd hn
    exact nx d (by
      by_contra k
      exact hn (mem_inter.mpr ⟨hd,mem_sdiff.mpr ⟨mem_univ _,k⟩⟩))
  apply lastItem v A B b hi f N
  · apply (rest 2).trans_lt
    by_contra! t
    exact f.1.not_ge (splitBound v A B b hi (allocation_bundle B 2)
      (by intro d hd; simp [(mem_filter.mp hd).2]) t)
  · linarith only [restriction v B N,R,rest 0,sm,low]
  intro S s
  have lb : (∑ d ∈ S, (r d - v 1 d)) ≤ ∑ d ∈ N, (r d - v 1 d) :=
    sum_le_sum_of_subset_of_nonneg s (fun d _ _ => sub_nonneg.mpr (h.2.2.2.2 false false d 1))
  have ub : (∑ d ∈ S, v 2 d) ≤ ∑ d ∈ S, r d :=
    sum_le_sum fun d _ => h.2.2.2.2 false false d 2
  rw [sum_sub_distrib,sum_sub_distrib,T] at lb
  linarith only [ub,lb,R]

theorem topBoth (v : Profile m) (g c : Fin m) (A : Corners m) (hs : same v)
    (h : cell v g c A) (pg : 0 < v 2 g) (qc : v 2 c < 0) (pat : pattern v A)
    (B : Assignment m) (b : inside v A B)
    (hi : ∀ D, inside v A D → own v 2 D ≤ own v 2 B) (f : fails v B 2 1) :
    False := by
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
  apply exclude w g c A signs cellW (by simpa only [w2] using pg)
    (by simpa only [w2] using qc) patW B bW high (by simpa only [fails,value,w2] using f)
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
end MannaCrest

open MannaCrest MannaWindow MannaBoundary MannaCycle MannaSplit MixedManna

theorem mixed_manna_center_safe (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (g c : Fin m) (A : Corners m) (hs : same v)
    (h : cell v g c A) (pg : 0 < v 2 g) (qc : v 2 c < 0) (pat : pattern v A) :
    ∃ t : ℝ, (∃ D, above v A t D) ∧ (∀ D, inside v A D → own v 2 D ≤ t) ∧
      (∀ D, inside v A D → t ≤ own v 2 D → ∀ j, ¬ fails v D 2 j) ∧
      (first v A ∨ (∀ D, above v A t D → fails v D 0 1) ∨
        (∀ D, above v A t D → fails v D 1 0)) := by
  obtain ⟨t,ne,hi,_⟩ := mixed_manna_first_step_top m v g c A hs h pg pat
  have safe (B) (b : inside v A B) (k : t ≤ own v 2 B) (j : Fin 3) : ¬ fails v B 2 j := by
    have cap : ∀ D, inside v A D → own v 2 D ≤ own v 2 B := fun D d => (hi D d).trans k
    fin_cases j
    · exact (topSafe v g c A hs h pg pat B b cap).1
    · exact topBoth v g c A hs h pg qc pat B b cap
    · exact fun f => lt_irrefl _ f.1
  refine ⟨t,ne,hi,safe,?_⟩
  by_cases q : ∃ B, above v A t B ∧ ¬ fails v B 0 1 ∧ ¬ fails v B 1 0
  · obtain ⟨B,b,l,r⟩ := q
    left
    refine ⟨B,b.1,b.2.1,?_⟩
    intro i j a
    have ij : i ≠ j := by rintro rfl; exact lt_irrefl _ a.1
    have ni : i ≠ 2 := by rintro rfl; exact safe B b.2.1 b.2.2 j a
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ij rfl).elim | exact (l a).elim | exact (r a).elim | exact (ni rfl).elim
  exact Or.inr (MannaCrest.side v A hs t ne q)
