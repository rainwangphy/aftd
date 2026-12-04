import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverThreshold
import AFTD.Kb.Tcs.PinwheelThreeTeamCoverFromThreshold
import AFTD.Kb.Tcs.PinwheelFiveTypeNoTwoPrefixChecksExcludeFailure
import AFTD.Kb.Tcs.PinwheelNoTwoCoverAtSixTypeDensity
import AFTD.Kb.Tcs.PinwheelSixAndHigherPeriodUpperBoundsFromTwoAndThree
import AFTD.Kb.Tcs.PinwheelDistinctPeriodUpperBoundReducesToNoTwo
import AFTD.Kb.Tcs.PinwheelFourTeamFoldExceptionHasThreeFiveCore
import AFTD.Kb.Tcs.PinwheelSevenResidualTwoTeamDensity
import AFTD.Kb.Tcs.PinwheelCoverSchedulable
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.PinwheelTeamFoldPeriod
import AFTD.Kb.Tcs.PinwheelSevenCoreExtend
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.PinwheelSevenCoreThresholdGap
import AFTD.Kb.Tcs.C

/-!
# pinwheel_cover_threshold_upper_bound

Topic: algorithms   Node: 00104eeefb5c

Provenance: helper lemma. step towards pinwheel_cover_threshold_distinct_periods

For every natural number k with k ≥ 2, the pinwheel cover threshold pinwheel_cover_threshold k is at most the sum over j from 0 to k-2 of 1/(2^j+1) plus 1/2^(k-1).
-/

section
set_option autoImplicit false
namespace Groups2742
theorem in_core (p x : Fin 4→ℕ) (p0 : p 0=3) (p1 : p 1=5) (x0 : x 0=1) (x1 : x 1=3)
    (bc : p 1 < p 2) (cd : p 2 < p 3) (pos : ∀j,0 < x j) (density : (139:ℝ)/120 ≤ ∑j,(x j:ℝ)/p j) :
    Schedule (teamPeriod p x) := by
  classical
  let L : Fin 4 → TeamAgents x := Fin.cases ⟨0,⟨0,pos 0⟩⟩ (fun j : Fin 3 => ⟨1,Fin.cast x1.symm j⟩)
  have left_inj : Function.Injective L := by
    let code : TeamAgents x → ℕ := fun j=>if j.1=0 then 0 else j.2.val+1
    have ret : ∀i,code (L i)=i.val := Fin.cases (by simp [L,code]) (by intro i; simp [L,code])
    intro i j e
    apply Fin.ext
    simpa only [ret] using congrArg code e
  have idx (i : Fin 4) : (L i).1 < 2 := by refine Fin.cases ?_ ?_ i <;> simp [L]
  have lim (i : Fin 4) : teamPeriod p x (L i)=(![3,5,5,5] : Fin 4→ℕ) i := by
    fin_cases i <;> first | exact p0 | exact p1
  let t : Fin (x 2) ⊕ Fin (x 3) → TeamAgents x := Sum.elim (fun j=>⟨2,j⟩) (fun j=>⟨3,j⟩)
  have t_inj : Function.Injective t := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (Sigma.mk.inj e).2.eq
    · have f : (2:Fin 4)=3 := congrArg Sigma.fst e; contradiction
    · have f : (3:Fin 4)=2 := congrArg Sigma.fst e; contradiction
    · exact congrArg Sum.inr (Sigma.mk.inj e).2.eq
  have ti (j) : 2 ≤ (t j).1 := by cases j <;> first | exact (le_rfl : (2:Fin 4)≤2) | exact (by decide : (2:Fin 4)≤3)
  let put := Sum.elim L t
  have put_inj : Function.Injective put := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (left_inj e)
    · have f : (L i).1=(t j).1 := congrArg Sigma.fst e
      exact False.elim ((not_lt_of_ge (ti j)) (f ▸ idx i))
    · have f : (t i).1=(L j).1 := congrArg Sigma.fst e
      exact False.elim ((not_lt_of_ge (ti i)) (f.symm ▸ idx j))
    · exact congrArg Sum.inr (t_inj e)
  let raw := Fin.append (fun _ : Fin (x 2)=>p 2) (fun _ : Fin (x 3)=>p 3)
  let periods : Fin 4→ℕ := ![3,5,5,5]
  have goalDensity : (139:ℝ)/120 ≤ 1/3+3/5+(x 2:ℝ)/p 2+(x 3:ℝ)/p 3 := by
    simpa [Fin.sum_univ_four,x0,x1,p0,p1,add_assoc] using density
  have s : Schedule (Sum.elim periods raw) := (append_iff ..).mp
    (core (p 2) (p 3) (x 2) (x 3) (by omega) cd (pos 2) (pos 3) goalDensity)
  let e := Equiv.sumCongr (Equiv.refl (Fin 4))
    (finSumFinEquiv : Fin (x 2) ⊕ Fin (x 3) ≃ Fin (x 2+x 3))
  have s' := (equiv_iff e (Sum.elim periods raw)).mpr s
  apply transfer put put_inj _ s'
  rintro (i|i|i)
  · exact le_of_eq (lim i)
  · simp [put,e,t,teamPeriod,raw,Fin.append_left]
  · simp [put,e,t,teamPeriod,raw,Fin.append_right]
theorem sorted (small : Small) (p x : Fin 4→ℕ) (mono : StrictMono p) (pos : ∀i,0 < p i)
    (xt : ∀i,0 < x i) (density : (139:ℝ)/120 ≤ ∑j,(x j:ℝ)/p j) :
    Schedule (teamPeriod p x) := by
  classical
  by_cases full : ∃i,p i ≤ x i
  · obtain ⟨i,h⟩:=full
    exact from_full_team p x (xt i) h
  push_neg at full
  have xp (i) : 0 < x i ∧ x i < p i := ⟨xt i,full i⟩
  have two (i) : 2 ≤ p i := by have := xp i; omega
  let q (i j : Fin 4) := pinwheel_team_fold_period (p i) (x i) (p j)
  by_cases escape : ∃i : Fin 4, let s:=Finset.univ.erase i
                    (if (s.image (q i)).card ≤ 2 then (1:ℝ) else 13/12) ≤ ∑j∈s,(x j:ℝ)/q i j
  · obtain ⟨i,h⟩:=escape
    exact on_fold small p x i pos xp h
  have miss (i : Fin 4) := not_exists.mp escape i
  obtain ⟨p0,x0,p1,x1⟩ := FourCalendar2742.exception p x mono two xp density (fun i=>lt_of_not_ge (miss i))
  exact in_core p x p0 p1 x0 x1 (mono (by decide : (1:Fin 4) < 2)) (mono (by decide : (2:Fin 4) < 3)) xt density
end Groups2742

namespace FourArity2742
open Groups2742
noncomputable def density {n : ℕ} (a : Fin n→ℕ) : ℝ := ∑i,(1:ℝ)/a i
def Guarantee (k : ℕ) (t : ℝ) : Prop := ∀ n (a : Fin n→ℕ), (∀i,0 < a i) →
    (Finset.univ.image a).card ≤ k → t ≤ density a → pinwheel_cover_schedulable a

theorem small_of_known (g2 : FourArity2742.Guarantee 2 1) (g3 : FourArity2742.Guarantee 3 (13/12)) : Small := by
  classical
  intro α _ p pos card D
  by_cases few : (Finset.univ.image p).card≤2
  · exact typed (k:=2) (t:=1) g2 p pos few (by simpa [few] using D)
  · exact typed (k:=3) (t:=13/12) g3 p pos card (by simpa [few] using D)

theorem at_four (g2 : FourArity2742.Guarantee 2 1) (g3 : FourArity2742.Guarantee 3 (13/12)) :
    FourArity2742.Guarantee 4 (139/120) := by
  classical
  intro m a pos lim D
  let s:=Finset.univ.image a
  by_cases few : s.card ≤ 3
  · exact g3 m a pos few (by exact (by norm_num : (13:ℝ)/12 ≤ 139/120).trans D)
  have card : s.card=4 := by change s.card ≤ 4 at lim; omega
  exact of_sorted a 1 pos card (139/120) D (sorted (small_of_known g2 g3))

end FourArity2742
end

section
set_option autoImplicit false
namespace Groups2742
theorem seven_typed {α : Type} [Fintype α] (b : α→ℕ)
    (h : Schedule (fun i=>(b i+6)/7)) : Schedule (Sum.elim (![3,5,5,5] : Fin 4→ℕ) b) := by
  classical
  let e:=(Fintype.equivFin α).symm
  let c : Fin 4→ℕ := ![3,5,5,5]
  let r:=fun i=>b (e i)
  have h' := (equiv_iff e (fun i=>(b i+6)/7)).mpr h
  have a : Schedule (Sum.elim c r) := (append_iff _ _).mp (pinwheel_seven_core_extend r h')
  let emb:=Equiv.sumCongr (Equiv.refl (Fin 4)) e
  apply transfer emb emb.injective _ a
  intro i; cases i <;> rfl
theorem from_seven_five (g3 : Bound 3 (13/12)) (p x : Fin 5→ℕ) (mono : StrictMono p)
    (xp : ∀i,0<x i) (p0 : p 0=3) (x0 : x 0=1) (p1 : p 1=5) (x1 : x 1=3)
    (D : (869:ℝ)/720 ≤ ∑i,(x i:ℝ)/p i) : Schedule (teamPeriod p x) := by
  classical
  let s : Finset (Fin 5):={2,3,4}
  let B:=TeamAgents (fun j:s=>x j.val)
  let rp : B→ℕ:=fun u=>p u.1.val
  let c : Fin 4→ℕ:=![3,5,5,5]
  let L : Fin 4 → TeamAgents x := Fin.cases ⟨0,⟨0,xp 0⟩⟩ (fun j : Fin 3 => ⟨1,Fin.cast x1.symm j⟩)
  have left_inj : Function.Injective L := by
    let code : TeamAgents x → ℕ := fun j=>if j.1=0 then 0 else j.2.val+1
    have ret : ∀i,code (L i)=i.val := Fin.cases (by simp [L,code]) (by intro i; simp [L,code])
    intro i j e
    apply Fin.ext
    simpa only [ret] using congrArg code e
  have idx (i : Fin 4) : (L i).1 < 2 := by refine Fin.cases ?_ ?_ i <;> simp [L]
  have lim (i : Fin 4) : teamPeriod p x (L i)=c i := by
    fin_cases i <;> first | exact p0 | exact p1
  let R (u : B) : TeamAgents x:=⟨u.1.val,u.2⟩
  have ri : Function.Injective R := by
    rintro ⟨⟨i,hi⟩,u⟩ ⟨⟨j,hj⟩,v⟩ h
    have ij : i=j := congrArg Sigma.fst h
    subst j
    have uv : u=v := (Sigma.mk.inj h).2.eq
    subst v; rfl
  have ix (u : B) : 2 ≤ (R u).1 := by
    have mem : u.1.val=2 ∨ u.1.val=3 ∨ u.1.val=4 := by
      have mem : u.1.val∈({2,3,4}:Finset (Fin 5)) := u.1.property
      simpa only [Finset.mem_insert,Finset.mem_singleton] using mem
    change 2 ≤ u.1.val
    rcases mem with h|h|h <;> rw [h] <;> decide
  let put:=Sum.elim L R
  have inj : Function.Injective put := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (left_inj h)
    · have eq : (L i).1=(R j).1 := congrArg Sigma.fst h
      exact False.elim ((not_lt_of_ge (ix j)) (eq ▸ idx i))
    · have eq : (R i).1=(L j).1 := congrArg Sigma.fst h
      exact False.elim ((not_lt_of_ge (ix i)) (eq.symm ▸ idx j))
    · exact congrArg Sum.inr (ri h)
  have pp : ∀i,0<p i := fun i=>lt_of_lt_of_le (by omega : 0 < p 0) (mono.monotone (Fin.zero_le i))
  let q:=fun i=>(p i+6)/7
  have den : (13:ℝ)/12 ≤ ∑j∈s,(x j:ℝ)/q j := by
    have each (j : Fin 5) (lo : 2≤j) : 4*((x j:ℝ)/p j) ≤ (x j:ℝ)/q j := by
      have lt : p 1<p j := mono (show (1:Fin 5)<j by omega)
      have pos : 0<q j := by dsimp [q];omega
      apply PinwheelSeven.ratio 4 (x j) (p j) (q j) (by positivity) (by exact_mod_cast pp j) (by exact_mod_cast pos)
      exact_mod_cast (show 4*q j≤p j by dsimp [q];omega)
    have u:=each 2 le_rfl
    have v:=each 3 (by decide)
    have w:=each 4 (by decide)
    norm_num [Fin.sum_univ_five,p0,p1,x0,x1] at D
    simp [s]
    linarith
  have f : Schedule (fun u : B=>(rp u+6)/7) := on_set g3 s q x
    (fun i=>by dsimp [q];have :=pp i;omega) xp (Finset.card_image_le.trans (by decide)) den
  apply transfer put inj _ (seven_typed rp f)
  rintro (i|i)
  · exact (lim i).le
  · rfl
end Groups2742
end

section
set_option autoImplicit false
namespace Groups2742
theorem small_bounds (g3 : Bound 3 (13/12)) (g4 : Bound 4 (139/120)) (k : ℕ) (hk : k≤4) :
    Bound k (PinwheelGap.C k) := by
  intro n a pos card D
  by_cases two : k≤2
  · apply under_two n a pos (card.trans two)
    have eq : PinwheelGap.C k=1 := by interval_cases k <;> norm_num [PinwheelGap.C,Finset.sum_range_succ]
    simpa [eq] using D
  by_cases three : k=3
  · subst k
    exact g3 n a pos card (by norm_num [PinwheelGap.C,Finset.sum_range_succ] at D ⊢;exact D)
  have eq : k=4 := by omega
  subst k
  exact g4 n a pos card (by norm_num [PinwheelGap.C,Finset.sum_range_succ] at D ⊢;exact D)
theorem five_sorted (g3 : Bound 3 (13/12)) (g4 : Bound 4 (139/120)) (p x : Fin 5→ℕ)
    (inc : StrictMono p) (pos : ∀i,3≤p i) (xp : ∀i,0<x i) (D : (869:ℝ)/720 ≤ ∑i,(x i:ℝ)/p i) :
    Schedule (teamPeriod p x) := by
  classical
  by_contra no
  have pp (i) : 0<p i := by have :=pos i;omega
  have lt (i) : x i < p i := lt_of_not_ge (fun h=>no (from_full_team p x (xp i) h))
  apply FiveTree2742.conclusion (p:=p) (x:=x) _ FiveTree2742.all_five
  refine ⟨inc,pos,fun i=>⟨xp i,lt i⟩,D,?_,?_,?_⟩
  · rintro ⟨p0,x0,p1,x1⟩
    exact no (from_seven_five g3 p x inc xp p0 x0 p1 x1 D)
  · intro s _ ne
    apply lt_of_not_ge
    intro hit
    have sz : s.card<5 := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ne)
    exact no (from_subset p x s (on_set (small_bounds g3 g4 s.card (by omega)) s p x pp xp Finset.card_image_le hit))
  · intro i
    let s:=Finset.univ.erase i
    let f:=fun j=>pinwheel_team_fold_period (p i) (x i) (p j)
    have bound : (s.image f).card≤4 := Finset.card_image_le.trans (by simp [s])
    apply lt_of_not_ge
    intro hit
    exact no (use_fold (small_bounds g3 g4 _ bound) p x i pp xp (lt i) le_rfl hit)
theorem no_two_five (g3 : Bound 3 (13/12)) (g4 : Bound 4 (139/120)) (n : ℕ) (a : Fin n→ℕ)
    (pos : ∀i,3≤a i) (card : (Finset.univ.image a).card≤5) (D : (869:ℝ)/720 ≤ ∑i,(1:ℝ)/a i) :
    pinwheel_cover_schedulable a := by
  by_cases four : (Finset.univ.image a).card≤4
  · exact g4 n a (fun i=>by have :=pos i;omega) four ((by norm_num : (139:ℝ)/120 ≤ 869/720).trans D)
  exact of_sorted a 3 pos (show (Finset.univ.image a).card=5 by omega) (869/720) D (five_sorted g3 g4)
end Groups2742
end

section
set_option autoImplicit false
namespace PinwheelFinish2742
open Groups2742
theorem bound_no_two {k : ℕ} (g : Bound k (PinwheelGap.C k)) : DyadicCut2742.NoTwo k := by
  intro n a pos c D
  exact g n a (fun i=>by have :=pos i;omega) c D
theorem all_upper (known : ThreeTeams) (k : ℕ) (hk : 2≤k) : Bound k (PinwheelGap.C k) := by
  have g3:=three_of_teams known
  have g4 : Bound 4 (139/120) := FourArity2742.at_four under_two g3
  by_cases four : k≤4
  · exact small_bounds g3 g4 k four
  by_cases five : k=5
  · subst k
    apply DyadicCut2742.reduction 5 (by decide)
    intro j _ ub
    by_cases fj : j≤4
    · exact bound_no_two (small_bounds g3 g4 _ fj)
    have eq : j=5 := by omega
    subst j
    intro n a pos card D
    apply no_two_five g3 g4 n a pos card
    have eq : DyadicCut2742.target 5=(869:ℝ)/720 := by norm_num [DyadicCut2742.target,DyadicCut2742.pref,Finset.sum_range_succ]
    rw [eq] at D; exact D
  apply DyadicCut2742.uniform_reduction k (by omega) _ (fun _ a pos h=>pinwheel_no_two_cover_at_six_type_density a pos h)
  intro j _ ub
  exact bound_no_two (small_bounds g3 g4 _ (by omega))
theorem upper_threshold {k : ℕ} {d : ℝ} (g : Bound k d) : pinwheel_cover_threshold k ≤ d := by
  change sInf {z : ℝ | Bound k z} ≤ d
  apply csInf_le _ g
  refine ⟨0,?_⟩
  intro z hz
  by_contra! neg
  let a : Fin 0→ℕ := Fin.elim0
  have H : Bound k z := hz
  have bad := H 0 a (by intro i; exact i.elim0) (by simp) (by simpa using neg.le)
  obtain ⟨f,_⟩:=bad
  exact (f 0).elim0
theorem general (base : ThreeTeams) (low : ∀ (k : ℕ),2≤k → PinwheelGap.C k ≤ pinwheel_cover_threshold k)
    (k : ℕ) (hk : 2≤k) : pinwheel_cover_threshold k=PinwheelGap.C k :=
  le_antisymm (upper_threshold (all_upper base k hk)) (low k hk)
end PinwheelFinish2742
end

/-- For k ≥ 2, the pinwheel cover threshold is at most ∑_{j=0}^{k-2} 1/(2^j+1) + 1/2^(k-1). -/
theorem pinwheel_cover_threshold_upper_bound (k : ℕ) (hk : 2 ≤ k) :
    pinwheel_cover_threshold k ≤
      (∑ j ∈ Finset.range (k - 1), 1 / ((2 : ℝ) ^ j + 1)) + 1 / (2 : ℝ) ^ (k - 1) := by exact PinwheelFinish2742.upper_threshold (PinwheelFinish2742.all_upper pinwheel_three_team_cover_from_threshold k hk)
