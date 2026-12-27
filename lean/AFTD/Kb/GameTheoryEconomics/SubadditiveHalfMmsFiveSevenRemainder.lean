import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsProtectedTwoTwoOne
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsThreeTriplesExchange
import AFTD.Kb.GameTheoryEconomics.MmsThreeTriplesRainbow
import AFTD.Kb.GameTheoryEconomics.MmsPairOrientationNecessary
import AFTD.Kb.GameTheoryEconomics.MmsTightFourThreeOneOne
import AFTD.Kb.GameTheoryEconomics.MmsFourFourTwoRainbow
import AFTD.Kb.GameTheoryEconomics.MmsTightFiveFourOne
import AFTD.Kb.GameTheoryEconomics.MmsOneSpareFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsDisjointPairsFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsThreeThreeTwoStrictExchange
import AFTD.Kb.GameTheoryEconomics.MmsMinimumFiveFourOne
import AFTD.Kb.GameTheoryEconomics.MmsSpareStrictOrFiveFive
import AFTD.Kb.GameTheoryEconomics.MmsDisjointPairsFourFourOne
import AFTD.Kb.GameTheoryEconomics.MmsFourTwoTwoStrictExchange
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrThreeDoubles
import AFTD.Kb.GameTheoryEconomics.MmsDenseMinimumFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsRestrictedSpareSquare
import AFTD.Kb.GameTheoryEconomics.MmsSquareWithSpareToNine
import AFTD.Kb.GameTheoryEconomics.MmsFiveFourOneRainbow
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# subadditive_half_mms_five_seven_remainder

Topic: fair_division   Node: 5e6850a61c57

Provenance: original. Related work: OP-4106, IN-3036. Partial result for the five-agent case of arXiv:2612.31277 §4. Compare arXiv:2502.05141 and the earlier subadditive_half_mms_five_or_three_doubles. See state/campaigns/subadditive_half_mms_five/no_high.md.

Five agents have normalized monotone subadditive valuations on a finite set of goods and each has a five-way maximizing partition with all parts nonempty. A bundle qualifies for an agent at half of that agent’s five-way maximin share. Suppose a pool contains seven pairwise disjoint qualifying bundles for four distinct agents A,B,C,D, two apiece for A,B,C and one for D. If the remainder outside the pool of one part of A’s maximizing partition is nonempty and qualifies for A, all the goods can be allocated so that each of the five agents receives a qualifying bundle.
-/

namespace MmsSpares
open MmsCube
open Finset MmsNext MmsGuard MmsDouble
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {R : I → I → Finset α → Prop}
    {a b c d e i j k : I} {T U V G S : Finset α}
variable {X Y : Finset α} [Fintype α]
open MmsNarrow

def Certified (C : I → I → Finset α) (R : I → I → Finset α → Prop) (i : I) (S : Finset α) :=
  ∃ j, S ⊆ C i j ∧ R i j S

theorem certifiedFive (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,b,c,d]) : P (Certified C R) G [e,e,e,e,e] := by
  have w : P W G ([a,b,c] ++ [d]) := p
  obtain ⟨H,K,hk,sep,q,u⟩ := w.pieces
  obtain ⟨D,ds,wd,_,_⟩ := (show mms_pack_slots W ∅ K [(d,false)] from u)
  have r (i) : R e i G :=
    h.cover n q wd (sep.mono_right ds) (subset_union_left.trans hk)
      (fun z hz _ => hk (mem_union_right _ (ds hz)))
  apply (reps (n := 5)).mpr
  exact ⟨fun i => C e i ∩ G,fun i => ⟨i,inter_subset_left,
    (mms_self_dual_local (h.rule e i) _).mpr (r i)⟩,fun _ => inter_subset_right,
    fun _ _ g => Disjoint.mono inter_subset_left inter_subset_left (h.hd e g)⟩

theorem certifiedUp (h : Counter W C R) {l : List I}
    (p : P (Certified C R) G l) : P W G l := by
  induction l generalizing G with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨D,ds,⟨j,sub,w⟩,f,q⟩ := p
    exact ⟨D,ds,h.ok i j D sub w,f,ih q⟩

theorem pinnedSeven (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,b,b,c,c,d]) (off : Disjoint G S) (win : R a i S) : False := by
  have perm : ([0,0,1,1,2,2,3] : List I).Perm [0,1,2,3,0,1,2] := by decide
  have w : P W G ([a,b,c,d] ++ [a,b,c]) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,U,sub,tu,t,u⟩ := w.pieces
  have q : P (Certified C R) T ([e] ++ [e,e,e,e]) := certifiedFive h n t
  obtain ⟨X,Y,xy,sep,x,y⟩ := q.pieces
  have r := certifiedFive h (turnRoles n)
    (u.join (certifiedUp h x) (tu.symm.mono_right (subset_union_left.trans xy)))
  have dxy := disjoint_union_left.mpr ⟨tu.symm.mono_right (subset_union_right.trans xy),sep⟩
  have all := (r.join y dxy).up (show U ∪ X ∪ Y ⊆ G by
    rw [union_assoc]
    exact (union_subset_union (Subset.refl _) xy).trans ((union_comm U T).subset.trans sub))
  have z : Certified C R a (C a i ∩ S) :=
    ⟨i,inter_subset_left,(mms_self_dual_local (h.rule a i) S).mpr win⟩
  have hc : Counter (Certified C R) C R :=
    ⟨h.hd,h.rule,fun _ j _ s w => ⟨j,s,w⟩,fun v => h.miss (certifiedUp h v)⟩
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles d e a b c := ⟨de,ad.symm,bd.symm,cd.symm,ae.symm,be.symm,ce.symm,ab,ac,bc⟩
  exact noHigh hc (fun _ _ w => w) _ ⟨d,e,a,b,c,n',all.join (one z) (off.mono_right inter_subset_right)⟩

theorem chooseWin {m : ℕ} {v : Finset (Fin m) → ℝ}
    (hv : is_monotone_valuation v) (hs : ∀ S T, v (S ∪ T) ≤ v S + v T)
    {C : Finset (Fin m)} (hc : C.Nonempty) (t : ℝ) (ht : 2*t ≤ v C)
    (Z : Finset (Fin m)) :
    ∃ R, mms_self_dual C R ∧ (∀ S, R S → t ≤ v S) ∧
      ((C ∩ Z).Nonempty → t ≤ v (C ∩ Z) → R Z) := by
  obtain ⟨x,hx,xz⟩ : ∃ x ∈ C, (C ∩ Z).Nonempty → x ∈ Z := by
    by_cases h : (C ∩ Z).Nonempty
    · obtain ⟨x,g⟩ := h
      exact ⟨x,(mem_inter.mp g).1,fun _ => (mem_inter.mp g).2⟩
    obtain ⟨x,g⟩ := hc
    exact ⟨x,g,fun u => (h u).elim⟩
  let R := fun S : Finset (Fin m) => t ≤ v (C ∩ S) ∧ (v (C \ S) < t ∨ x ∈ S)
  refine ⟨R,⟨?_,?_⟩,fun S y => y.1.trans (hv.2 _ _ inter_subset_right),
    fun w h => ⟨h,.inr (xz w)⟩⟩
  · rintro S T sub ⟨w,l|r⟩
    · exact ⟨w.trans (hv.2 _ _ (inter_subset_inter (Subset.refl _) sub)),
        .inl (lt_of_le_of_lt (hv.2 _ _ (sdiff_subset_sdiff (Subset.refl _) sub)) l)⟩
    exact ⟨w.trans (hv.2 _ _ (inter_subset_inter (Subset.refl _) sub)),.inr (sub r)⟩
  intro S
  have h1 : C \ (C \ S) = C ∩ S := by ext y; simp
  have h2 : C ∩ (C \ S) = C \ S := by ext y; simp
  have eq : C ∩ S ∪ (C \ S) = C := by ext y; simp; tauto
  have both := hs (C ∩ S) (C \ S)
  rw [eq] at both
  simp only [R,h1,h2,mem_sdiff,hx,true_and]
  by_cases r : x ∈ S <;> simp [r] <;> grind
end
end MmsSpares

open Finset MmsSpares MmsCube MmsNext MmsGuard MmsDouble

theorem subadditive_half_mms_five_seven_remainder (m : ℕ) (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (π : Fin 5 → Fin m → Fin 5)
    (hp : ∀ i j, (bundle_of (π i) j).Nonempty ∧ maximin_share (v i) 5 ≤ v i (bundle_of (π i) j))
    (a b c d : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (G : Finset (Fin m))
    (p : mms_pack_slots (fun i X => (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i X) ∅ G
      ([a,a,b,b,c,c,d].map fun x => (x,false)))
    (j : Fin 5) (ne : (bundle_of (π a) j \ G).Nonempty)
    (ok : (1/2 : ℝ) * maximin_share (v a) 5 ≤ v a (bundle_of (π a) j \ G)) :
    ∃ σ : Fin m → Fin 5, ∀ i, (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (bundle_of σ i) := by
  classical
  let C := fun i k => bundle_of (π i) k
  let W := fun i S => (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i S
  have hd (i) : Pairwise (fun j k => Disjoint (C i j) (C i k)) := by
    intro j k hjk
    exact disjoint_left.mpr fun _ hx hy => hjk
      ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hh (i k) := chooseWin (hv i).2.1 (hv i).2.2 (hp i k).1
    ((1/2 : ℝ) * maximin_share (v i) 5) (by linarith [(hp i k).2]) (univ \ G)
  choose R hr hval hrest using hh
  have y : P W univ [0,1,2,3,4] := by
    by_contra no
    have h : Counter W C R := ⟨hd,hr,fun i k S _ u => hval i k S u,no⟩
    obtain ⟨e,_,ae,be,ce,de⟩ := MmsNext.missing ab ac ad bc bd cd
    have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
    have eq : bundle_of (π a) j ∩ (univ \ G) = bundle_of (π a) j \ G := by ext; simp
    exact pinnedSeven h n p disjoint_sdiff (hrest a j (by rw [eq]; exact ne) (by rw [eq]; exact ok))
  obtain ⟨σ,z⟩ := mms_slots_to_allocation (W := W) (T := @id (Fin 5)) (by decide) y
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨S,s,w⟩ := z i
  exact le_trans w ((hv i).2.1.2 _ _ s)
