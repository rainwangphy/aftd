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
import AFTD.Kb.GameTheoryEconomics.MmsDisjointPairsFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsFourFourTwoRainbow
import AFTD.Kb.GameTheoryEconomics.MmsOneSpareFiveFour
import AFTD.Kb.GameTheoryEconomics.MmsTightFiveFourOne

/-!
# mms_three_three_two_strict_exchange

Topic: fair_division   Node: 3175175990a6

Provenance: helper lemma. OP-4106, IN-2979. Step toward subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Further steps in the disjoint-pairs condition. See state/campaigns/subadditive_half_mms_five/two_pairs.md and square.md, experiments 83187, 83200, 83211 and 83261.

On a finite set each of five rows has five internally disjoint classes, each equipped with a monotone self-dual rule. Wins are arbitrary except that any accepted subset of a class must win for its row. If the five rows a,b,c,d,e are distinct and G supports disjoint wins of multiplicities 3,3,2 on a,b,c respectively, then the full set supports one disjoint win for each row or a single proper subset of G supports two packings of nine disjoint wins, one with five on d and four on e and the other with the two counts reversed.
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

theorem no4311 (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,a,b,b,b,c,d]) : False := by
  have perm : ([0,0,0,0,1,1,1,2,3] : List I).Perm [0,1,2,3,0,0,0,1,1] := by decide
  have r := replaceFour (L := [a,a,a,b,b]) h n (p.shuffle (perm.map ![a,b,c,d,e]))
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  exact no532 h ⟨ae.symm,be.symm,ce.symm,de.symm,ab,ac,ad,bc,bd,cd⟩ r

theorem pushTwo (h : Counter W C R) (n : Roles a b c d e)
    (q : P W U [a,b,c]) (x : P W X [a,b])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (wins : ∀ l, l ≠ i → Arrow C R d e T U l j) (r : I) :
    ∃ k, k ≠ j ∧ k ≠ r ∧ Arrow C R d e U X i k := by
  by_contra! no
  have dp := allBut (S := T ∪ (U ∩ C e j)) h i wins
  have ep : P W ((U ∪ (C d i \ X)) \ C e j) [e,e,e] := by
    apply (reps (n := 3)).mpr
    have size := (show ∀ j r : I, 3 ≤ ((univ.erase j).erase r).card by decide) j r
    apply pick (fun k => C e k ∩ (U ∪ (C d i \ X))) size
      (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left (h.hd e z))
    · intro k hk
      obtain ⟨kr,hk⟩ := mem_erase.mp hk
      exact h.loc (initial h n q i k (no k (mem_erase.mp hk).1 kr))
    exact fun _ hk => subset_sdiff.mpr ⟨inter_subset_right,
      Disjoint.mono_left inter_subset_left (h.hd e (mem_erase.mp (mem_erase.mp hk).2).1)⟩

  have off : Disjoint ((T ∪ (U ∩ C e j)) \ C d i) ((U ∪ (C d i \ X)) \ C e j) := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨uz,nd⟩ := mem_sdiff.mp hz
    obtain ⟨vz,ne⟩ := mem_sdiff.mp hy
    exact disjoint_left.mp tu
      ((mem_union.mp uz).resolve_right (fun g => ne (mem_inter.mp g).2))
      ((mem_union.mp vz).resolve_right (fun g => nd (mem_sdiff.mp g).1))
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have n' : Roles d e a b c :=
    ⟨de,ad.symm,bd.symm,cd.symm,ae.symm,be.symm,ce.symm,ab,ac,bc⟩
  have sep : Disjoint X (((T ∪ (U ∩ C e j)) \ C d i) ∪ ((U ∪ (C d i \ X)) \ C e j)) :=
    disjoint_union_right.mpr
      ⟨(disjoint_union_right.mpr ⟨xt,xu.mono_right inter_subset_left⟩).mono_right sdiff_subset,
        (disjoint_union_right.mpr ⟨xu,disjoint_sdiff⟩).mono_right sdiff_subset⟩
  exact no4311 h n' ((dp.join ep off).join x sep.symm)

theorem propagate (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,b])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (wins : ∀ l, l ≠ i → Arrow C R d e T U l j) (k : I) : Arrow C R e d T U k i := by
  obtain ⟨l,_,ne,w⟩ := pushTwo h n q x tu xt xu wins k
  exact step h n p tu xt.symm w ne.symm

theorem allArrows (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,b])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (wins : ∀ l, l ≠ i → Arrow C R d e T U l j) : Edge C R d e T U := by
  have e0 := propagate h n p q x tu xt xu wins
  have full (k l) : Arrow C R d e T U k l :=
    propagate h (turnRoles n) p q x tu xt xu (fun s _ => e0 s) k
  exact ⟨full,fun k _ => propagate h n p q x tu xt xu (fun s _ => full s 0) k⟩

theorem orient332 (h : Counter W C R) (n : Roles a b c d e)
    (p : P W T [a,b,c]) (q : P W U [a,b,c]) (x : P W X [a,b])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U) :
    Edge C R d e T U ∨ Edge C R d e U T := by
  by_cases f : ∀ i, Arrow C R d e T U i 0
  · exact .inl (allArrows (i := 0) h n p q x tu xt xu (fun s _ => f s))
  obtain ⟨i,no⟩ := not_forall.mp f
  exact .inr (allArrows h n q p x tu.symm xu xt (reverseAll h n p q tu no))

theorem eraseSpare (h : Counter W C R) (n : Roles a b c d e)
    (q : P W U [a,b,c]) (x : P W X [a,b])
    (tu : Disjoint T U) (xt : Disjoint X T) (xu : Disjoint X U)
    (ar : Edge C R d e T U) (z : α) :
    P W (T ∪ U ∪ X.erase z) [d,d,d,d,d,e,e,e,e] := by
  have missing : ∃ r, ∀ k, k ≠ r → z ∉ C d k := by
    by_cases g : ∃ i, z ∈ C d i
    · obtain ⟨i,zi⟩ := g
      exact ⟨i,fun k ne zk => disjoint_left.mp (h.hd d ne) zk zi⟩
    exact ⟨0,fun k _ zk => g ⟨k,zk⟩⟩
  obtain ⟨r,rr⟩ := missing
  have dp := fifth (e := d) (S := T ∪ (U ∩ C e 0)) h (fun i => ar.1 i 0)
  have ep : P W ((U ∪ X.erase z) \ C e 0) [e,e,e,e] := by
    apply allBut h 0
    intro l _
    obtain ⟨k,_,ne,w⟩ := pushTwo (i := l) h (turnRoles n) q x tu xt xu
      (fun s _ => ar.2 s 0) r
    apply (h.rule e l).1 _ _ (union_subset_union (Subset.refl _) _) w
    intro t ht
    obtain ⟨tx,tk⟩ := mem_inter.mp ht
    exact mem_erase.mpr ⟨fun eq => rr k ne (eq ▸ tk),tx⟩
  have off : Disjoint (T ∪ (U ∩ C e 0)) ((U ∪ X.erase z) \ C e 0) :=
    disjoint_union_left.mpr
      ⟨(disjoint_union_right.mpr ⟨tu,xt.symm.mono_right (erase_subset _ _)⟩).mono_right sdiff_subset,
        disjoint_sdiff.mono_left inter_subset_right⟩
  exact (dp.join ep off).up (union_subset
    ((union_subset_union (Subset.refl _) inter_subset_left).trans subset_union_left)
    (sdiff_subset.trans (union_subset_union subset_union_right (Subset.refl _))))


theorem strictExchange (h : Counter W C R) (n : Roles a b c d e)
    (p : P W G [a,a,a,b,b,b,c,c]) :
    ∃ H ⊂ G, P W H [d,d,d,d,d,e,e,e,e] ∧ P W H [e,e,e,e,e,d,d,d,d] := by
  have perm : ([0,0,0,1,1,1,2,2] : List I).Perm [0,1,2,0,1,2,0,1] := by decide
  have s : P W G ([a,b,c] ++ ([a,b,c] ++ [a,b])) := p.shuffle (perm.map ![a,b,c,d,e])
  obtain ⟨T,M,sub,tm,t,m⟩ := s.pieces
  obtain ⟨U,X,ux,off,u,x⟩ := m.pieces
  have tu := tm.mono_right (subset_union_left.trans ux)
  have xt := tm.symm.mono_left (subset_union_right.trans ux)
  have sp := mixed h n x
  have someX : X.Nonempty := by
    by_contra g
    exact sp univ (by rw [not_nonempty_iff_eq_empty.mp g]; simp)
      (ofLeads (singleSpare h n t u sp tu xt off.symm))
  obtain ⟨z,zz⟩ := someX
  have subX := (subset_union_right.trans ux).trans (subset_union_right.trans sub)
  refine ⟨T ∪ U ∪ X.erase z,⟨?_,?_⟩,?_⟩
  · exact union_subset ((union_subset_union (Subset.refl _) (subset_union_left.trans ux)).trans sub)
      ((erase_subset z X).trans subX)
  · intro g
    rcases mem_union.mp (g (subX zz)) with y|y
    · exact disjoint_left.mp (disjoint_union_right.mpr ⟨xt,off.symm⟩) zz y
    exact (mem_erase.mp y).1 rfl
  rcases orient332 h n t u x tu xt off.symm with ar|ar
  · exact ⟨eraseSpare h n u x tu xt off.symm ar z,
      eraseSpare h (turnRoles n) u x tu xt off.symm ⟨ar.2,ar.1⟩ z⟩
  rw [union_comm T U]
  exact ⟨eraseSpare h n t x tu.symm off.symm xt ar z,
    eraseSpare h (turnRoles n) t x tu.symm off.symm xt ⟨ar.2,ar.1⟩ z⟩

end
end MmsSpares

open MmsNext MmsGuard MmsCube MmsSpares

theorem mms_three_three_two_strict_exchange {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X)
    (G : Finset α) (a b c d e : Fin 5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (p : mms_pack_slots W ∅ G ([a,a,a,b,b,b,c,c].map fun x => (x,false))) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun x => (x,false)) ∨
    ∃ H ⊂ G, mms_pack_slots W ∅ H ([d,d,d,d,d,e,e,e,e].map fun x => (x,false)) ∧
      mms_pack_slots W ∅ H ([e,e,e,e,e,d,d,d,d].map fun x => (x,false)) := by
  by_cases w : P W Finset.univ [0,1,2,3,4]
  · exact .inl w
  have h : Counter W C R := ⟨hd,hr,ok,w⟩
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  exact .inr (strictExchange h n p)
