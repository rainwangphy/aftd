import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.EjrLargestBlock
import AFTD.Kb.GameTheoryEconomics.EjrPairPreservationWindow

/-!
# ejr_shift_pair_of_traces

Topic: social_choice   Node: 971ab734a5c0

Provenance: helper lemma. IN-3440, OP-22. Approval rankings, arXiv:2007.01795 §7.1 Q2. Use ejr_largest_block to prepare an arbitrary early core, then ejr_pair_preservation_window as a four-level subroutine at an intermediate size. Overlaps of previous choices are handled when realizing the schedule. Motivated by the odd triangles of 92820.

Fix an approval profile with n positive voters and m candidates, positive a and natural b,c,k,u with b≤m, c≥3, (c−1)a≤u≤ca and u+k≤b. Suppose a list H of k voter sets and nonnegative integers d(i) satisfy the following. Each voter i is in at least d(i) entries and each entry containing i has at least d(i)+c common approvals. For every positive r and every r-cohesive G at b, either a member i has d(i)≥r, or G contains a subgroup T cohesive at u at some level z in {1,2,c−1,c} with d(i)+z≥r for all i in T. Then there is an EJR committee of size a contained in an EJR committee of size b.
-/

namespace EJRLift
open Finset
variable {n m a b L : ℕ}

private def hit (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (i : Fin n) :=
  (A i ∩ W).card
private def common (A : Fin n → Finset (Fin m)) (G : Finset (Fin n)) :=
  univ.filter fun c => ∀ i ∈ G, c ∈ A i

private lemma more {A : Fin n → Finset (Fin m)} {V W : Finset (Fin m)} (vw : V ⊆ W)
    (i : Fin n) : hit A V i ≤ hit A W i := card_le_card (inter_subset_inter_left vw)

private lemma raiseOne (A : Fin n → Finset (Fin m)) (G : Finset (Fin n)) (W : Finset (Fin m)) :
    ∃ V : Finset (Fin m), W ⊆ V ∧ V.card ≤ W.card + 1 ∧
      ∀ i ∈ G, min (common A G).card (hit A W i + 1) ≤ hit A V i := by
  by_cases h : common A G ⊆ W
  · refine ⟨W,Subset.rfl,by omega,fun i hi => (min_le_left _ _).trans (card_le_card ?_)⟩
    intro c hc
    exact mem_inter.mpr ⟨(mem_filter.mp hc).2 i hi,h hc⟩
  obtain ⟨c,cm,no⟩ := not_subset.mp h
  refine ⟨insert c W,subset_insert _ _,card_insert_le _ _,fun i hi => ?_⟩
  unfold hit
  rw [inter_insert_of_mem ((mem_filter.mp cm).2 i hi),
    card_insert_of_notMem (fun h => no (mem_inter.mp h).2)]
  exact min_le_right _ _

private lemma supply {k c : ℕ} (A : Fin n → Finset (Fin m)) (H : Fin k → Finset (Fin n))
    (d : Fin n → ℕ) (S : Finset (Fin n))
    (many : ∀ i ∈ S, d i ≤ (univ.filter fun j => i ∈ H j).card)
    (room : ∀ j, ∀ i ∈ S, i ∈ H j → d i + c ≤ (common A (H j)).card)
    (V : Finset (Fin m)) :
    ∃ W : Finset (Fin m), V ⊆ W ∧ W.card ≤ V.card + k ∧
      ∀ i ∈ S, d i + min c (hit A V i) ≤ hit A W i := by
  classical
  have go (T : Finset (Fin k)) : ∃ W : Finset (Fin m), V ⊆ W ∧ W.card ≤ V.card + T.card ∧
      ∀ i ∈ S, min (d i) (T.filter fun j => i ∈ H j).card + min c (hit A V i) ≤ hit A W i := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨V,Subset.rfl,by simp,fun i _ => by simp⟩
    | @insert j T outside ih =>
      obtain ⟨W,vw,size,gain⟩ := ih
      obtain ⟨U,wu,sz,up⟩ := raiseOne A (H j) W
      refine ⟨U,vw.trans wu,by rw [card_insert_of_notMem outside]; omega,?_⟩
      intro i hi
      have prev := gain i hi
      rw [filter_insert]
      by_cases ij : i ∈ H j
      · simp only [if_pos ij,card_insert_of_notMem (fun e => outside (mem_filter.mp e).1)]
        have inc := up i ij
        have enough := room j i hi ij
        omega
      rw [if_neg ij]
      exact prev.trans (more wu i)
  obtain ⟨W,vw,cost,h⟩ := go univ
  refine ⟨W,vw,by simpa using cost,fun i hi => ?_⟩
  simpa only [min_eq_left (many i hi)] using h i hi

private lemma seed (A : Fin n → Finset (Fin m)) (hn : 0 < n) (a : ℕ)
    (S : Finset (Fin n)) :
    ∃ (B : Finset (Fin m)) (Z : Finset (Fin n)), Z ⊆ S ∧
      B.card*n ≤ Z.card*a ∧ (∀ i ∈ Z, 2 ≤ hit A B i) ∧
      ∀ r, 2 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
        ∃ i ∈ G, r ≤ hit A B i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ r, 2 ≤ r ∧ ∃ G ⊆ S, is_ejr_cohesive_group A a r G
    · obtain ⟨r,r2,G,gs,co⟩ := h
      obtain ⟨s,H,_,hs,ne,ok,best⟩ :=
        ejr_largest_block A S hn (t := a) ⟨r,by omega,G,gs,co⟩
      have maxr := (best r (by omega) G gs co).1
      have strict : S \ H ⊂ S := by
        obtain ⟨i,h⟩ := ne
        exact ⟨sdiff_subset,fun g => (mem_sdiff.mp (g (hs h))).2 h⟩
      obtain ⟨B,Z,zs,cost,pair,old⟩ := ih _ strict
      obtain ⟨F,fs,fc⟩ := exists_subset_card_eq ok.2
      have good (i) (hi : i ∈ H) : s ≤ hit A (B ∪ F) i := by
        rw [← fc]
        exact card_le_card fun c hc => mem_inter.mpr
          ⟨(mem_filter.mp (fs hc)).2 i hi,mem_union_right _ hc⟩
      refine ⟨B ∪ F,Z ∪ H,union_subset (zs.trans sdiff_subset) hs,?_,?_,?_⟩
      · have dis : Disjoint Z H := disjoint_left.mpr fun i h => (mem_sdiff.mp (zs h)).2
        rw [card_union_of_disjoint dis,add_mul]
        have h := Nat.mul_le_mul_right n (card_union_le B F)
        rw [fc,add_mul] at h
        exact h.trans (Nat.add_le_add cost ok.1)
      · intro i hi
        rcases mem_union.mp hi with h|h
        · exact (pair i h).trans (more subset_union_left i)
        exact (r2.trans maxr).trans (good i h)
      intro l hl T ts valid
      by_cases touch : ∃ i ∈ T, i ∈ H
      · obtain ⟨i,it,mem⟩ := touch
        exact ⟨i,it,(best l (by omega) T ts valid).1.trans (good i mem)⟩
      obtain ⟨i,it,done⟩ := old l hl T
        (fun i it => mem_sdiff.mpr ⟨ts it,fun e => touch ⟨i,it,e⟩⟩) valid
      exact ⟨i,it,done.trans (more subset_union_left i)⟩
    refine ⟨∅,∅,empty_subset _,by simp,by simp,?_⟩
    exact fun r hr G gs ok => (h ⟨r,hr,G,gs,ok⟩).elim

end EJRLift
open Finset EJRLift

theorem ejr_shift_pair_of_traces {n m a b c k u : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ha : 0 < a) (bm : b ≤ m) (hc : 3 ≤ c)
    (lo : (c-1)*a ≤ u) (up : u ≤ c*a) (budget : u + k ≤ b)
    (H : Fin k → Finset (Fin n)) (d : Fin n → ℕ)
    (many : ∀ i, d i ≤ (univ.filter fun j => i ∈ H j).card)
    (room : ∀ j, ∀ i ∈ H j, d i + c ≤ (univ.filter fun e => ∀ v ∈ H j, e ∈ A v).card)
    (trace : ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A b r G →
      (∃ i ∈ G, r ≤ d i) ∨
      (∃ z, 1 ≤ z ∧ z ≤ c ∧ (z ≤ 2 ∨ c-1 ≤ z) ∧
        ∃ T ⊆ G, is_ejr_cohesive_group A u z T ∧ ∀ i ∈ T, r ≤ d i + z)) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ is_ejr_committee A a U ∧ is_ejr_committee A b V := by
  obtain ⟨B,Z,zs,pay,full,high⟩ := seed A hn a univ
  obtain ⟨U,V,bu,uv,ec,lc,jr,sat⟩ :=
    ejr_pair_preservation_window A hn ha hc lo up univ Z B zs pay full
  obtain ⟨W,vw,wc,gain⟩ := supply A H d univ (fun i _ => many i)
    (c := c) (fun j i _ hi => room j i hi) V
  simp only [card_univ,Fintype.card_fin] at ec lc
  rw [mul_comm n a] at ec
  rw [mul_comm n u] at lc
  have small := Nat.le_of_mul_le_mul_right ec hn
  have fits : W.card ≤ b := (wc.trans (Nat.add_le_add_right (Nat.le_of_mul_le_mul_right lc hn) k)).trans budget
  obtain ⟨L,wl,_,ls⟩ := exists_subsuperset_card_eq (subset_univ W) fits (by simpa using bm)
  have au : a ≤ u := (show a ≤ (c-1)*a from Nat.le_mul_of_pos_left _ (by omega)).trans lo
  obtain ⟨E,ue,el,es⟩ := exists_subsuperset_card_eq (uv.trans (vw.trans wl)) small (by omega)
  refine ⟨E,L,el,⟨es,?_⟩,⟨ls,?_⟩⟩
  · intro r hr G co
    by_cases one : r = 1
    · subst r
      obtain ⟨i,ig,h⟩ := jr G (subset_univ G) co
      exact ⟨i,ig,h.trans (more ue i)⟩
    obtain ⟨i,ig,h⟩ := high r (by omega) G (subset_univ G) co
    exact ⟨i,ig,h.trans (more (bu.trans ue) i)⟩
  intro r hr G co
  have fin (i) := (gain i (mem_univ i)).trans (more wl i)
  rcases trace r hr G co with ⟨i,ig,h⟩|⟨z,lo',hi',side,T,tg,tight,ok⟩
  · exact ⟨i,ig,h.trans ((Nat.le_add_right _ _).trans (fin i))⟩
  obtain ⟨i,it,h⟩ := sat z lo' hi' T (subset_univ _) tight (side.imp_right Or.inl)
  exact ⟨i,tg it,(ok i it).trans ((Nat.add_le_add_left (le_min hi' h) _).trans (fin i))⟩
