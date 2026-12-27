import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CommonRankBelowTopEfxEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# common_rank_one_outlier_transfer

Topic: fair_division   Node: 395243b3d5aa

Provenance: original. Related work: OP-4563, IN-2947. Extends the shared-ranking method of common_rank_below_top_efx_envy_freeable in a different direction. Related to arXiv:2610.14994, Sections 2 and 5. Experiments 83188, 83192, 83212 and 83221.

For any natural numbers n and m and a distinguished agent z among n agents, let all agents have normalized nonnegative monotone valuations of subsets of m goods. Let r be a natural-valued ranking that strictly increases under proper inclusion, and assume that each agent except z values a bundle S no more than T whenever r(S) ≤ r(T). There exists a complete allocation with nonnegative subsidies eliminating envy and an agent b such that, ignoring subsidies, every agent i values any agent j's bundle with any one of its goods g removed at most as much as i's own bundle with g added. If i is z or i differs from b, this already holds without adding g to i's own bundle. Moreover if for any disjoint bundles S and T with r(S) < r(T), adding a common good outside both leaves the rank of the enlarged S at most the rank of the enlarged T, then this allocation is EF2 without subsidies and for every ordered pair i,j removing any two distinct goods from j's bundle leaves a bundle worth no more to i than i's own.
-/

set_option maxHeartbeats 1600000
namespace RankOutlier
open Finset
variable {n m : ℕ}
abbrev Piece (m : ℕ) := Finset (Fin m)
abbrev Assignment (n m : ℕ) := Fin m → Fin n
abbrev part (A : Assignment n m) (i) := allocation_bundle A i

def Least (r : Piece m → ℕ) (A : Assignment n m) (x : Fin n) :=
  ∀ j, r (part A x) ≤ r (part A j)

def Favorite (r : Piece m → ℕ) (w : Piece m → ℝ) (A : Assignment n m) (x : Fin n) :=
  Least r A x ∧ ∀ (B : Assignment n m) (y : Fin n), Least r B y →
    w (part B y) ≤ w (part A x) ∧
    (w (part A x) = w (part B y) → (part B y).card ≤ (part A x).card)

lemma apart {A : Assignment n m} {i j : Fin n} (ne : i ≠ j)
    {g} (mem : g ∈ part A j) : g ∉ part A i :=
  fun h => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp mem).2)

lemma start (z : Fin n) (r : Piece m → ℕ) (w : Piece m → ℝ) :
    ∃ (A : Assignment n m) (x : Fin n), Favorite r w A x := by
  classical
  let P := fun u : Assignment n m × Fin n => part u.1 u.2
  let K := univ.filter fun u : Assignment n m × Fin n => Least r u.1 u.2
  obtain ⟨i,_,minim⟩ := exists_min_image univ (fun i => r (part (fun _ => z) i))
    ⟨z,mem_univ _⟩
  have ne : K.Nonempty := ⟨(fun _ => z,i),mem_filter.mpr
    ⟨mem_univ _,fun j => minim j (mem_univ _)⟩⟩
  obtain ⟨p,hp,top⟩ := exists_max_image K (fun u => w (P u)) ne
  obtain ⟨a,ha,large⟩ := exists_max_image (K.filter fun u => w (P u) = w (P p))
    (fun u => (P u).card) ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨ak,eq⟩ := mem_filter.mp ha
  refine ⟨a.1,a.2,(mem_filter.mp ak).2,?_⟩
  intro B y least
  have k : (B,y) ∈ K := mem_filter.mpr ⟨mem_univ _,least⟩
  exact ⟨(top (B,y) k).trans eq.ge,fun e =>
    large (B,y) (mem_filter.mpr ⟨k,e.symm.trans eq⟩)⟩

variable {r : Piece m → ℕ} {w : Piece m → ℝ}

lemma refine_rest (hr : StrictMono r) {A : Assignment n m} {x : Fin n}
    (fa : Favorite r w A x) :
    ∃ B, Favorite r w B x ∧
      ∀ j, j ≠ x → ∀ g ∈ part B j, ∀ k, k ≠ x → r ((part B j).erase g) ≤ r (part B k) := by
  classical
  let good := fun (q : ℕ) (B : Assignment n m) =>
    part B x = part A x ∧ ∀ k, k ≠ x → q ≤ r (part B k)
  let V := (range (r univ+1)).filter fun q => ∃ B, good q B
  have init : r (part A x) ∈ V := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hr.monotone (subset_univ _))), A,rfl,
      fun k _ => fa.1 k⟩
  obtain ⟨q,mem,maxq⟩ := exists_max_image V id ⟨_,init⟩
  obtain ⟨B,hB⟩ := (mem_filter.mp mem).2
  let low := fun C : Assignment n m => univ.filter fun k => k ≠ x ∧ r (part C k) = q
  obtain ⟨C,cm,few⟩ := exists_min_image (univ.filter (good q)) (fun C => (low C).card)
    ⟨B,mem_filter.mpr ⟨mem_univ _,hB⟩⟩
  obtain ⟨cx,hc⟩ := (mem_filter.mp cm).2
  have minC : Least r C x := by
    intro j
    by_cases e : j = x
    · exact le_of_eq (by rw [e])
    rw [cx]
    exact (maxq _ init).trans (hc j e)
  refine ⟨C,⟨minC,fun D y h => by rw [cx]; exact fa.2 D y h⟩,?_⟩
  intro j jx g hg k kx
  by_contra! lt
  have active : (low C).Nonempty := by
    by_contra bad
    have lim : q + 1 ≤ r univ := Nat.succ_le_of_lt
      (lt_of_le_of_lt (hc k kx) (lt.trans_le (hr.monotone (subset_univ _))))
    have hit : q + 1 ∈ V := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le lim),C,cx,?_⟩
      intro i ix
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (hc i ix) (fun h =>
        bad ⟨i,mem_filter.mpr ⟨mem_univ _,ix,h.symm⟩⟩))
    exact (Nat.lt_succ_self q).not_ge (maxq _ hit)
  obtain ⟨b,hb⟩ := active
  obtain ⟨bx,eb⟩ := (mem_filter.mp hb).2
  have high := lt_of_le_of_lt (hc k kx) lt
  have jb : j ≠ b := by
    intro e
    have d := high.trans_le (hr.monotone (erase_subset _ _))
    rw [e,eb] at d
    exact lt_irrefl _ d
  obtain ⟨D,dj,db,rest⟩ := PersonalTop.transfer C j b g hg jb
  have hi (i) : i = j ∨ i = b → q < r (part D i) := by
    rintro (rfl|rfl)
    · simpa only [part,dj] using high
    · have l := hr (ssubset_insert (apart jb.symm hg))
      change r (part C _) < _ at l
      rw [eb] at l
      simpa only [part,db] using l
  have ok : good q D := by
    refine ⟨(rest _ jx.symm bx.symm).trans cx,?_⟩
    intro i ix
    by_cases a : i = j ∨ i = b
    · exact (hi i a).le
    exact (hc i ix).trans (le_of_eq (congrArg r (rest i (not_or.mp a).1 (not_or.mp a).2).symm))
  have ss : low D ⊂ low C := by
    have old (i) (h : i ∈ low D) : i ∈ low C ∧ i ≠ b := by
      obtain ⟨ix,e⟩ := (mem_filter.mp h).2
      have d : ¬(i = j ∨ i = b) := fun a => (hi i a).ne e.symm
      obtain ⟨ij,ib⟩ := not_or.mp d
      exact ⟨mem_filter.mpr ⟨mem_univ _,ix,(congrArg r (rest i ij ib).symm).trans e⟩,ib⟩
    exact ⟨fun _ h => (old _ h).1,fun sub => (old _ (sub hb)).2 rfl⟩
  exact (card_lt_card ss).not_ge (few D (mem_filter.mpr ⟨mem_univ _,ok⟩))

end RankOutlier

namespace RankOutlier
open Finset
variable {n m : ℕ} {r : Piece m → ℕ} {w : Piece m → ℝ}
    {A : Assignment n m} {x : Fin n}

lemma shield (mw : Monotone w) (fa : Favorite r w A x)
    (ok : ∀ j, j ≠ x → ∀ g ∈ part A j, ∀ k, k ≠ x → r ((part A j).erase g) ≤ r (part A k))
    {j} (jx : j ≠ x) {g} (hg : g ∈ part A j) :
    w ((part A j).erase g) ≤ w (part A x) ∧
    r ((part A j).erase g) < r (insert g (part A x)) := by
  obtain ⟨B,bj,bx,bo⟩ := PersonalTop.transfer A j x g hg jx
  have next (k) (kx : k ≠ x) : r ((part A j).erase g) ≤ r (part B k) := by
    by_cases kj : k = j
    · subst k; exact le_of_eq (congrArg r bj.symm)
    exact (ok j jx g hg k kx).trans (le_of_eq (congrArg r (bo k kj kx).symm))
  have lt : r ((part A j).erase g) < r (insert g (part A x)) := by
    by_contra! bad
    have e : Least r B x := by
      intro k
      by_cases kx : k = x
      · rw [kx]
      exact ((congrArg r bx).le.trans bad).trans (next k kx)
    obtain ⟨le,small⟩ := fa.2 B x e
    have sub : part A x ⊂ part B x := by
      unfold part; rw [bx]; exact ssubset_insert (apart jx.symm hg)
    exact (card_lt_card sub).not_ge (small (le_antisymm (mw sub.1) le))
  have e : Least r B j := by
    intro k
    apply (congrArg r bj).le.trans
    by_cases kx : k = x
    · subst k; exact lt.le.trans (congrArg r bx.symm).le
    exact next k kx
  exact ⟨(congrArg w bj.symm).le.trans (fa.2 B j e).1,lt⟩

lemma two {X T : Piece m}
    (cancel : ∀ S U : Piece m, Disjoint S U → r S < r U →
      ∀ g, g ∉ S → g ∉ U → r (insert g S) ≤ r (insert g U))
    (d : Disjoint X T) (h : ∀ g ∈ T, r (T.erase g) < r (insert g X))
    {g b : Fin m} (hg : g ∈ T) (hb : b ∈ T.erase g) :
    r ((T.erase g).erase b) ≤ r X := by
  by_contra! bad
  obtain ⟨bg,bt⟩ := mem_erase.mp hb
  have cut := cancel X _ (d.mono_right ((erase_subset _ _).trans (erase_subset _ _))) bad
  have ig := cut g (fun e => disjoint_left.mp d e hg) (by simp)
  have ib := cut b (fun e => disjoint_left.mp d e bt) (by simp)
  rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨bg.symm,hg⟩)] at ig
  rw [insert_erase hb] at ib
  exact (h g hg).not_ge (ig.trans ((h b bt).le.trans ib))

end RankOutlier

open RankOutlier Finset

theorem common_rank_one_outlier_transfer {n m : ℕ} (z : Fin n)
    (v : Fin n → Finset (Fin m) → ℝ) (r : Finset (Fin m) → ℕ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) (hr : StrictMono r)
    (ord : ∀ i, i ≠ z → ∀ S T, r S ≤ r T → v i S ≤ v i T) :
    ∃ (A : Fin m → Fin n) (b : Fin n), allocation_is_envy_freeable v A ∧
      (∀ i j, ∀ g ∈ allocation_bundle A j,
        v i ((allocation_bundle A j).erase g) ≤ v i (insert g (allocation_bundle A i))) ∧
      (∀ i, i = z ∨ i ≠ b → ∀ j, ∀ g ∈ allocation_bundle A j,
        v i ((allocation_bundle A j).erase g) ≤ v i (allocation_bundle A i)) ∧
      ((∀ S T : Finset (Fin m), Disjoint S T → r S < r T →
          ∀ g, g ∉ S → g ∉ T → r (insert g S) ≤ r (insert g T)) →
        allocation_is_efc 2 v A ∧ ∀ i j, ∀ g ∈ allocation_bundle A j,
          ∀ h ∈ (allocation_bundle A j).erase g,
            v i (((allocation_bundle A j).erase g).erase h) ≤ v i (allocation_bundle A i)) := by
  classical
  obtain ⟨B,x,start⟩ := RankOutlier.start z r (v z)
  obtain ⟨C,fa,ok⟩ := refine_rest hr start
  obtain ⟨π,p,nn,he⟩ := PersonalTop.reassign C v
  let A := π.symm ∘ C
  let b := π.symm x
  have fibers (i) : allocation_bundle A i = part C (π i) := by
    ext g; simp [allocation_bundle,part,A,Equiv.symm_apply_eq]
  have bx : allocation_bundle A b = part C x := by simp [fibers,b]
  have paid : allocation_is_envy_freeable v A := by
    refine ⟨p,nn,fun i j => ?_⟩
    rw [fibers,fibers]
    exact he i j
  have sh (j) (jx : π j ≠ x) (g) (hg : g ∈ allocation_bundle A j) :
      v z ((allocation_bundle A j).erase g) ≤ v z (part C x) ∧
      r ((allocation_bundle A j).erase g) < r (insert g (part C x)) := by
    rw [fibers] at hg ⊢
    exact shield (fun _ _ h => (hv z).2.2 _ _ h) fa ok jx hg
  have vz : v z (part C x) ≤ v z (allocation_bundle A z) := by
    by_cases e : b = z
    · rw [← e,bx]
    have aa := he b z
    have bb := he z b
    have l : π b = x := π.apply_symm_apply x
    rw [l] at aa bb
    have d := ord b e _ _ (fa.1 (π z))
    rw [fibers]
    unfold part at *
    linarith only [aa,bb,d]
  have safe (i) (hi : i = z ∨ i ≠ b) (j) (g) (hg : g ∈ allocation_bundle A j) :
      v i ((allocation_bundle A j).erase g) ≤ v i (allocation_bundle A i) := by
    by_cases e : i = z
    · subst i
      apply le_trans _ vz
      by_cases jx : π j = x
      · rw [fibers,jx]
        exact (hv z).2.2 _ _ (erase_subset _ _)
      exact (sh j jx g hg).1
    have ix : π i ≠ x := fun u => hi.resolve_left e (π.eq_symm_apply.mpr u)
    apply ord i e
    rw [fibers] at hg ⊢
    rw [fibers]
    by_cases jx : π j = x
    · rw [jx]; exact (hr.monotone (erase_subset _ _)).trans (fa.1 _)
    exact ok _ jx _ hg _ ix
  refine ⟨A,b,paid,?_,safe,?_⟩
  · intro i j g hg
    by_cases e : i = z ∨ i ≠ b
    · exact (safe i e j g hg).trans ((hv i).2.2 _ _ (subset_insert _ _))
    push Not at e
    apply ord i e.1
    rw [e.2,bx]
    by_cases jx : π j = x
    · rw [fibers,jx]
      exact hr.monotone ((erase_subset _ _).trans (subset_insert _ _))
    exact (sh j jx g hg).2.le
  intro cancel
  have twice (i j) (g) (hg : g ∈ allocation_bundle A j)
      (h) (hh : h ∈ (allocation_bundle A j).erase g) :
      v i (((allocation_bundle A j).erase g).erase h) ≤ v i (allocation_bundle A i) := by
    by_cases e : i = z ∨ i ≠ b
    · exact ((hv i).2.2 _ _ (erase_subset _ _)).trans (safe i e j g hg)
    push Not at e
    apply ord i e.1
    rw [e.2,bx]
    by_cases jx : π j = x
    · rw [fibers,jx]
      exact hr.monotone ((erase_subset _ _).trans (erase_subset _ _))
    have d : Disjoint (part C x) (allocation_bundle A j) := by
      rw [fibers]; exact disjoint_left.mpr fun _ y t => apart (Ne.symm jx) t y
    exact two cancel d (fun a ha => (sh j jx a ha).2) hg hh
  refine ⟨?_,twice⟩
  intro i j
  rcases (allocation_bundle A j).eq_empty_or_nonempty with e|⟨g,hg⟩
  · exact ⟨∅,empty_subset _,by simp,by simp [e]; exact (hv i).2.2 _ _ (empty_subset _)⟩
  rcases ((allocation_bundle A j).erase g).eq_empty_or_nonempty with e|⟨h,hh⟩
  · exact ⟨{g},singleton_subset_iff.mpr hg,by simp,
      by rw [sdiff_singleton_eq_erase,e]; exact (hv i).2.2 _ _ (empty_subset _)⟩
  refine ⟨{h,g},insert_subset_iff.mpr ⟨(mem_erase.mp hh).2,singleton_subset_iff.mpr hg⟩,?_,?_⟩
  · simp [(mem_erase.mp hh).1]
  have eq : allocation_bundle A j \ {h,g} = ((allocation_bundle A j).erase g).erase h := by
    ext y; simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase]; tauto
  rw [eq]
  exact twice i j g hg h hh
