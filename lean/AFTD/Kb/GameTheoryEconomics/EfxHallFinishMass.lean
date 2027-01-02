import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxHallPileObstruction
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyTransport
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyCut
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.BalancedBinaryStrictHall
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_hall_finish_mass

Topic: fair_division   Node: b34b7a8d242a

Provenance: helper lemma. OP-7, IN-4063. The two-seat search stalled on a twelve-good market in experiment 103555. The symmetric family in 103561 tests whether step 94 can work by changing a bounded number of seats. Compare arXiv:2312.07241 and arXiv:2609.15358 on reconfiguration between fair allocations and efx_first_offer_seat_changes for a partial starting allocation. Here both endpoints cover all goods and the intermediate objective counts goods on seats neighboring the largest group of maximum deficiency. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For n agents with the same n high goods worth n+1 and n low goods worth one, consider valid cuts with an optional mark. If a cut of maximum deficiency one retains k seats as sets of goods in any cut passing every matching inequality, and k+2 ≤ n, then the neighborhood of its largest maximizing group contains at least n+k goods.
-/

set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxDeficit
set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxTwin EfxDeficit
namespace EfxBarrier
variable {n : ℕ}
abbrev Good (n : ℕ) := Fin (n+n)
abbrev Seat (n : ℕ) := Finset (Good n)
def high (i : Fin n) : Good n := Fin.castAdd n i
def low (i : Fin n) : Good n := Fin.natAdd n i
def small (n : ℕ) : Seat n := univ.image low
def w (n : ℕ) (_i : Fin n) (g : Good n) : ℝ := if g.val < n then (n : ℝ)+1 else 1
@[simp] lemma high_pay (i j : Fin n) : w n i (high j) = (n : ℝ)+1 := by
  exact if_pos j.isLt
@[simp] lemma low_pay (i j : Fin n) : w n i (low j) = 1 := by
  apply if_neg
  change ¬n + j.val < n
  omega
lemma high_inj : Function.Injective (high (n:=n)) := by
  intro i j h
  exact Fin.ext (congrArg (fun g : Good n => g.val) h)
lemma low_inj : Function.Injective (low (n:=n)) := by
  intro i j h
  have h' : n + i.val = n + j.val := congrArg Fin.val h
  exact Fin.ext (Nat.add_left_cancel h')
@[simp] lemma distinct (i j : Fin n) : high i ≠ low j := by
  intro h
  have h' : i.val = n + j.val := congrArg Fin.val h
  omega
lemma cases_good (g : Good n) : (∃ i : Fin n, high i = g) ∨ ∃ i : Fin n, low i = g := by
  by_cases h : g.val < n
  · exact .inl ⟨⟨g.val,h⟩,Fin.ext rfl⟩
  right
  refine ⟨⟨g.val-n,by omega⟩,Fin.ext ?_⟩
  change n + (g.val-n) = g.val
  omega
lemma small_card (n : ℕ) : (small n).card = n := by
  rw [small,card_image_of_injective _ low_inj,card_univ,Fintype.card_fin]
lemma small_pay (i : Fin n) : EfxTwin.V (w n i) (small n) = (n:ℝ) := by
  unfold EfxTwin.V additive_valuation small
  rw [sum_image low_inj.injOn]
  simp
lemma pos (i : Fin n) (g : Good n) : 0 < w n i g := by
  unfold w
  split <;> positivity
end EfxBarrier

namespace EfxBarrier
variable {n : ℕ} {Y Z : Cut n (n+n)} {i j p : Fin n}

lemma total (v : valid Y) : mass Y univ = n+n := by
  have eq : univ.biUnion Y.1 = univ := by
    ext g
    obtain ⟨a,ha⟩ := v.2.1 g
    simp only [mem_biUnion,mem_univ,true_and,iff_true]
    exact ⟨a,ha⟩
  unfold mass
  rw [← card_biUnion (fun a _ b _ ne => v.1 a b ne),eq,card_univ,Fintype.card_fin]

lemma short (v : valid Y) (p : Fin n) (big : 3 ≤ (Y.1 p).card) :
    ∃ j, j ≠ p ∧ (Y.1 j).card ≤ 1 := by
  by_contra! h
  have lt : (∑ _j : Fin n, 2 : ℕ) < mass Y univ := by
    apply sum_lt_sum _ ⟨p,mem_univ _,big⟩
    intro j _
    by_cases e : j = p
    · subst j; omega
    exact h j e
  rw [total v] at lt
  simp at lt
  omega

lemma heavy_test (v : valid Y) {a : Fin n} (ha : high a ∈ Y.1 p)
    (big : 2 ≤ (Y.1 p).card) (i : Fin n) :
    ∃ T, test Y p T ∧ (n:ℝ)+1 ≤ EfxTwin.V (w n i) T ∧
      (3 ≤ (Y.1 p).card → (n:ℝ)+1 < EfxTwin.V (w n i) T) := by
  have h : ∃ T, test Y p T ∧ high a ∈ T ∧ (3 ≤ (Y.1 p).card → 2 ≤ T.card) := by
    by_cases mp : Y.2 = some p
    · have sz := v.2.2 p mp
      obtain ⟨T,st,ts,c⟩ := exists_subsuperset_card_eq
        (singleton_subset_iff.mpr ha) (n := (Y.1 p).card-2) (by simp;omega) (by omega)
      exact ⟨T,by rw [test,if_pos mp];exact ⟨ts,by omega⟩,
        singleton_subset_iff.mp st,by omega⟩
    have ne : ((Y.1 p).erase (high a)).Nonempty := by
      rw [← card_pos,card_erase_of_mem ha];omega
    obtain ⟨g,hg⟩ := ne
    obtain ⟨ga,gp⟩ := mem_erase.mp hg
    exact ⟨(Y.1 p).erase g,by rw [test,if_neg mp];exact ⟨_,gp,rfl⟩,
      mem_erase.mpr ⟨ga.symm,ha⟩,by rw [card_erase_of_mem gp];omega⟩
  obtain ⟨T,t,at',len⟩ := h
  have sub := singleton_subset_iff.mpr at'
  have eq : EfxTwin.V (w n i) {high a} = (n:ℝ)+1 := by
    simp [EfxTwin.V,additive_valuation]
  refine ⟨T,t,eq ▸ rise (u:=w n) (fun b g => (pos b g).le) i sub,?_⟩
  intro b
  rw [← eq]
  unfold EfxTwin.V additive_valuation
  have sm : ({high a} : Seat n) ⊂ T := by
    refine ⟨sub,fun ss => ?_⟩
    have le := card_le_card ss
    rw [card_singleton] at le
    have := len b
    omega
  obtain ⟨g,hg,hn⟩ := exists_of_ssubset sm
  exact sum_lt_sum_of_subset sm.1 hg hn (pos i g) (fun a _ _ => (pos i a).le)

lemma paid_short (mem : j ∈ lists (w n) Y i) (len : (Y.1 j).card ≤ 1)
    {T : Seat n} (ht : test Y p T) : EfxTwin.V (w n i) T ≤ (n:ℝ)+1 := by
  obtain ⟨B,pr,pa⟩ := edge.mp mem
  have sub : B ⊆ Y.1 j := by
    unfold prize at pr
    split at pr
    · exact pr.1
    rw [pr]
  have le := (card_le_card sub).trans len
  apply (pa p T ht).trans
  unfold EfxTwin.V additive_valuation
  calc
    _ ≤ ∑ _g ∈ B, ((n:ℝ)+1) := by
      apply sum_le_sum
      intro g _
      unfold w
      split <;> simp
    _ = (B.card : ℝ)*((n:ℝ)+1) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by exact_mod_cast le)

lemma missing (v : valid Y) (seen : ∀ j, j ≠ p → j ∈ lists (w n) Y i)
    (big : 3 ≤ (Y.1 p).card) : Y.1 p ⊆ small n := by
  intro g gp
  rcases cases_good g with ⟨a,rfl⟩|⟨a,rfl⟩
  · obtain ⟨T,ht,_,gt⟩ := heavy_test v gp (by omega) i
    obtain ⟨j,jp,s⟩ := short v p big
    exact False.elim ((gt big).not_ge (paid_short (seen j jp) s ht))
  exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
end EfxBarrier
namespace EfxBarrier
variable {n : ℕ} {Y : Cut n (n+n)} {i : Fin n}
lemma each_high (v : valid Y) (seen : ∀ j, j ∈ lists (w n) Y i) (p : Fin n) :
    ∃ a, high a ∈ Y.1 p := by
  by_contra! h
  have sub : Y.1 p ⊆ small n := by
    intro g gp
    rcases cases_good g with ⟨a,rfl⟩|⟨a,rfl⟩
    · exact False.elim (h a gp)
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  obtain ⟨B,pr,pa⟩ := edge.mp (seen p)
  have bs : B ⊆ small n := by
    unfold prize at pr
    split at pr
    · exact pr.1.trans sub
    rwa [pr]
  have lowB := rise (u:=w n) (fun a g => (pos a g).le) i bs
  rw [small_pay] at lowB
  choose f ok using fun a => v.2.1 (high a)
  have inj : Function.Injective f := by
    intro a b eq
    have le : (Y.1 (f a)).card ≤ 1 := by
      by_contra! big
      obtain ⟨T,t,highT,_⟩ := heavy_test v (ok a) big i
      exact (not_le_of_gt (lt_add_one (n:ℝ))) ((highT.trans (pa _ _ t)).trans lowB)
    exact high_inj (card_le_one.mp le (high a) (ok a) (high b) (by rw [eq]; exact ok b))
  obtain ⟨a,eq⟩ := Finite.surjective_of_injective inj p
  exact h a (by rw [← eq];exact ok a)

lemma each_small (v : valid Y) (seen : ∀ j, j ∈ lists (w n) Y i) (p : Fin n) :
    ∃ a, low a ∈ Y.1 p := by
  choose f ok using each_high v seen
  have inj : Function.Injective f := by
    intro a b eq
    exact Classical.byContradiction fun ne =>
      disjoint_left.mp (v.1 a b ne) (ok a) (by rw [eq];exact ok b)
  have two (j) : (Y.1 j).card ≤ 2 := by
    by_contra! big
    have sub := missing v (p:=j) (fun a _ => seen a) big
    obtain ⟨a,_,eq⟩ := mem_image.mp (sub (ok j))
    exact distinct _ _ eq.symm
  by_contra! h
  have le : (Y.1 p).card ≤ 1 := by
    have sub : Y.1 p ⊆ {high (f p)} := by
      intro g gp
      rcases cases_good g with ⟨a,rfl⟩|⟨a,rfl⟩
      · obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj a
        have eq : j = p := Classical.byContradiction fun ne =>
          disjoint_left.mp (v.1 j p ne) (ok j) gp
        simp [eq]
      exact False.elim (h a gp)
    exact (card_le_card sub).trans (card_singleton _).le
  have lt : mass Y univ < (∑ _j : Fin n, 2 : ℕ) :=
    sum_lt_sum (fun j _ => two j) ⟨p,mem_univ _,by omega⟩
  rw [total v] at lt
  simp at lt
  omega

lemma uniform (Y : Cut n (n+n)) (i j : Fin n) : lists (w n) Y i = lists (w n) Y j := by
  classical
  ext a
  rw [edge,edge]
  rfl

lemma allsee (s : Cap (lists (w n) Y) 0) (i j : Fin n) : j ∈ lists (w n) Y i := by
  have t := s univ
  unfold gap at t
  have sub : nb (lists (w n) Y) univ ⊆ lists (w n) Y i := by
    intro a ha
    obtain ⟨b,_,ab⟩ := mem_biUnion.mp ha
    rwa [uniform Y i b]
  have k := card_le_card sub
  have eq := eq_of_subset_of_card_le (subset_univ (lists (w n) Y i)) (by omega)
  rw [eq];exact mem_univ _

lemma allnb (Y : Cut n (n+n)) (i : Fin n) :
    nb (lists (w n) Y) univ = lists (w n) Y i := by
  apply Subset.antisymm
  · intro j hj
    obtain ⟨k,_,jk⟩ := mem_biUnion.mp hj
    rwa [uniform Y i k]
  exact fun _ hj => incl (mem_univ _) hj

lemma one_missing (v : valid Y) {S : Finset (Fin n)}
    (pk : PeakAt (lists (w n) Y) S) (one : gap (lists (w n) Y) S = 1) :
    ∃ p, nb (lists (w n) Y) S = univ.erase p ∧
       (3 ≤ (Y.1 p).card → Y.1 p ⊆ small n) := by
  have sn : S.Nonempty := by
    apply card_pos.mp
    unfold gap at one
    omega
  obtain ⟨i,ii⟩ := sn
  have eq : nb (lists (w n) Y) S = lists (w n) Y i := by
    apply Subset.antisymm
    · intro j hj
      obtain ⟨k,_,jk⟩ := mem_biUnion.mp hj
      rwa [uniform Y i k]
    exact fun _ hj => incl ii hj
  have h := pk.1 univ
  rw [one] at h
  unfold gap at h one
  rw [allnb Y i] at h
  rw [eq] at one
  have su := card_le_card (subset_univ S)
  obtain ⟨p,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (lists (w n) Y i).card < (#(univ : Finset (Fin n))) by omega)
  have er : lists (w n) Y i = univ.erase p := by
    apply eq_of_subset_of_card_le (subset_erase.mpr ⟨subset_univ _,out⟩)
    rw [card_erase_of_mem (mem_univ _)]
    omega
  exact ⟨p,eq.trans er,missing v (i:=i) (fun j ne => by rw [er];simp [ne])⟩

lemma mass_one (v : valid Y) (p : Fin n) :
    mass Y (univ.erase p) + (Y.1 p).card = n+n := by
  unfold mass
  rw [sum_erase_add _ _ (mem_univ p)]
  exact total v

def shared (Y Z : Cut n (n+n)) (C : Finset (Fin n)) :=
  ∀ j ∈ C, ∃ k, Y.1 j = Z.1 k
end EfxBarrier
open EfxBarrier

theorem efx_hall_finish_mass {n : ℕ} {Y Z : Cut n (n+n)}
    {S C : Finset (Fin n)} (vy : valid Y) (vz : valid Z)
    (pk : PeakAt (lists (w n) Y) S) (one : gap (lists (w n) Y) S = 1)
    (ok : Cap (lists (w n) Z) 0) (keep : shared Y Z C) (le : C.card + 2 ≤ n) :
    n + C.card ≤ mass Y (nb (lists (w n) Y) S) := by
  classical
  obtain ⟨p,eq,sm⟩ := one_missing vy pk one
  rw [eq]
  have tot := mass_one vy p
  by_cases few : (Y.1 p).card ≤ 2
  · omega
  have sub := sm (by omega)
  have pc : p ∉ C := by
    intro hp
    obtain ⟨a,ha⟩ := keep p hp
    obtain ⟨g,hg⟩ := each_high vz (allsee ok p) a
    obtain ⟨j,_,e⟩ := mem_image.mp (sub (show high g ∈ Y.1 p by rwa [ha]))
    exact distinct g j e.symm
  have ex (j : Fin n) : ∃ g, j ∈ C → low g ∈ Y.1 j := by
    by_cases jc : j ∈ C
    · obtain ⟨a,ha⟩ := keep j jc
      obtain ⟨g,hg⟩ := each_small vz (allsee ok p) a
      exact ⟨g,fun _ => by rwa [ha]⟩
    exact ⟨p,fun h => False.elim (jc h)⟩
  choose f hf using ex
  have inj : Set.InjOn (fun j => low (f j)) ↑C := by
    intro a ac b bc eq
    change low (f a) = low (f b) at eq
    exact Classical.byContradiction fun ne =>
      disjoint_left.mp (vy.1 a b ne) (hf a ac) (by rw [eq];exact hf b bc)
  have ss : C.image (fun j => low (f j)) ⊆ small n \ Y.1 p := by
    intro x hx
    obtain ⟨j,jc,rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,
      disjoint_left.mp (vy.1 j p (by rintro rfl; exact pc jc)) (hf j jc)⟩
  have l := card_le_card ss
  rw [card_image_of_injOn inj,card_sdiff_of_subset sub,small_card] at l
  have t := card_le_card sub
  rw [small_card] at t
  omega
