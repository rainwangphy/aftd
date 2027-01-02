import AFTD.Prelude
import AFTD.Kb.Tcs.UlamGapChoice
import AFTD.Kb.Tcs.UlamEndpointConflict
import AFTD.Kb.Tcs.UlamGridGap
import AFTD.Kb.Tcs.UlamGapGrid
import AFTD.Kb.Tcs.UlamCutAverage
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamProjectLayoutLink
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamCutPathBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# ulam_shuffled_endpoint

Topic: combinatorics   Node: fd1f51dfcc33

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Uses the two-color variance bound ulam_trace_isoperimetry, the path lemma ulam_cut_average and colored matching from ulam_peel_matching. See state/campaigns/ulam_anticode_conjecture/swap-4048.md

In the coordinate system of ordinary order and anchor cuts, suppose at least d−floor(d/3) of the d ordinary letters are in the chosen endpoint gap. A transport reversing ordinary lists and sending this gap to the opposite endpoint using l≥2 colors gives common length at most l even if one first changes these end positions by a two-list shuffle.
-/

set_option maxHeartbeats 1800000
open UBound Finset UPacket UGapCuts UPeel
open scoped Classical
namespace USwap
variable {n d s l : ℕ} {C : Pool n} {p w : Word n} {r : Fin n → ℕ}

structure Coords (p : Word n) (C : Pool n) (d s : ℕ) where
  e : Fin d ↪ Fin n
  g : Grid d s ≃ ↥(cylinder p (univ \ C))
  count : C.card = s
  onto : univ.image e = univ \ C
  proj : ∀ a x, UGapRestrict.proj e (g (a,x)).val = a
  ranks : ∀ a x (i : Fin d), rk (g (a,x)).val C (e i) =
    ((univ : Finset (Fin s)).filter fun j => (x.val j).val ≤ pos a i).card
  change : ∀ a x y, Near x y → ∃ z ∈ C, ∀ v ∈ C, v ≠ z → ∀ u ∉ C,
    (pos (g (a,x)).val v < pos (g (a,x)).val u ↔
      pos (g (a,y)).val v < pos (g (a,y)).val u)

variable (I : Coords p C d s)

abbrev row (q : Grid d s) := (I.g q).val

lemma anchors (q : Grid d s) : Same (row I q) p C := by
  simpa using mem_cylinder.mp (I.g q).property

lemma ords (a : Word d) (x : Profile d s) (i j : Fin d) :
    pos (row I (a,x)) (I.e i) < pos (row I (a,x)) (I.e j) ↔ pos a i < pos a j := by
  have eq := UGapRestrict.proj_lt I.e (row I (a,x)) i j
  unfold row at eq ⊢
  rw [I.proj] at eq
  exact eq.symm

lemma lift_out {u : Fin n} (h : u ∉ C) : ∃ i, I.e i = u := by
  have e : u ∈ univ.image I.e := by rw [I.onto]; exact mem_sdiff.mpr ⟨mem_univ _,h⟩
  obtain ⟨i,_,hi⟩ := mem_image.mp e
  exact ⟨i,hi⟩

lemma same_ord (a : Word d) (x y : Profile d s) :
    Same (row I (a,x)) (row I (a,y)) (univ \ C) := by
  intro i hi j hj
  obtain ⟨v,rfl⟩ := lift_out I (mem_sdiff.mp hi).2
  obtain ⟨u,rfl⟩ := lift_out I (mem_sdiff.mp hj).2
  exact (ords I _ _ _ _).trans (ords I _ _ _ _).symm

lemma ramp {first : Bool} {x : Profile d s} (room : Room first x)
    (a : Word d) (i : Fin d) (hi : a.symm i ∈ frontSlots d first) :
    rk (row I (a,x)) C (I.e i) = if first then 0 else C.card := by
  rw [row,I.ranks]
  have h := (mem_filter.mp hi).2
  cases first
  · simp only [Bool.false_eq_true,if_false] at h ⊢
    rw [filter_true_of_mem,card_univ,Fintype.card_fin,I.count]
    intro j _
    exact (show (x.val j).val ≤ d/3 from room j).trans h
  · simp only [if_true] at h ⊢
    rw [filter_false_of_mem,card_empty]
    intro j _
    exact not_le.mpr (lt_of_lt_of_le h (show d-d/3 ≤ (x.val j).val from room j))

lemma unchanged {first : Bool} {x : Profile d s} (room : Room first x)
    {a b : Word d} (fix : ∀ i ∉ frontSlots d first, a i = b i) (i : Fin d) :
    rk (row I (a,x)) C (I.e i) = rk (row I (b,x)) C (I.e i) ∧
    (rk (row I (a,x)) C (I.e i) ≠ (if first then 0 else C.card) → pos a i = pos b i) := by
  by_cases eq : a.symm i = b.symm i
  · have val : pos a i = pos b i := congrArg Fin.val eq
    refine ⟨?_, fun _ => val⟩
    rw [row,row,I.ranks,I.ranks,val]
  have ai : a.symm i ∈ frontSlots d first := by
    by_contra no
    exact eq (b.injective (((fix _ no).symm.trans (a.apply_symm_apply i)).trans
      (b.apply_symm_apply i).symm))
  have bi : b.symm i ∈ frontSlots d first := by
    by_contra no
    exact eq (a.injective ((a.apply_symm_apply i).trans
      ((fix _ no).trans (b.apply_symm_apply i)).symm))
  exact ⟨(ramp I room a _ ai).trans (ramp I room b _ bi).symm,
    fun no => (no (ramp I room a _ ai)).elim⟩

lemma partner (M : Map p w C r l) :
    ∃ f : Grid d s → Word n, Function.Injective f ∧
      ∀ z, Same (f z) w C ∧ Sends C M.f (row I z) (f z) := by
  choose f good using (fun z : Grid d s =>
    UPacket.arrange (row I z) w C M.f (fun i hi => (M.ok _ hi).1))
  have send (z) : Sends C M.f (row I z) (f z) := (good z).2
  refine ⟨f,?_,fun z => ⟨(good z).1.symm,send z⟩⟩
  intro x y he
  have xs := send x
  rw [he] at xs
  exact I.g.injective (Subtype.ext
    (UPacket.recover ((anchors I x).trans (anchors I y).symm) xs (send y) M.inj))

end USwap
open USwap

theorem ulam_shuffled_endpoint {n d s l : ℕ} {p w : Word n} {C : Pool n} {r : Fin n → ℕ}
    (I : Coords p C d s) (hl : 2 ≤ l) (rankedC : ranked p w C l r)
    (M : USwap.Map p w C r l) (first : Bool) (x : Profile d s) (room : Room first x)
    (ext : (first = true → M.f 0 = C.card) ∧ (first = false → M.f C.card = 0))
    (a b : Word d) (c : Fin d → Fin 2)
    (fix : ∀ i ∉ frontSlots d first, a i = b i)
    (same : ∀ i j, c i = c j → (pos a i < pos a j ↔ pos b i < pos b j))
    (v : Word n) (vw : Same v w C) (sent : Sends C M.f (row I (b,x)) v) :
    ulam_lcs n (row I (a,x)) v ≤ l := by
  let j := if first then 0 else C.card
  have ends : j = 0 ∧ M.f j = C.card ∨ j = C.card ∧ M.f j = 0 := by
    cases first
    · exact Or.inr ⟨rfl,ext.2 rfl⟩
    exact Or.inl ⟨rfl,ext.1 rfl⟩
  let c' := Function.extend I.e c (fun _ => 0)
  have agree (i) : Function.extend I.e c (fun _ => 0) (I.e i) = c i := I.e.injective.extend_apply _ _ _
  refine ulam_endpoint_conflict hl M rankedC (anchors I _) vw (anchors I _) sent j ends ?_ c' ?_
  · intro u hu
    obtain ⟨i,rfl⟩ := lift_out I hu
    exact (unchanged I room fix i).1.symm
  intro y hy z hz eq cc
  obtain ⟨i,rfl⟩ := lift_out I hy
  obtain ⟨k,rfl⟩ := lift_out I hz
  rw [ords,ords]
  by_cases h : rk (row I (b,x)) C (I.e i) = j
  · have col := cc h
    unfold c' at col
    rw [agree,agree] at col
    exact (same i k col).symm
  have other : rk (row I (b,x)) C (I.e k) ≠ j := by rwa [← eq]
  have ii := (unchanged I room fix i).2 (by rw [(unchanged I room fix i).1]; exact h)
  have kk := (unchanged I room fix k).2 (by rw [(unchanged I room fix k).1]; exact other)
  rw [ii,kk]
