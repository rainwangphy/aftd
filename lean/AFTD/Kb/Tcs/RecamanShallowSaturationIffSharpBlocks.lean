import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanShallowSaturationForcesBlockLanguage
import AFTD.Kb.Tcs.RecamanExtendedSharpBlockConcatenation
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.Tcs.RecamanProgramAllSuffixWitnesses
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanExtendedSharpBlock
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.NatSegment

/-!
# recaman_shallow_saturation_iff_sharp_blocks

Topic: combinatorics   Node: 1977f59d6cf9

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

A finite sign word has as many shallow witnessed rises as descents if and only if it is a concatenation of the single rise, −+++, and −−++++−+++.
-/

namespace RecamanEquality
open RecamanSharp RecamanProgram ShallowFrontier

theorem word_walk (w : List Bool) : finite_walk w.length (path w) := by
  intro i
  cases e : w[i.val]?.getD false
  · exact Or.inr ((step_direction w i).2.mpr e)
  · exact Or.inl ((step_direction w i).1.mpr e)

theorem word_segment (w : List Bool) : segment (path w) 0 w.length = w := by
  apply List.ext_getElem?; intro i
  by_cases lo : i< w.length
  · have v := letter_seg (path w) 0 w.length i lo
    rw [Nat.zero_add] at v
    rw [v,List.getElem?_eq_getElem lo]
    congr 1
    let j : Fin w.length := ⟨i,lo⟩
    change decide (path w (point w.length (j.val+1))=path w (point w.length j.val)+1)=w[j.val]
    rw [point_succ,point_cast]
    have hh := (step_direction w j).1
    rw [List.getElem?_eq_getElem j.isLt] at hh
    simp only [Option.getD_some] at hh
    cases e : w[j.val] <;> simp_all
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt lo),List.getElem?_eq_none (Nat.le_of_not_lt lo)]

theorem encode (xs : List (List Bool)) (ok : ∀ b∈xs, b∈blocks) :
    ∃ bs : List (Option Bool), bs.flatMap recaman_extended_sharp_block=xs.flatten := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    obtain ⟨bs,eb⟩ := ih (fun x hx => ok _ (List.mem_cons_of_mem _ hx))
    have h := ok a List.mem_cons_self
    simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨none::bs,by simp only [List.flatMap_cons,List.flatten_cons,eb]; rfl⟩
    · exact ⟨some false::bs,by simp only [List.flatMap_cons,List.flatten_cons,eb]; rfl⟩
    · exact ⟨some true::bs,by simp only [List.flatMap_cons,List.flatten_cons,eb]; rfl⟩

def safePrefixes (p : List Bool) : Prop :=
  ∀ x, x <+: p → ∀ y, y <:+ x → -2 ≤ (sig y).1

theorem valid_nonnegative {p y : List Bool} (hp : valid p) (hy : y <:+ p) : 0≤ (sig y).1 := by
  rcases hp y hy with h|h
  · omega
  · have check : profiles.all (fun z => decide (0≤ z.1))=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp check _ h)

theorem block_small (b : Option Bool) : safePrefixes (recaman_extended_sharp_block b) := by
  have check : (recaman_extended_sharp_block b).inits.all
      (fun x => x.tails.all (fun y => decide (-2≤ (sig y).1)))=true := by
    cases b with
    | none => decide
    | some b => cases b <;> decide
  intro x xp y yx
  have e := List.all_eq_true.mp check x ((List.mem_inits _ _).mpr xp)
  exact of_decide_eq_true (List.all_eq_true.mp e y ((List.mem_tails _ _).mpr yx))

theorem safe_append (p : List Bool) (good : safePrefixes p) (v : valid p)
    (b : Option Bool) : safePrefixes (p++recaman_extended_sharp_block b) := by
  let B := recaman_extended_sharp_block b
  intro x xp y yx
  rcases List.prefix_or_prefix_of_prefix xp (List.prefix_append p B) with left|right
  · exact good x left y yx
  obtain ⟨z,hz⟩ := right
  obtain ⟨tail,h⟩ := xp
  have e : z++tail=B := List.append_cancel_left (as:=p) (by simpa only [←hz,List.append_assoc] using h)
  have sub : z <+: B := ⟨tail,e⟩
  rw [←hz] at yx
  rcases decomp yx with yz|⟨t,tp,eq⟩
  · exact block_small b z sub y yz
  · have a := valid_nonnegative v tp
    have c := block_small b z sub z (List.suffix_refl _)
    rw [eq,RecamanProgram.append]
    omega

theorem blocks_safe (bs : List (Option Bool)) : safePrefixes (bs.flatMap recaman_extended_sharp_block) := by
  have base : safePrefixes [] := by
    intro x hx y hy
    have ex : x=[] := by simpa using hx
    subst x
    have ey : y=[] := by simpa using hy
    subst y; decide
  have run (p : List Bool) (hp : safePrefixes p) (vp : valid p) :
      safePrefixes (p++bs.flatMap recaman_extended_sharp_block) := by
    induction bs generalizing p with
    | nil => simpa using hp
    | cons b bs ih =>
      rw [List.flatMap_cons,←List.append_assoc]
      apply ih _ (safe_append _ hp vp b)
      cases b with
      | none => exact valid_free p vp
      | some b => exact valid_block p vp b
  simpa using run [] base valid_empty

theorem safe_walk {w : List Bool} (safe : safePrefixes w) (i j : Fin (w.length+1)) (le : i≤ j) :
    path w i ≤ path w j+2 := by
  have ij : i.val≤ j.val := le
  let y := (w.take j.val).drop i.val
  have eq : w.take i.val ++ y = w.take j.val := by
    have e := List.take_append_drop i.val (w.take j.val)
    simpa only [List.take_take,Nat.min_eq_left ij] using e
  have c := safe (w.take j.val) (List.take_prefix _ _) y ⟨w.take i.val,eq⟩
  have h := congrArg Prod.fst (RecamanProgram.append (w.take i.val) y)
  rw [eq] at h
  change path w j=path w i+(sig y).1 at h
  omega

theorem all_shallow {N : ℕ} (u : Fin (N+1) → ℤ) (depth : ∀ i j, i≤ j → u i≤ u j+2) :
    recaman_shallow_witness_targets u = finite_walk_witnessed_up_steps u := by
  classical
  ext t; constructor
  · exact fun h => (Finset.mem_filter.mp h).1
  · intro h
    obtain ⟨s,w⟩ := (Finset.mem_filter.mp h).2.2
    let S := Finset.univ.filter (fun s => finite_walk_witness u s t)
    have ne : S.Nonempty := ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩⟩
    refine Finset.mem_filter.mpr ⟨h,S.max' ne,(Finset.mem_filter.mp (Finset.max'_mem S ne)).2,?_,?_⟩
    · exact fun z hz => Finset.le_max' S z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
    · exact fun _ _ _ le _ => depth _ _ le

end RecamanEquality

theorem recaman_shallow_saturation_iff_sharp_blocks (w : List Bool) :
    (recaman_shallow_witness_targets (RecamanSharp.path w)).card=(finite_walk_down_steps (RecamanSharp.path w)).card ↔
    ∃ bs : List (Option Bool), bs.flatMap recaman_extended_sharp_block=w := by
  constructor
  · intro sat
    obtain ⟨xs,ok,eq⟩ := recaman_shallow_saturation_forces_block_language _ (RecamanEquality.word_walk w) sat
    obtain ⟨bs,eb⟩ := RecamanEquality.encode _ ok
    exact ⟨bs,eb.trans (eq.trans (RecamanEquality.word_segment w))⟩
  · rintro ⟨bs,rfl⟩
    rw [RecamanEquality.all_shallow _ (RecamanEquality.safe_walk (RecamanEquality.blocks_safe bs))]
    exact recaman_extended_sharp_block_concatenation bs
