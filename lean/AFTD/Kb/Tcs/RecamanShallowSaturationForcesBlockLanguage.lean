import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanShallowChargeFactorExclusions
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.Tcs.RecamanShallowChargeIsLatestWitness
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalk

/-!
# recaman_shallow_saturation_forces_block_language

Topic: combinatorics   Node: db1664b82fc4

Provenance: original. Related work: OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

When the number of shallow witnessed rises equals the number of descents, the entire walk parses into single rises and the two blocks −+++ and −−++++−+++.
-/

namespace ShallowFrontier

def blocks : List (List Bool) :=
  [[true],[false,true,true,true],[false,false,true,true,true,true,false,true,true,true]]

def terminalLoss (w : List Bool) : Bool := (List.range w.length).any (fun k =>
  w[k]? == some false && noFirstHit (w.drop k))

def firstBlockCheck : ℕ → List Bool → Bool
  | 0,_ => false
  | n+1,w => decide (w ∈ blocks) || !clear w.reverse none ||
      ((w.isEmpty || terminalLoss w) && firstBlockCheck n (w++[false]) && firstBlockCheck n (w++[true]))

theorem first_block_tree : firstBlockCheck 16 [] = true := by
  set_option maxRecDepth 16384 in decide +kernel

theorem drop_seg {N : ℕ} (u : Fin (N+1) → ℤ) (a n k : ℕ) (le : k ≤ n) :
    (segment u a n).drop k = segment u (a+k) (n-k) := by
  have e : n=k+(n-k) := by omega
  conv_lhs => rw [e,seg_add]
  have t := List.drop_left (l₁ := segment u a k) (l₂ := segment u (a+k) (n-k))
  simpa using t

theorem unfinished_loss {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bound : a+n=N) (fail : terminalLoss (segment u a n)=true) :
    ∃ d : Fin N, a ≤ d.val ∧ free u d := by
  classical
  obtain ⟨k,mem,e⟩ := List.any_eq_true.mp fail
  have kn : k< n := by simpa using List.mem_range.mp mem
  obtain ⟨down,nh⟩ := Bool.and_eq_true_iff.mp e
  rw [drop_seg u a n k kn.le] at nh
  let d : Fin N := ⟨a+k,by omega⟩
  have b := letter_seg u a n k kn
  rw [beq_iff_eq, b,Option.some.injEq] at down
  refine ⟨d,by dsimp [d]; omega,down_from_letter u hu d down,?_⟩
  intro bad
  obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp bad
  have geom := recaman_shallow_charge_is_latest_witness u hu t ht
  dsimp only at geom
  rw [eq] at geom
  have lt := t.isLt
  have miss := no_first_hit u hu (a+k) (n-k) (by omega) d.isLt nh t (by omega) (Finset.mem_filter.mp ht).1
  exact miss (by simpa only [show a+k=d.val from rfl,point_cast] using geom.1)

theorem peel_first {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bound : a+n=N) (full : ∀ d : Fin N, a≤ d.val → ¬free u d)
    (x tail : List Bool) (word : segment u a n=x++tail) (fuel : ℕ) (verified : firstBlockCheck fuel x=true) :
    segment u a n=[] ∨ ∃ b∈blocks, b <+: segment u a n := by
  induction fuel generalizing x tail with
  | zero => simp [firstBlockCheck] at verified
  | succ f ih =>
    have len := congrArg List.length word
    simp only [seg_len,List.length_append] at len
    have prefixEq : segment u a x.length=x := by
      rw [←take_seg u a n x.length (by omega),word,List.take_left]
    have clearX : clear x.reverse none=true := by
      have ck := clear_under_one_exception u hu a x.length x.length (by omega)
        (fun d ds _ free => (full d ds free).elim)
      simpa only [prefixEq,lt_self_iff_false,if_false] using ck
    simp only [firstBlockCheck,clearX,Bool.not_true,Bool.or_false,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at verified
    rcases verified with bx|⟨⟨small,no⟩,yes⟩
    · exact Or.inr ⟨x,bx,tail,word.symm⟩
    cases tail with
    | nil =>
      rw [List.append_nil] at word
      rcases small with emp|loss
      · left; simpa [List.isEmpty_iff] using word.trans (List.isEmpty_iff.mp emp)
      · rw [←word] at loss
        obtain ⟨d,ad,fr⟩ := unfinished_loss u hu a n bound loss
        exact (full d ad fr).elim
    | cons b tail =>
      have nextPart : segment u a n=(x++[b])++tail := by simpa only [List.append_assoc,List.cons_append,List.nil_append] using word
      apply ih (x++[b]) tail nextPart
      cases b <;> assumption

theorem suffix_language {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (a n : ℕ) (bound : a+n=N) (full : ∀ d : Fin N, a≤ d.val → ¬free u d) :
    ∃ xs : List (List Bool), (∀ b∈xs,b∈blocks) ∧ xs.flatten=segment u a n := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    rcases peel_first u hu a n bound full [] (segment u a n) rfl 16 first_block_tree with empty|⟨b,bgood,rest,e⟩
    · exact ⟨[],by simp,by simpa only [List.flatten_nil] using empty.symm⟩
    · have positive : 0< b.length := by
        simp only [blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at bgood
        rcases bgood with rfl|rfl|rfl <;> decide
      have bl := congrArg List.length e
      simp only [List.length_append,seg_len] at bl
      have later := ih (n-b.length) (by omega) (a+b.length) (by omega)
        (fun d ds => full d (by omega))
      obtain ⟨xs,valid,comp⟩ := later
      have drop := congrArg (List.drop b.length) e
      rw [List.drop_left,drop_seg u a n b.length (by omega)] at drop
      refine ⟨b::xs,?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with eq|t
        · simpa only [eq] using bgood
        · exact valid y t
      · simpa only [List.flatten_cons,comp,←drop] using e

end ShallowFrontier

theorem recaman_shallow_saturation_forces_block_language {N : ℕ} (u : Fin (N+1) → ℤ)
    (hu : finite_walk N u) (sat : (recaman_shallow_witness_targets u).card=(finite_walk_down_steps u).card) :
    ∃ xs : List (List Bool), (∀ b∈xs,b∈ShallowFrontier.blocks) ∧ xs.flatten=ShallowFrontier.segment u 0 N := by
  classical
  let I := (recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)
  obtain ⟨inj,edges⟩ := recaman_shallow_area_partial_matching u hu
  have eq : I=finite_walk_down_steps u := by
    apply Finset.eq_of_subset_of_card_le
    · intro d mem
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp mem
      exact (edges t ht).1
    · change (finite_walk_down_steps u).card≤ ((recaman_shallow_witness_targets u).image (recaman_shallow_area_assignment u)).card
      rw [Finset.card_image_of_injOn inj,sat]
  apply ShallowFrontier.suffix_language u hu 0 N (by omega)
  intro d _ fr
  have := fr.2
  change d ∉ I at this
  rw [eq] at this
  exact this fr.1
