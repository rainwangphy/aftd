import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanProgramAllSuffixWitnesses
import AFTD.Kb.Tcs.RecamanWitnessOfCumulativeAreas
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanWordDisplacementArea

/-!
# recaman_witness_every_suffix_step_by_a_prefix

Topic: combinatorics   Node: 1675e77711ad

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; finite sign walks and exact witness windows.

For every finite sign word there is a prefix such that every suffix step in the concatenated finite walk has a witness at or before the joining vertex. This applies to both step directions.
-/

theorem recaman_witness_every_suffix_step_by_a_prefix (w : List Bool) :
    ∃ p : List Bool, let v := p++w
      let u : Fin (v.length+1) → ℤ :=
        fun i => (recaman_word_displacement_area (v.take i.val)).1
      finite_walk v.length u ∧
        ∀ i : Fin w.length, ∃ s : Fin (v.length+1), s.val ≤ p.length ∧
          finite_walk_witness u s (⟨p.length+i.val, by simp [v] <;> omega⟩ : Fin v.length) := by
  obtain ⟨p,hp⟩ := recaman_program_all_suffix_witnesses w
  refine ⟨p,?_⟩
  let v := p++w
  let u (i : Fin (v.length+1)) := (RecamanProgram.sig (v.take i.val)).1
  let A (i : Fin (v.length+1)) := (RecamanProgram.sig (v.take i.val)).2
  have area (i : Fin v.length) : A i.succ=A i.castSucc+u i.castSucc :=
    congrArg Prod.snd (RecamanProgram.step_values v i)
  constructor
  · intro i
    have rise := congrArg Prod.fst (RecamanProgram.step_values v i)
    change u i.succ = u i.castSucc+1 ∨ u i.succ = u i.castSucc-1
    change u i.succ = u i.castSucc + (if v[i.val] then (1:ℤ) else -1) at rise
    cases h : v[i.val] <;> simp [h] at rise <;> omega
  · intro i
    obtain ⟨l,r,eq,hit⟩ := hp ⟨i.val,by omega⟩
    let chunk := r++w.take i.val
    have hit' : RecamanProgram.sig chunk=(1,-1) := hit
    have plen : p.length=l.length+r.length := by simp [eq]
    have clen : chunk.length=r.length+i.val := by simp [chunk,List.length_take,Nat.min_eq_left i.isLt.le]
    have cn : 0< chunk.length := by
      by_contra! hz
      have empty : chunk=[] := List.length_eq_zero_iff.mp (by omega)
      rw [empty] at hit'
      norm_num [RecamanProgram.sig,recaman_word_displacement_area] at hit'
    let s : Fin (v.length+1) := ⟨l.length,by dsimp [v]; rw [List.length_append]; omega⟩
    let t : Fin v.length := ⟨p.length+i.val,by dsimp [v]; rw [List.length_append]; omega⟩
    refine ⟨s,show l.length≤ p.length by omega,?_⟩
    change finite_walk_witness u s t
    apply (recaman_witness_of_cumulative_areas u A area s t).mpr
    have atS : v.take s.val=l := by
      change (p++w).take l.length=l
      rw [eq,List.append_assoc,List.take_left]
    have atT : v.take t.val=l++chunk := by
      change (p++w).take (p.length+i.val)=l++(r++w.take i.val)
      rw [List.take_append, List.take_of_length_le (by omega : p.length≤ p.length+i.val)]
      simp only [Nat.add_sub_cancel_left,eq,List.append_assoc]
    have lengths : (chunk.length:ℤ)=(t.val:ℤ)-(s.val:ℤ) := by
      change (chunk.length:ℤ)=((p.length+i.val : ℕ):ℤ)-(l.length:ℤ)
      rw [clen,plen]
      push_cast; ring
    have endval : RecamanProgram.sig (v.take t.val) =
        ((RecamanProgram.sig l).1+1, (RecamanProgram.sig l).2-1+
           (chunk.length:ℤ)*(RecamanProgram.sig l).1) := by
      rw [atT,RecamanProgram.append,hit']
      rfl
    refine ⟨show l.length< p.length+i.val by omega,?_,?_⟩
    · change (RecamanProgram.sig (v.take t.val)).1=(RecamanProgram.sig (v.take s.val)).1+1
      rw [endval,atS]
    · change (RecamanProgram.sig (v.take t.val)).2-(RecamanProgram.sig (v.take s.val)).2-
          ((t.val:ℤ)-(s.val:ℤ))*(RecamanProgram.sig (v.take s.val)).1 = -1
      rw [endval,atS,← lengths]
      ring
