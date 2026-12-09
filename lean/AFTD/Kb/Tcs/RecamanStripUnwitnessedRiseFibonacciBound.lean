import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanWitnessLayerNegativeVariation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_strip_unwitnessed_rise_fibonacci_bound

Topic: combinatorics   Node: 594171580881

Provenance: original. Related work: OP-2872; arXiv:2612.03291v1 §§7.1–7.2. AFTD levelwise negative-variation bound and the finite strip question.

For every finite sign walk contained in a height interval of width H, let E count its rises having no witness. Then the number of vertices N+1 is at most Fibonacci(2H+2) times E+1, where Fibonacci(0)=0 and Fibonacci(1)=1.
-/

namespace RecamanStripCutoff
open Classical

noncomputable def rises {N : Nat} (u : Fin (N+1) → Int) : Finset (Fin N) :=
  Finset.univ.filter (fun t => u t.succ=u t.castSucc+1)
noncomputable def unpaid {N : Nat} (u : Fin (N+1) → Int) : Finset (Fin N) :=
  rises u \ finite_walk_witnessed_up_steps u
noncomputable def low {N : Nat} (u : Fin (N+1) → Int) (r : Int) : Finset (Fin (N+1)) :=
  Finset.univ.filter (fun s => u s ≤ r)

def variation {N : Nat} (u : Fin (N+1) → Int) (r : Int) : Nat :=
  ∑ t : Fin N, (r-u t.castSucc).toNat

theorem layer {N : Nat} (u : Fin (N+1) → Int) (hu : finite_walk N u) (r : Int) :
    (low u (r+1)).card ≤ (unpaid u).card+1+2*(low u r).card+variation u r := by
  classical
  let A:=low u r
  let G:=(finite_walk_witnessed_up_steps u).filter (fun t => u t.castSucc=r+1)
  let D:=Finset.univ.filter (fun t : Fin N => u t.castSucc=r+1 ∧ u t.succ=u t.castSucc-1)
  have bg : G.card ≤ variation u r := recaman_witness_layer_negative_variation u r
  have bd : D.card ≤ A.card := Finset.card_le_card_of_injOn Fin.succ (by
    intro t ht
    obtain ⟨h,d⟩:=(Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩) (fun _ _ _ _ e => Fin.succ_inj.mp e)
  let O:=G∪unpaid u∪D
  have cover : low u (r+1) ⊆ insert (Fin.last N) (A∪O.image Fin.castSucc) := by
    intro z hz
    refine Fin.lastCases (motive:=fun z => z∈low u (r+1) → z∈insert (Fin.last N) (A∪O.image Fin.castSucc))
      (fun _ => Finset.mem_insert_self _ _) (fun t ht => ?_) z hz
    apply Finset.mem_insert_of_mem
    by_cases le : u t.castSucc ≤ r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩)
    · have l : u t.castSucc=r+1 := by have bound:=(Finset.mem_filter.mp ht).2;omega
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨t,?_,rfl⟩
      rcases hu t with up|dn
      · apply Finset.mem_union_left
        by_cases hit : t∈finite_walk_witnessed_up_steps u
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hit,l⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,up⟩,hit⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,dn⟩)
  have first:= (Finset.card_le_card cover).trans (Finset.card_insert_le _ _)
  have second:=Finset.card_union_le A (O.image Fin.castSucc)
  have third : (O.image Fin.castSucc).card ≤ O.card := Finset.card_image_le
  have fourth : O.card ≤ (G∪unpaid u).card+D.card := Finset.card_union_le _ _
  have fifth := Finset.card_union_le G (unpaid u)
  change _ ≤ (unpaid u).card+1+2*A.card+variation u r
  omega

theorem variation_step {N : Nat} (u : Fin (N+1) → Int) (r : Int) :
    variation u (r+1) ≤ variation u r+(low u r).card := by
  classical
  let S := Finset.univ.filter (fun t : Fin N => u t.castSucc ≤ r)
  have inc (t : Fin N) : (r+1-u t.castSucc).toNat =
      (r-u t.castSucc).toNat + (if t∈S then 1 else 0) := by
    by_cases p : u t.castSucc ≤ r <;> simp [S,p] <;> omega
  have sum : variation u (r+1)=variation u r+S.card := by
    unfold variation
    simp_rw [inc,Finset.sum_add_distrib]
    simp
  have sub : S.card ≤ (low u r).card := Finset.card_le_card_of_injOn Fin.castSucc (by
    intro t mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp mem).2⟩)
    (fun _ _ _ _ e => Fin.castSucc_inj.mp e)
  omega

theorem net {N : Nat} (u : Fin (N+1) → Int) (hu : finite_walk N u) :
    ((rises u).card:Int)-((finite_walk_down_steps u).card:Int)=u (Fin.last N)-u 0 := by
  classical
  have sums := (Fin.sum_univ_succ u).symm.trans (Fin.sum_univ_castSucc u)
  have diff (t : Fin N) : u t.succ-u t.castSucc =
      (if t∈rises u then (1:Int) else 0)-(if t∈finite_walk_down_steps u then 1 else 0) := by
    rcases hu t with h|h <;> simp [rises,finite_walk_down_steps,h] <;> omega
  have tel : (∑ t : Fin N, (u t.succ-u t.castSucc))=u (Fin.last N)-u 0 := by
    rw [Finset.sum_sub_distrib];linarith
  simp_rw [diff] at tel
  simpa [Finset.sum_sub_distrib,Finset.sum_boole] using tel



theorem fib_length {N : Nat} (u : Fin (N+1) → Int) (hu : finite_walk N u)
    (b : Int) (H : Nat) (lo : ∀ i, b ≤ u i) (hi : ∀ i, u i ≤ b+H) :
    N+1 ≤ Nat.fib (2*(H+1))*((unpaid u).card+1) := by
  classical
  let B := (unpaid u).card+1
  have stages (k : Nat) :
      (low u (b-1+k)).card ≤ Nat.fib (2*k)*B ∧
      (low u (b-1+k)).card+variation u (b-1+k)+B ≤ Nat.fib (2*k+1)*B := by
    induction k with
    | zero =>
      have empty : low u (b-1)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i mem
        have a:=(Finset.mem_filter.mp mem).2
        have l:=lo i
        omega
      have no : variation u (b-1)=0 := by
        apply Finset.sum_eq_zero
        intro t _
        have l:=lo t.castSucc
        omega
      simp [empty,no]
    | succ k ih =>
      let r := b-1+(k:Int)
      obtain ⟨f,z⟩ := ih
      change (low u r).card ≤ Nat.fib (2*k)*B at f
      change (low u r).card+variation u r+B ≤ Nat.fib (2*k+1)*B at z
      have fw:=layer u hu r
      have vw:=variation_step u r
      have bd : (unpaid u).card+1=B := rfl
      have p : Nat.fib (2*(k+1))=Nat.fib (2*k)+Nat.fib (2*k+1) := by
        rw [show 2*(k+1)=2*k+2 by omega,Nat.fib_add_two]
      have q : Nat.fib (2*(k+1)+1)=Nat.fib (2*k+1)+Nat.fib (2*(k+1)) := by
        simpa only [show 2*(k+1)+1=(2*k+1)+2 by omega,show 2*(k+1)=2*k+1+1 by omega] using (Nat.fib_add_two (n:=2*k+1))
      rw [Nat.cast_succ,show b-1+((k:Int)+1)=r+1 by dsimp [r];ring,q,p]
      simp only [Nat.add_mul]
      constructor <;> omega
  have all : low u (b-1+(H+1:Nat))=Finset.univ := by
    ext i
    simp only [low,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    have a:=hi i
    push_cast;omega
  simpa only [all,Finset.card_univ,Fintype.card_fin] using (stages (H+1)).1
end RecamanStripCutoff

theorem recaman_strip_unwitnessed_rise_fibonacci_bound {N : Nat} (u : Fin (N+1) → Int)
    (hu : finite_walk N u) (b : Int) (H : Nat) (lo : ∀ i, b ≤ u i) (hi : ∀ i, u i ≤ b+H) :
    let E := (((Finset.univ : Finset (Fin N)).filter (fun t => u t.succ=u t.castSucc+1)) \ finite_walk_witnessed_up_steps u).card
    N+1 ≤ Nat.fib (2*(H+1))*(E+1) := by
  exact RecamanStripCutoff.fib_length u hu b H lo hi
