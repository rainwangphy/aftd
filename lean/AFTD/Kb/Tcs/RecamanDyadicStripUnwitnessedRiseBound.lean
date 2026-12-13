import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanWitnessLayerTripledVariation
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalk

/-!
# recaman_dyadic_strip_unwitnessed_rise_bound

Topic: combinatorics   Node: 07e8da9ee8d3

Provenance: original. Related work: OP-2872; arXiv:2612.03291v1 §7. Unrestricted-lag walks in a bounded height strip.

In every unit-step walk of length N confined to an integer strip of width H, the number E of unwitnessed rises satisfies N+3(E+1)≤3·2^(H+1)(E+1).
-/

namespace RecamanBinaryStrip
open Classical

def ups {N : Nat} (u : Fin (N+1) → Int) (r : Int) : Finset (Fin N) :=
  Finset.univ.filter (fun t => u t.castSucc=r ∧ u t.succ=u t.castSucc+1)
def downs {N : Nat} (u : Fin (N+1) → Int) (r : Int) : Finset (Fin N) :=
  Finset.univ.filter (fun t => u t.castSucc=r ∧ u t.succ=u t.castSucc-1)
def below {N : Nat} (u : Fin (N+1) → Int) (r : Int) : Finset (Fin N) :=
  Finset.univ.filter (fun t => u t.castSucc<r)
def variation {N : Nat} (u : Fin (N+1) → Int) (r : Int) : Nat :=
  ∑ t : Fin N, (r-u t.castSucc).toNat
noncomputable def unpaid {N : Nat} (u : Fin (N+1) → Int) : Finset (Fin N) :=
  (Finset.univ.filter (fun t => u t.succ=u t.castSucc+1)) \ finite_walk_witnessed_up_steps u

theorem flow {N : Nat} (u : Fin (N+1) → Int) (walk : finite_walk N u) (r : Int) :
    (downs u r).card ≤ (ups u (r-1)).card+1 := by
  let I (i : Fin (N+1)) : Int := if r≤u i then 1 else 0
  have indiv (t : Fin N) : I t.succ-I t.castSucc=
      (if t∈ups u (r-1) then (1:Int) else 0)-(if t∈downs u r then 1 else 0) := by
    have ht:=walk t
    simp only [I,ups,downs,Finset.mem_filter,Finset.mem_univ,true_and]
    split_ifs <;> omega
  have sum:=(Fin.sum_univ_succ I).symm.trans (Fin.sum_univ_castSucc I)
  have e:=Finset.sum_congr (s₁:=(Finset.univ : Finset (Fin N))) rfl (fun t _ => indiv t)
  simp [Finset.sum_sub_distrib,Finset.sum_boole] at e
  have l : 0≤ I (Fin.last N) := by dsimp [I];split <;> omega
  have b : I 0≤1 := by dsimp [I];split <;> omega
  omega

theorem charge {N : Nat} (u : Fin (N+1) → Int) (walk : finite_walk N u) (r : Int) :
    3*(ups u r).card ≤ 3*(unpaid u).card+variation u (r-1)+2*(downs u r).card+2 := by
  let W:=(finite_walk_witnessed_up_steps u).filter (fun t => u t.castSucc=r)
  have cov : ups u r ⊆ unpaid u ∪ W := by
    intro t ht
    obtain ⟨lev,up⟩:=(Finset.mem_filter.mp ht).2
    by_cases h : t∈finite_walk_witnessed_up_steps u
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,lev⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,up⟩,h⟩)
  have card:=(Finset.card_le_card cov).trans (Finset.card_union_le _ _)
  have a : 3*W.card ≤ variation u (r-1)+2*((downs u r).card+1) := by
    simpa only [W,variation,downs,sub_add_cancel] using recaman_witness_layer_tripled_variation u (r-1) walk
  omega

theorem level {N : Nat} (u : Fin (N+1) → Int) (walk : finite_walk N u) (r : Int) :
    (below u (r+1)).card ≤ (below u r).card+(ups u r).card+(downs u r).card := by
  have sub : below u (r+1) ⊆ (below u r ∪ ups u r) ∪ downs u r := by
    intro t mem
    have l:=(Finset.mem_filter.mp mem).2
    by_cases lo : u t.castSucc<r
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo⟩))
    · have eq : u t.castSucc=r := by omega
      rcases walk t with up|dn
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq,up⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq,dn⟩)
  have a:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have b:=Finset.card_union_le (below u r) (ups u r)
  omega

theorem variation_next {N : Nat} (u : Fin (N+1) → Int) (r : Int) :
    variation u r=variation u (r-1)+(below u r).card := by
  have eq (t : Fin N) : (r-u t.castSucc).toNat=(r-1-u t.castSucc).toNat+
      (if t∈below u r then 1 else 0) := by
    simp only [below,Finset.mem_filter,Finset.mem_univ,true_and];split <;> omega
  unfold variation
  simp_rw [eq,Finset.sum_add_distrib]
  simp

theorem bound {N : Nat} (u : Fin (N+1) → Int) (walk : finite_walk N u) (b : Int) (H : Nat)
    (lo : ∀ t, b≤u t) (hi : ∀ t, u t≤b+H) :
    N+3*((unpaid u).card+1) ≤ 3*2^(H+1)*((unpaid u).card+1) := by
  let B:=(unpaid u).card+1
  have stages (k : Nat) :
      (ups u (b+k-1)).card+1≤2^k*B ∧
      (below u (b+k)).card+3*B≤3*(2^k*B) ∧ variation u (b+k-1)+3*B≤3*(2^k*B) := by
    induction k with
    | zero =>
      have up : ups u (b-1)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t mem;have eq:=(Finset.mem_filter.mp mem).2.1;have :=lo t.castSucc;omega
      have lb : below u b=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t mem;have h:=(Finset.mem_filter.mp mem).2;have :=lo t.castSucc;omega
      have v : variation u (b-1)=0 := by
        apply Finset.sum_eq_zero
        intro t _;have :=lo t.castSucc;omega
      simp [up,lb,v,B]
    | succ k ih =>
      let r:=b+(k:Int)
      let Z:=2^k*B
      obtain ⟨a,l,v⟩:=ih
      change (ups u (r-1)).card+1≤Z at a
      change (below u r).card+3*B≤3*Z at l
      change variation u (r-1)+3*B≤3*Z at v
      have dn:=flow u walk r
      have pay:=charge u walk r
      have inc:=level u walk r
      have nex:=variation_next u r
      have bp : (unpaid u).card+1=B := rfl
      have zpos : 0<Z := by dsimp [Z,B];positivity
      simp only [Nat.cast_succ,show b+((k:Int)+1)=r+1 by dsimp [r];ring,add_sub_cancel_right,pow_succ,
        show 2^k*2*B=2*Z by dsimp [Z];ring]
      omega
  have top : below u (b+(H+1:Nat))=Finset.univ := by
    ext t
    simp only [below,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    have :=hi t.castSucc;push_cast;omega
  have z:=(stages (H+1)).2.1
  rw [top,Finset.card_univ,Fintype.card_fin] at z
  simpa only [Nat.mul_assoc] using z
end RecamanBinaryStrip

theorem recaman_dyadic_strip_unwitnessed_rise_bound {N : Nat} (u : Fin (N+1) → Int) (walk : finite_walk N u) (b : Int) (H : Nat)
    (lo : ∀ i, b≤u i) (hi : ∀ i, u i≤b+H) :
    let E:=(((Finset.univ : Finset (Fin N)).filter (fun t => u t.succ=u t.castSucc+1)) \ finite_walk_witnessed_up_steps u).card
    N+3*(E+1) ≤ 3*2^(H+1)*(E+1) := by
  exact RecamanBinaryStrip.bound u walk b H lo hi
