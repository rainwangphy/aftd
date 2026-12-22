import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTwentyTwoHamiltonTable
import AFTD.Kb.Tcs.QuarticTurnMaskEnumeration
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.Tcs.F

/-!
# quartic_twenty_two_turn_slice

Topic: graphs   Node: 0b1c31f01e85

Provenance: original. Related work: OP-3798. IN-2306. Strengthens the obstruction in quartic_seventeen_separated_slice by allowing every choice of the local turn and either value of two arbitrary edge bits. Experiments 72903, 72914, 72916–72919, 72921, 72928 and 72936. This tests the proposed counting method and leaves pair flexibility open.

There is a connected simple 4-regular graph on 22 vertices with 610 unordered Hamilton decompositions and with the number of unordered partitions into two spanning trees after deleting vertex zero congruent to two modulo four. For some pin q and distinct edges e,f, exactly 238 Hamilton decompositions separate e and f when represented by the cycle avoiding q. For every ordered triple of distinct edges p,s,t at vertex zero, any two edges i,j (possibly equal) and any two bit values c,d, an even number of these separating decompositions have the cycle avoiding p also avoiding s, containing t and having bits c,d at i,j.
-/

set_option maxHeartbeats 9600000
set_option maxRecDepth 8000
namespace QTurn22


def turn (a b k : Fin 4) (x : Nat) : Bool :=
  (!x.testBit a.val) && (!x.testBit b.val) && x.testBit k.val && (x.testBit 16 != x.testBit 20)
def spar (i : Nat) (c d : Bool) : List Nat → Nat
  | [] => 0
  | x::xs => (if x.testBit i == c then (if d then x else invM x) else 0) ^^^ spar i c d xs

def rowScan (a b k : Fin 4) (c d : Bool) :=
  (List.range 44).all (fun i => spar i c d (words22.filter (turn a b k)) == 0)

theorem scan : ∀ a b k : Fin 4, a ≠ b → a ≠ k → b ≠ k →
    ∀ c d : Bool, rowScan a b k c d = true := by decide +kernel

end QTurn22

set_option maxHeartbeats 9600000
set_option maxRecDepth 8000
namespace QTurn22
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

def entry (i : Idx) (x : Nat) : F := if x.testBit i.val then 1 else 0

lemma entry_pick (i : Idx) (x : Nat) : enc (pick x) (key i)=entry i x := by
  simp [enc,pick_mem,entry]

def bitF (c : Bool) : F := if c then 1 else 0
lemma bitF_surj (z : F) : ∃ c : Bool, bitF c=z :=
  (show ∀ t : F, ∃ c : Bool, bitF c=t by decide) z

lemma spar_spec (i j : Idx) (c d : Bool) (xs : List Nat) :
    entry j (spar i.val c d xs) =
    (xs.map (fun x => if entry i x=bitF c ∧ entry j x=bitF d then 1 else (0:F))).sum := by
  induction xs with
  | nil => simp [spar,entry]
  | cons x xs ih =>
    rw [spar,List.map_cons,List.sum_cons,←ih]
    let w := spar i.val c d xs
    change entry j ((if x.testBit i.val == c then (if d then x else invM x) else 0) ^^^ w) =
      _ + entry j w
    have inv : (invM x).testBit j.val = !(x.testBit j.val) := by
      rw [invM,full,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
      simp [j.isLt]
    unfold entry bitF
    rw [Nat.testBit_xor]
    cases c <;> cases d <;> cases h : x.testBit i.val <;> cases g : x.testBit j.val <;>
      cases z : w.testBit j.val <;> simp [g,inv] <;> decide

def lift4 (a : Fin 4) : Idx := ⟨a.val,by omega⟩
lemma lift4_star (p : net.edgeSet) (hp : p∈star net 0) :
    ∃ a : Fin 4, key (lift4 a)=p := by
  obtain ⟨i,rfl⟩ := key.surjective p
  rw [mem_star,←flag] at hp
  have h : ∀ j : Idx, (row 0).1.testBit j.val=true → j.val<4 := by decide +kernel
  exact ⟨⟨i.val,h _ hp⟩,rfl⟩

lemma turn_spec (a b k : Fin 4) (x : Nat) :
    (entry (lift4 a) x=0 ∧ entry (lift4 b) x=0 ∧ entry (lift4 k) x=1 ∧
      entry 16 x + entry 20 x=1) ↔ turn a b k x=true := by
  have sep : entry 16 x + entry 20 x=1 ↔ (x.testBit 16 != x.testBit 20)=true := by
    change (if x.testBit 16 then (1:F) else 0) + (if x.testBit 20 then 1 else 0) = 1 ↔ _
    cases x.testBit 16 <;> cases x.testBit 20 <;> decide
  rw [sep]
  simp [entry,lift4,turn,and_assoc]
  by_cases A : x.testBit a.val = true <;> by_cases B : x.testBit b.val = true <;>
    by_cases K : x.testBit k.val = true <;> simp [A,B,K]

lemma map_filter_ite (g : Nat → Bool) (u : Nat → F) (xs : List Nat) :
    (xs.map (fun x => if g x then u x else 0)).sum = ((xs.filter g).map u).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : g x <;> simp [h,ih]

def selectWord (p s t i j : net.edgeSet) (c d : F) (y : net.edgeSet → F) : F :=
  if (y p=0 ∧ y s=0 ∧ y t=1 ∧ y (key 16)+y (key 20)=1) then
    (if y i=c ∧ y j=d then 1 else 0) else 0

lemma all_zero (p s t i j : net.edgeSet) (c d : F)
    (hp : p∈star net 0) (hs : s∈star net 0) (ht : t∈star net 0)
    (ps : p≠s) (pt : p≠t) (st : s≠t) :
    (∑ X∈parts net tour,selectWord p s t i j c d (enc X)) = 0 := by
  obtain ⟨a,rfl⟩ := lift4_star _ hp
  obtain ⟨b,rfl⟩ := lift4_star _ hs
  obtain ⟨k,rfl⟩ := lift4_star _ ht
  obtain ⟨u,rfl⟩ := key.surjective i
  obtain ⟨v,rfl⟩ := key.surjective j
  obtain ⟨c,rfl⟩ := bitF_surj c
  obtain ⟨d,rfl⟩ := bitF_surj d
  have h := scan a b k (fun e => ps (e ▸ rfl)) (fun e => pt (e ▸ rfl))
    (fun e => st (e ▸ rfl)) c d
  have z := List.all_eq_true.mp h u.val (List.mem_range.mpr u.isLt)
  rw [beq_iff_eq] at z
  rw [quartic_twenty_two_hamilton_table]
  simp only [selectWord,entry_pick,turn_spec]
  rw [map_filter_ite,←spar_spec,z]
  simp [entry]

lemma pin_zero (p s t i j : net.edgeSet) (c d : F)
    (hp : p∈star net 0) (hs : s∈star net 0) (ht : t∈star net 0)
    (ps : p≠s) (pt : p≠t) (st : s≠t) :
    (∑ x : pinned net p, if x.val s=0 ∧ x.val t=1 ∧
      (x.val (key 16)+x.val (key 20)=1 ∧ x.val i=c ∧ x.val j=d) ∧ dec x.val∈parts net tour
      then 1 else (0:ℕ)) % 2 = 0 := by
  let u := fun X : Finset net.edgeSet => selectWord p s t i j c d (enc X)
  let f := fun X : Finset net.edgeSet => if X∈parts net tour then u X else 0
  have hs' : ((family net).filter (fun X => p∉X)).filter (fun X => X∈parts net tour)=
      (parts net tour).filter (fun X => p∉X) := by
    ext X
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨tour_mem net _ h.1,h.2⟩,h.1⟩⟩
  have h := pin_sum net p f
  unfold f at h
  conv_rhs at h => rw [←sum_filter,hs',sum_filter]
  have z : (∑ x : pinned net p,f (dec x.val)) = 0 := by
    refine h.trans (Eq.trans ?_ (all_zero p s t i j c d hp hs ht ps pt st))
    apply sum_congr rfl
    intro X _
    by_cases m : p∈X
    · simp [m,selectWord,enc_zero]
    · simp [m,u]
  apply Nat.mod_eq_zero_of_dvd
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  rw [Nat.cast_sum]
  refine Eq.trans ?_ z
  apply sum_congr rfl
  intro x _
  simp only [f,u,selectWord,enc_dec,pin_bit,true_and]
  split_ifs <;> simp_all only [Nat.cast_zero,Nat.cast_one] <;> tauto
end
end QTurn22

set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace QTurn22
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

lemma sep_spec (x : Nat) : entry 16 x + entry 20 x = 1 ↔ (x.testBit 16 != x.testBit 20)=true := by
  change (if x.testBit 16 then (1:F) else 0) + (if x.testBit 20 then 1 else 0) = 1 ↔ _
  cases x.testBit 16 <;> cases x.testBit 20 <;> decide

lemma countSep :
    (∑ x : pinned net pin, if dec x.val∈parts net tour ∧ x.val (key 16)+x.val (key 20) = 1
      then 1 else (0:Nat)) = 238 := by
  let w (X : Finset net.edgeSet) := if enc X (key 16)+enc X (key 20)=1 then 1 else (0:Nat)
  let f (X : Finset net.edgeSet) := if X∈parts net tour then w X else 0
  have hs : ((family net).filter (fun X => pin∉X)).filter (fun X => X∈parts net tour)=cuts := by
    ext X
    simp only [cuts,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨tour_mem net _ h.1,h.2⟩,h.1⟩⟩
  have h := pin_sum net pin f
  unfold f at h
  conv_rhs at h => rw [←sum_filter,hs,reindex_sum]
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro x _
    simp only [w,enc_dec]
    split_ifs <;> grind
  · simp only [w,entry_pick,sep_spec]
    rw [List.sum_toFinset _ noDup22]
    decide +kernel
end
end QTurn22

open Q3798Graph Q3798Fourier in
open scoped Classical in
theorem quartic_twenty_two_turn_slice :
    ∃ (G : SimpleGraph (Fin 22)) (_d : DecidableRel G.Adj), G.Connected ∧ G.IsRegularOfDegree 4 ∧
      Nat.card (unord (drop G 0) SimpleGraph.IsTree)%4=2 ∧ Nat.card (unord G tour)=610 ∧
      ∃ q e f : G.edgeSet, e≠f ∧
        (∑ x : pinned G q, if dec x.val∈parts G tour ∧ x.val e+x.val f=1 then 1 else (0:ℕ)) = 238 ∧
        ∀ (p s t i j : G.edgeSet) (c d : F),
          p∈star G 0 → s∈star G 0 → t∈star G 0 → p≠s → p≠t → s≠t →
          (∑ x : pinned G p, if x.val s=0 ∧ x.val t=1 ∧
            (x.val e+x.val f=1 ∧ x.val i=c ∧ x.val j=d) ∧ dec x.val∈parts G tour
            then 1 else (0:ℕ)) % 2 = 0 := by
  open QTurn22 in
    exact ⟨net,netDec,netConn,netReg,countTree,countTour,pin,key 16,key 20,
      key.injective.ne (by decide),countSep,pin_zero⟩
