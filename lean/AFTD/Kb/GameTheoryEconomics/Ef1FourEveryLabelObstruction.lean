import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLinkIncompatible
import AFTD.Kb.GameTheoryEconomics.Ef1FourPathObstruction

/-!
# ef1_four_every_label_obstruction

Topic: fair_division   Node: 92fbe2c3889a

Provenance: helper lemma. Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. Local test with fixed bases and marker deletions in the AFTD campaign on ef1_arbitrary_valuations_four_agents. Experiments 86893, 86896.

There are three strict rankings of the 32 states of four private bases with subsets of three movable items. On the path cube with destinations 01,12,23 exactly one of the 48 vertex-edge-square flags has labels 0,1,2 in some order, using the repeated favorite or the missing slot for three distinct favorites. Across all 64 placements, with EF1 using at most one moving item per comparison, a slot can be spare precisely if it is slot 3 or receives all three markers. Every label can thus be spare and some seating has a covered occupied slot, yet no seating has two distinct covered occupied slots. Coverage allows a separate witness per slot, sharing a shortening with a spare at that base in any placement.
-/

namespace EfSpareCube
open EfLink
abbrev S := Fin 4
abbrev Move := S × S × S

def pos (p : Move) : Pos := (p.1,p.2.1,p.2.2,4)

/-- The fourth coordinate stays absent. Each row ranks the 32 states
of one fixed base with an arbitrary subset of the three markers. -/
def data3 : Table :=
  (0x39c2c55c828d00000000000025051849d7de00000000000045b4da0c458700000000000008101518f64c,
   0x2852022441cc00000000000019259d51978b0000000000000515584dc68300000000000000d39b3d07d7,
   0x40b3096051910000000000003d939d6de7ca00000000000011351a5d259c0000000000000c21d504020d)

def strict (r : ℕ) : Bool :=
  let states := slots.flatMap fun s => (List.range 8).map (fun m => 16*s+m)
  decide (states.map (rank r)).Nodup

def label (v : Table) (a b c : ℕ) : ℕ :=
  let (x,y,z) := votes v (a,b,c,4)
  if x == y || x == z then x else if y == z then y else 6 - (x+y+z)

def count (v : Table) : ℕ :=
  let L := label v
  let H := EfPath.hit
  ([0,1].map fun a => ([1,2].map fun b => ([2,3].map fun c =>
    let f := L a b c
    H f (L 4 b c) (L 4 4 c) + H f (L 4 b c) (L 4 b 4) +
    H f (L a 4 c) (L 4 4 c) + H f (L a 4 c) (L a 4 4) +
    H f (L a b 4) (L 4 b 4) + H f (L a b 4) (L a 4 4)).sum).sum).sum

/-- Try the six assignments to the three slots other than t, using
the one-deletion acceptance masks of EfLink. -/
def spare (v : Table) (p : Move) (t : S) : Bool :=
  let x := support v.1 (pos p)
  let y := support v.2.1 (pos p)
  let z := support v.2.2 (pos p)
  let bit := fun (i : ℕ) => 1 <<< ((t.val+i)%4)
  let a := bit 1
  let b := bit 2
  let c := bit 3
  let ok := fun i j k => x &&& i != 0 && y &&& j != 0 && z &&& k != 0
  ok a b c || ok a c b || ok b a c || ok b c a || ok c a b || ok c b a

/-- Shortenings preserve the private base. For each marker mask,
also list its intersection with each two-marker set. -/
def share (x y : ℕ) : Bool :=
  let cuts := fun u => [u,u &&& 6,u &&& 5,u &&& 3]
  (cuts x).any fun a => (cuts y).contains a

def covered (v : Table) (p : Move) (i : S) : Prop :=
  ∃ q : Move, spare v q i = true ∧ share (mask (pos p) i) (mask (pos q) i) = true

def law (v : Table) : Prop :=
  ∀ a b c t : S, spare v (a,b,c) t = true ↔ t = 3 ∨ (a = t ∧ b = t ∧ c = t)

def two (v : Table) : Prop :=
  ∃ (p : Move) (t i j : S), spare v p t = true ∧
    i ≠ t ∧ j ≠ t ∧ i ≠ j ∧ covered v p i ∧ covered v p j

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

lemma law3 : law data3 := by
  intro a
  fin_cases a <;> decide +kernel

lemma noPair (v : Table) (h : law v) : ¬ two v := by
  let may := fun (p : Move) (i : S) => i = 3 ∨ share (mask (pos p) i) 7 = true
  have incl (p : Move) (i : S) (hc : covered v p i) : may p i := by
    obtain ⟨⟨a,b,c⟩,hs,hc⟩ := hc
    rcases (h a b c i).mp hs with e|⟨rfl,rfl,rfl⟩
    · exact Or.inl e
    · right
      simpa [pos, mask, show 4 ≠ (c : ℕ) by omega] using hc
  have bound : ∀ a b c t i j : S, (t = 3 ∨ (a = t ∧ b = t ∧ c = t)) →
      i ≠ t → j ≠ t → i ≠ j → may (a,b,c) i → ¬ may (a,b,c) j := by
    unfold may
    decide +kernel
  rintro ⟨⟨a,b,c⟩,t,i,j,hs,it,jt,ij,hi,hj⟩
  exact bound a b c t i j ((h a b c t).mp hs) it jt ij (incl _ _ hi) (incl _ _ hj)

end EfSpareCube

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open EfSpareCube in
theorem ef1_four_every_label_obstruction :
    ∃ v : EfLink.Table,
      strict v.1 = true ∧ strict v.2.1 = true ∧ strict v.2.2 = true ∧
      count v = 1 ∧ law v ∧
      (∀ s : S, ∃ p : Move, spare v p s = true) ∧
      (∃ (p : Move) (t i : S), spare v p t = true ∧ i ≠ t ∧ covered v p i) ∧ ¬ two v := by
  refine ⟨data3, ?_, ?_, ?_, ?_, law3, ?_, ?_, noPair _ law3⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun s => ⟨(s,s,s), (law3 s s s s).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩
  · exact ⟨(0,0,0),3,0,(law3 0 0 0 3).mpr (.inl rfl),by decide,
      (0,0,0),(law3 0 0 0 0).mpr (.inr ⟨rfl,rfl,rfl⟩),by decide⟩
