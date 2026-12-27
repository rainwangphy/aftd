import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourForcedFace
import AFTD.Kb.GameTheoryEconomics.Ef1FourOddVoteObstruction

/-!
# ef1_four_private_pair_escape

Topic: fair_division   Node: 22a851412ff5

Provenance: helper lemma. Escape step for ef1_four_vacancy_second_round, OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . The two fixed-pair obstructions are ef1_four_forced_face and ef1_four_odd_vote_obstruction. AFTD experiment 84764.

For either of the two fixed private-pair examples, suppose the three known real valuations preserve every weak score comparison on bags with tags from exactly one pair. One or two tags from that pair give the same code. Items 0 through 7 form consecutive pairs, items 8 through 10 give the three mover bits and, for the 15-item instance only, the last four items set a marker-presence bit. Use the first three rows of the forced-face table on 11 items and of the odd-vote table on 15 items. Values of mixed and untagged bags are arbitrary. Once the pairs are movable, an available assignment exists in which each assigned bag shares a shortening with a possible spare. The three witnessing assignments may differ.
-/

namespace EfTagEscape
open EfVacant Finset

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {m : ℕ}

abbrev Board (m : ℕ) := Fin 4 → Bag m

/-- The first eight bits form four pairs. The next three are movers.
Any higher bit records a marker. -/
def bag (m x : ℕ) : Bag m := univ.filter fun i => x.testBit i.val

def number (X : Bag m) : ℕ := ∑ i ∈ X, 2^i.val

/-- A pure bag contains one or two tags, all from one pair. Its score
is known only in that case. -/
def score (upper : Bool) (i : Fin 3) (X : Bag m) : Option ℕ :=
  let x := number X
  let b := x % 256
  let s : ℕ := if b ≤ 3 then 0 else if b ≤ 12 then 1 else if b ≤ 48 then 2 else 3
  let r := x / 256 % 8
  if b = 0 ∨ b % (4^s) ≠ 0 then none
  else if upper then
    some (EfVoteCounter.score (EfVoteCounter.entry EfVoteCounter.tables i.val)
      (16*s + r + if x < 2048 then 0 else 8))
  else some (EfFace.score (EfFace.entry EfFace.tables i.val) (8*s + r))

def ge (u : Bool) (i : Fin 3) (X Y : Bag m) : Bool :=
  match score u i X, score u i Y with
  | some a, some b => Nat.ble b a
  | _, _ => false

def ExtendsTable (u : Bool) (v : TripleProfile m) : Prop :=
  ∀ i X Y, ge u i X Y = true → v i Y ≤ v i X

def passes (u : Bool) (i : Fin 3) (X Y : Bag m) : Bool :=
  ge u i X Y || decide (∃ g ∈ X ∪ Y, ge u i (X.erase g) (Y.erase g) = true)

def valid (u : Bool) (F : Board m) : Prop :=
  (∀ g : Fin m, ∃ s : Fin 4, g ∈ F s ∧ ∀ t, g ∈ F t → t = s) ∧
  ∀ (i : Fin 3) (j : Fin 4), i.castSucc ≠ j → passes u i (F i.castSucc) (F j) = true

instance (u : Bool) (F : Board m) : Decidable (valid u F) := by
  unfold valid
  infer_instance

lemma available {u : Bool} {v : TripleProfile m} {F : Board m}
    (h : ExtendsTable u v) (ok : valid u F) :
    Available v (F 3) (fun i => F i.castSucc) := by
  have accept (i : Fin 3) (j : Fin 4) : Test (v i) (F i.castSucc) (F j) := by
    by_cases e : i.castSucc = j
    · exact .inl (by rw [e])
    rcases Bool.or_eq_true_iff.mp (ok.2 i j e) with a|a
    · exact .inl (h _ _ _ a)
    obtain ⟨g,hg,good⟩ := of_decide_eq_true a
    exact .inr ⟨g,hg,h _ _ _ good⟩
  exact ⟨⟨F,ok.1,Fin.castSucc,Fin.castSucc_injective _,3,by decide,rfl,fun _ => rfl⟩,
    fun i => accept i 3, fun i j => accept i j.castSucc⟩

/-- Board zero seats the three. Board i+1 supplies the spare
whose shortening meets the bundle assigned to i on board zero. -/
def cert (u : Bool) (F : Fin 4 → Board m) (Y : Fin 3 → Bag m) : Prop :=
  (∀ k, valid u (F k)) ∧
  ∀ i, Short (Y i) (F 0 i.castSucc) ∧ Short (Y i) (F i.succ 3)

instance (u : Bool) (F : Fin 4 → Board m) (Y : Fin 3 → Bag m) :
    Decidable (cert u F Y) := by unfold cert Short; infer_instance

lemma escape {u : Bool} {v : TripleProfile m} {F : Fin 4 → Board m} {Y : Fin 3 → Bag m}
    (h : ExtendsTable u v) (c : cert u F Y) : second v :=
  ⟨_,_,available h (c.1 0),fun i =>
    ⟨_,(c.2 i).1,_,_,available h (c.1 i.succ),(c.2 i).2⟩⟩

def matrix (m : ℕ) (r : Fin 4 → Fin 4 → ℕ) : Fin 4 → Board m :=
  fun i j => bag m (r i j)

def face := matrix 11 ![![2,780,1072,193],![1027,268,624,128],
    ![3,304,1216,524],![515,268,1216,48]]

def vote := matrix 15 ![![12,28864,2097,1794],![3075,960,24624,4108],
    ![3084,48,771,28864],![4876,16576,9248,2067]]

lemma face_ok : cert false face (fun i => bag 11 (![0,524,48] i)) := by decide +kernel
lemma vote_ok : cert true vote (fun i => bag 15 (![12,28864,2065] i)) := by decide +kernel

end EfTagEscape

open EfTagEscape EfVacant in
theorem ef1_four_private_pair_escape :
    (∀ v : TripleProfile 11, ExtendsTable false v → second v) ∧
    (∀ v : TripleProfile 15, ExtendsTable true v → second v) := by
  exact ⟨fun _ h => escape h face_ok, fun _ h => escape h vote_ok⟩
