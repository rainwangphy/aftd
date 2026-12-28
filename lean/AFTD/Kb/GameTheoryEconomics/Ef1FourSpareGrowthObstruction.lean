import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourDisjointSpare
import AFTD.Kb.GameTheoryEconomics.Ef1FourLargerAssignedBundle

/-!
# ef1_four_spare_growth_obstruction

Topic: fair_division   Node: da4f795bdd56

Provenance: original. Related work: Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. AFTD experiments 84557 and 85912 on whether the containment in ef1_four_disjoint_spare can be realized with at most one extra item.

There are three real valuations on subsets of eight items, a two-item set S and an available assignment with spare S. An available assignment is a partition into four labeled slots with three distinct slots occupied by the observers, each passing EF1 against every slot by deleting at most one item in total per comparison. The remaining slot is spare. The full set cannot be spare. Some available assignment has a spare disjoint from S and one occupied bundle containing S. In every available assignment, no occupied bundle equals S or becomes S by deleting a single item.
-/

namespace EfSpareGrowth
open EfVacant Finset
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def core : Bag 8 := {6, 7}
def seats : Fin 3 → Bag 8 := ![{0,1,2}, {3,4,5}, ∅]

/-- Bits 6 and 7 identify the two items of the prescribed bundle. -/
def pairBits (g h : Bool) : ℕ := (if g then 64 else 0) + (if h then 128 else 0)

def pack (a b c d e f g h : Bool) : ℕ :=
  pairBits g h + (if a then 1 else 0) + (if b then 2 else 0) +
    (if c then 4 else 0) + (if d then 8 else 0) + (if e then 16 else 0) +
    (if f then 32 else 0)

def code (X : Bag 8) : ℕ :=
  pack (decide (0 ∈ X)) (decide (1 ∈ X)) (decide (2 ∈ X)) (decide (3 ∈ X))
    (decide (4 ∈ X)) (decide (5 ∈ X)) (decide (6 ∈ X)) (decide (7 ∈ X))

/-- One byte per bundle state from experiment 85912. Either of items
6 and 7 activates the same upper half of the table. -/
def data : Fin 3 → ℕ := ![
  0x969696969696969696969696969696969696969696969696969696969696963f969696969696969696969696969696439696969696969641969696429644403e4c487570574d4f556b5a5c736f6d7d2b516c5d5647716938667f7b3c7e3b31264b49596879786a3a54617627743637212a4652326434281d7c293d1b391a1945,
  0x969696969696969696969696969696969696969696969696969696969696963e96969696969696969696969696969642969696969696963a9696963d96413b404c6f614a537d715c7c64677f7a697b345b5045594678723758796a23702931226b525e75626e652a576d762873392d0155444e257e33272077353826321d1343,
  0x96969696969696969696969696969696969696969696969696969696969696499696969696969696969696969696964b96969696969696449696964a96484c476d72523267304d744f4546567a767d3c5f7e545e626c783950586b3479373d285b68607c577165365c7b7f3a77432e2c596e642d6f424015753f382b33230f4e
]

def rankOf (i : Fin 3) (x : ℕ) : ℕ :=
  (data i >>> (8 * (if x < 64 then x else 64 + x % 64))) % 256

def score (i : Fin 3) (X : Bag 8) := rankOf i (code X)
def profile : TripleProfile 8 := fun i X => (score i X : ℝ)

lemma cast_test (i : Fin 3) (X Y : Bag 8) :
    Test (profile i) X Y ↔ Test (score i) X Y := by
  simp only [Test, profile, Nat.cast_le]

lemma starts : Available profile core seats := by
  have p : core = EfAnchor.rest seats := by decide +kernel
  rw [p]
  apply EfAnchor.complete
  · decide +kernel
  · simp only [cast_test]
    unfold Test
    decide +kernel
  · simp only [cast_test]
    unfold Test
    decide +kernel

lemma proper : ¬ ∃ T, Available profile univ T := by
  rintro ⟨T,h⟩
  have emp : T 0 = ∅ :=
    eq_empty_of_forall_notMem fun g hg => disjoint_left.mp (apart h 0) (mem_univ g) hg
  have ht := (cast_test _ _ _).mp (h.2.1 0)
  rw [emp] at ht
  have impossible : ¬ Test (score 0) ∅ univ := by
    unfold Test
    decide +kernel
  exact impossible ht

/-- Clear bit g. This works whether or not that bit was present. -/
def clearBit (x : ℕ) (g : Fin 8) : ℕ :=
  (x ||| 2^g.val) - 2^g.val

lemma erase_code (X : Bag 8) (g : Fin 8) :
    code (X.erase g) = clearBit (code X) g := by
  have check : ∀ a b c d e f u v : Bool, ∀ t : Fin 8,
      pack (decide (0 ≠ t) && a) (decide (1 ≠ t) && b) (decide (2 ≠ t) && c)
        (decide (3 ≠ t) && d) (decide (4 ≠ t) && e) (decide (5 ≠ t) && f)
        (decide (6 ≠ t) && u) (decide (7 ≠ t) && v) = clearBit (pack a b c d e f u v) t := by
    decide +kernel
  simp only [code, mem_erase, Bool.decide_and]
  exact check _ _ _ _ _ _ _ _ _

def accepts (i : Fin 3) (x y : ℕ) : Bool :=
  decide (rankOf i y ≤ rankOf i x ∨
    ∃ g : Fin 8, rankOf i (clearBit y g) ≤ rankOf i (clearBit x g))

lemma accepts_of_test {i : Fin 3} {X Y : Bag 8} (h : Test (profile i) X Y) :
    accepts i (code X) (code Y) = true := by
  unfold accepts
  apply decide_eq_true
  rcases (cast_test i X Y).mp h with a|⟨g,_,a⟩
  · exact Or.inl a
  unfold score at a
  rw [erase_code,erase_code] at a
  exact Or.inr ⟨g,a⟩

/-- Masks for the pair with at most one additional item. -/
def closeToCore (x : ℕ) : Bool :=
  Nat.ble 192 x && (((x-192) &&& (x-193)) == 0)

lemma close_of_short {X : Bag 8} (h : Short core X) : closeToCore (code X) = true := by
  rcases h with h|⟨g,hg,e⟩
  · rw [← h]
    decide +kernel
  have eq : X = insert g core := by rw [e, insert_erase hg]
  have all : ∀ j : Fin 8, closeToCore (code (insert j core)) = true := by decide +kernel
  rw [eq]
  exact all g

def success (x y z w : ℕ) : Bool :=
  (closeToCore x || closeToCore y || closeToCore z) &&
    accepts 0 x w && accepts 0 x y && accepts 0 x z &&
    accepts 1 y w && accepts 1 y x && accepts 1 y z &&
    accepts 2 z w && accepts 2 z x && accepts 2 z y

/-- Assign the six ordinary items freely among the three owners and the spare. -/
def search : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], x, y, z, w => success x y z w
  | g :: gs, x, y, z, w =>
    ((search gs (x+g) y z w || search gs x (y+g) z w) ||
      search gs x y (z+g) w) || search gs x y z (w+g)

def pairAt (p q j : Fin 4) := pairBits (decide (p = j)) (decide (q = j))

lemma blocked : ∀ i : Fin 3, let k := i.castSucc;
    search [1,2,4,8,16,32] (pairAt k k 0) (pairAt k k 1) (pairAt k k 2) (pairAt k k 3) =
      false := by
  decide +kernel

lemma pushItem {g x y z w : ℕ} {gs : List ℕ} (k : Fin 4)
    (h : search (g :: gs) x y z w = false) :
    search gs (x + if decide (k = 0) then g else 0) (y + if decide (k = 1) then g else 0)
      (z + if decide (k = 2) then g else 0) (w + if decide (k = 3) then g else 0) = false := by
  rw [search] at h
  simp only [Bool.or_eq_false_iff] at h
  fin_cases k
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  exact h.2

def readSlot (p : Fin 8 → Fin 4) (j : Fin 4) : ℕ :=
  pack (decide (p 0 = j)) (decide (p 1 = j)) (decide (p 2 = j)) (decide (p 3 = j))
    (decide (p 4 = j)) (decide (p 5 = j)) (decide (p 6 = j)) (decide (p 7 = j))

lemma forbidden (p : Fin 8 → Fin 4) (i : Fin 3)
    (h6 : p 6 = i.castSucc) (h7 : p 7 = i.castSucc) :
    success (readSlot p 0) (readSlot p 1) (readSlot p 2) (readSlot p 3) = false := by
  have s : search [1,2,4,8,16,32] (pairAt (p 6) (p 7) 0) (pairAt (p 6) (p 7) 1)
      (pairAt (p 6) (p 7) 2) (pairAt (p 6) (p 7) 3) = false := by
    rw [h6,h7]
    exact blocked i
  exact pushItem (p 5) (pushItem (p 4) (pushItem (p 3) (pushItem (p 2) (pushItem (p 1) (pushItem (p 0) s)))))

lemma owner {X : Bag 8} {T : Fin 3 → Bag 8} (h : Available profile X T) (g : Fin 8) :
    ∃ j : Fin 4, (∀ i : Fin 3, j = i.castSucc ↔ g ∈ T i) ∧ (j = 3 ↔ g ∈ X) := by
  obtain ⟨⟨A,part,f,inj,t,ne,rfl,eq⟩,_⟩ := h
  obtain ⟨k,hk,uniq⟩ := part g
  have e (j) : g ∈ A j ↔ k = j := ⟨fun a => (uniq j a).symm, fun a => a ▸ hk⟩
  have a := ne 0
  have b := ne 1
  have c := ne 2
  have u := inj.ne (by decide : (0 : Fin 3) ≠ 1)
  have v := inj.ne (by decide : (0 : Fin 3) ≠ 2)
  have w := inj.ne (by decide : (1 : Fin 3) ≠ 2)
  have cases4 : k = f 0 ∨ k = f 1 ∨ k = f 2 ∨ k = t := by omega
  simp only [eq,e]
  have eqs : ∀ j i : Fin 3, j.castSucc = i.castSucc ↔ j = i := by decide
  have no : ∀ i : Fin 3, (3 : Fin 4) ≠ i.castSucc := by decide
  rcases cases4 with e0|e1|e2|e3
  · refine ⟨(0 : Fin 3).castSucc,?_,iff_of_false (no 0).symm (fun h => a (e0.symm.trans h))⟩
    intro i
    rw [e0,inj.eq_iff,eqs]
  · refine ⟨(1 : Fin 3).castSucc,?_,iff_of_false (no 1).symm (fun h => b (e1.symm.trans h))⟩
    intro i
    rw [e1,inj.eq_iff,eqs]
  · refine ⟨(2 : Fin 3).castSucc,?_,iff_of_false (no 2).symm (fun h => c (e2.symm.trans h))⟩
    intro i
    rw [e2,inj.eq_iff,eqs]
  refine ⟨3,?_,iff_of_true rfl e3⟩
  intro i
  rw [e3]
  exact iff_of_false (no i) (ne i).symm

lemma read_of_owned {p : Fin 8 → Fin 4} {j : Fin 4} {Y : Bag 8}
    (h : ∀ g, p g = j ↔ g ∈ Y) : readSlot p j = code Y := by
  simp only [readSlot,code,h]

lemma must_grow {X : Bag 8} {T : Fin 3 → Bag 8} (h : Available profile X T) (i : Fin 3) :
    ¬ Short core (T i) := by
  intro sh
  have sub : core ⊆ T i := by
    rcases sh with e|⟨g,_,e⟩
    · exact e.subset
    rw [e]
    exact erase_subset _ _
  choose p hp using owner h
  have hx : readSlot p 3 = code X := read_of_owned (fun g => (hp g).2)
  have ht (j : Fin 3) : readSlot p j.castSucc = code (T j) :=
    read_of_owned (fun g => (hp g).1 j)
  have no := forbidden p i (((hp 6).1 i).mpr (sub (by decide))) (((hp 7).1 i).mpr (sub (by decide)))
  have h0 : readSlot p 0 = code (T 0) := ht 0
  have h1 : readSlot p 1 = code (T 1) := ht 1
  have h2 : readSlot p 2 = code (T 2) := ht 2
  rw [h0,h1,h2,hx] at no
  have near : (closeToCore (code (T 0)) || closeToCore (code (T 1)) ||
      closeToCore (code (T 2))) = true := by
    have c := close_of_short sh
    simp only [Bool.or_eq_true_iff]
    have idx : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases idx with rfl|rfl|rfl
    · exact .inl (.inl c)
    · exact .inl (.inr c)
    exact .inr c
  have yes : success (code (T 0)) (code (T 1)) (code (T 2)) (code X) = true := by
    unfold success
    simp only [near, accepts_of_test (h.2.1 0), accepts_of_test (h.2.1 1),
      accepts_of_test (h.2.1 2), accepts_of_test (h.2.2 0 1), accepts_of_test (h.2.2 0 2),
      accepts_of_test (h.2.2 1 0), accepts_of_test (h.2.2 1 2), accepts_of_test (h.2.2 2 0),
      accepts_of_test (h.2.2 2 1), Bool.and_self]
  exact Bool.false_ne_true (no.symm.trans yes)

end EfSpareGrowth

open EfVacant Finset in
theorem ef1_four_spare_growth_obstruction :
    ∃ (v : TripleProfile 8) (S : Bag 8) (R : Fin 3 → Bag 8),
      S.card = 2 ∧ Available v S R ∧ (¬ ∃ T, Available v univ T) ∧
      (∃ X T, Available v X T ∧ Disjoint S X ∧ ∃ i, S ⊆ T i) ∧
      ∀ X T, Available v X T → ∀ i, ¬ Short S (T i) := by
  refine ⟨EfSpareGrowth.profile, EfSpareGrowth.core, EfSpareGrowth.seats, by decide,
    EfSpareGrowth.starts, EfSpareGrowth.proper,
    ef1_four_disjoint_spare _ _ _ EfSpareGrowth.starts EfSpareGrowth.proper, ?_⟩
  exact fun _ _ h i => EfSpareGrowth.must_grow h i
