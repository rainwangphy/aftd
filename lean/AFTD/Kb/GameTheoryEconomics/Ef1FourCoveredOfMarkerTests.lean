import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourCoveredOfEightItemTest
import AFTD.Kb.GameTheoryEconomics.Ef1FourMarkerSwapParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourStrictCommon
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourFourErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeMarkerTag
import AFTD.Kb.GameTheoryEconomics.Ef1FourRemainingMarkerTests
import AFTD.Kb.GameTheoryEconomics.Ef1FourThreeMarkerTagOfPaths
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotActual
import AFTD.Kb.GameTheoryEconomics.Ef1FourFlagCrossing
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_covered_of_marker_tests

Topic: fair_division   Node: ddbc1fc970eb

Provenance: original. Related work: Open Question 1 in Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Four-slot parity approach and local tests from the AFTD campaign on ef1_arbitrary_valuations_four_agents, state/campaigns/ef1_arbitrary_valuations_four_agents/four-erasure-test.md.

Assume EfRank.Four.Remaining, the 242 outstanding normalized four-marker Boolean implications. For each natural number m take the items to be Fin m. Fix any v in EfVacant.TripleProfile m, which abbreviates Fin 3 → Finset (Fin m) → ℝ. Each of the three observers may have an arbitrary set function with no additivity or monotonicity assumption. There are a spare bundle X and an ordered triple of occupied bundles R with EfVacant.Available v X R. Some observer i has a bundle R i with a shortening y satisfying both EfVacant.Short y (R i) and EfVacant.possible v y. Here Available means that all items are partitioned into four labeled slots, possibly empty, and the observers occupy distinct slots, leaving X. Each observer can compare their own slot to every slot without envy after at most one deletion in total per comparison from either of the two bundles. Short keeps a bundle intact or erases a single item. The predicate possible means y is a shortening of the spare in some available assignment for v, possibly a different assignment.
-/

namespace EfFourLocal
open EfBox EfTests EfCycle EfCover EfEight EfMarker Finset
open EfPaint (part)
open EfVacant (Bag TripleProfile)
open EfRank (spot drops others people slots two owner TopSlot LosesTo
  LowerVote Defeated Leaves StrictSlots)
open EfRank.Four (board4 complete placements SeatColors4 SharedVote)
open EfThreeLocal (person person_val slotOf spot_lt slot_spot seatNo owner_table
  other_mem slot_mem people_mem passes votes_to_gate)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def pending4 : Finset (Item 1) := univ.image front
def bit (x : ℕ) (i : Col) : Bool := ((x % 16) >>> i.val) % 2 == 1
def movers (x : ℕ) := (univ.filter (fun i : Col => bit x i)).image front

/-- Code slots and voters in arbitrary orders, retaining the four physical bases. -/
def pack (G : Pos 1) (σ : Equiv.Perm Col) (x : ℕ) : Bag 8 :=
  part (hole4 G) (σ (slotOf x)) ∪ movers x
def scores4 (v : TripleProfile 8) (G : Pos 1) (σ : Equiv.Perm Col)
    (τ : Equiv.Perm (Fin 3)) (i x : ℕ) := v (τ (person i)) (pack G σ x)
def high4 (b : Bag 8 → Bool) (G : Pos 1) (σ : Equiv.Perm Col) (x : ℕ) :=
  !(b (pack G σ x))

variable {v : TripleProfile 8} {b : Bag 8 → Bool} {G Q : Pos 1}
  {σ : Equiv.Perm Col} {τ : Equiv.Perm (Fin 3)} {B C : ℕ} {L : EfTests.B 1 → Col}

lemma free (i : Col) : front i ∈ pending4 := mem_image_of_mem _ (mem_univ i)
lemma private_item : ∀ s, back s ∉ pending4 := by decide +kernel
lemma front_inj : Function.Injective front :=
  fun i j => (show ∀ i j, front i = front j → i = j by decide +kernel) i j

lemma moved (x : ℕ) (i : Col) : front i ∈ movers x ↔ bit x i = true := by
  constructor
  · intro h
    obtain ⟨j,hj,hji⟩ := mem_image.mp h
    have eq := front_inj hji
    subst j
    exact (mem_filter.mp hj).2
  intro h
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma move_sub (x : ℕ) : movers x ⊆ pending4 := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact free i

lemma back_mem (core : ∀ s, physical G (back s) = s) (σ : Equiv.Perm Col) (x : ℕ) (s : Col) :
    back s ∈ pack G σ x ↔ s = σ (slotOf x) := by
  have fixed : back s ∉ movers x := fun h => private_item s (move_sub x h)
  rw [pack,mem_union,or_iff_left fixed,hole4,EfPaint.mem,core]
  exact and_iff_right (private_item s)

lemma strict (core : ∀ s, physical G (back s) = s) (inj : ∀ i, Function.Injective (v i))
    (σ : Equiv.Perm Col) (τ : Equiv.Perm (Fin 3)) :
    StrictSlots (scores4 v G σ τ) := by
  intro i _ x hx y hy ne
  apply (inj (τ (person i))).ne
  intro eq
  have h := (back_mem core σ x (σ (slotOf x))).mpr rfl
  rw [eq] at h
  have e := σ.injective ((back_mem core σ y _).mp h)
  have he := congrArg Fin.val e
  simp only [slotOf] at he
  omega

lemma initial (G : Pos 1) (σ : Equiv.Perm Col) (s : Col) :
    pack G σ (16*s.val) = part (hole4 G) (σ s) := by
  have h : ∀ t : Col, slotOf (16*t.val) = t ∧ movers (16*t.val) = ∅ := by decide +kernel
  rw [pack,(h s).1,(h s).2,union_empty]

lemma following (G : Pos 1) (σ : Equiv.Perm Col) (s : Col) (hs : σ s = firstSlot G) :
    pack G σ (16*s.val+1) = part (hole3 G front) (σ s) := by
  have h : ∀ t : Col, slotOf (16*t.val+1) = t ∧ movers (16*t.val+1) = {front 0} :=
    by decide +kernel
  have base : hole4 G = mark G {front 0,front 1,front 2,front 3} :=
    erase_first G (Equiv.refl Col)
  rw [pack,(h s).1,(h s).2,base,hole3]
  ext x
  rw [mem_union,mem_singleton,EfPaint.mem,EfPaint.mem]
  by_cases e : x = front 0
  · have fresh : front 0 ∉ ({front 1,front 2,front 3} : Finset (Item 1)) := by decide +kernel
    exact iff_of_true (Or.inr e) (by subst x; exact ⟨fresh,hs.symm⟩)
  simp only [mem_insert,e,false_or,or_false]

lemma erase_mark (G : Pos 1) (σ : Equiv.Perm Col) (x z : ℕ) (i : Col)
    (same : slotOf z = slotOf x) (erase : movers z = (movers x).erase (front i)) :
    pack G σ z = (pack G σ x).erase (front i) := by
  have outside : front i ∉ part (hole4 G) (σ (slotOf x)) :=
    fun h => ((EfPaint.mem _ _ _ _).mp h).1 (free i)
  rw [pack,pack,same,erase]
  ext y
  simp only [mem_union,mem_erase]
  by_cases h : y = front i
  · simp [h,outside]
  simp [h]

lemma drop_data : ∀ x : Fin 64, ∀ z ∈ drops x.val, slotOf z = slotOf x.val ∧
    ∃ i, front i ∈ movers x.val ∧ movers z = (movers x.val).erase (front i) := by
  decide +kernel

lemma shortened (G : Pos 1) (σ : Equiv.Perm Col) {x z : ℕ} (hx : x < 64)
    (hz : z ∈ x :: drops x) :
    SmallShort (hole4 G) (pack G σ z) (pack G σ x) := by
  rcases List.mem_cons.mp hz with rfl|hd
  · exact Or.inl rfl
  obtain ⟨same,i,mem,erase⟩ := drop_data ⟨x,hx⟩ z hd
  have blank : hole4 G (front i) = none := if_pos (free i)
  exact Or.inr ⟨front i,mem_union_right _ mem,blank,erase_mark G σ x z i same erase⟩

lemma reverse_drop : ∀ x : Fin 64, ∀ i : Col, front i ∈ movers x.val →
    ∃ z ∈ drops x.val, slotOf z = slotOf x.val ∧
      movers z = (movers x.val).erase (front i) := by
  decide +kernel

lemma drop_of_mem {x : ℕ} (hx : x < 64) {a : Item 1} (ha : a ∈ pack G σ x)
    (hp : hole4 G a = none) : ∃ z ∈ drops x, pack G σ z = (pack G σ x).erase a := by
  have pending : a ∈ pending4 := by
    by_contra no
    change (if a ∈ pending4 then none else some (G a)) = none at hp
    rw [if_neg no] at hp
    cases hp
  have moved : a ∈ movers x := (mem_union.mp ha).resolve_left
    (fun h => ((EfPaint.mem _ _ _ _).mp h).1 pending)
  obtain ⟨i,_,rfl⟩ := mem_image.mp pending
  obtain ⟨z,hz,same,erase⟩ := reverse_drop ⟨x,hx⟩ i moved
  exact ⟨z,hz,erase_mark G σ x z i same erase⟩

set_option maxHeartbeats 12000000 in
/-- Infer the fourth mask from the ordinary sum before testing disjoint
coverage. The table therefore has only three free four-bit masks. -/
lemma row_bits (h : complete B = true) :
    ∀ i : Col, ∃ s : Col, ∀ t : Col, bit (spot B t.val) i = true ↔ t = s := by
  let a := spot B 0 % 16
  let b := spot B 1 % 16
  let c := spot B 2 % 16
  let d := spot B 3 % 16
  have h' : B < 65536 ∧ (a ||| b ||| c ||| d) = 15 ∧ a+b+c+d = 15 := by
    simpa only [complete,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,and_assoc,a,b,c,d]
      using h
  have eq : ∀ t : Col, ![a,b,c,d] t = spot B t.val % 16 := by
    intro t; fin_cases t <;> rfl
  have table : ∀ a b c : Fin 16,
      let d := 15 - (a.val+b.val+c.val)
      (a.val ||| b.val ||| c.val ||| d) = 15 → a.val+b.val+c.val+d = 15 →
      ∀ i : Col, ∃ s : Col, ∀ t : Col,
        ((![a.val,b.val,c.val,d] t >>> i.val) % 2 == 1) = true ↔ t = s := by
    decide +kernel
  have le := h'.2.2
  have h0 := table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
  change (a ||| b ||| c ||| (15 - (a+b+c))) = 15 → a+b+c+(15-(a+b+c)) = 15 →
      ∀ i : Col, ∃ s : Col, ∀ t : Col,
        ((![a,b,c,15-(a+b+c)] t >>> i.val) % 2 == 1) = true ↔ t = s at h0
  rw [show 15 - (a+b+c) = d by omega] at h0
  intro i
  obtain ⟨s,hs⟩ := h0 h'.2.1 le i
  refine ⟨s,fun t => ?_⟩
  rw [bit,← eq]
  exact hs t

def Snapshot (G : Pos 1) (σ : Equiv.Perm Col) (B : ℕ) (q : EfTests.B 1) :=
  ∀ s : Col, pack G σ (spot B s.val) = part q (σ s)

lemma snapshot {T : Finset (Item 1)} (sub : T ⊆ pending4)
    (agree : ∀ x, x ∉ pending4 → Q x = G x)
    (bits : ∀ s i : Col, bit (spot B s.val) i = true ↔ front i ∉ T ∧ physical Q (front i) = σ s) :
    Snapshot G σ B (mark Q T) := by
  intro s
  ext x
  rw [pack,slot_spot,mem_union,hole4,EfPaint.mem,EfPaint.mem]
  change (x ∉ pending4 ∧ physical G x = σ s) ∨ x ∈ movers (spot B s.val) ↔ _
  by_cases hx : x ∈ pending4
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp only [hx,not_true_eq_false,false_and,false_or,moved,bits]
  have ht : x ∉ T := fun h => hx (sub h)
  have hm : x ∉ movers (spot B s.val) := fun h => hx (move_sub _ h)
  simp only [hx,ht,hm,not_false_eq_true,true_and,or_false,physical,agree x hx]

lemma realize_row (G : Pos 1) (σ : Equiv.Perm Col) (h : complete B = true) :
    ∃ Q : Pos 1, (∀ x, hole4 G x = none ∨ hole4 G x = some (Q x)) ∧
      Snapshot G σ B (mark Q ∅) := by
  choose D hD using row_bits h
  let Q : Pos 1 := fun x => if x ∈ pending4 then
    move (σ (D (Function.invFun front x))) (offset x) else G x
  have off (x : Item 1) (hx : x ∉ pending4) : Q x = G x := if_neg hx
  refine ⟨Q,?_,snapshot (empty_subset _) off ?_⟩
  · intro x
    by_cases hx : x ∈ pending4
    · exact Or.inl (if_pos hx)
    change (if x ∈ pending4 then none else some (G x)) = none ∨
      (if x ∈ pending4 then none else some (G x)) = some (Q x)
    rw [if_neg hx,off x hx]
    exact Or.inr rfl
  intro s i
  have eq : physical Q (front i) = σ (D i) := by
    change move (Q (front i)) (offset (front i)) = _
    simp only [Q,if_pos (free i),Function.leftInverse_invFun front_inj i,right_invol]
  simp only [hD,eq,notMem_empty,not_false_eq_true,true_and,σ.injective.eq_iff]
  exact eq_comm

lemma score_row (v : TripleProfile 8) (G : Pos 1) (σ : Equiv.Perm Col)
    (τ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    scores4 v G σ τ i.val = v (τ i) ∘ pack G σ := by
  funext x
  rw [scores4,person_val,Function.comp_apply]

lemma apart (snap : Snapshot G σ B (mark Q ∅)) {a t : Col} (ne : t ≠ a) :
    Disjoint (pack G σ (spot B a.val)) (pack G σ (spot B t.val)) := by
  rw [snap a,snap t]
  apply disjoint_left.mpr
  intro x ha ht
  exact ne (σ.injective (((EfPaint.mem _ _ _ _).mp ht).2.symm.trans
    ((EfPaint.mem _ _ _ _).mp ha).2))

lemma seat_of_leaves (s : Col) (row : complete B = true)
    (h : Leaves (scores4 v G σ τ) s.val B) :
    ∃ (Q : Pos 1) (r : Fin 3 → Col),
      Snapshot G σ B (mark Q ∅) ∧ Seated v (hole4 G) Q r (σ s) ∧
      ∀ t : Col, t ≠ s → ∃ i, r i = σ t := by
  obtain ⟨Q,fits,snap⟩ := realize_row G σ row
  obtain ⟨j,hj,ok⟩ := h
  have bound : j < 6 := by simp at hj; omega
  let q : Fin 6 := ⟨j,bound⟩
  obtain ⟨val,inj,ne,cover⟩ := owner_table s q
  let r := σ ∘ seatNo s q ∘ τ.symm
  have vals (i : Fin 3) : r (τ i) = σ (seatNo s q i) := by simp [r]
  have hi : Function.Injective (seatNo s q) := fun i k => inj i k
  have hr : Function.Injective r := σ.injective.comp (hi.comp τ.symm.injective)
  refine ⟨Q,r,snap,⟨fits,hr,fun i => σ.injective.ne (ne (τ.symm i)),?_⟩,?_⟩
  · intro i u
    obtain ⟨k,rfl⟩ := τ.surjective i
    obtain ⟨t,rfl⟩ := σ.surjective u
    rw [vals]
    let a := seatNo s q k
    change accepts _ _ (whole Q (σ a)) (whole Q (σ t))
    by_cases eq : t = a
    · rw [eq]; exact Or.inl le_rfl
    have ot : t.val ∈ others (owner s.val j k.val) := by
      apply other_mem.mpr
      exact ⟨t.isLt,fun e => eq (Fin.ext (e.trans (val k).symm))⟩
    have neg := ok k.val (people_mem.mpr k.isLt) t.val ot
    change ¬ LosesTo (scores4 v G σ τ k.val) (spot B (owner s.val q.val k.val))
      (spot B t.val) at neg
    rw [← val k,score_row] at neg
    simp only [whole,← snap a,← snap t]
    exact passes (v (τ k)) (pack G σ)
      (fun z hz => shortened _ _ (spot_lt B a) hz)
      (fun z hz => shortened _ _ (spot_lt B t) hz) (apart snap eq) neg
  intro t nt
  obtain ⟨i,hi⟩ := cover t nt
  exact ⟨τ i,(vals i).trans (congrArg σ hi)⟩

lemma colors (sep : SmallSeparated v (fun X => b X = true) (hole4 G))
    (σ : Equiv.Perm Col) (τ : Equiv.Perm (Fin 3)) :
    SeatColors4 (scores4 v G σ τ) (high4 b G σ) := by
  intro B row s hs leaves t ht z hz
  let a : Col := ⟨s,hs⟩
  let k : Col := ⟨t,ht⟩
  obtain ⟨Q,r,snap,seat,cover⟩ := seat_of_leaves a row leaves
  obtain ⟨free,used⟩ := sep _ _ _ seat
  have hz' : SmallShort (hole4 G) (pack G σ z) (whole Q (σ k)) := by
    rw [whole,← snap k]
    exact shortened _ _ (spot_lt B k) hz
  by_cases e : s = t
  · have eq : k = a := Fin.ext e.symm
    rw [eq] at hz'
    have low : b (pack G σ z) = true := free _ hz'
    simp [high4,e,low]
  obtain ⟨i,hi⟩ := cover k (fun eq => e (congrArg Fin.val eq.symm))
  rw [← hi] at hz'
  have high : ¬ b (pack G σ z) = true := used i _ hz'
  simp [high4,e,Bool.eq_false_iff.mpr high]

lemma not_lost (u : Bag 8 → ℝ) {x y : ℕ} (hx : x < 64) (hy : y < 64)
    (apart : Disjoint (pack G σ x) (pack G σ y))
    (test : accepts (hole4 G) u (pack G σ x) (pack G σ y)) :
    ¬ LosesTo (u ∘ pack G σ) x y := by
  intro bad
  rcases test with le|⟨a,mem,free,le⟩
  · exact (bad.1 x (List.mem_cons.mpr (.inl rfl))).not_ge le
  rcases mem_union.mp mem with ha|ha
  · obtain ⟨z,hz,e⟩ := drop_of_mem hx ha free
    rw [erase_eq_of_notMem (disjoint_left.mp apart ha),← e] at le
    exact (bad.1 z (List.mem_cons.mpr (.inr hz))).not_ge le
  obtain ⟨z,hz,e⟩ := drop_of_mem hy ha free
  rw [erase_eq_of_notMem (disjoint_right.mp apart ha),← e] at le
  exact (bad.2 z hz).not_ge le

set_option maxHeartbeats 12000000 in
lemma board_bits : ∀ a b c d s i : Col,
    bit (spot (board4 a.val b.val c.val d.val) s.val) i = true ↔ ![a,b,c,d] i = s := by
  decide +kernel

lemma pack_full {r : Fin 3 → Col} {t : Col} (σ : Equiv.Perm Col)
    (seat : Seated v (hole4 G) Q r t) :
    ∃ B ∈ placements, Snapshot G σ B (mark Q ∅) := by
  let D := fun i => σ.symm (physical Q (front i))
  let A := board4 (D 0).val (D 1).val (D 2).val (D 3).val
  have mem (i : Col) : (D i).val ∈ slots := slot_mem.mpr (D i).isLt
  have good : A ∈ placements := by
    simp only [placements,List.mem_flatMap,List.mem_map]
    exact ⟨_,mem 0,_,mem 1,_,mem 2,_,mem 3,rfl⟩
  refine ⟨A,good,snapshot (empty_subset _) ?_ ?_⟩
  · intro x hx
    have same := seat.fits x
    change (if x ∈ pending4 then none else some (G x)) = none ∨
      (if x ∈ pending4 then none else some (G x)) = some (Q x) at same
    have e : G x = Q x := by
      simpa only [if_neg hx,reduceCtorEq,false_or,Option.some.injEq] using same
    exact e.symm
  intro s i
  have e : ![D 0,D 1,D 2,D 3] i = D i := by fin_cases i <;> rfl
  unfold A
  rw [board_bits,e,and_iff_right (notMem_empty _)]
  exact σ.symm_apply_eq

lemma owner_exists (s : Col) (w : Fin 3 → Col) (inj : Function.Injective w)
    (ne : ∀ i, w i ≠ s) : ∃ j : Fin 6, ∀ i, seatNo s j i = w i := by
  have table : ∀ s a b c : Col, a ≠ s → b ≠ s → c ≠ s → a ≠ b → a ≠ c → b ≠ c →
      ∃ j : Fin 6, seatNo s j 0 = a ∧ seatNo s j 1 = b ∧ seatNo s j 2 = c :=
    by decide +kernel
  obtain ⟨j,h0,h1,h2⟩ := table s (w 0) (w 1) (w 2) (ne 0) (ne 1) (ne 2)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  refine ⟨j,fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  exact h2

lemma leaves_of_spare (τ : Equiv.Perm (Fin 3)) (s : Col)
    (h : Spare v (hole4 G) (σ s)) :
    ∃ B ∈ placements, Leaves (scores4 v G σ τ) s.val B := by
  obtain ⟨Q,r,seat⟩ := h
  obtain ⟨B,mem,snap⟩ := pack_full σ seat
  let w := σ.symm ∘ r ∘ τ
  have hi : Function.Injective w := σ.symm.injective.comp (seat.inj.comp τ.injective)
  have hn (i) : w i ≠ s := fun e => seat.vacant (τ i) (σ.symm_apply_eq.mp e)
  obtain ⟨j,hj⟩ := owner_exists s w hi hn
  have val := (owner_table s j).1
  have vals (k : Fin 3) : σ (seatNo s j k) = r (τ k) :=
    (congrArg σ (hj k)).trans (σ.apply_symm_apply _)
  have jm : j.val ∈ [0,1,2,3,4,5] := by simp; omega
  refine ⟨B,mem,j.val,jm,?_⟩
  intro i pi t ht
  let k : Fin 3 := ⟨i,people_mem.mp pi⟩
  obtain ⟨bound,ne⟩ := other_mem.mp ht
  let u : Col := ⟨t,bound⟩
  let a := seatNo s j k
  have diff : u ≠ a := fun e => ne ((congrArg Fin.val e).trans (val k))
  have good := seat.ok (τ k) (σ u)
  rw [← vals k] at good
  change accepts (hole4 G) (v (τ k)) (whole Q (σ a)) (whole Q (σ u)) at good
  simp only [whole,← snap a,← snap u] at good
  change ¬ LosesTo (scores4 v G σ τ k.val) (spot B (owner s.val j.val k.val)) (spot B u.val)
  rw [← val k,score_row]
  exact not_lost _ (spot_lt B a) (spot_lt B u) (apart snap diff) good

structure Packing (v : TripleProfile 8) (low : Bag 8 → Prop) (G : Pos 1)
    (σ : Equiv.Perm Col) (τ : Equiv.Perm (Fin 3))
    (u : ℕ → ℕ → ℝ) (bits : ℕ → Bool) : Prop where
  strict : StrictSlots u
  colors : SeatColors4 u bits
  base0 : ∀ s : Col, bits (16*s.val) = false ↔ lows low (hole4 G) (σ s)
  base1 : ∀ s : Col, σ s = firstSlot G →
    (bits (16*s.val + 1) = false ↔ lows low (hole3 G front) (σ s))
  rank0 : ∀ (i : Fin 3) (s : Col), u i.val (16*s.val) = v (τ i) (part (hole4 G) (σ s))
  rank1 : ∀ (i : Fin 3) (s : Col), σ s = firstSlot G →
    u i.val (16*s.val + 1) = v (τ i) (part (hole3 G front) (σ s))
  spare : ∀ s : Col, Spare v (hole4 G) (σ s) → ∃ B ∈ placements, Leaves u s.val B

theorem packing (inj : ∀ i, Function.Injective (v i)) (core : ∀ s, physical G (back s) = s)
    (sep : SmallSeparated v (fun X => b X = true) (hole4 G))
    (σ : Equiv.Perm Col) (τ : Equiv.Perm (Fin 3)) :
    Packing v (fun X => b X = true) G σ τ (scores4 v G σ τ) (high4 b G σ) := by
  refine ⟨strict core inj σ τ,colors sep σ τ,?_,?_,?_,?_,leaves_of_spare τ⟩
  · intro s
    simp [high4,initial,lows]
  · intro s e
    simp [high4,following G σ s e,lows]
  · intro i s
    rw [scores4,person_val,initial]
  intro i s e
  rw [scores4,person_val,following G σ s e]

lemma gate_to_vote {u : ℕ → ℕ → ℝ} {w : Fin 3 → Col} {s : Col}
    (top : ∀ (i : Fin 3) (k : Col), TopSlot (u i.val) k.val B ↔ w i = σ k)
    (gate : LowerVote u s.val B) : votes (w 0) (w 1) (w 2) = σ s := by
  rcases gate with major|⟨none,absent⟩
  · have table : ∀ a b c t : Col,
        (a = t ∧ b = t) ∨ (a = t ∧ c = t) ∨ (b = t ∧ c = t) → votes a b c = t :=
      by decide +kernel
    by_contra ne
    apply major
    rintro ⟨j,hj,h⟩
    have win (i : Fin 3) (hi : i.val ∈ two j) : w i = σ s := (top i s).mp (h _ hi)
    apply ne
    apply table
    simp only [people,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact Or.inl ⟨win 0 (by decide),win 1 (by decide)⟩
    · exact Or.inr (Or.inl ⟨win 0 (by decide),win 2 (by decide)⟩)
    exact Or.inr (Or.inr ⟨win 1 (by decide),win 2 (by decide)⟩)
  have diff (i j : Fin 3) (ne : i ≠ j) : w i ≠ w j := by
    intro eq
    obtain ⟨k,hk⟩ := σ.surjective (w i)
    have pairs : ∀ i j : Fin 3, i ≠ j → ∃ q ∈ people,
        ∀ l ∈ two q, l = i.val ∨ l = j.val := by decide +kernel
    obtain ⟨q,hq,mem⟩ := pairs i j ne
    apply none k.val (slot_mem.mpr k.isLt)
    refine ⟨q,hq,?_⟩
    intro l hl
    rcases mem l hl with rfl|rfl
    · exact (top i k).mpr hk.symm
    exact (top j k).mpr (hk.trans eq).symm
  have miss (i : Fin 3) : w i ≠ σ s :=
    fun e => absent i.val (people_mem.mpr i.isLt) ((top i s).mpr e)
  have table : ∀ a b c t : Col, a ≠ b → a ≠ c → b ≠ c → a ≠ t → b ≠ t → c ≠ t →
      votes a b c = t := by decide +kernel
  exact table _ _ _ _ (diff 0 1 (by decide)) (diff 0 2 (by decide)) (diff 1 2 (by decide))
    (miss 0) (miss 1) (miss 2)

lemma voter_order (w : Fin 3 → Col) (τ : Equiv.Perm (Fin 3)) :
    votes (w (τ 0)) (w (τ 1)) (w (τ 2)) = votes (w 0) (w 1) (w 2) := by
  have order : ∀ a b c : Col, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      votes (![a,b,c] i) (![a,b,c] j) (![a,b,c] k) = votes a b c := by decide +kernel
  have val (i : Fin 3) : ![w 0,w 1,w 2] i = w i := by fin_cases i <;> rfl
  have eq := order (w 0) (w 1) (w 2) (τ 0) (τ 1) (τ 2)
    (τ.injective.ne (by decide)) (τ.injective.ne (by decide)) (τ.injective.ne (by decide))
  simpa only [val] using eq

lemma lower_iff {p : EfTests.B 1} (τ : Equiv.Perm (Fin 3)) (map : VoteMap v L)
    (core : ∀ s, physical G (back s) = s) (snap : Snapshot G σ B p) (s : Col) :
    LowerVote (scores4 v G σ τ) s.val B ↔ L p = σ s := by
  have alive (t : Col) : (part p t).Nonempty := by
    obtain ⟨k,rfl⟩ := σ.surjective t
    rw [← snap k]
    exact ⟨back (σ k),(back_mem core σ _ _).mpr (by rw [slot_spot])⟩
  obtain ⟨w,best,win⟩ := map p alive
  have val (i : Fin 3) (k : Col) :
      scores4 v G σ τ i.val (spot B k.val) = v (τ i) (part p (σ k)) := by
    rw [scores4,person_val,snap k]
  have top (i : Fin 3) (k : Col) :
      TopSlot (scores4 v G σ τ i.val) k.val B ↔ (w ∘ τ) i = σ k := by
    change TopSlot _ _ _ ↔ w (τ i) = σ k
    constructor
    · intro hi
      by_contra ne
      obtain ⟨t,ht⟩ := σ.surjective (w (τ i))
      have diff : t.val ≠ k.val := fun h => ne (ht.symm.trans (congrArg σ (Fin.ext h)))
      have gt := hi t.val (other_mem.mpr ⟨t.isLt,diff⟩)
      rw [val i t,val i k,ht] at gt
      exact gt.not_ge (best (τ i) (σ k) (Ne.symm ne)).le
    intro eq t ht
    obtain ⟨bound,ne⟩ := other_mem.mp ht
    let a : Col := ⟨t,bound⟩
    change scores4 v G σ τ i.val (spot B a.val) < scores4 v G σ τ i.val (spot B k.val)
    rw [val i a,val i k,← eq]
    exact best (τ i) _ (fun bad => ne (congrArg Fin.val (σ.injective (bad.trans eq))))
  rw [win,← voter_order w τ]
  exact ⟨gate_to_vote (w := w ∘ τ) (s := s) top,votes_to_gate (w := w ∘ τ) (s := s) top⟩

theorem shared_iff {p q : EfTests.B 1} (τ : Equiv.Perm (Fin 3)) (map : VoteMap v L)
    (core : ∀ s, physical G (back s) = s) (sp : Snapshot G σ B p) (sq : Snapshot G σ C q) :
    SharedVote (scores4 v G σ τ) B C ↔ L p = L q := by
  constructor
  · rintro ⟨t,ht,a,b⟩
    let k : Col := ⟨t,slot_mem.mp ht⟩
    exact ((lower_iff τ map core sp k).mp a).trans ((lower_iff τ map core sq k).mp b).symm
  intro e
  obtain ⟨t,ht⟩ := σ.surjective (L p)
  exact ⟨t.val,slot_mem.mpr t.isLt,(lower_iff τ map core sp t).mpr ht.symm,
    (lower_iff τ map core sq t).mpr (ht.trans e).symm⟩
end EfFourLocal

namespace EfFourLocal
open EfBox EfTests EfCover EfEight EfMarker Finset
open EfCycle (physical)
open EfPaint (part)
open EfVacant (Bag TripleProfile)
open EfRank (spot slots)
open EfRank.Four (code dest marker stage original pairs SharedVote VoteRainbow StableVotes)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

/- Every address in a stage is distinct, even when two markers have the
same destination. Hence adding their powers of two causes no carries. -/
private lemma stage_add_bits (x y : ℕ)
    (sep : ∀ i, x.testBit i = true → y.testBit i ≠ true) (r : ℕ) :
    (x+y).testBit r = true ↔ x.testBit r = true ∨ y.testBit r = true := by
  induction r generalizing x y with
  | zero =>
    have h := sep 0
    simp only [Nat.testBit_zero,ne_eq,decide_eq_true_eq] at h ⊢
    omega
  | succ r ih =>
    have h := sep 0
    simp only [Nat.testBit_zero,ne_eq,decide_eq_true_eq] at h
    have div : (x+y)/2 = x/2 + y/2 := by omega
    simp only [Nat.testBit_succ,div]
    exact ih _ _ (fun j => by simpa only [Nat.testBit_succ] using sep j.succ)

private lemma stage_sum_bits (f : ℕ → ℕ) (k : ℕ)
    (inj : ∀ i < k, ∀ j < k, f i = f j → i = j) : ∀ r : ℕ,
    ((List.range k).map (fun i => (1 : ℕ) <<< f i)).sum.testBit r = true ↔
      ∃ i < k, f i = r := by
  have unit (i j : ℕ) : ((1 : ℕ) <<< f i).testBit j = true ↔ f i = j := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
  induction k with
  | zero => simp
  | succ k ih =>
    have step := ih (fun i hi j hj => inj i (by omega) j (by omega))
    have sep (j : ℕ)
        (h : ((List.range k).map (fun i => (1 : ℕ) <<< f i)).sum.testBit j = true) :
        ((1 : ℕ) <<< f k).testBit j ≠ true := by
      intro e
      obtain ⟨i,hi,ei⟩ := (step j).mp h
      exact hi.ne (inj i (by omega) k (by omega) (ei.trans ((unit k j).mp e).symm))
    intro r
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,stage_add_bits _ _ sep,step,unit]
    constructor
    · rintro (⟨i,hi,ei⟩|e)
      · exact ⟨i,by omega,ei⟩
      · exact ⟨k,by omega,e⟩
    rintro ⟨i,hi,ei⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact Or.inl ⟨i,lt,ei⟩
    · exact Or.inr ei

private lemma stage_spot_bit (M : ℕ) (s i : Col) :
    bit (spot (M % 65536) s.val) i = true ↔ M.testBit (4*s.val+i.val) = true := by
  have mask : spot (M % 65536) s.val % 16 =
      ((M % 65536) >>> (4*s.val)) % 16 := by unfold spot; omega
  rw [bit,mask,beq_iff_eq,Nat.mod_two_eq_one_iff_testBit_zero,
    Nat.testBit_shiftRight,Nat.add_zero]
  change (((M % 2^16) >>> (4*s.val)) % 2^4).testBit i.val = true ↔ _
  have lt : 4*s.val+i.val < 16 := by omega
  rw [Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and,
    Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and]

private def pathCode4 (D : Col → Col) :=
  code (D 0).val (D 1).val (D 2).val (D 3).val

private lemma stage_address (D : Col → Col) (a c i : Col) :
    4 * dest (pathCode4 D) i.val + marker (a.val,c.val) i.val =
      4 * (D i).val + (Equiv.swap a c i).val := by
  have de : ∀ w x y z j : Col, dest (code w.val x.val y.val z.val) j.val =
      (![w,x,y,z] j).val := by decide +kernel
  have mk : ∀ x y j : Col, marker (x.val,y.val) j.val =
      (Equiv.swap x y j).val := by decide +kernel
  have e : ![D 0,D 1,D 2,D 3] i = D i := by fin_cases i <;> rfl
  rw [pathCode4,de,e,mk]

private lemma stage_bit (D : Col → Col) (a c k s i : Col) :
    bit (spot (stage (pathCode4 D) (a.val,c.val) k.val) s.val) (Equiv.swap a c i) = true ↔
      i ≤ k ∧ D i = s := by
  let f := fun j => 4 * dest (pathCode4 D) j + marker (a.val,c.val) j
  have atCol (j : Col) : f j.val = 4 * (D j).val + (Equiv.swap a c j).val :=
    stage_address D a c j
  have inj (n : ℕ) (hn : n < k.val+1) (m : ℕ) (hm : m < k.val+1) (e : f n = f m) :
      n = m := by
    let x : Col := ⟨n,by omega⟩
    let y : Col := ⟨m,by omega⟩
    change f x.val = f y.val at e
    rw [atCol,atCol] at e
    have eq : Equiv.swap a c x = Equiv.swap a c y := by apply Fin.ext; omega
    exact congrArg Fin.val ((Equiv.swap a c).injective eq)
  rw [stage,stage_spot_bit,stage_sum_bits f _ inj]
  constructor
  · rintro ⟨n,hn,e⟩
    let j : Col := ⟨n,by omega⟩
    change f j.val = _ at e
    rw [atCol] at e
    have eq : Equiv.swap a c j = Equiv.swap a c i := by apply Fin.ext; omega
    have ji := (Equiv.swap a c).injective eq
    have le : j ≤ k := Nat.le_of_lt_succ hn
    have ds : D j = s := by apply Fin.ext; omega
    rw [← ji]
    exact ⟨le,ds⟩
  rintro ⟨le,ds⟩
  exact ⟨i.val,Nat.lt_succ_of_le le,by rw [atCol,ds]⟩

private def later4 (J : Col → Item 1) (k : Col) : Finset (Item 1) :=
  (![{J 1,J 2,J 3},{J 2,J 3},{J 3},∅] : Col → Finset (Item 1)) k

private lemma later4_sub : ∀ a c k : Col,
    later4 (front ∘ Equiv.swap a c) k ⊆ pending4 := by decide +kernel

private lemma later4_out : ∀ a c k i : Col,
    front (Equiv.swap a c i) ∉ later4 (front ∘ Equiv.swap a c) k ↔ i ≤ k := by
  decide +kernel

variable {v : TripleProfile 8} {b : Bag 8 → Bool} {G H : Pos 1}
  {σ : Equiv.Perm Col} {L : EfTests.B 1 → Col} {D : Col → Col}

private lemma stage_snapshot (eqD : D = σ.symm ∘ physical G ∘ front)
    (a c : Col) (same : hole4 H = hole4 G)
    (destEq : physical H ∘ (front ∘ Equiv.swap a c) = physical G ∘ front) (k : Col) :
    Snapshot G σ (stage (pathCode4 D) (a.val,c.val) k.val)
      (mark H (later4 (front ∘ Equiv.swap a c) k)) := by
  apply snapshot (later4_sub a c k)
  · intro x hx
    have e := congrFun same x
    change mark H pending4 x = mark G pending4 x at e
    simpa only [mark,if_neg hx,Option.some.injEq] using e
  intro s t
  obtain ⟨i,rfl⟩ := (Equiv.swap a c).surjective t
  have target : physical H (front (Equiv.swap a c i)) = physical G (front i) :=
    congrFun destEq i
  rw [stage_bit,later4_out,target,eqD]
  exact and_congr Iff.rfl σ.symm_apply_eq

private lemma original_snapshot (eqD : D = σ.symm ∘ physical G ∘ front) (k : Col) :
    Snapshot G σ (original (pathCode4 D) k.val) (mark G (later4 front k)) := by
  have e : front ∘ Equiv.swap (0 : Col) 0 = front := by funext i; simp
  have hs := stage_snapshot eqD 0 0 (H := G) rfl (by rw [e]) k
  rw [e] at hs
  exact hs

/-- The lower labels in insertion order are distinct on the original path. -/
lemma stage_rainbow (τ : Equiv.Perm (Fin 3)) (map : VoteMap v L)
    (core : ∀ s, physical G (back s) = s) (eqD : D = σ.symm ∘ physical G ∘ front)
    (rain : rainbow L G front) :
    VoteRainbow (scores4 v G σ τ) (code (D 0).val (D 1).val (D 2).val (D 3).val) := by
  obtain ⟨ρ,h0,h1,h2,h3⟩ := EfThreeLocal.normalized rain
  have lab (i : Col) : L (mark G (later4 front i)) = ρ i := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have diff (i j : Col) (ne : i ≠ j) :
      ¬ SharedVote (scores4 v G σ τ) (original (pathCode4 D) i.val)
        (original (pathCode4 D) j.val) := by
    intro h
    have e := (shared_iff τ map core (original_snapshot eqD i) (original_snapshot eqD j)).mp h
    rw [lab,lab] at e
    exact ne (ρ.injective e)
  intro p hp
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact diff 0 1 (by decide)
  · exact diff 0 2 (by decide)
  · exact diff 0 3 (by decide)
  · exact diff 1 2 (by decide)
  · exact diff 1 3 (by decide)
  · exact diff 2 3 (by decide)

/-- A successful exchange preserves each lower label and leaves the first
insertion high at its original physical destination. -/
lemma stage_stable (τ : Equiv.Perm (Fin 3)) (map : VoteMap v L)
    (core : ∀ s, physical G (back s) = s) (eqD : D = σ.symm ∘ physical G ∘ front)
    (zero : D 0 = 0) (a c : Col) (same : hole4 H = hole4 G)
    (destEq : physical H ∘ (front ∘ Equiv.swap a c) = physical G ∘ front)
    (stable : StableVotes (scores4 v G σ τ) (high4 b G σ)
      (code (D 0).val (D 1).val (D 2).val (D 3).val) (a.val,c.val)) :
    StablePath L (fun X => b X = true) G H (front ∘ Equiv.swap a c) := by
  have old := original_snapshot eqD
  have swapped := stage_snapshot eqD a c same destEq
  have lab (i : Col) :
      L (mark H (later4 (front ∘ Equiv.swap a c) i)) = L (mark G (later4 front i)) := by
    have hi : i.val ∈ slots := EfThreeLocal.slot_mem.mpr i.isLt
    exact ((shared_iff τ map core (old i) (swapped i)).mp (stable.2 i.val hi)).symm
  refine ⟨lab 3,lab 2,lab 1,lab 0,?_⟩
  have fst : firstSlot G = σ 0 := by
    rw [eqD] at zero
    exact σ.symm_apply_eq.mp zero
  have sb : pack G σ (spot (stage (pathCode4 D) (a.val,c.val) 0) 0) =
      part (hole3 H (front ∘ Equiv.swap a c)) (σ 0) := swapped 0 0
  have hi := stable.1
  change high4 b G σ (spot (stage (pathCode4 D) (a.val,c.val) 0) 0) = true at hi
  rw [high4,sb] at hi
  rw [lows,fst]
  intro h
  simp [h] at hi

end EfFourLocal

namespace EfFourNormalize
open EfBox EfTests EfCycle EfCoverSum EfCover EfEight EfMarker
open EfPaint (part)
open EfVacant (Bag TripleProfile)
open EfRank (two people)
open EfRank.Four (Conditions Normalized FourCheck VoteOutcome VoteRainbow StableVotes
  code dest start exchanges MajorityBelow OtherSpare)
open EfFourLocal (Packing)
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

variable {v : TripleProfile 8} {low : Bag 8 → Prop} {G H : Pos 1} {L : B 1 → Col}
  {σ : Equiv.Perm Col} {τ : Equiv.Perm (Fin 3)}
  {u : ℕ → ℕ → ℝ} {bits : ℕ → Bool}

private theorem permTwo {α : Type} [DecidableEq α] {i j a b : α}
    (ij : i ≠ j) (ab : a ≠ b) : ∃ e : Equiv.Perm α, e i = a ∧ e j = b := by
  let p := Equiv.swap i a
  have pi : p i = a := Equiv.swap_apply_left _ _
  have aj : a ≠ p j := by rw [← pi]; exact p.injective.ne ij
  refine ⟨p.trans (Equiv.swap (p j) b), ?_, Equiv.swap_apply_left (p j) b⟩
  change Equiv.swap (p j) b (p i) = a
  rw [pi,Equiv.swap_apply_of_ne_of_ne aj ab]

private theorem permThree {a b c : Col} (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) :
    ∃ σ : Equiv.Perm Col, σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by
  obtain ⟨p,p0,p1⟩ := permTwo (by decide : (0 : Col) ≠ 1) ab
  have a2 : a ≠ p 2 := by rw [← p0]; exact p.injective.ne (by decide)
  have b2 : b ≠ p 2 := by rw [← p1]; exact p.injective.ne (by decide)
  refine ⟨p.trans (Equiv.swap (p 2) c), ?_, ?_, Equiv.swap_apply_left (p 2) c⟩
  · change Equiv.swap (p 2) c (p 0) = a
    rw [p0,Equiv.swap_apply_of_ne_of_ne a2 ca.symm]
  change Equiv.swap (p 2) c (p 1) = b
  rw [p1,Equiv.swap_apply_of_ne_of_ne b2 cb.symm]

/-- Slot permutations go from the normalized labels to the original slots. -/
def encoded (G : Pos 1) (σ : Equiv.Perm Col) : ℕ :=
  code (σ.symm (physical G (front 0))).val (σ.symm (physical G (front 1))).val
    (σ.symm (physical G (front 2))).val (σ.symm (physical G (front 3))).val

def InOrder (G : Pos 1) (σ : Equiv.Perm Col) (g : ℕ) : Prop :=
  Normalized g (σ.symm (physical G (front 1))).val (σ.symm (physical G (front 2))).val
    (σ.symm (physical G (front 3))).val

/-- Other than case 4, the two unnamed slots can be interchanged.
Name them in order of first occurrence in the remaining insertions. -/
private theorem orient (G : Pos 1) (g : ℕ) {a b : Col} (ne : a ≠ b) :
    ∃ σ : Equiv.Perm Col, σ 0 = a ∧ σ 1 = b ∧ InOrder G σ g := by
  obtain ⟨p,p0,p1⟩ := permTwo (by decide : (0 : Col) ≠ 1) ne
  let e := Equiv.swap (2 : Col) 3
  have normal : ∀ i j k : Col, Normalized 0 i.val j.val k.val ∨
      Normalized 0 (e i).val (e j).val (e k).val := by
    unfold Normalized
    decide +kernel
  have extendCase {x y z : ℕ} (h : Normalized 0 x y z) : Normalized g x y z := by
    unfold Normalized at h ⊢
    exact Or.inr (h.resolve_left (by decide))
  rcases normal (p.symm (physical G (front 1))) (p.symm (physical G (front 2)))
      (p.symm (physical G (front 3))) with h|h
  · exact ⟨p,p0,p1,extendCase h⟩
  refine ⟨e.trans p,?_,?_,?_⟩
  · change p (e 0) = a
    rw [show e 0 = 0 by decide,p0]
  · change p (e 1) = b
    rw [show e 1 = 1 by decide,p1]
  exact extendCase h

private def fixedChoices (D : Col → Col) : List (ℕ × ℕ) :=
  if D 1 = D 0 then [(0,1)] else if D 2 = D 0 then [(0,2)] else
  if D 3 = D 0 then [(0,3)] else
  if D 1 ≠ D 2 ∧ D 1 ≠ D 3 ∧ D 2 ≠ D 3 then [(0,1),(1,2),(2,3)] else []

private theorem readChoices (G : Pos 1) (σ : Equiv.Perm Col) :
    exchanges (encoded G σ) = fixedChoices (physical G ∘ front) := by
  have get : ∀ a b c d : Col, dest (code a.val b.val c.val d.val) 0 = a.val ∧
      dest (code a.val b.val c.val d.val) 1 = b.val ∧
      dest (code a.val b.val c.val d.val) 2 = c.val ∧
      dest (code a.val b.val c.val d.val) 3 = d.val := by decide +kernel
  obtain ⟨h0,h1,h2,h3⟩ := get (σ.symm (physical G (front 0))) (σ.symm (physical G (front 1)))
    (σ.symm (physical G (front 2))) (σ.symm (physical G (front 3)))
  simp only [exchanges,encoded,h0,h1,h2,h3,ne_eq,← Fin.ext_iff,σ.symm.injective.eq_iff,
    fixedChoices,Function.comp_apply]

private theorem eitherRepeat (D : Col → Col) (ne : fixedChoices D ≠ [])
    (bad : ¬ Function.Injective D) :
    again D ≠ 0 ∧ (0,(again D).val) ∈ fixedChoices D := by
  by_cases h1 : D 1 = D 0
  · simp only [again,fixedChoices,if_pos h1]; decide
  by_cases h2 : D 2 = D 0
  · simp only [again,fixedChoices,if_neg h1,if_pos h2]; decide
  by_cases h3 : D 3 = D 0
  · simp only [again,fixedChoices,if_neg h1,if_neg h2,if_pos h3]; decide
  have rest : D 1 ≠ D 2 ∧ D 1 ≠ D 3 ∧ D 2 ≠ D 3 := by
    by_contra no
    exact ne (by rw [fixedChoices,if_neg h1,if_neg h2,if_neg h3,if_neg no])
  apply False.elim
  apply bad
  intro i j eq
  obtain ⟨h12,h13,h23⟩ := rest
  have optionsFor : ∀ x : Col, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide +kernel
  rcases optionsFor i with rfl|rfl|rfl|rfl <;> rcases optionsFor j with rfl|rfl|rfl|rfl <;>
    first | rfl | exact absurd eq (by assumption) | exact absurd eq.symm (by assumption)

private theorem distinctChoices (D : Col → Col) (good : Function.Injective D) (i : Fin 3) :
    (i.castSucc.val,i.succ.val) ∈ fixedChoices D := by
  have eq : fixedChoices D = [(0,1),(1,2),(2,3)] := by
    simp only [fixedChoices,ne_eq,good.eq_iff]; decide
  rw [eq]
  fin_cases i <;> decide

private theorem repeatSame (G : Pos 1) :
    physical G ∘ (front ∘ Equiv.swap 0 (again (physical G ∘ front))) = physical G ∘ front := by
  let D := physical G ∘ front
  change D ∘ Equiv.swap 0 (again D) = D
  funext i
  by_cases z : i = 0
  · rw [Function.comp_apply,z,Equiv.swap_apply_left,next_hit D]
  by_cases h : i = again D
  · rw [Function.comp_apply,h,Equiv.swap_apply_right,next_hit D]
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne z h]

/-- The first majority can be normalized to agents zero and one. -/
private def FirstTwo (v : TripleProfile 8) (p : B 1) (τ : Equiv.Perm (Fin 3)) (a b : Col) : Prop :=
  v (τ 0) (part p a) < v (τ 0) (part p b) ∧ v (τ 1) (part p a) < v (τ 1) (part p b)

private theorem voters {p : B 1} {a b : Col} (h : Loses v p a b) :
    ∃ τ : Equiv.Perm (Fin 3), FirstTwo v p τ a b := by
  obtain ⟨i,j,ij,hi,hj⟩ := h
  obtain ⟨t,h0,h1⟩ := permTwo (by decide : (0 : Fin 3) ≠ 1) ij
  refine ⟨t,?_⟩
  unfold FirstTwo
  rw [h0,h1]
  exact ⟨hi,hj⟩

private def Reads (u : ℕ → ℕ → ℝ) (v : TripleProfile 8) (τ : Equiv.Perm (Fin 3))
    (p : B 1) (x : ℕ) (s : Col) : Prop :=
  ∀ i : Fin 3, u i.val x = v (τ i) (part p s)

private theorem firstLoss {p : B 1} {a b : Col} {x y : ℕ}
    (h : FirstTwo v p τ a b) (left : Reads u v τ p x a) (right : Reads u v τ p y b) :
    u 0 x < u 0 y ∧ u 1 x < u 1 y := by
  have same (i : Fin 3) (lt : v (τ i) (part p a) < v (τ i) (part p b)) :
      u i.val x < u i.val y := by rw [left i,right i]; exact lt
  exact ⟨same 0 h.1,same 1 h.2⟩

/-- The other comparison may use any pair of voters. -/
private theorem otherLoss {p : B 1} {a b : Col} {x y : ℕ}
    (h : Loses v p a b) (left : Reads u v τ p x a) (right : Reads u v τ p y b) :
    MajorityBelow u x y := by
  obtain ⟨i,j,ij,hi,hj⟩ := h
  obtain ⟨m,rfl⟩ := τ.surjective i
  obtain ⟨n,rfl⟩ := τ.surjective j
  have table : ∀ m n : Fin 3, m ≠ n → ∃ k ∈ people, ∀ l ∈ two k,
      l = m.val ∨ l = n.val := by decide +kernel
  obtain ⟨k,mem,hk⟩ := table m n (fun e => ij (congrArg τ e))
  refine ⟨k,mem,?_⟩
  intro l hl
  rcases hk l hl with rfl | rfl
  · rw [left m,right m]
    exact hi
  rw [left n,right n]
  exact hj

private theorem baseRead (P : Packing v low G σ τ u bits) (s : Col) :
    Reads u v τ (hole4 G) (16*s.val) (σ s) :=
  fun i => P.rank0 i s

private theorem movedRead (P : Packing v low G σ τ u bits) (s : Col) (e : σ s = firstSlot G) :
    Reads u v τ (hole3 G front) (16*s.val+1) (σ s) :=
  fun i => P.rank1 i s e

private theorem stillRead (P : Packing v low G σ τ u bits) (s : Col) (e : σ s ≠ firstSlot G) :
    Reads u v τ (hole3 G front) (16*s.val) (σ s) := by
  have same : part (hole3 G front) (σ s) = part (hole4 G) (σ s) :=
    same_part G (Equiv.refl Col) (σ s) e
  intro i
  rw [same]
  exact P.rank0 i s

private theorem otherSpare (P : Packing v low G σ τ u bits) {s : Col} (a : Col)
    (different : s ≠ σ a) (avail : Spare v (hole4 G) s) : OtherSpare u a.val := by
  obtain ⟨t,rfl⟩ := σ.surjective s
  have ne : t.val ≠ a.val := fun e => different (congrArg σ (Fin.ext e))
  exact ⟨t.val,EfThreeLocal.other_mem.mpr ⟨t.isLt,ne⟩,P.spare t avail⟩

private theorem notLow {d : Bool} {A : Prop} (h : d = false ↔ A) (no : ¬ A) : d = true := by
  cases d
  · exact False.elim (no (h.mp rfl))
  rfl

private theorem afterMove (P : Packing v low G σ τ u bits) (s : Col) (e : σ s = firstSlot G) :
    bits (16*s.val+1) = false ↔ lows low (hole3 G front) (firstSlot G) := by
  rw [P.base1 s e,e]

private theorem twoLow (P : Packing v low G σ τ u bits)
    (pair : Pair (lows low (hole4 G)) (σ 0) (σ 1)) :
    bits 0 = false ∧ bits 16 = false ∧ bits 32 = true ∧ bits 48 = true := by
  have read (s : Col) : bits (16*s.val) = false ↔ s = 0 ∨ s = 1 := by
    rw [P.base0 s,pair (σ s)]
    simp only [σ.injective.eq_iff]
  exact ⟨(read 0).mpr (.inl rfl),(read 1).mpr (.inr rfl),
    notLow (read 2) (by decide),notLow (read 3) (by decide)⟩

/-- The packing and the lower-label transfer are required for every
choice of numbering for the physical slots and the three voters. -/
private def Prepared (v : TripleProfile 8) (low : Bag 8 → Prop) (L : B 1 → Col) (G : Pos 1) : Prop :=
  ∀ (σ : Equiv.Perm Col) (τ : Equiv.Perm (Fin 3)), ∃ (u : ℕ → ℕ → ℝ) (bits : ℕ → Bool),
    Packing v low G σ τ u bits ∧ VoteRainbow u (encoded G σ) ∧
    (σ 0 = firstSlot G → ∀ (a c : Col) (H : Pos 1), hole4 H = hole4 G →
      physical H ∘ (front ∘ Equiv.swap a c) = physical G ∘ front →
      StableVotes u bits (encoded G σ) (a.val,c.val) → StablePath L low G H (front ∘ Equiv.swap a c))

private theorem tested (check : FourCheck ℝ) (g : ℕ) (hg : g < 6) (a : Col)
    (init : a.val = start g) (e : σ a = firstSlot G) (n : InOrder G σ g)
    (P : Packing v low G σ τ u bits) (rain : VoteRainbow u (encoded G σ))
    (conditions : Conditions u bits g) : VoteOutcome u bits g (encoded G σ) := by
  have path := check ⟨g,hg⟩ (σ.symm (physical G (front 1))) (σ.symm (physical G (front 2)))
    (σ.symm (physical G (front 3))) n
  have firstCode : (σ.symm (physical G (front 0))).val = start g := by
    rw [show σ.symm (physical G (front 0)) = a from σ.symm_apply_eq.mpr e.symm,init]
  unfold encoded at rain ⊢
  rw [firstCode] at rain ⊢
  exact path u bits P.strict P.colors conditions rain

private theorem four_of_prepared (check : FourCheck ℝ) (prep : Prepared v low L G) :
    FourCases v low L G := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro high addedLow s spare
    by_contra ne
    obtain ⟨σ,e0,_,n⟩ := orient G 5 (Ne.symm ne)
    obtain ⟨u,bits,P,rain,_⟩ := prep σ (Equiv.refl _)
    have c : Conditions u bits 5 := ⟨notLow (P.base0 0) (high _),notLow (P.base0 1) (high _),
      notLow (P.base0 2) (high _),notLow (P.base0 3) (high _),(afterMove P 0 e0).mpr addedLow,
      otherSpare P (s := s) 0 (by rwa [e0]) spare⟩
    have out := tested check 5 (by decide) 0 (by decide) e0 n P rain c
    exact (by decide : 5 ≠ 0) out.1
  · intro t ne solo addedLow loss
    obtain ⟨σ,e0,e1,n⟩ := orient G 3 ne
    rw [← e1,← e0] at loss
    obtain ⟨τ,hvoters⟩ := voters loss
    obtain ⟨u,bits,P,rain,_⟩ := prep σ τ
    have read (s : Col) : bits (16*s.val) = false ↔ s = 0 := by
      rw [P.base0 s,solo (σ s),← e0,σ.injective.eq_iff]
    have both := firstLoss hvoters (movedRead P 1 e1) (stillRead P 0 (by rwa [e0]))
    have c : Conditions u bits 3 := ⟨(read 0).mpr rfl,notLow (read 1) (by decide),
      notLow (read 2) (by decide),notLow (read 3) (by decide),(afterMove P 1 e1).mpr addedLow,both⟩
    have out := tested check 3 (by decide) 1 (by decide) e1 n P rain c
    exact (by decide : 3 ≠ 0) out.1
  · intro t b ne ba bt trio high loss s spare
    by_contra diff
    obtain ⟨σ,e0,e1,e2⟩ := permThree ne.symm ba bt
    have n : InOrder G σ 4 := Or.inl rfl
    rw [← e1,← e2] at loss
    obtain ⟨τ,hvoters⟩ := voters loss
    obtain ⟨u,bits,P,rain,_⟩ := prep σ τ
    have read (k : Col) : bits (16*k.val) = false ↔ k = 0 ∨ k = 1 ∨ k = 2 := by
      rw [P.base0 k,trio (σ k),← e0,← e1,← e2]
      simp only [σ.injective.eq_iff]
    have both := firstLoss hvoters (stillRead P 1 (by rwa [e1])) (stillRead P 2 (by rwa [e2]))
    have c : Conditions u bits 4 := ⟨(read 0).mpr (by decide),(read 1).mpr (by decide),
      (read 2).mpr (by decide),notLow (read 3) (by decide),notLow (afterMove P 0 e0) high,
      both.1,both.2,otherSpare P (s := s) 1 (by rwa [e1]) spare⟩
    have out := tested check 4 (by decide) 0 (by decide) e0 n P rain c
    exact (by decide : 4 ≠ 0) out.1
  · intro t ne pair addedLow loss rev
    obtain ⟨σ,e0,e1,n⟩ := orient G 1 ne.symm
    rw [← e0,← e1] at pair loss rev
    obtain ⟨τ,hvoters⟩ := voters loss
    obtain ⟨u,bits,P,rain,_⟩ := prep σ τ
    obtain ⟨b0,b1,b2,b3⟩ := twoLow P pair
    have both := firstLoss hvoters (baseRead P 0) (baseRead P 1)
    have maj := otherLoss rev (stillRead P 1 (by rwa [e1])) (movedRead P 0 e0)
    have c : Conditions u bits 1 :=
      ⟨b0,b1,b2,b3,(afterMove P 0 e0).mpr addedLow,both.1,both.2,maj⟩
    have out := tested check 1 (by decide) 0 (by decide) e0 n P rain c
    exact (by decide : 1 ≠ 0) out.1
  · intro t ne pair addedLow loss rev
    obtain ⟨σ,e0,e1,n⟩ := orient G 2 ne
    rw [← e0,← e1] at pair loss rev
    obtain ⟨τ,hvoters⟩ := voters loss
    obtain ⟨u,bits,P,rain,_⟩ := prep σ τ
    obtain ⟨b0,b1,b2,b3⟩ := twoLow P pair
    have both := firstLoss hvoters (baseRead P 0) (baseRead P 1)
    have maj := otherLoss rev (movedRead P 1 e1) (stillRead P 0 (by rwa [e0]))
    have c : Conditions u bits 2 :=
      ⟨b0,b1,b2,b3,(afterMove P 1 e1).mpr addedLow,both.1,both.2,maj⟩
    have out := tested check 2 (by decide) 1 (by decide) e1 n P rain c
    exact (by decide : 2 ≠ 0) out.1
  intro t ne pair high loss
  obtain ⟨σ,e0,e1,n⟩ := orient G 0 ne.symm
  rw [← e0,← e1] at pair loss
  obtain ⟨τ,hvoters⟩ := voters loss
  obtain ⟨u,bits,P,rain,stable⟩ := prep σ τ
  obtain ⟨b0,b1,b2,b3⟩ := twoLow P pair
  have both := firstLoss hvoters (baseRead P 0) (baseRead P 1)
  have c : Conditions u bits 0 := ⟨b0,b1,b2,b3,notLow (afterMove P 0 e0) high,both⟩
  obtain ⟨_,nonempty,every⟩ := tested check 0 (by decide) 0 (by decide) e0 n P rain c
  rw [readChoices] at nonempty every
  constructor
  · intro bad
    obtain ⟨nz,mem⟩ := eitherRepeat _ nonempty bad
    exact ⟨nz,stable e0 0 _ G rfl (repeatSame G) (every _ mem)⟩
  intro good i H old eq
  exact stable e0 i.castSucc i.succ H old eq (every _ (distinctChoices _ good i))

private theorem prepare {b : Bag 8 → Bool} (hi : ∀ i, Function.Injective (v i))
    (map : VoteMap v L) (core : ∀ s, physical G (back s) = s)
    (sep : SmallSeparated v (fun X => b X = true) (hole4 G)) (rain : rainbow L G front) :
    Prepared v (fun X => b X = true) L G := by
  intro σ τ
  let D : Col → Col := fun i => σ.symm (physical G (front i))
  have eqD : D = σ.symm ∘ physical G ∘ front := rfl
  have packeq : code (D 0).val (D 1).val (D 2).val (D 3).val = encoded G σ := rfl
  have rv := EfFourLocal.stage_rainbow (σ := σ) (D := D) τ map core eqD rain
  rw [packeq] at rv
  refine ⟨EfFourLocal.scores4 v G σ τ, EfFourLocal.high4 b G σ,
    EfFourLocal.packing (b := b) hi core sep σ τ,rv,?_⟩
  intro e a c H old same good
  have z : D 0 = 0 := σ.symm_apply_eq.mpr (show firstSlot G = σ 0 from e.symm)
  rw [← packeq] at good
  exact EfFourLocal.stage_stable (σ := σ) (D := D) (b := b) (H := H) τ map core eqD z a c old same good

/-- A certificate covering just the normalized four-marker paths
therefore suffices for the unrestricted test on actual boards. -/
theorem four_of_check (check : FourCheck ℝ) : FourTest := by
  intro r b inj L map G core sep rain
  have hi (i : Fin 3) : Function.Injective (asReal r i) := by
    intro A B h
    apply inj i
    apply Fin.ext
    exact Nat.cast_injective (R := ℝ) h
  exact four_of_prepared check (prepare (b := b) hi map core sep rain)

end EfFourNormalize

open EfVacant in
theorem ef1_four_covered_of_marker_tests (h : EfRank.Four.Remaining) {m : ℕ} (v : TripleProfile m) :
    ∃ X R, Available v X R ∧ ∃ i y, Short y (R i) ∧ possible v y := by
  have four := EfFourNormalize.four_of_check (ef1_four_remaining_marker_tests h)
  exact ef1_four_covered_of_eight_item_test (EfMarker.ranked ef1_four_three_marker_tag four) v
