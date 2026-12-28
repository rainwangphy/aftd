import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourFiveFaceParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourSixAxisParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_four_shared_chain_parity

Topic: fair_division   Node: ee48e9460b78

Provenance: helper lemma. IN-3257 for OP-4560, Open Question 1 in Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves existence for three agents. Step toward ef1_four_vacancy_second_round and ef1_arbitrary_valuations_four_agents. Uses ef1_four_five_face_parity to allow invariant corrections on overlapping cells.

Consider n+7 positions with four labels and any two colorings of partial assignments that respect simultaneous translation when a position is filled. Let w be the sum mod two of the six lower rainbow orders on each triple. Place w at the upper vertex of that triple. Suppose E gives edge coefficients on four-sets, G gives triangle coefficients on five-sets, equivariantly in the full assignment. Write d for sum over facets. For any star centers the following mixed differences cannot all vanish. In rank four test the sum of d of the vertex assignment and the boundary of E against a rainbow with the current upper label and any two additional labels. In rank five test dE plus the boundary of G against a rainbow with the current upper label and any further label. In rank six test dG against a rainbow with the current upper label. This tests all roots together. It includes the case of edge chains alone by setting G to zero.
-/

namespace EfSharedFaces
open EfBox EfCycle EfParent EfTests Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
variable {n : ℕ}

abbrev Keys (n : ℕ) := Finset (Item n)
abbrev Edge (n : ℕ) := Pos n → Keys n → Col → Col → Bit
abbrev Tri (n : ℕ) := Pos n → Keys n → Col → Col → Col → Bit

def color (U : B n → Col) (F : Pos n) (T : Keys n) := U (mark F T)

def low (L : B n → Col) (F : Pos n) (T : Keys n) : Bit :=
  ∑ a, ∑ b, ∑ c, if {c,b,a} = T then lowerStep L F a b c else 0

def step4 (L U : B n → Col) (F : Pos n) (T : Keys n) (p q : Col) : Bit :=
  ∑ d ∈ T, low L F (T.erase d) *
    full (color U F (T.erase d)) (color U F T) p q

def step5 (L U : B n → Col) (F : Pos n) (T : Keys n) (q : Col) : Bit :=
  ∑ e ∈ T, step4 L U F (T.erase e) (color U F T) q

def step6 (L U : B n → Col) (F : Pos n) (T : Keys n) : Bit :=
  ∑ f ∈ T, step5 L U F (T.erase f) (color U F T)

lemma peel (T S : Keys n) (lt : S.card < T.card) (h : Keys n → Keys n → Bit) :
    (∑ x ∈ T, if S = T.erase x then h (T.erase x) T else 0) =
      ∑ x, if insert x S = T then h S (insert x S) else 0 := by
  symm
  refine Eq.trans (sum_subset (subset_univ T) (f := fun x =>
    if insert x S = T then h S (insert x S) else 0) ?_).symm ?_
  · intro x _ no
    have ne : insert x S ≠ T := fun e => no (e ▸ mem_insert_self x S)
    simp only [if_neg ne]
  refine sum_congr rfl fun x hx => ?_
  by_cases e : S = T.erase x
  · simp only [e,insert_erase hx]
  have ne : insert x S ≠ T := by
    rintro rfl
    by_cases h : x ∈ S
    · rw [insert_eq_of_mem h] at lt
      exact lt.ne rfl
    exact e (erase_insert h).symm
  simp only [if_neg e,if_neg ne]


lemma group4 (L U : B n → Col) (F : Pos n) (T : Keys n) (ht : T.card = 4) (p q : Col) :
    step4 L U F T p q =
      ∑ a, ∑ b, ∑ c, ∑ d, if {d,c,b,a} = T then
        lowerStep L F a b c * full (color U F {c,b,a}) (color U F {d,c,b,a}) p q else 0 := by
  have hs : ∀ i ∈ T, (T.erase i).card = 3 := by
    intro i hi
    rw [card_erase_of_mem hi, ht]
  simp only [step4,low,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  exact peel T {c,b,a} (by rw [ht]; exact Nat.lt_succ_of_le card_le_three)
    (fun s t => lowerStep L F a b c * full (color U F s) (color U F t) p q)


lemma group5 (L U : B n → Col) (F : Pos n) (T : Keys n) (ht : T.card = 5) (q : Col) :
    step5 L U F T q =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, if {e,d,c,b,a} = T then
        lowerStep L F a b c * full (color U F {c,b,a}) (color U F {d,c,b,a}) (color U F {e,d,c,b,a}) q else 0 := by
  have hs : ∀ i ∈ T, (T.erase i).card = 4 := by
    intro i hi
    rw [card_erase_of_mem hi, ht]
  unfold step5
  apply Eq.trans (sum_congr rfl (fun i hi => group4 L U F (T.erase i) (hs i hi) (color U F T) q))
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  exact peel T {d,c,b,a} (by rw [ht]; exact Nat.lt_succ_of_le card_le_four)
    (fun s t => lowerStep L F a b c * full (color U F {c,b,a}) (color U F {d,c,b,a}) (color U F t) q)


lemma group6 (L U : B n → Col) (F : Pos n) (T : Keys n) (ht : T.card = 6) :
    step6 L U F T =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, if {f,e,d,c,b,a} = T then
        lowerStep L F a b c * full (color U F {c,b,a}) (color U F {d,c,b,a}) (color U F {e,d,c,b,a}) (color U F {f,e,d,c,b,a}) else 0 := by
  have hs : ∀ i ∈ T, (T.erase i).card = 5 := by
    intro i hi
    rw [card_erase_of_mem hi, ht]
  unfold step6
  apply Eq.trans (sum_congr rfl (fun i hi => group5 L U F (T.erase i) (hs i hi) (color U F T)))
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  exact peel T {e,d,c,b,a} (by rw [ht]; exact Nat.lt_succ_of_le card_le_five)
    (fun s t => lowerStep L F a b c * full (color U F {c,b,a}) (color U F {d,c,b,a}) (color U F {e,d,c,b,a}) (color U F t))


lemma toFlag (L U : B n → Col) (F : Pos n) (T : Keys n) (ht : T.card = 6) :
    step6 L U F T = sumSteps L U (mark F T) F := by
  have inj : Function.Injective (mark F) :=
    fun a b e => by simpa only [holes_mark] using congrArg holes e
  rw [group6 L U F T ht]
  simp only [sumSteps,kernel,inj.eq_iff,color,upper,R]

def onE (E : Edge n) (F : Pos n) (T : Keys n) (x y : Col) :=
  ∑ i, ∑ j, E F T i j * full i j x y

def onG (G : Tri n) (F : Pos n) (T : Keys n) (x : Col) :=
  ∑ i, ∑ j, ∑ k, G F T i j k * full i j k x

def bdE (E : Edge n) (F : Pos n) (T : Keys n) (x p q : Col) :=
  ∑ i, ∑ j, E F T i j * (full i x p q + full j x p q)

def bdG (G : Tri n) (F : Pos n) (T : Keys n) (x p : Col) :=
  ∑ i, ∑ j, ∑ k, G F T i j k * (full j k x p + full i k x p + full i j x p)

def four (L U : B n → Col) (E : Edge n) (F : Pos n) (T : Keys n) (p q : Col) :=
  step4 L U F T p q + bdE E F T (color U F T) p q

def five (U : B n → Col) (E : Edge n) (G : Tri n) (F : Pos n) (T : Keys n) (p : Col) :=
  (∑ e ∈ T, onE E F (T.erase e) (color U F T) p) + bdG G F T (color U F T) p

def six (U : B n → Col) (G : Tri n) (F : Pos n) (T : Keys n) :=
  ∑ f ∈ T, onG G F (T.erase f) (color U F T)

def shared (U : B n → Col) (E : Edge n) (G : Tri n) (F : Pos n) (T : Keys n) :=
  (∑ e ∈ T, onE E F (T.erase e) (color U F (T.erase e)) (color U F T)) +
    onG G F T (color U F T)


lemma edge_faces (E : Edge n) (F : Pos n) (T : Keys n) (x p q : Col) :
    bdE E F T x p q = onE E F T p q + onE E F T x q + onE E F T x p := by
  have h : ∀ i j x p q : Col, full i x p q + full j x p q =
      full i j p q + full i j x q + full i j x p := by decide +kernel
  simp only [bdE,onE,h,mul_add,sum_add_distrib]

lemma tri_faces (G : Tri n) (F : Pos n) (T : Keys n) (x p : Col) :
    bdG G F T x p = onG G F T p + onG G F T x := by
  have h : ∀ i j k x p : Col, full j k x p + full i k x p + full i j x p =
      full i j k p + full i j k x := by decide +kernel
  simp only [bdG,onG,h,mul_add,sum_add_distrib]

lemma twice_erase (T : Keys n) (h : Keys n → Bit) :
    (∑ i ∈ T, ∑ j ∈ T.erase i, h ((T.erase i).erase j)) = 0 := by
  have hc : ∀ i : Item n, (∑ j ∈ T.erase i, h ((T.erase i).erase j)) =
      ∑ j ∈ T, if j ≠ i then h ((T.erase i).erase j) else 0 := by
    intro i
    rw [← sum_filter]
    congr 1
    ext
    simp [and_comm]
  simp_rw [hc]
  let z := fun i j => if i < j then h ((T.erase i).erase j) else 0
  have k (i j) : (if j ≠ i then h ((T.erase i).erase j) else 0) = z i j + z j i := by
    rcases lt_trichotomy i j with l|l|l
    · simp [z,l,l.ne',not_lt.mpr l.le]
    · subst j; simp [z]
    simp [z,l,l.ne,not_lt.mpr l.le,erase_right_comm (s:=T) (a:=i) (b:=j)]
  simp only [k,sum_add_distrib]
  rw [sum_comm (f := fun i j => z j i),twice]

lemma decompose (L U : B n → Col) (E : Edge n) (G : Tri n) (F : Pos n) (T : Keys n) :
    step6 L U F T + (∑ f ∈ T, shared U E G F (T.erase f)) =
      (∑ f ∈ T, ∑ e ∈ T.erase f,
         four L U E F ((T.erase f).erase e) (color U F (T.erase f)) (color U F T)) +
      (∑ f ∈ T, five U E G F (T.erase f) (color U F T)) + six U G F T := by
  have zero := twice_erase T (fun S => onE E F S (color U F S) (color U F T))
  simp only [step6,step5,shared,four,five,six,edge_faces,tri_faces,sum_add_distrib,zero]
  -- cancel paired summands
  generalize (∑ f ∈ T, ∑ e ∈ T.erase f, onE E F ((T.erase f).erase e)
    (color U F (T.erase f)) (color U F T)) = a
  generalize (∑ f ∈ T, onG G F (T.erase f) (color U F T)) = b
  have paired : a + a + (b + b) = 0 := by rw [twice,twice,zero_add]
  conv_lhs => rw [← add_zero (_ + _), ← paired]
  abel


/-- Simultaneous translation of all labels, acting on ordered representatives.
An edge or triangle can be stored in either order. -/
def ShiftE (E : Edge n) := ∀ g F T i j, E (move g ∘ F) T (move g i) (move g j) = E F T i j
def ShiftG (G : Tri n) := ∀ g F T i j k,
  G (move g ∘ F) T (move g i) (move g j) (move g k) = G F T i j k

lemma transE {E : Edge n} (h : ShiftE E) (g : Col) (F : Pos n) (T : Keys n) (x y : Col) :
    onE E (move g ∘ F) T (move g x) (move g y) = onE E F T x y := by
  symm
  refine Fintype.sum_equiv (perm g) _ _ fun i => ?_
  refine Fintype.sum_equiv (perm g) _ _ fun j => ?_
  change E F T i j * full i j x y = E (move g ∘ F) T (move g i) (move g j) *
    full (move g i) (move g j) (move g x) (move g y)
  rw [h,full_map (move g) (perm g).injective]

lemma transG {G : Tri n} (h : ShiftG G) (g : Col) (F : Pos n) (T : Keys n) (x : Col) :
    onG G (move g ∘ F) T (move g x) = onG G F T x := by
  symm
  refine Fintype.sum_equiv (perm g) _ _ fun i => ?_
  refine Fintype.sum_equiv (perm g) _ _ fun j => ?_
  refine Fintype.sum_equiv (perm g) _ _ fun k => ?_
  change G F T i j k * full i j k x = G (move g ∘ F) T (move g i) (move g j) (move g k) *
    full (move g i) (move g j) (move g k) (move g x)
  rw [h,full_map (move g) (perm g).injective]

def fixup (U : B n → Col) (E : Edge n) (G : Tri n) (F : Pos n) (T : Keys n) :=
  if T.card = 5 then shared U E G F T else 0

lemma stable {U : B n → Col} {E : Edge n} {G : Tri n}
    (u : Paints U) (a : ShiftE E) (b : ShiftG G) (g : Col) (F : Pos n) (T : Keys n) :
    fixup U E G (move g ∘ F) T = fixup U E G F T := by
  unfold fixup
  split
  · rename_i ht
    have eq (S : Keys n) (le : S ⊆ T) : color U (move g ∘ F) S = move g (color U F S) := by
      unfold color
      rw [mark_shift]
      exact u g _ (liveMark F ((card_le_card le).trans (by omega)))
    unfold shared
    rw [eq T Subset.rfl,transG b]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [eq _ (erase_subset _ _),transE a]
  · rfl


lemma same (F C : Pos n) (R T : Keys n) (sub : R ⊆ T) :
    mark (patch F C R) T = mark F T := by
  funext i
  by_cases hi : i ∈ T
  · simp [mark,hi]
  simp [mark,hi,patch,mt (@sub i) hi]

lemma splitCube (T : Keys n) (i : Item n) (hi : i ∈ T)
    (h : Pos n → Bit) (F C : Pos n) :
    cube T h F C =
      cube (T.erase i) h F C + cube (T.erase i) h (Function.update F i (C i)) C := by
  have e : T.powerset = (T.erase i).powerset ∪ (T.erase i).powerset.image (insert i) := by
    rw [← powerset_insert,insert_erase hi]
  have miss (R : Keys n) (hr : R ∈ (T.erase i).powerset) : i ∉ R :=
    fun h => notMem_erase i T ((mem_powerset.mp hr) h)
  have dis : Disjoint (T.erase i).powerset ((T.erase i).powerset.image (insert i)) := by
    refine disjoint_left.mpr fun R hr hR => ?_
    obtain ⟨Q,_,rfl⟩ := mem_image.mp hR
    exact miss _ hr (mem_insert_self _ _)
  have inj : Set.InjOn (insert i) (↑(T.erase i).powerset : Set (Keys n)) := by
    intro R hr S hs eq
    simpa only [erase_insert (miss R hr),erase_insert (miss S hs)] using
      congrArg (fun s : Keys n => s.erase i) eq
  unfold cube
  rw [e,sum_union dis,sum_image inj]
  congr 1
  refine sum_congr rfl fun R _ => congrArg h ?_
  funext j
  by_cases hj : j = i
  · subst j; simp [patch]
  simp [patch,hj]

/-- If all mixed tests vanish on the facets then they vanish after summing
over the last erasure. The final color is constant on the larger cube. -/
lemma raise_zero (U : B n → Col) (C : Pos n) (m : ℕ)
    (h : Pos n → Keys n → Col → Bit)
    (hz : ∀ S : Keys n, S.card = m → ∀ F p, cube S (fun Q => h Q S p) F C = 0)
    (T : Keys n) (ht : T.card = m+1) (F : Pos n) :
    cube T (fun Q => ∑ i ∈ T, h Q (T.erase i) (color U Q T)) F C = 0 := by
  unfold cube
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have hs : (T.erase i).card = m := by rw [card_erase_of_mem hi,ht]; omega
  calc
    _ = cube T (fun Q => h Q (T.erase i) (color U F T)) F C := by
      refine sum_congr rfl fun R hr => ?_
      simp only [color,same F C R T (mem_powerset.mp hr)]
    _ = 0 := by rw [splitCube T i hi,hz _ hs,hz _ hs,add_zero]


def level4 (L U : B n → Col) (E : Edge n) (C : Pos n) :=
  ∀ S : Keys n, S.card = 4 → ∀ F p q, cube S (fun Q => four L U E Q S p q) F C = 0

def level5 (U : B n → Col) (E : Edge n) (G : Tri n) (C : Pos n) :=
  ∀ S : Keys n, S.card = 5 → ∀ F p, cube S (fun Q => five U E G Q S p) F C = 0

def level6 (U : B n → Col) (G : Tri n) (C : Pos n) :=
  ∀ S : Keys n, S.card = 6 → ∀ F, cube S (fun Q => six U G Q S) F C = 0

lemma forbidden {L U : B n → Col} {E : Edge n} {G : Tri n} {C : Pos n}
    (h4 : level4 L U E C) (h5 : level5 U E G C) (h6 : level6 U G C)
    (T : Keys n) (ht : T.card = 6) (F : Pos n) :
    cube T (fun Q => step6 L U Q T + ∑ i ∈ T, shared U E G Q (T.erase i)) F C = 0 := by
  have hfour (S : Keys n) (hs : S.card = 5) (R : Pos n) (q : Col) :=
    raise_zero U C 4 (fun Q W p => four L U E Q W p q)
      (fun W hw Q p => h4 W hw Q p q) S hs R
  have a := raise_zero U C 5
    (fun Q S q => ∑ e ∈ S, four L U E Q (S.erase e) (color U Q S) q)
    hfour T ht F
  have b := raise_zero U C 5 (five U E G) h5 T ht F
  have c := h6 T ht F
  simp only [cube] at a b c
  simp only [cube,decompose,sum_add_distrib,a,b,c,add_zero]


end EfSharedFaces

open EfTests EfBox EfCycle EfSharedFaces in
theorem ef1_four_shared_chain_parity {n : ℕ} (L U : B n → Col)
    (l : Paints L) (u : Paints U) (E : Edge n) (G : Tri n)
    (a : ShiftE E) (b : ShiftG G) (C : Pos n) :
    ¬ (level4 L U E C ∧ level5 U E G C ∧ level6 U G C) := by
  rintro ⟨h4,h5,h6⟩
  obtain ⟨p,hp,_,all⟩ :=
    ef1_four_five_face_parity L U l u (fixup U E G) (stable u a b)
  obtain ⟨F,eq,_,_,nz⟩ := all C
  apply nz
  refine Eq.trans ?_ (forbidden h4 h5 h6 (EfParent.holes p) hp F)
  unfold EfParent.cube
  refine Finset.sum_congr rfl fun R hr => ?_
  dsimp only
  rw [toFlag _ _ _ _ hp,same _ _ _ _ (Finset.mem_powerset.mp hr),eq]
  refine congrArg (fun t => EfParent.sumSteps L U p (EfParent.patch F C R) + t) ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  have ht : ((EfParent.holes p).erase i).card = 5 := by
    rw [Finset.card_erase_of_mem hi,hp]
  unfold fixup
  rw [if_pos ht]
