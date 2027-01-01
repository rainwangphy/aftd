import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# epistemic_one_divider_obstruction

Topic: fair_division   Node: 8ec53473db98

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. The blocked pair route in epistemic_blocked_pair and reefx_with_one_possible_envy would settle the three-agent case if either side of a suitable balanced split could always supply the missing forward certificate for the possible complainer. Experiments 97392, 97406 and 97414 obstruct this for a prescribed divider and pivot. This is not a counterexample to the main problem.

There exist three monotone valuations a,b,c on eight goods with no ordinary EFX allocation, and a partition P,Q,C with a accepting both P,Q, the other two each preferring a deletion of C to both, and a(P) strictly below a(Q). The smaller a-value is maximal even among all pairs of disjoint bundles. Every bundle outside Q has a-value at most a(P). There exists a split H,K of the exterior of Q with both sides EFX for b against each other and Q. In every such split, H fails to admit an EEFX certificate for a at factor one.
-/

namespace CutFailure
open Finset EpistemicTriple
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {m : ℕ}

lemma rep (S : Bag m) :
    ∃ p : ℕ, p < 2^m ∧ ∀ g : Fin m, p.testBit g.val = true ↔ g ∈ S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by positivity,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨s,hs,h⟩ := ih
    exact ⟨2^a.val ||| s,Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) hs,
      fun g => by simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,Fin.val_inj,h,mem_insert]; grind⟩

noncomputable def code (S : Bag m) : ℕ := (rep S).choose
lemma bound (S : Bag m) : code S < 2^m := (rep S).choose_spec.1
lemma bit (S : Bag m) (g : Fin m) : (code S).testBit g.val = true ↔ g ∈ S :=
  (rep S).choose_spec.2 g

lemma unique {S : Bag m} {p : ℕ} (hp : p < 2^m)
    (h : ∀ g : Fin m, p.testBit g.val = true ↔ g ∈ S) : code S = p := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact Bool.eq_iff_iff.mpr ((bit S ⟨i,hi⟩).trans (h ⟨i,hi⟩).symm)
  · have le : 2^m ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    have sp : code S < 2^m := bound S
    rw [Nat.testBit_lt_two_pow (sp.trans_le le), Nat.testBit_lt_two_pow (hp.trans_le le)]

lemma remove {S : Bag m} {g : Fin m} (hg : g ∈ S) :
    code (S.erase g) = code S ^^^ 2^g.val := by
  apply unique (Nat.xor_lt_two_pow (bound S) (Nat.pow_lt_pow_right (by decide) g.isLt))
  intro h
  by_cases e : g = h
  · subst h
    simp [(bit S g).mpr hg]
  · simp [Fin.val_inj,e,Ne.symm e,bit]

def upper (n x : ℕ) := x ^^^ (x % 2^n)
lemma test (n x i : ℕ) :
    (upper n x).testBit i = true ↔ n ≤ i ∧ x.testBit i = true := by
  simp [upper]
  cases x.testBit i <;> simp
lemma step {g : Fin m} {S : Bag m} (hg : g ∈ S) :
    upper g.val (code S) = upper (g.val+1) (code S) ||| 2^g.val := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [test,Nat.testBit_or, Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
  have := (bit _ _).mpr hg
  grind
lemma skip {g : Fin m} {S : Bag m} (hg : g ∉ S) :
    upper g.val (code S) = upper (g.val+1) (code S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [test]
  have := mt (bit S g).mp hg
  grind

def sweep (f : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
| 0,x,y,z => f x y z
| k+1,x,y,z => sweep f k (x ||| 2^k) y z &&
    sweep f k x (y ||| 2^k) z && sweep f k x y (z ||| 2^k)

lemma swept {P Q C : Bag m} (s : Split P Q C) (f : ℕ → ℕ → ℕ → Bool)
    (e : sweep f m 0 0 0 = true) : f (code P) (code Q) (code C) = true := by
  have go (k : ℕ) (hk : k ≤ m) :
      sweep f k (upper k (code P)) (upper k (code Q)) (upper k (code C)) = true →
        f (code P) (code Q) (code C) = true := by
    induction k with
    | zero => simp [upper,sweep,Nat.mod_one]
    | succ k ih =>
      let g : Fin m := ⟨k,hk⟩
      intro h
      rw [sweep,Bool.and_eq_true,Bool.and_eq_true] at h
      apply ih (by omega)
      obtain ⟨cov,d,e,w⟩ := s g
      rcases cov with u|u|u
      · rw [show k = g.val from rfl,step u,skip (d u),skip (e u)]
        exact h.1.1
      · rw [show k = g.val from rfl,step u,skip (show g ∉ P from fun v => d v u),skip (w u)]
        exact h.1.2
      · have hp : g ∉ P := fun a => e a u
        have hq : g ∉ Q := fun a => w a u
        rw [show k = g.val from rfl,step u,skip hp,skip hq]
        exact h.2
  have zero (S : Bag m) : upper m (code S) = 0 := by
    unfold upper
    rw [Nat.mod_eq_of_lt (show code S < 2^m from bound S),Nat.xor_self]
  apply go m le_rfl
  rwa [zero,zero,zero]

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x9999999999998885999999999999888599999999999988858883888388838883888788878887888588878887888788858887888788878885888188818881888199999999999966609999999999996660999999999999666066606660666066607777777777772220777777777777000077777777777700004440444044400000
    else if i.val = 1 then 0x9998999899989993999899989998999399989998999899938888888888885553888888888888777188888888888877718888888888887771888888888888555199969996999699909996999699969990999699969996999066666666666600007774777477747770777477747774777077747774777477702000200020000000
    else 0x9998999899988888999899989998888899989998999888889995999599953333888888888888888888888888888888888888888888888888777577757775111199969996999666669996999699966666999699969996666699909990999000007772777077704440777277707770444077727770777044407770777077700000 : ℕ) >>> (4*s)) % 16

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x9999999999998885999999999999888599999999999988858883888388838881888788878887888588878887888788818887888788878881888188818881811099999999999966609999999799976660999999979997666066606660666060007777777777772000777777707770000077777770777000004440400040000000
    else if i.val = 1 then 0x9998999899989993999899989998999399989998999899938888888888885551888888888888777188888888888877718888888888887771888888818881511099969996999699909996999699969770999699969996977066666660666000007774777477747770777477707770700077747770777070002000000000000000
    else 0x9998999899988888999899989998888899989998999888889995999599953331888888888888888888888888888888818888888888888881777577717771111099969996999666669996999699966660999699969996666099909770977000007772777077704440777077707770400077707770777040007770700070000000 : ℕ) >>> (4*s)) % 16

lemma cert : ∀ i : Fin 3, ∀ s : Fin 256,
    (cut i s ≤ val i s) ∧
    (∀ g : Fin 8, s.val.testBit g.val = true →
      val i (s.val ^^^ 2^g.val) ≤ cut i s) ∧
    (cut i s = 0 ∨ ∃ g : Fin 8, s.val.testBit g.val = true ∧
      val i (s.val ^^^ 2^g.val) = cut i s) := by decide +kernel

noncomputable def row (i : Fin 3) (S : Bag 8) : ℝ := val i (code S)

lemma mono (i : Fin 3) : is_monotone_valuation (row i) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  intro S T st
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : T ⊆ S
    · rw [Subset.antisymm st e]
    obtain ⟨a,ht,hs⟩ := not_subset.mp e
    have sub : S ⊆ T.erase a := by
      intro b hb
      exact mem_erase.mpr ⟨by rintro rfl; exact hs hb,st hb⟩
    apply (ih _ (erase_ssubset ht) sub).trans
    have u := cert i ⟨code T,bound _⟩
    have d := (u.2.1 a ((bit _ _).mpr ht)).trans u.1
    unfold row
    rw [remove ht]
    exact Nat.cast_le.mpr d

lemma safe (i : Fin 3) (S T : Bag 8) :
    Safe (row i) S T ↔ cut i (code T) ≤ val i (code S) := by
  have h := cert i ⟨code T,bound _⟩
  constructor
  · intro ok
    rcases h.2.2 with e|⟨g,hg,e⟩
    · exact e.le.trans (Nat.zero_le _)
    have w := (bit T g).mp hg
    have l := Nat.cast_le (α := ℝ) |>.mp (show (val i (code (T.erase g)) : ℝ) ≤ ↑(val i (code S)) from ok _ w)
    rw [remove w] at l
    exact e.ge.trans l
  · intro ok g hg
    unfold row
    rw [remove hg]
    exact Nat.cast_le.mpr ((h.2.1 g ((bit T g).mpr hg)).trans ok)

def sees (i : Fin 3) (x y z : ℕ) : Bool :=
  decide (cut i y ≤ val i x) && decide (cut i z ≤ val i x)

lemma seat (i : Fin 3) (P Q C : Bag 8) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]

def audit (p q c : ℕ) : Bool :=
  !(sees 0 p q c && sees 1 q p c && sees 2 c p q) &&
  !(val 0 p > 8 && val 0 q > 8) &&
  !(c == 84 && val 0 p > 8) &&
  (!(c == 84 && sees 1 p q c && sees 1 q p c) || p == 136 || p == 35) &&
  !((p == 136 || p == 35) && sees 0 p q c)

lemma full : sweep audit 8 0 0 0 = true := by decide +kernel

lemma facts {P Q C : Bag 8} (s : Split P Q C) :
    ¬ (Seat (row 0) P Q C ∧ Seat (row 1) Q P C ∧ Seat (row 2) C P Q) ∧
    ¬ (8 < val 0 (code P) ∧ 8 < val 0 (code Q)) ∧
    (code C = 84 → val 0 (code P) ≤ 8) ∧
    (code C = 84 → Seat (row 1) P Q C → Seat (row 1) Q P C →
      code P = 136 ∨ code P = 35) ∧
    (code P = 136 ∨ code P = 35 → ¬ Seat (row 0) P Q C) := by
  have h := swept s audit full
  simp only [seat]
  simp [audit] at h
  grind

lemma bad {S : Bag 8} (e : code S = 136 ∨ code S = 35) :
    ¬ is_alpha_eefx_bundle (row 0) 3 1 S := by
  rintro ⟨Y,dis,all,ok⟩
  have s : Split S (Y 0) (Y 1) := by
    intro g
    have hj (i) (h : g ∈ Y i) : g ∉ S := by
      have w := mem_biUnion.mpr ⟨i,mem_univ _,h⟩
      rw [all] at w
      exact (mem_sdiff.mp w).2
    refine ⟨?_,fun t h => hj _ h t,fun t h => hj _ h t,fun u => disjoint_left.mp (dis 0 1 (by decide)) u⟩
    by_cases h : g ∈ S
    · exact Or.inl h
    have w : g ∈ univ.biUnion Y := by rw [all]; simp [h]
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp w
    right
    fin_cases i <;> tauto
  simp only [one_mul] at ok
  exact (facts s).2.2.2.2 e ⟨ok 0,ok 1⟩

def P : Bag 8 := {0,7}
def Q : Bag 8 := {2,4,6}
def C : Bag 8 := {1,3,5}
def H : Bag 8 := {3,7}
def K : Bag 8 := {0,1,5}
lemma codes : code P = 129 ∧ code Q = 84 ∧ code C = 42 ∧ code H = 136 ∧ code K = 35 := by
  refine ⟨unique ?_ ?_,unique ?_ ?_,unique ?_ ?_,unique ?_ ?_,unique ?_ ?_⟩ <;> decide +kernel

end CutFailure
open EpistemicTriple CutFailure

theorem epistemic_one_divider_obstruction :
    ∃ a b c : Row 8, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      is_monotone_valuation c ∧ ¬ Exact a b c ∧
      ∃ P Q C, Split P Q C ∧ Seat a P Q C ∧ Seat a Q P C ∧
        Dominates b C P Q ∧ Dominates c C P Q ∧ a P < a Q ∧
        (∀ X Y Z, Split X Y Z → min (a X) (a Y) ≤ a P) ∧
        (∀ H K, Split H K Q → a H ≤ a P) ∧
        (∃ H K, Split H K Q ∧ Seat b H K Q ∧ Seat b K H Q) ∧
        ∀ H K, Split H K Q → Seat b H K Q → Seat b K H Q →
          ¬ is_alpha_eefx_bundle a 3 1 H := by
  obtain ⟨p,q,r,h,k⟩ := codes
  have price : val 0 (code P) = 8 := by rw [p]; decide +kernel
  refine ⟨row 0,row 1,row 2,mono _,mono _,mono _,?_,P,Q,C,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨X,Y,Z,s,u⟩
    exact (facts s).1 u
  · unfold Split
    decide +kernel
  · rw [seat,p,q,r]
    decide +kernel
  · rw [seat,p,q,r]
    decide +kernel
  · refine ⟨3,by decide,?_⟩
    unfold row
    rw [remove (show (3 : Fin 8) ∈ C by decide),p,q,r]
    simp only [Nat.cast_lt]
    decide +kernel
  · refine ⟨5,by decide,?_⟩
    unfold row
    rw [remove (show (5 : Fin 8) ∈ C by decide),p,q,r]
    simp only [Nat.cast_lt]
    decide +kernel
  · unfold row
    rw [p,q,Nat.cast_lt]
    decide +kernel
  · intro X Y Z s
    have w := (facts s).2.1
    unfold row
    simp only [price,min_le_iff,Nat.cast_le]
    omega
  · intro X Y s
    unfold row
    rw [price,Nat.cast_le]
    exact (facts s).2.2.1 q
  · refine ⟨H,K,?_,?_,?_⟩
    · unfold Split
      decide +kernel
    · rw [seat,h,k,q]
      decide +kernel
    · rw [seat,h,k,q]
      decide +kernel
  · intro X Y s u v
    exact bad ((facts s).2.2.2.1 q u v)
