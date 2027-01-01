import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicDirectedOfRemovableSupport
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# epistemic_two_divider_failure

Topic: fair_division   Node: 6edc8248eee9

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Even allowing either observer as the one possible ordinary EFX exception, requiring the other to accept both exterior arms fails. J-3467, experiments 100851, 100871, 100873, 100875 and 100876.

There exist three nonnegative monotone real valuations a,b,c on ten goods with no ordinary EFX allocation. For either ordering x,y of a,b, one can partition all goods into H,K,Q with y accepting K, c accepting Q, x on H covering K, and H an EEFX bundle for x among three agents at factor one. In addition one can repartition the complement of this same Q into P,C so that x on P and y on C both cover Q. For neither ordering is such a choice possible if one also requires y to accept H in the first partition. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace PairUnbalanced
open Finset EpistemicTriple
open CutFailure (code remove swept sweep bound unique)
set_option maxHeartbeats 35000000
set_option maxRecDepth 5000

def val (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108420b8421084210842108420b842108421084210839ca8421084210842108420e8421084210842108420a8421084210842108420a842108420e8420e829478420e8420584205839c584205839c5839c5739c484205839c5839c5739c470000100001000010000842108421084210842108421084210842108420e8421084210842108420e8421084210842108420e8421084210842108420e8421084210842108420a8421084210842108420a842108421084210831888421084210842108420c84210842108421084208842108421084210842088420e8420b8420b5252784205831858318573184739c46a9446a94461ce4739c46a9446a94461ce400000000000000000000842108421084210842108421084210842108420e8421084210842108420e8421084210842108420e8421084210842108420e8421084210842108420a8421084210842108420a842108421084210831888421084210842108420c84210842108421084208842108421084210842088420e8420b8420b5252784205831858318573184739c46a9446a94461ce4739c46a9446a94461ce400000000000000000000842108421084210842108421084210842108420e8421084210842108420e842108421084210739c3842108421084210839c28421084210842108294184210842108421082941842108420f8420f618c1842108421084210842008420e8420c8420c842008420e8420c8420c842008420d8318b8318b2084084205829448294471ce061ce451ce451ce439ce061ce451ce451ce439ce000000000000000000000
    else if i.val = 1 then 0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108420a8421084210842108421084210842108421084210842108421084210842108420e8420e8420e829498421084205842058000084205839c5839c51000084205839c5839c510000839c0739c0739c00800084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108420a8420a82d68842108421084210842108421084210842108420b8421084210842108420b8420e8420984209525278420582d6482d6400000839c5729447294400000839c57294472944000007318061ce061ce00000084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108420a8420a82d68842108421084210842108421084210842108420b8421084210842108420b8420e8420984209525278420582d6482d6400000839c5729447294400000839c57294472944000007318061ce061ce000000842108421084210842108421084210842108421084210842108421084210842108420e8420e84203842108421084210842108421084210842108420f8421084210842108420f842108294182941818c18421084210842108420d842108420b8420b8318b842108420b8420b8318b842008420084200210808420551ce451ce4000008294551ce451ce4000008294551ce451ce40000061ce039ce039ce000000
    else 0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421083186842108420e8420e810838420e8420e8420e210838420e8420e8420e210835084208420084200800084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842088421084210842108420b842108421084210842078421084210842108420784210842098420972d668420e8420c8420c20c638420c829468294618c638420c829468294618c630000000000000000000084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842088421084210842108420b842108421084210842078421084210842108420784210842098420972d668420e8420c8420c20c638420c829468294618c638420c829468294618c63000000000000000000008421084210842108420b84210842108421084206842108421084210842068421084210842108420184210842108421084209842108420c8420c84203842108420c8420c8420384210842058420583de18421084210842108420084210842108421082d6084210842108421082d608420382d6082d606ad608420e82107821072042081ce7318c6318c61800081ce7318c6318c61800000000000000000000000 : ℕ) >>> (5*s)) % 32

def cut (i : Fin 3) (s : ℕ) : ℕ :=
  ((if i.val = 0 then 0x8421084210842108421084210842108421084210842108421084210842108421084210842108420e8421084210842108420e8421084210842108420a8421084210842108420a842108421084210831888421084210842108420c84210842108421084208842108421084210842088420e8420b8420b5252784205839c5839c5739c4839c5739c4739c471ce4839c5739c4739c471ce410000100001000000000842108421084210842108421084210842108420e8421084210842108420e842108421084210839c88421084210842108420a8421084210842108318884210842108421083188842108420f8420f6210184210842108421084208842108420c8420c84207842108420c8420c842078420d8318b8318b49ce084205831848318471ce47294461ce461ce439ce07294461ce461ce439ce000000000000000000000842108421084210842108421084210842108420e8421084210842108420e842108421084210839c88421084210842108420a8421084210842108318884210842108421083188842108420f8420f6210184210842108421084208842108420c8420c84207842108420c8420c842078420d8318b8318b49ce084205831848318471ce47294461ce461ce439ce07294461ce461ce439ce0000000000000000000008421084210842108420e8421084210842108420384210842108421084203842108420f8420f718c184210842108421082941842108420f8420f61ce1842108420f8420f61ce18420f83de183de130420842108420c8420c842008420d8420b8420b81ce08420d8420b8420b81ce0835ab62d6062d60100008294471ce471ce439ce051ce439ce039ce03800051ce439ce039ce03800000000000000000000000
    else if i.val = 1 then 0x84210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108420a8420a82d68842108421084210842108421084210842108420b8421084210842108420b8420e84209842095252784205839c5839c510000839c5739c4739c408000839c5739c4739c408000739c071ce071ce00000084210842108421084210842108421084210842108421084210842108421084210842108421084208842108421084210842108421084210842108420f8421084210842108420f8421082d6882d68821018421084210842108420d842108420b8420b8318b842108420b8420b8318b84209842078420749ce0842057294472944000008318561ce461ce4000008318561ce461ce40000061ce039ce039ce00000084210842108421084210842108421084210842108421084210842108421084210842108421084208842108421084210842108421084210842108420f8421084210842108420f8421082d6882d68821018421084210842108420d842108420b8420b8318b842108420b8420b8318b84209842078420749ce0842057294472944000008318561ce461ce4000008318561ce461ce40000061ce039ce039ce000000842108421084210842108421084210842108420f8421084210842108420f842108420384203818c18421084210842108420f842108420f8420f83de1842108420f8420f83de18420181ce181ce130420842108420d8420d835ab8420b8420b8420b62d608420b8420b8420b62d608420081ce081ce0200008294551ce451ce40000061ce439ce039ce00000061ce439ce039ce00000039ce0380003800000000
    else 0x842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108420884210842108421084210842108421084210842078421084210842108420784210842098420972d668420e8420e8420e210838420e839c6839c620c638420e839c6839c620c63108400800008000000008421084210842108421084210842108421084210842108421084210842108421084210842108420884210842108421084210842108421084210842088421084210842108420884210842088420883de18421084210842108420784210842108421082d6684210842108421082d668420982d6682d666ad608420e831878318720c6383187518c6518c618c6083187518c6518c618c60000000000000000000008421084210842108421084210842108421084210842108421084210842108421084210842108420884210842108421084210842108421084210842088421084210842108420884210842088420883de18421084210842108420784210842108421082d6684210842108421082d668420982d6682d666ad608420e831878318720c6383187518c6518c618c6083187518c6518c618c600000000000000000000084210842108421084209842108421084210842038421084210842108420384210842058420583de1842108420c8420c8420384210842068420683de184210842068420683de18420583de183de17842084210842108421082d608421084206842066ad608421084206842066ad6082d606ad606ad6058000839c741ce641ce61800039ce6318c0318c00000039ce6318c0318c00000000000000000000000000 : ℕ) >>> (5*s)) % 32

lemma cert : ∀ i : Fin 3, ∀ s : Fin 1024,
    (cut i s ≤ val i s) ∧
    (∀ g : Fin 10, s.val.testBit g.val = true →
      val i (s.val ^^^ 2^g.val) ≤ cut i s) ∧
    (cut i s = 0 ∨ ∃ g : Fin 10, s.val.testBit g.val = true ∧
      val i (s.val ^^^ 2^g.val) = cut i s) := by decide +kernel

noncomputable def row (i : Fin 3) (S : Bag 10) : ℝ := val i (code S)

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
    have d := (u.2.1 a ((CutFailure.bit _ _).mpr ht)).trans u.1
    unfold row
    rw [remove ht]
    exact Nat.cast_le.mpr d

lemma safe (i : Fin 3) (S T : Bag 10) :
    Safe (row i) S T ↔ cut i (code T) ≤ val i (code S) := by
  have h := cert i ⟨code T,bound _⟩
  constructor
  · intro ok
    rcases h.2.2 with e|⟨g,hg,e⟩
    · exact e.le.trans (Nat.zero_le _)
    have w := (CutFailure.bit T g).mp hg
    have l := Nat.cast_le (α := ℝ) |>.mp (show (val i (code (T.erase g)) : ℝ) ≤ ↑(val i (code S)) from ok _ w)
    rw [remove w] at l
    exact e.ge.trans l
  · intro ok g hg
    unfold row
    rw [remove hg]
    exact Nat.cast_le.mpr ((h.2.1 g ((CutFailure.bit T g).mpr hg)).trans ok)

def sees (i : Fin 3) (x y z : ℕ) : Bool :=
  decide (cut i y ≤ val i x) && decide (cut i z ≤ val i x)

lemma seat (i : Fin 3) (P Q C : Bag 10) :
    Seat (row i) P Q C ↔ sees i (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]



def paid (z : ℕ) : Bool := Nat.testBit 0x100000000000000010117111f111f7fff000000000000000000000001000101170000000100010117111f177f177fffff000000000000000000000001000101170000000100010117111f177f177fffff00000000000000010000000100010117000100070007177f177f7fff7fffffff z
def good (x : ℕ) : Bool := Nat.testBit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8880ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000fffffffffffffffffffffffefffefffefffefffefffefffefffefffefffe0000 x
def other (x : ℕ) : Bool := Nat.testBit 0xfffffffffffffffffffffffffffffffffffffffffffffffffff8fff8fff8eee0fffffffffffffffffffffffffffffffffffffffffffffffffff0fff0fff0eee0fffffffffffffffffffffffffffffffffffffffffffffffffff0fff0fff0eee0fffffffffffffffffffffffffffffeeeffffffffffffeeeefff0fff0fff0eee0 x

def verify (x y z : ℕ) : Bool :=
  (!(sees 0 x y z && sees 1 y x z && sees 2 z x y)) &&
  (!sees 0 x y z || good x) &&
  (!sees 1 y x z || other y) &&
  (!(cut 0 z ≤ val 0 x && cut 1 z ≤ val 1 y) || paid z) &&
  (!(good x && paid z && sees 2 z x y && cut 0 y ≤ val 0 x && sees 1 y x z && sees 1 x y z)) &&
  (!(other y && paid z && sees 2 z x y && cut 1 x ≤ val 1 y && sees 0 x y z && sees 0 y x z))

lemma checked : sweep verify 10 0 0 0 = true := by decide +kernel

lemma bounds {H K Q : Bag 10} (d : Split H K Q) :
    ¬ (Seat (row 0) H K Q ∧ Seat (row 1) K H Q ∧ Seat (row 2) Q H K) ∧
    (Seat (row 0) H K Q → good (code H) = true) ∧
    (Seat (row 1) K H Q → other (code K) = true) ∧
    (Safe (row 0) H Q → Safe (row 1) K Q → paid (code Q) = true) ∧
    (good (code H) = true → paid (code Q) = true → Seat (row 2) Q H K →
      Safe (row 0) H K → Seat (row 1) K H Q → Seat (row 1) H K Q → False) ∧
    (other (code K) = true → paid (code Q) = true → Seat (row 2) Q H K →
      Safe (row 1) K H → Seat (row 0) H K Q → Seat (row 0) K H Q → False) := by
  have h := swept d verify checked
  simp only [seat,safe]
  simp [verify] at h
  grind

lemma forward {S : Bag 10} : is_alpha_eefx_bundle (row 0) 3 1 S → good (code S) = true := by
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
  exact (bounds s).2.1 ⟨ok 0,ok 1⟩

lemma second {S : Bag 10} : is_alpha_eefx_bundle (row 1) 3 1 S → other (code S) = true := by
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
  exact (bounds s.swap).2.2.1 ⟨ok 0,ok 1⟩


def Balanced (a b c : Row 10) : Prop :=
  ∃ H K Q P C, Split H K Q ∧ Seat b K H Q ∧ Seat b H K Q ∧ Seat c Q H K ∧ Safe a H K ∧
    is_alpha_eefx_bundle a 3 1 H ∧ Split P C Q ∧ Safe a P Q ∧ Safe b C Q

def Directed (a b c : Row 10) : Prop :=
  ∃ H K Q P C, Split H K Q ∧ Seat b K H Q ∧ Seat c Q H K ∧ Safe a H K ∧
    is_alpha_eefx_bundle a 3 1 H ∧ Split P C Q ∧ Safe a P Q ∧ Safe b C Q

lemma firstPlan : Directed (row 0) (row 1) (row 2) := by
  let H : Bag 10 := {0,1,2,4}
  have h : code H = 23 := unique (by decide) (by decide +kernel)
  let K : Bag 10 := {5,7,9}
  have k : code K = 672 := unique (by decide) (by decide +kernel)
  let Q : Bag 10 := {3,6,8}
  have q : code Q = 328 := unique (by decide) (by decide +kernel)
  let S : Bag 10 := {5,7,8,9}
  have s : code S = 928 := unique (by decide) (by decide +kernel)
  let T : Bag 10 := {3,6}
  have t : code T = 72 := unique (by decide) (by decide +kernel)
  let P : Bag 10 := {0,1,4,5}
  have p : code P = 51 := unique (by decide) (by decide +kernel)
  let C : Bag 10 := {2,7,9}
  have c : code C = 644 := unique (by decide) (by decide +kernel)
  refine ⟨H,K,Q,P,C,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Split
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · rw [safe,h,k]
    decide +kernel
  · apply EpistemicSupport.cert (K := S) (Q := T)
    · unfold Split
      decide +kernel
    rw [seat,h,s,t]
    decide +kernel
  · unfold Split
    decide +kernel
  · rw [safe,p,q]
    decide +kernel
  · rw [safe,c,q]
    decide +kernel

lemma nextPlan : Directed (row 1) (row 0) (row 2) := by
  let H : Bag 10 := {0,1,2,3}
  have h : code H = 15 := unique (by decide) (by decide +kernel)
  let K : Bag 10 := {5,6,9}
  have k : code K = 608 := unique (by decide) (by decide +kernel)
  let Q : Bag 10 := {4,7,8}
  have q : code Q = 400 := unique (by decide) (by decide +kernel)
  let S : Bag 10 := {7,8,9}
  have s : code S = 896 := unique (by decide) (by decide +kernel)
  let T : Bag 10 := {4,5,6}
  have t : code T = 112 := unique (by decide) (by decide +kernel)
  let P : Bag 10 := {0,2,6}
  have p : code P = 69 := unique (by decide) (by decide +kernel)
  let C : Bag 10 := {1,3,5,9}
  have c : code C = 554 := unique (by decide) (by decide +kernel)
  refine ⟨H,K,Q,P,C,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Split
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · rw [seat,h,k,q]
    decide +kernel
  · rw [safe,h,k]
    decide +kernel
  · apply EpistemicSupport.cert (K := S) (Q := T)
    · unfold Split
      decide +kernel
    rw [seat,h,s,t]
    decide +kernel
  · unfold Split
    decide +kernel
  · rw [safe,p,q]
    decide +kernel
  · rw [safe,c,q]
    decide +kernel

end PairUnbalanced
open EpistemicTriple PairUnbalanced

theorem epistemic_two_divider_failure :
    ∃ a b c : Row 10, is_monotone_valuation a ∧ is_monotone_valuation b ∧
      is_monotone_valuation c ∧ ¬ Exact a b c ∧ Directed a b c ∧ Directed b a c ∧
      ¬ Balanced a b c ∧ ¬ Balanced b a c := by
  refine ⟨row 0,row 1,row 2,mono 0,mono 1,mono 2,?_,firstPlan,nextPlan,?_,?_⟩
  · rintro ⟨H,K,Q,d,h,k,q⟩
    exact (bounds d).1 ⟨h,k,q⟩
  · rintro ⟨H,K,Q,P,C,d,k,j,q,h,f,s,u,v⟩
    exact (bounds d).2.2.2.2.1 (forward f) ((bounds s).2.2.2.1 u v) q h k j
  · rintro ⟨H,K,Q,P,C,d,k,j,q,h,f,s,u,v⟩
    exact (bounds d.swap).2.2.2.2.2 (second f) ((bounds s.swap).2.2.2.1 v u) q.flip h k j
