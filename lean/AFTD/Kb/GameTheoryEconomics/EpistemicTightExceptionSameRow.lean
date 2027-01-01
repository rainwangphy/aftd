import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicOneDividerObstruction
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.EpistemicPriorityPreservesForward
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.Tcs.Bit

/-!
# epistemic_tight_exception_same_row

Topic: fair_division   Node: 6ae209623b91

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Tests 97622, 97625, 97628 then 97630, 97632, 97634 and 97635. The stronger seven-good example simultaneously has tightness, a forward matching, identical valuations and a slot with no possible reverse owner.

There exists a nonnegative monotone real valuation u on seven goods satisfying two properties. First, whenever three pairwise disjoint bundles A, B and C each qualify as an EEFX bundle for u with three agents at factor one, they partition all seven goods. Second, there exist P,Q,R partitioning all seven goods that each qualify as an EEFX bundle for u with three agents at factor one, yet the complement of P cannot be partitioned into two bundles H,K such that both u(H) and u(K) are at least the u-value of every one-good deletion of P.
-/

namespace SingleRow
open Finset EpistemicTriple
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

open CutFailure (code remove swept sweep bound bit unique)

def val (s : ℕ) : ℕ := ((0x44444444444444444444444444444444444444444430443044444444440044004444444444314431444444444411441144304430323030304400440022000000 : ℕ) >>> (4*s)) % 16
def cut (s : ℕ) : ℕ := ((0x44444444444444444444444444444441444444444430443044444440440040004444444444314431444444414411411044304430323030004400400020000000 : ℕ) >>> (4*s)) % 16
def front (s : ℕ) := (0xffffffffffeeffccffffffeeeee8cc80 : ℕ).testBit s
def extra (s : ℕ) := (0xfffffffeffecfec8fffefee8ec80c800 : ℕ).testBit s

lemma cert : ∀ s : Fin 128,
    (cut s ≤ val s) ∧
    (∀ g : Fin 7, s.val.testBit g.val = true →
      val (s.val ^^^ 2^g.val) ≤ cut s) ∧
    (cut s = 0 ∨ ∃ g : Fin 7, s.val.testBit g.val = true ∧
      val (s.val ^^^ 2^g.val) = cut s) := by decide +kernel

noncomputable def row (S : Bag 7) : ℝ := val (code S)

lemma mono : is_monotone_valuation row := by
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
    have u := cert ⟨code T,bound _⟩
    have d := (u.2.1 a ((bit _ _).mpr ht)).trans u.1
    unfold row
    rw [remove ht]
    exact Nat.cast_le.mpr d

lemma safe (S T : Bag 7) :
    Safe row S T ↔ cut (code T) ≤ val (code S) := by
  have h := cert ⟨code T,bound _⟩
  constructor
  · intro ok
    rcases h.2.2 with e|⟨g,hg,e⟩
    · exact e.le.trans (Nat.zero_le _)
    have w := (bit T g).mp hg
    have l := Nat.cast_le (α := ℝ) |>.mp (show (val (code (T.erase g)) : ℝ) ≤ ↑(val (code S)) from ok _ w)
    rw [remove w] at l
    exact e.ge.trans l
  · intro ok g hg
    unfold row
    rw [remove hg]
    exact Nat.cast_le.mpr ((h.2.1 g ((bit T g).mpr hg)).trans ok)

def sees (x y z : ℕ) : Bool :=
  decide (cut y ≤ val x) && decide (cut z ≤ val x)

lemma seat (P Q C : Bag 7) :
    Seat row P Q C ↔ sees (code P) (code Q) (code C) = true := by
  simp [Seat,safe,sees]


lemma nextGood : ∀ x : Fin 128, ∀ g : Fin 7, x.val.testBit g.val = true →
    front (x.val ^^^ 2^g.val) = true → extra x = true := by decide +kernel
def audit (x y z : ℕ) : Bool :=
  (!sees x y z || front x) && !(extra x && front y && front z) &&
    !(x == 7 && decide (cut x ≤ val y) && decide (cut x ≤ val z))
lemma tested : sweep audit 7 0 0 0 = true := by decide +kernel

lemma fmask {S : Bag 7} (f : is_alpha_eefx_bundle row 3 1 S) : front (code S) = true := by
  obtain ⟨Y,dis,all,ok⟩ := f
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
  have w := swept s audit tested
  have a := (seat _ _ _).mp ⟨ok 0,ok 1⟩
  simp only [audit,Bool.and_eq_true] at w
  simpa [a] using w.1.1

lemma covers (A B C : Bag 7) (u : Disjoint A B) (v : Disjoint A C) (w : Disjoint B C)
    (a : is_alpha_eefx_bundle row 3 1 A) (b : is_alpha_eefx_bundle row 3 1 B)
    (c : is_alpha_eefx_bundle row 3 1 C) : Split A B C := by
  let H := (B ∪ C)ᶜ
  have s : Split H B C := by
    intro g
    have h : g ∈ B → g ∉ C := fun m => disjoint_left.mp w m
    simp only [H,mem_compl,mem_union]
    tauto
  have sub : A ⊆ H := fun g t => mem_compl.mpr (fun h =>
    (mem_union.mp h).elim (disjoint_left.mp u t) (disjoint_left.mp v t))
  have eq : H ⊆ A := by
    intro g hg
    by_contra no
    have low : A ⊆ H.erase g := by
      intro x hx
      exact mem_erase.mpr ⟨fun e => no (e ▸ hx),sub hx⟩
    have k := fmask (ForwardRank.up mono a low)
    rw [remove hg] at k
    have t : extra (code H) = true := nextGood ⟨code H,bound _⟩ g ((bit _ _).mpr hg) k
    have q := swept s audit tested
    simp [audit,t,fmask b,fmask c] at q
  rwa [Subset.antisymm eq sub] at s

lemma toForward {X Y Z : Bag 7} (s : Split X Y Z) (a : Seat row X Y Z) :
    is_alpha_eefx_bundle row 3 1 X := by
  let W : Fin (3-1) → Bag 7 := ![Y,Z]
  refine ⟨W,?_,?_,?_⟩
  · intro i j ne
    have d : Disjoint Y Z := disjoint_left.mpr fun g => (s g).2.2.2
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact d | exact d.symm
  · ext g
    have k := s g
    simp only [mem_biUnion,mem_univ,true_and,mem_sdiff]
    change (∃ i : Fin 2, g ∈ W i) ↔ g ∉ X
    rw [Fin.exists_fin_two]
    change (g ∈ Y ∨ g ∈ Z) ↔ g ∉ X
    unfold Split at s
    tauto
  · intro i g h
    rw [one_mul]
    fin_cases i
    · exact a.1 g h
    · exact a.2 g h

end SingleRow
open SingleRow EpistemicTriple
open CutFailure (code unique swept)

theorem epistemic_tight_exception_same_row :
    ∃ u : Row 7, is_monotone_valuation u ∧
      (∀ A B C, Disjoint A B → Disjoint A C → Disjoint B C →
        is_alpha_eefx_bundle u 3 1 A → is_alpha_eefx_bundle u 3 1 B →
        is_alpha_eefx_bundle u 3 1 C → Split A B C) ∧
      ∃ P Q R, Split P Q R ∧ is_alpha_eefx_bundle u 3 1 P ∧
        is_alpha_eefx_bundle u 3 1 Q ∧ is_alpha_eefx_bundle u 3 1 R ∧
        ¬ ∃ H K, Split P H K ∧ Safe u H P ∧ Safe u K P := by
  let P : Bag 7 := {0,1,2}
  let Q : Bag 7 := {4,5}
  let R : Bag 7 := {3,6}
  let U : Bag 7 := {0,2,6}
  let V : Bag 7 := {1,3}
  let W : Bag 7 := {5,6}
  let Z : Bag 7 := {3,4}
  have p : code P = 7 := unique (by decide) (by decide +kernel)
  have q : code Q = 48 := unique (by decide) (by decide +kernel)
  have r : code R = 72 := unique (by decide) (by decide +kernel)
  have x : code U = 69 := unique (by decide) (by decide +kernel)
  have y : code V = 10 := unique (by decide) (by decide +kernel)
  have w : code W = 96 := unique (by decide) (by decide +kernel)
  have z : code Z = 24 := unique (by decide) (by decide +kernel)
  have s : Split P Q R := by unfold Split; decide +kernel
  refine ⟨row,mono,covers,P,Q,R,s,?_,?_,?_,?_⟩
  · apply toForward (show Split P W Z by unfold Split; decide +kernel)
    rw [seat,p,w,z]
    decide +kernel
  · apply toForward (show Split Q U V by unfold Split; decide +kernel)
    rw [seat,q,x,y]
    decide +kernel
  · apply toForward s.last.swap
    rw [seat,r,p,q]
    decide +kernel
  · rintro ⟨H,K,d,a,b⟩
    have e := swept d audit tested
    rw [safe,p] at a b
    simp [audit,p,a,b] at e
