import AFTD.Prelude
import AFTD.Kb.Tcs.UlamColoredTraceCount
import AFTD.Kb.Tcs.UlamAdaptiveTraceBound
import AFTD.Kb.Tcs.UlamPeakPolicy
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_trace_holes

Topic: combinatorics   Node: eae0cbcd6195

Provenance: original. Related work: OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Extend the insertion-branch and paired-level arguments of ulam_cross_extension_deficit using the level slack of OP-2807. See state/campaigns/ulam_three_anticode/rank-game.md.

Fix n,p and a natural-valued function V on permutation families and pools of labels satisfying UGapMark.Policy p V. Take c : Paint n p, a set S of labels and words a,b satisfying the within-color condition Agree c S (revWord b) a. Suppose F,G are permutation families such that for every f in F we have Same f a S and for every g in G we have Same g b S. These last two hypotheses each require agreement on all pairs in S, including pairs of different colors. Assume also that every f in F and g in G have ulam_lcs n f g at least p+2. Then V F S plus V G S plus the cardinality of UPlayTrace.missing c S a F G is at most (n+p) descending n−|S|. The missing set counts joint records of coloring and color orders absent both in F and reversed in G.
-/

open UBound Finset UGapMark
namespace UPlayTrace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {n p : ℕ}

def revWord (f : Word n) : Word n := Fin.revPerm.trans f

lemma turn (f : Word n) (x y : Fin n) :
    pos (revWord f) x < pos (revWord f) y ↔ pos f y < pos f x := by
  change (f.symm x).rev < (f.symm y).rev ↔ f.symm y < f.symm x
  exact Fin.rev_lt_rev

lemma transfer {f g : Word n} {S : Pool n} (sm : Same f g S) :
    Same (revWord f) (revWord g) S := by
  intro x hx y hy
  rw [turn,turn]
  exact sm y hy x hx

lemma from_colors {f g : Word n} {c : Paint n p} (sm : Agree c univ f (revWord g)) :
    ulam_lcs n f g ≤ p + 1 := by
  apply Finset.sup_le
  intro D hd
  have ord : Same f g D := (mem_filter.mp hd).2
  have nlt (x) (hx : x ∈ D) (y) (hy : y ∈ D) (hxy : c x = c y) :
      ¬ pos f x < pos f y := by
    intro h
    have h₁ := (ord x hx y hy).mp h
    have h₂ := (sm (c y) x (by simp [part,hxy]) y (by simp [part])).mp h
    rw [turn] at h₂
    omega
  have inj : Set.InjOn c D := by
    intro x hx y hy eq
    have a := nlt x hx y hy eq
    have b := nlt y hy x hx eq.symm
    exact pos_inj f (by omega)
  have h := card_le_univ (D.image c)
  rw [Fintype.card_fin, card_image_of_injOn inj] at h
  exact h

def rotate (v : View n p) : View n p := (v.1,v.2.image Prod.swap)

lemma rotate_code (c : Paint n p) (g : Word n) :
    rotate (code c g) = code c (revWord g) := by
  refine Prod.ext rfl ?_
  ext ⟨x,y⟩
  change (x,y) ∈ (code c g).2.image Prod.swap ↔ (x,y) ∈ (code c (revWord g)).2
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,ha,eq⟩ := mem_image.mp h
    change (b,a) = (x,y) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simpa [code,turn,eq_comm] using ha
  intro h
  exact mem_image.mpr ⟨(y,x),by simpa [code,turn,eq_comm] using h,rfl⟩

lemma inj_rotate : Function.Injective (rotate (n:=n) (p:=p)) := by
  apply Function.Involutive.injective
  intro e
  simp [rotate,image_image,Function.comp_def]

def allow (c : Paint n p) (S : Pool n) (a : Word n) : Fam n :=
  univ.filter fun f => Agree c S f a

def missing (c : Paint n p) (S : Pool n) (a : Word n) (F G : Fam n) : Finset (View n p) :=
  shadow c S (allow c S a) \ (shadow c S F ∪ (shadow c S G).image rotate)

lemma separates (c : Paint n p) (S : Pool n) (F G : Fam n)
    (co : ∀ f ∈ F, ∀ g ∈ G, p+2 ≤ ulam_lcs n f g) :
    Disjoint (shadow c S F) ((shadow c S G).image rotate) := by
  rw [disjoint_left]
  intro u hu he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  obtain ⟨d,_,g,hg,rfl⟩ := mem_shadow.mp hv
  obtain ⟨e,_,f,hf,eq⟩ := mem_shadow.mp hu
  rw [rotate_code] at eq
  have ed : e = d := congrArg Prod.fst eq
  subst e
  have low := from_colors ((eq_code ..).mp eq)
  have high := co f hf g hg
  omega
end
end UPlayTrace
open UPlayTrace
set_option maxHeartbeats 1200000

theorem ulam_trace_holes {n p : ℕ} {V : Fam n → Pool n → ℕ}
    (pol : Policy p V) (c : Paint n p) (S : Pool n) (a b : Word n)
    (sep : Agree c S (revWord b) a)
    (F G : Fam n) (af : ∀ f ∈ F, Same f a S) (bg : ∀ g ∈ G, Same g b S)
    (co : ∀ f ∈ F, ∀ g ∈ G, p+2 ≤ ulam_lcs n f g) :
    V F S + V G S + (missing c S a F G).card ≤ (n+p).descFactorial (n-S.card) := by
  classical
  let U := shadow c S (allow c S a)
  let W := shadow c S F ∪ (shadow c S G).image rotate
  have le : W ⊆ U := by
    intro e he
    rcases mem_union.mp he with hf | hg
    · refine UPlayTrace.mono (F:=F) ?_ hf
      intro f ff
      exact mem_filter.mpr ⟨mem_univ _,fun _ => (af f ff).mono (filter_subset _ _)⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hg
    obtain ⟨d,dd,g,gg,rfl⟩ := mem_shadow.mp hv
    refine mem_shadow.mpr ⟨d,dd,revWord g,mem_filter.mpr ⟨mem_univ _,?_⟩,(rotate_code ..).symm⟩
    exact fun i => ((transfer (bg g gg)).mono (filter_subset _ _)).trans (sep i)
  have sz := card_sdiff_add_card_eq_card le
  have low : V F S + V G S ≤ W.card := by
    dsimp [W]
    rw [card_union_of_disjoint (separates c S F G co),card_image_of_injective _ inj_rotate]
    exact Nat.add_le_add (ulam_adaptive_trace_bound pol c S F a af)
      (ulam_adaptive_trace_bound pol c S G b bg)
  have high : U.card ≤ (n+p).descFactorial (n-S.card) := by
    refine ulam_colored_trace_count c S _ ?_
    intro f hf g hg i
    exact ((mem_filter.mp hf).2 i).trans ((mem_filter.mp hg).2 i).symm
  change V F S + V G S + (U \ W).card ≤ _
  omega
