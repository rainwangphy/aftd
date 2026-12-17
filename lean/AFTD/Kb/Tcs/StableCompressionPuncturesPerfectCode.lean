import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.StableCompressionPunctureBlocks
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# stable_compression_punctures_perfect_code

Topic: learning   Node: 87ff657e4a98

Provenance: original. Related work: OP-3800. AFTD question motivated by arXiv:2612.23478, Lemma 39 and Theorem 2, and arXiv:2612.21318, Proposition 2. Orient each cube edge by the prediction with that coordinate deleted. The blocks obtained from saturating the two-deletion counts force every nonzero indegree to be at least p+1. Vertices of indegree zero are absent and cannot share a neighbor, since the two other corners of a square would force different predictions on the same sample. Summing indegrees forces their radius-one neighborhoods to cover, and the full projections then identify all missing words.

Let H be a class of binary words of length 2p+1. Suppose that after deleting any single coordinate every binary word on the remaining coordinates occurs, and H has a stable learner of size p. The complement of H is then a perfect one-error-correcting code. Every missing word has all its single flips in H, and each member of H has exactly one single flip outside H. A stable learner of size k predicts a total binary function extending each realizable labeled sample S. Some subset of at most k labeled examples in S preserves the entire prediction under every deletion of the other examples. Predictions may lie outside the class.
-/

open Finset
namespace StablePuncture
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {p : ℕ} {A : Learner X} {H : Set (Word X)}

lemma missing (h : Extends H) (w : Word X) (hw : w ∉ H) (i : X) :
    flip i w ∈ H := by
  obtain ⟨g,hg,ag⟩ := h w i
  have ne : g i ≠ w i := by
    intro eq
    have q : g=w := by
      funext j
      by_cases m : j=i
      · rwa [m]
      exact ag j m
    exact hw (q ▸ hg)
  have r : flip i w=g := by
    funext j
    by_cases m : j=i
    · subst j;rw [same];revert ne;cases g i <;> cases w i <;> decide
    rw [other m,ag j m]
  rwa [r]

def near (A : Learner X) (w : Word X) : Finset X :=
  univ.filter fun i => dirs A (flip i w)=∅
@[simp] lemma near_iff (A : Learner X) (w : Word X) (i : X) :
    i ∈ near A w ↔ dirs A (flip i w)=∅ := by simp [near]

lemma adj (a : Good A p) (w : Word X) (i : X) (h : i ∈ near A w) : i ∈ dirs A w := by
  by_contra z
  have k := (out_flip a w i).mpr z
  rw [(near_iff _ _ _).mp h] at k
  exact notMem_empty _ k

lemma commute (w : Word X) (i j : X) : flip i (flip j w)=flip j (flip i w) := by
  funext k
  by_cases e : k=i <;> by_cases e' : k=j <;> simp [flip,e,e'] <;> aesop

lemma two (hn : Fintype.card X=2*p+1) (h : Extends H) (a : Good A p)
    (f : ∀ w ∈ H, Full A p w) (w : Word X) {i j : X} (m : i ∈ near A w) (l : j ∈ near A w) :
    i=j := by
  have r := (stable_compression_puncture_blocks hn a).2
  have t (v : Word X) (k : X) (e : k ∈ near A v) : v ∈ H := by
    by_contra nv
    obtain ⟨x,hx⟩ := (r _ (f _ (missing h v nv k))).1
    rw [(near_iff _ _ _).mp e] at hx
    exact notMem_empty _ hx
  have q (v : Word X) (e : i∈near A v) (e' : j∈near A v) : onPair A v i j=v :=
    (r v (f v (t v i e))).2 i (adj a v i e) j (adj a v j e')
  have z := q (flip i (flip j w)) (by simpa using l) (by
    rw [commute w i j];simpa using m)
  unfold onPair at z
  rw [cut_flip (flip j w) (show i ∈ ({i,j}:Finset X) by simp),
    cut_flip w (show j ∈ ({i,j}:Finset X) by simp)] at z
  have v := congrFun ((q w m l).symm.trans z) i
  by_contra ne
  rw [same,other ne] at v
  cases e : w i <;> simp [e] at v

def zero (A : Learner X) (w : Word X) : ℕ := if dirs A w=∅ then 1 else 0
lemma upper (hn : Fintype.card X=2*p+1) (h : Extends H) (a : Good A p)
    (f : ∀ w ∈ H, Full A p w) (w : Word X) : zero A w+(near A w).card≤1 := by
  unfold zero
  split_ifs with e
  · have z : near A w=∅ := eq_empty_of_forall_notMem fun i m => by
      have t := adj a w i m
      simp [e] at t
    simp [z]
  rw [zero_add]
  exact card_le_one.mpr fun _ hi _ hj => two hn h a f w hi hj

lemma exactCover (hn : Fintype.card X=2*p+1) (h : Extends H) (a : Good A p)
    (f : ∀ w ∈ H, Full A p w) (w : Word X) : zero A w+(near A w).card=1 := by
  have mx := upper hn h a f
  have tot : 2*(∑ v,(dirs A v).card)=Fintype.card (Word X)*(2*p+1) := by
    have u := total (dirs A) (fun _ => 1) (by
      intro v i; simp only [out_flip a];by_cases e : i∈dirs A v <;> simp [e])
    simpa [hn] using u
  have lower (v : Word X) : p+1 ≤ (dirs A v).card + zero A v*(p+1) := by
    by_cases m : dirs A v=∅
    · simp [zero,m]
    simpa [zero,m] using (stable_compression_puncture_blocks hn a).1 v (nonempty_iff_ne_empty.mpr m)
  have lo := sum_le_sum (s:=univ) (fun v _ => lower v)
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,←sum_mul] at lo
  have eq : (∑ v,(near A v).card)=Fintype.card X*(∑ v,zero A v) := by
    simp only [near,card_filter]
    change (∑ v,∑ i,zero A (flip i v))=_
    rw [sum_comm]
    simp_rw [flip_sum]
    simp
  refine (sum_eq_sum_iff_of_le (s:=univ) (fun v _ => mx v)).mp ?_ w (mem_univ _)
  apply le_antisymm (sum_le_sum (fun v _ => mx v))
  rw [sum_add_distrib,eq,hn,sum_const,card_univ,smul_eq_mul]
  linarith only [tot,lo]

end
end StablePuncture

open StablePuncture in

theorem stable_compression_punctures_perfect_code {X : Type*} [Fintype X] (H : Set (X → Bool))
    (p : ℕ) (hn : Fintype.card X=2*p+1)
    (h : ∀ w : X → Bool, ∀ i : X, ∃ g ∈ H, ∀ j, j≠i → g j=w j)
    (hs : has_stable_sample_compression H p) (w : X → Bool) :
    (w ∉ H ∧ ∀ i, flip i w ∈ H) ∨ (w ∈ H ∧ ∃! i : X, flip i w ∉ H) := by
  classical
  obtain ⟨A,a,f⟩ := getGood hn h hs
  have ne (v : Word X) (e : v ∈ H) : dirs A v ≠ ∅ := ((agreeAll hn a v (f v e)).1).ne_empty
  have full (v : Word X) (hv : v ∈ H) : (near A v).card=1 := by
    simpa [zero,ne v hv] using exactCover hn h a f v
  have m (v : Word X) (hv : v ∉ H) : dirs A v = ∅ := by
    by_contra u
    have s : (near A v).card=1 := by simpa [zero,u] using exactCover hn h a f v
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<(near A v).card by omega)
    exact ne _ (missing h v hv i) ((near_iff _ _ _).mp hi)
  by_cases hw : w ∈ H
  · obtain ⟨i,ei⟩ := card_eq_one.mp (full w hw)
    have hi : i ∈ near A w := by simp [ei]
    refine Or.inr ⟨hw,i,fun h' => ne _ h' ((near_iff _ _ _).mp hi),fun j hj => ?_⟩
    have mk := (near_iff A w j).mpr (m _ hj)
    rwa [ei,mem_singleton] at mk
  exact Or.inl ⟨hw,missing h w hw⟩
