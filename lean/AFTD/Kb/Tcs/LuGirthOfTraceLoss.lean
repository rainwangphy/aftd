import AFTD.Prelude
import AFTD.Kb.Tcs.LuGirthOfTracePair
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.Tcs.LuTraceDegreeFilter
import AFTD.Kb.Tcs.LuPrimeFibreGcdCount
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuPrefixMonicMass
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.G

/-!
# lu_girth_of_trace_loss

Topic: graphs   Node: 9a3b07ed6689

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. A quantitative sufficient condition. The required uniform next determinant bound remains open.

In the setting of lu_girth_of_trace_pair take all full-degree points with their dual elements and admissible roots at fixed K. Let B(r) be the set passing the first r Hankel tests in both directions, and L(r) those in B(r) with the next determinant zero in the forward direction. If B(0) is nonempty and 4|L(r)|≤|B(r)| for every r<floor((n−2)/2), then the graph has girth 2n and at least a proportion 2^(-floor((n−2)/2)) of the starts pass both half runs.
-/

namespace LUMoment
open Polynomial Finset Classical LUCount LUPoly LUCurve LUExact LUFlag LUMark
noncomputable section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {n r : ℕ} {K : F}

abbrev Point (F E : Type) := E × E × E × F

def admissible (n : ℕ) (K : F) (p : Point F E) : Prop :=
  let (x,w,y,z) := p
  x≠0 ∧ (minpoly F x).natDegree=compressedWidth n ∧ Dual F (compressedWidth n) x w ∧
    origin n K z ∧ x^(n%2)*y*(x^(n/2)-y)=algebraMap F E K

def opposite (n : ℕ) (p : Point F E) : Point F E :=
  let (x,w,y,z) := p
  (x,w,x^(n/2)-y,-z)

def sequenceAt (n : ℕ) (p : Point F E) : ℕ → F :=
  let (x,w,y,z) := p
  moment F x w (sample n x y z)

def both (n r : ℕ) (K : F) (E : Type) [Field E] [Fintype E] [Algebra F E] :=
  (univ : Finset (Point F E)).filter fun p =>
    admissible n K p ∧ regular (sequenceAt n p) r ∧ regular (sequenceAt n (opposite n p)) r

def nextMinor (A : ℕ → F) (r : ℕ) := (hankel A (r%2) (r/2+1)).det

def lost (n r : ℕ) (K : F) (E : Type) [Field E] [Fintype E] [Algebra F E] :=
  (both n r K E).filter fun p => nextMinor (sequenceAt n p) r=0

lemma advance {A : ℕ → F} (h : regular A r) (k : nextMinor A r≠0) : regular A (r+1) := by
  unfold nextMinor at k
  constructor
  · intro b hb
    by_cases t : b≤(r+1)/2
    · exact h.1 b t
    rwa [show r%2=0 by omega,show r/2+1=b by omega] at k
  · intro b hb
    by_cases t : b≤ r/2
    · exact h.2 b t
    rwa [show r%2=1 by omega,show r/2+1=b by omega] at k

lemma backward (p : Point F E) : opposite n (opposite n p)=p := by
  rcases p with ⟨x,w,y,z⟩
  simp [opposite]

lemma keep {p : Point F E} (hp : p∈both n r K E) : opposite n p∈both n r K E := by
  obtain ⟨d,h,g⟩ := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_univ _,?_,g,by rw [backward];exact h⟩
  rcases p with ⟨x,w,y,z⟩
  obtain ⟨hx,hd,hw,hz,hy⟩ := d
  exact ⟨hx,hd,hw,⟨fun e => by rw [hz.1 e,neg_zero],fun e => by rw [neg_mul_neg,hz.2 e]⟩,LUExact.dual hy⟩

lemma step_bound (n r : ℕ) (K : F) (E : Type) [Field E] [Fintype E] [Algebra F E] :
    (both n r K E).card ≤ (both n (r+1) K E).card + 2*(lost n r K E).card := by
  have sub : both n r K E ⊆ both n (r+1) K E ∪
      (lost n r K E ∪ (lost n r K E).image (opposite n)) := by
    intro p hp
    by_cases h : nextMinor (sequenceAt n p) r=0
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩))
    by_cases u : nextMinor (sequenceAt n (opposite n p)) r=0
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨_,mem_filter.mpr ⟨keep hp,u⟩,backward p⟩))
    obtain ⟨d,a,b⟩ := (mem_filter.mp hp).2
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,d,advance a h,advance b u⟩)
  apply (card_le_card sub).trans
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add le_rfl
    ((card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le)))

end
end LUMoment

open Polynomial LUMoment LUMark Finset Classical in
theorem lu_girth_of_trace_loss {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (h2 : (2:F)≠0) {n k : ℕ} (hn : 5≤ n) (hk : 2≤k)
    (hkn : k+4=2*n ∨ k+5=2*n) {K : F} (hK : K≠0)
    (he : Module.finrank F E=compressedWidth n)
    (seed : (both n 0 K E).Nonempty)
    (loss : ∀ r < (n-2)/2, 4*(lost n r K E).card ≤ (both n r K E).card) :
    (lazebnik_ustimenko_lambda_graph F k).girth=2*n ∧
      (both n 0 K E).card ≤ 2^((n-2)/2)*(both n ((n-2)/2) K E).card := by
  have vol (r : ℕ) (h : r ≤ (n-2)/2) : (both n 0 K E).card ≤ 2^r*(both n r K E).card := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ,mul_assoc]
      apply (ih (by omega)).trans
      apply Nat.mul_le_mul_left
      have bound := step_bound n r K E
      have := loss r h
      omega
  have t := vol _ le_rfl
  refine ⟨?_,t⟩
  have q := (card_pos.mpr seed).trans_le t
  have pos : 0<(both n ((n-2)/2) K E).card := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at q;omega
  obtain ⟨⟨x,w,y,z⟩,hp⟩ := card_pos.mp pos
  obtain ⟨⟨hx,hd,hw,hz,hy⟩,l,u⟩ := (mem_filter.mp hp).2
  exact lu_girth_of_trace_pair h2 hn hk hkn hK he hd hx hw hz hy l u
