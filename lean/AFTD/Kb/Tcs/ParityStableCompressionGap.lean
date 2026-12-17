import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.StableCompressionPunctureBlocks
import AFTD.Kb.Tcs.StableCompressionPuncturesPerfectCode
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.TraceNoClashTeachingOfStableCompression
import AFTD.Kb.Tcs.StableCompressionOfDomainCardLeTwoMul
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F

/-!
# parity_stable_compression_gap

Topic: learning   Node: 9fadae4f2c1f

Provenance: original. Related work: OP-3800. AFTD question motivated by arXiv:2612.23478, Lemma 39 and Theorem 2, and arXiv:2612.21318, Proposition 2. Every proper projection is full. Dropping one coordinate on the whole class is injective, so the paired-coordinate teaching rule works there as well. Counting all single flips gives the matching teaching lower bound. At zero, every neighbor is odd, violating the perfect-code obstruction to stability at p. Pairing the coordinates supplies size p+1.

For every p≥1 the class of even-weight binary words on a set of 2p+1 coordinates has projected no-clash teaching dimension exactly p and minimum stable compression size p+1. The projected teaching dimension is the maximum over coordinate subsets of the least budget allowing each distinct projected word a teaching set of coordinates such that two words differ on the union of their sets. A stable learner of size k predicts a total binary function extending each realizable labeled sample S. Some subset of at most k labeled examples in S preserves the entire prediction under every deletion of the other examples. Predictions may lie outside the class.
-/

open Finset
namespace StablePuncture
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {H : Set (Word X)}

lemma fullTeaching {p : ℕ} (T : Word X → Finset X) (b : ∀ w,(T w).card≤p)
    (n : ∀ v w, v≠w → ∃ i:X, (i∈T v ∨ i∈T w) ∧ v i ≠ w i) :
    Fintype.card X ≤ 2*p := by
  have e (w : Word X) (i : X) :
      1 ≤ (if i ∈ T w then 1 else 0)+(if i ∈ T (flip i w) then 1 else 0 : ℕ) := by
    have u : w≠flip i w := by
      intro h
      have z := congrFun h i
      rw [same] at z
      cases v : w i <;> simp [v] at z
    obtain ⟨j,t,v⟩ := n w _ u
    have h : j=i := by
      by_contra l
      exact v (other l w).symm
    subst j
    rcases t with t|t <;> simp [t]
  have f (i : X) : Fintype.card (Word X) ≤ 2*∑ w : Word X, if i∈T w then (1:ℕ) else 0 := by
    have u := sum_le_sum (s:=univ) (fun w _ => e w i)
    let g (w : Word X) := if i∈T w then (1:ℕ) else 0
    rw [sum_add_distrib] at u
    change (∑ _ : Word X,(1:ℕ)) ≤ (∑ w,g w)+(∑ w,g (flip i w)) at u
    rw [flip_sum,←two_mul] at u
    simpa [g] using u
  have h := sum_le_sum (s:=univ) (fun i _ => f i)
  rw [←mul_sum,sum_comm (s:=univ) (t:=univ) (f:=fun i w => if i∈T w then (1:ℕ) else 0)] at h
  have l : (∑ i : X, Fintype.card (Word X)) ≤ 2*(∑ _ : Word X,p) := by
    refine h.trans (Nat.mul_le_mul_left _ (sum_le_sum ?_))
    intro w _
    simpa using b w
  simp only [sum_const,card_univ,smul_eq_mul] at l
  apply le_of_mul_le_mul_right _ (show 0 < Fintype.card (Word X) from Fintype.card_pos)
  simpa [mul_assoc,mul_comm,mul_left_comm] using l

lemma traceLower {k : ℕ} (h : Extends H) (t : has_trace_no_clash_teaching H k) (i : X) :
    Fintype.card X-1 ≤ 2*k := by
  let U := (univ : Finset X).erase i
  have c : Fintype.card U=Fintype.card X-1 := by simp [U]
  have q (w : Word U) : w ∈ U.restrict '' H := by
    let z : Word X := fun j => if u : j∈U then w ⟨j,u⟩ else false
    obtain ⟨g,m,e⟩ := h z i
    refine ⟨g,m,?_⟩
    funext j
    change g j.1=w j
    rw [e _ (mem_erase.mp j.2).1]
    simp [z,j.2]
  obtain ⟨T,b,n⟩ := t U
  rw [←c]
  exact fullTeaching T (fun w => b w (q w)) (fun v w => n v (q v) w (q w))

lemma traceUpper {p : ℕ} (hn : Fintype.card X=2*p+1)
    (hx : ∀ w ∈ H, ∀ i : X, flip i w ∉ H) : has_trace_no_clash_teaching H p := by
  intro U
  obtain ⟨i,hi⟩ : ∃ i:X, i∈U → U=univ := by
    by_cases e : U=univ
    · obtain ⟨i,_⟩ := card_pos.mp (show 0<(univ:Finset X).card by rw [card_univ,hn];omega)
      exact ⟨i,fun _ => e⟩
    by_contra! l
    exact e (eq_univ_of_forall fun i => (l i).1)
  let V := U.erase i
  have b : Fintype.card V ≤ 2*p := by
    have q : V ⊂ (univ:Finset X) :=
      ⟨subset_univ _,fun e => notMem_erase i U (e (mem_univ i))⟩
    rw [Fintype.card_coe]
    have r := card_lt_card q
    rw [card_univ,hn] at r
    omega
  let F : Set (Word V) := Set.univ
  have st := stable_compression_of_domain_card_le_two_mul F p b
  let Z := (univ : Finset V)
  obtain ⟨T,tc,tn⟩ := trace_no_clash_teaching_of_stable_compression _ _ st Z
  let emb : V → U := fun j => ⟨j.1,(mem_erase.mp j.2).2⟩
  let E : Z → U := fun z => emb z.1
  let P (v : Word U) := Z.restrict (fun j => v (emb j))
  have q (v : Word U) : P v ∈ Z.restrict '' F := ⟨fun j => v (emb j),Set.mem_univ _,rfl⟩
  refine ⟨fun v => (T (P v)).image E,fun v _ => card_image_le.trans (tc _ (q v)),?_⟩
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ ne
  have m : P (U.restrict v) ≠ P (U.restrict w) := by
    intro e
    have g (j : X) (ju : j∈U) (ji : j≠i) : v j=w j :=
      congrFun e ⟨⟨j,mem_erase.mpr ⟨ji,ju⟩⟩,mem_univ _⟩
    apply ne
    funext j
    change v j.1=w j.1
    by_cases l : j.1=i
    · have hi' : U=univ := hi (l ▸ j.2)
      rw [l]
      by_contra z
      have q' : flip i v=w := by
        funext k
        by_cases h : k=i
        · subst k; rw [same];revert z;cases v i <;> cases w i <;> decide
        exact (other h _).trans (g k (by simp [hi']) h)
      exact hx _ hv i (q'.symm ▸ hw)
    exact g j.1 j.2 l
  obtain ⟨z,mem,diff⟩ := tn _ (q _) _ (q _) m
  exact ⟨E z,mem.imp (mem_image_of_mem _) (mem_image_of_mem _),diff⟩

end
end StablePuncture

open StablePuncture in

theorem parity_stable_compression_gap (X : Type*) [Fintype X] (p : ℕ)
    (hp : 1≤p) (hn : Fintype.card X=2*p+1) :
    let H : Set (X → Bool) := {w | Even (univ.filter fun i => w i = true).card}
    has_trace_no_clash_teaching H p ∧ (∀ k, has_trace_no_clash_teaching H k → p≤k) ∧
    has_stable_sample_compression H (p+1) ∧ ¬ has_stable_sample_compression H p := by
  classical
  intro H
  have t (w : Word X) (i : X) : flip i w ∈ H ↔ w ∉ H := by
    let D (v : Word X) := univ.filter fun j => v j=true
    have u (v : Word X) (h : v i=false) : (D (flip i v)).card=(D v).card+1 := by
      have e : D (flip i v)=insert i (D v) := by
        ext j
        by_cases m : j=i
        · simp [D,m,h]
        simp [D,m,other m]
      rw [e,card_insert_of_notMem (by simp [D,h])]
    change Even (D (flip i w)).card ↔ ¬Even (D w).card
    cases e : w i with
    | false => rw [u w e,Nat.even_add_one]
    | true =>
      have h := u (flip i w) (by simp [e])
      rw [twice] at h
      rw [h,Nat.even_add_one,not_not]
  have extd : Extends H := by
    intro w i
    by_cases hw : w ∈ H
    · exact ⟨w,hw,fun _ _ => rfl⟩
    exact ⟨flip i w,(t _ _).mpr hw,fun _ ne => other ne w⟩
  have z (w : Word X) (hw : w ∈ H) (i : X) : flip i w ∉ H := fun e => (t _ _).mp e hw
  refine ⟨traceUpper hn z,?_,stable_compression_of_domain_card_le_two_mul H _ (by omega),?_⟩
  · intro k s
    obtain ⟨i,_⟩ := card_pos.mp (show 0 < (univ:Finset X).card by rw [card_univ,hn];omega)
    have b := traceLower extd s i
    omega
  intro hs
  let w : Word X := fun _ => false
  have hw : w ∈ H := by simp [H,w]
  obtain ⟨i,_,u⟩ := ((stable_compression_punctures_perfect_code _ _ hn extd hs w).resolve_left
    (fun m => m.1 hw)).2
  have e : (univ : Finset X)={i} := by
    ext j
    exact iff_of_true (mem_univ _) (mem_singleton.mpr (u j (z w hw j)))
  have c := congrArg Finset.card e
  rw [card_univ,card_singleton] at c
  omega
