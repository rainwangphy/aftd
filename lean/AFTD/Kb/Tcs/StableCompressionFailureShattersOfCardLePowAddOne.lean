import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.TraceNoClashTeachingOneStableTwo
import AFTD.Kb.Tcs.OrderedSampleRulesIffNoForkFamily
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# stable_compression_failure_shatters_of_card_le_pow_add_one

Topic: learning   Node: 329beb086a2f

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Work in a downward closed family of samples witnessing failure of ordered rules. At each split take a globally less frequent label. The extension counts are then exactly the binary tree lower bound at every nonempty subset of the chosen path. Subtracting counts for disjoint sets of required matches and mismatches gives every pattern on that path.

Let H be a class of binary functions on a finite set X, and k a natural number. Suppose H has at most 2^(k+1)+1 elements. If H has no stable learner of size k, some set U of k+1 coordinates is shattered, meaning every function U → Bool is the restriction of a member of H. A stable learner of size k predicts a total binary function extending each realizable labeled sample S. Some subset of at most k labeled examples in S preserves the entire prediction under every deletion of the other examples. Predictions may lie outside the class.
-/

open Finset SampleFork
namespace ForkTrace
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {H : Set (X → Bool)} {k : ℕ} {D : Finset (Sample X)}

structure Tree (H : Set (X → Bool)) (k : ℕ) (D : Finset (Sample X)) : Prop where
  down : Down D
  seen : ∀ C∈D, is_realizable_sample H C
  step : ∀ C∈D, C.card≤k → Fork D C

lemma tree_of_failure (bad : ¬has_stable_sample_compression H k) :
    ∃ D : Finset (Sample X), Tree H k D ∧ ∅ ∈ D := by
  obtain ⟨D,⟨C,c⟩,d,r,f⟩ := SampleFork.closed (H:=H) (k:=k)
    (by rintro ⟨L,a,b⟩; exact bad (TraceTeachingStable.stable_of_rules H k L a b))
  exact ⟨D,⟨d,r,f⟩,d C c _ (empty_subset _)⟩

lemma quota (t : Tree H k D) {C : Sample X} (h : C∈D) (m : C.card≤k+1) :
    2^(k+1-C.card) ≤ (versions H C).ncard :=
  (SampleFork.rich D t.seen t.step _ C h (by omega)).1

lemma partition (H : Set (X → Bool)) (C : Sample X) (x : X) (v : Bool) :
    (versions H (insert (x,v) C)).ncard + (versions H (insert (x,!v) C)).ncard =
    (versions H C).ncard := by
  have mem (w : X → Bool) (b : Bool) :
      w ∈ versions H (insert (x,b) C) ↔ w ∈ versions H C ∧ w x=b := by
    simp [versions,Matches,and_comm,and_left_comm]
  rw [← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  · congr 1
    ext w
    simp only [Set.mem_union,mem]
    cases w x <;> cases v <;> simp
  · apply Set.disjoint_left.mpr
    intro w hw hw'
    have e := ((mem w _).mp hw).2.symm.trans ((mem w _).mp hw').2
    cases v <;> contradiction

def Tight (H : Set (X → Bool)) (k : ℕ) (C : Sample X) :=
  (versions H C).ncard = 2^(k+1-C.card)

lemma extend_tight (t : Tree H k D) {C : Sample X} {x : X} {b : Bool}
    (n : ∀ v : Bool, (x,v) ∉ C) (m : ∀ v : Bool, insert (x,v) C ∈ D)
    (l : C.card ≤ k) (q : Tight H k C) : Tight H k (insert (x,b) C) := by
  have z (v : Bool) : (insert (x,v) C).card = C.card+1 := card_insert_of_notMem (n _)
  have a := quota t (m b) (by rw [z]; omega)
  have d := quota t (m (!b)) (by rw [z]; omega)
  have e := partition H C x b
  unfold Tight at *
  rw [z] at a d ⊢
  rw [q,show k+1-C.card=k+1-(C.card+1)+1 by omega,pow_succ] at e
  omega

def Sharp (H : Set (X → Bool)) (k : ℕ) (P : Sample X) :=
  ∀ B : Sample X, B ⊆ P → B.Nonempty → Tight H k B

lemma sharp_step (t : Tree H k D) (N : H.ncard ≤ 2^(k+1)+1)
    (C : Sample X) (m : C ∈ D) (l : C.card ≤ k) (r : Sharp H k C) :
    ∃ e : X × Bool, e∉C ∧ insert e C ∈ D ∧ Sharp H k (insert e C) := by
  obtain ⟨x,h⟩ := t.step _ m l
  have aux (A : Sample X) (ha : A ⊆ C) (v : Bool) : insert (x,v) A ∈ D :=
    t.down _ (h v).2 _ (insert_subset_insert _ ha)
  have lo (v : Bool) : 2^k ≤ (versions H {(x,v)}).ncard := by
    simpa using quota t (aux ∅ (empty_subset _) v) (by simp)
  have z := partition H ∅ x false
  have v0 : versions H ∅ = H := by ext; simp [versions,Matches]
  rw [v0] at z
  rw [pow_succ] at N
  obtain ⟨b,b0⟩ : ∃ b : Bool, Tight H k {(x,b)} := by
    simp only [Tight,card_singleton,Nat.add_sub_cancel]
    simp only [Bool.not_false,insert_empty_eq] at z
    have := lo true
    have := lo false
    by_cases a : (versions H {(x,true)}).ncard = 2^k
    · exact ⟨true,a⟩
    exact ⟨false,by omega⟩
  refine ⟨(x,b),(h b).1,(h b).2,?_⟩
  intro B sub ne
  by_cases i : (x,b)∈B
  · have u : B.erase (x,b) ⊆ C :=
      fun _ m => (mem_insert.mp (sub (mem_of_mem_erase m))).resolve_left (mem_erase.mp m).1
    rw [←insert_erase i]
    rcases (B.erase (x,b)).eq_empty_or_nonempty with e|e
    · rwa [e]
    exact extend_tight t (fun v hv => (h v).1 (u hv)) (aux _ u)
      ((card_le_card u).trans l) (r _ u e)
  exact r _ (fun _ a => (mem_insert.mp (sub a)).resolve_left (fun he => i (he ▸ a))) ne

lemma sharp_leaf (t : Tree H k D) (emp : ∅ ∈ D) (N : H.ncard ≤ 2^(k+1)+1) :
    ∃ P ∈ D, P.card = k+1 ∧ Sharp H k P := by
  suffices ∀ d ≤ k+1, ∃ P∈D, P.card = d ∧ Sharp H k P from this _ le_rfl
  intro d
  induction d with
  | zero =>
    exact fun _ => ⟨∅,emp,rfl,fun B s h => False.elim (h.ne_empty (subset_empty.mp s))⟩
  | succ d ih =>
    intro hd
    obtain ⟨C,m,c,q⟩ := ih (by omega)
    obtain ⟨e,n,u,z⟩ := sharp_step t N C m (by omega) q
    exact ⟨_,u,by rw [card_insert_of_notMem n,c],z⟩

def cell (H : Set (X → Bool)) (B W : Sample X) : Set (X → Bool) :=
  {w ∈ versions H B | ∀ e ∈ W, w e.1 ≠ e.2}

lemma counts (t : Tree H k D) (P : Sample X) (hp : P∈D)
    (size : P.card=k+1) (sh : Sharp H k P)
    (W B : Sample X) (w : W ⊆ P) (b : B ⊆ P) (d : Disjoint B W) :
    2^(k+1-(B.card+W.card)) ≤ (cell H B W).ncard ∧
    (B.Nonempty → (cell H B W).ncard = 2^(k+1-(B.card+W.card))) := by
  induction W using Finset.induction_on generalizing B with
  | empty =>
    have ec : cell H B ∅ = versions H B := by ext; simp [cell]
    rw [ec,card_empty,add_zero]
    exact ⟨quota t (t.down _ hp _ b) (by have := card_le_card b; omega), sh B b⟩
  | @insert e W m ih =>
    obtain ⟨u,v⟩ := insert_subset_iff.mp w
    obtain ⟨n,d'⟩ := disjoint_insert_right.mp d
    have sub := insert_subset u b
    have ds : Disjoint (insert e B) W := disjoint_insert_left.mpr ⟨m,d'⟩
    have l := card_le_card (union_subset sub v)
    rw [card_union_of_disjoint ds,card_insert_of_notMem n,size] at l
    have a := ih B v b d'
    have c := (ih _ v sub ds).2 (insert_nonempty _ _)
    have sum : (cell H B (insert e W)).ncard + (cell H (insert e B) W).ncard =
        (cell H B W).ncard := by
      rw [←Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
      · congr 1
        ext g
        by_cases he : g e.1=e.2 <;> simp [cell,versions,Matches,he]
      · apply Set.disjoint_left.mpr
        intro g h j
        exact h.2 e (mem_insert_self _ _) (j.1.2 e (mem_insert_self _ _))
    rw [card_insert_of_notMem n,show B.card+1+W.card=B.card+(W.card+1) by omega] at c
    rw [card_insert_of_notMem m]
    rw [show k+1-(B.card+W.card)=k+1-(B.card+(W.card+1))+1 by omega,pow_succ] at a
    exact ⟨by omega,fun h => by have := a.2 h;omega⟩

lemma full (t : Tree H k D) (P : Sample X) (hp : P∈D)
    (size : P.card=k+1) (sh : Sharp H k P) :
    ∃ U : Finset X, U.card=k+1 ∧ U.restrict '' H = Set.univ := by
  obtain ⟨h,_,agree⟩ := t.seen _ hp
  let U := P.image Prod.fst
  refine ⟨U,?_,Set.eq_univ_of_forall ?_⟩
  · refine (card_image_of_injOn ?_).trans size
    intro e he f hf eq
    exact Prod.ext eq ((agree _ he).symm.trans ((congrArg h eq).trans (agree _ hf)))
  intro g
  let f := fun x : X => if i : x ∈ U then g ⟨x,i⟩ else false
  let B := P.filter (fun e => f e.1=e.2)
  have u := (counts t P hp size sh (P \ B) B sdiff_subset (filter_subset _ _) disjoint_sdiff_self_right).1
  obtain ⟨w,⟨a,b⟩,c⟩ := (Set.ncard_pos (Set.toFinite _)).mp (lt_of_lt_of_le (by positivity) u)
  refine ⟨w,a,?_⟩
  funext x
  obtain ⟨e,he,hx⟩ := mem_image.mp x.2
  have wf : w e.1 = f e.1 := by
    by_cases z : f e.1=e.2
    · exact (b e (mem_filter.mpr ⟨he,z⟩)).trans z.symm
    have ne := c e (mem_sdiff.mpr ⟨he,fun m => z (mem_filter.mp m).2⟩)
    revert ne z
    cases w e.1 <;> cases f e.1 <;> cases e.2 <;> simp
  change w x.val=g x
  rw [hx] at wf
  simpa [f,x.property] using wf

end
end ForkTrace

theorem stable_compression_failure_shatters_of_card_le_pow_add_one {X : Type*} [Fintype X]
    (H : Set (X → Bool)) (k : ℕ) (N : H.ncard ≤ 2^(k+1)+1)
    (bad : ¬has_stable_sample_compression H k) :
    ∃ U : Finset X, U.card=k+1 ∧ U.restrict '' H = Set.univ := by
  classical
  obtain ⟨D,t,m⟩ := ForkTrace.tree_of_failure bad
  obtain ⟨P,p,h,s⟩ := ForkTrace.sharp_leaf t m N
  exact ForkTrace.full t P p h s
