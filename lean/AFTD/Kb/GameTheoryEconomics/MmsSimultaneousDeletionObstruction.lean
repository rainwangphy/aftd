import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingExtension
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_simultaneous_deletion_obstruction

Topic: fair_division   Node: 553e4f08bfeb

Provenance: original. Related work: Private label preselection for OP-4106 IN-2732, motivated by the discrete reduction of arXiv:2612.31277 and the two-allocation argument of arXiv:2502.05141. See state/campaigns/subadditive_half_mms/session9.md. The intermediate questions are original.

For any finite set β of labels and any nonempty finite set τ of tests, both with decidable equality, take the ground set α = Option β × (β → τ). There exist a monotone self-dual winning rule W on the whole ground set, a winning set P, pairwise disjoint sets p indexed by β each disjoint from P, and, for each label e, a family E e indexed by τ of pairwise disjoint sets whose union is the whole ground set. For each e and each index i, every two wins S,T avoiding p e must meet on E e i, that is, the intersection of S with E e i is not disjoint from T.
-/

set_option maxHeartbeats 750000
namespace MmsFibers
open Finset
open scoped Classical
noncomputable section
variable {β τ : Type} [Fintype β] [Fintype τ] [DecidableEq β] [DecidableEq τ]

abbrev Good (β τ : Type) := Option β × (β → τ)
abbrev Pool (β τ : Type) := Finset (Good β τ)

def bank (o : Option β) : Pool β τ := univ.filter fun x => x.1 = o
def line (e : β) (i : τ) : Pool β τ := univ.filter fun x => x.2 e = i
def step (S : Pool β τ) (e : β) (i : τ) := bank (some e) ∪ (line e i ∩ S)

@[simp] lemma inBank {x : Good β τ} {o : Option β} : x ∈ bank o ↔ x.1 = o := by
  simp [bank]

@[simp] lemma inLine {x : Good β τ} {e : β} {i : τ} : x ∈ line e i ↔ x.2 e = i := by
  simp [line]

inductive Reach (X : Pool β τ) : Pool β τ → Prop
| start : Reach X X
| next {S : Pool β τ} {e : β} (prev : Reach X S)
    (free : Disjoint S (bank (some e))) (i : τ) : Reach X (step S e i)

variable {X Y S T : Pool β τ} {o : Option β} {F : Finset (Pool β τ)}

-- The original bank and all inserted banks still have a common
-- coordinate fiber. A previously inserted bank cannot be inserted again.
lemma fiber [Nonempty τ] (whole : bank o ⊆ X) (r : Reach X Y) :
    ∃ (K : Finset β) (f : β → τ), ∀ a : Option β, a = o ∨ (∃ b ∈ K, a = some b) →
      ∀ g : β → τ, (∀ b ∈ K, g b = f b) → (a,g) ∈ Y := by
  induction r with
  | start =>
    refine ⟨∅,fun _ => Classical.arbitrary τ,?_⟩
    intro a t g _
    exact whole (inBank.mpr (by simpa using t))
  | @next S e _ miss i ih =>
    obtain ⟨K,f,h⟩ := ih
    have n : e ∉ K := by
      intro m
      exact disjoint_left.mp miss (h (some e) (Or.inr ⟨e,m,rfl⟩) f (fun _ _ => rfl)) (inBank.mpr rfl)
    refine ⟨insert e K,Function.update f e i,?_⟩
    intro a t g p
    by_cases eq : a = some e
    · exact mem_union_left _ (inBank.mpr eq)
    refine mem_union_right _ (mem_inter.mpr ⟨inLine.mpr ?_,h _ ?_ _ ?_⟩)
    · simpa using p e (mem_insert_self _ _)
    · rcases t with l|⟨b,bm,v⟩
      · exact Or.inl l
      exact Or.inr ⟨b,(mem_insert.mp bm).resolve_left (by rintro rfl; exact eq v),v⟩
    intro b bm
    have k : b ≠ e := fun v => n (v ▸ bm)
    simpa [k] using p b (mem_insert_of_mem bm)

def Closed (A : Pool β τ → Prop) :=
  ∀ S, A S → ∀ e, Disjoint S (bank (some e)) → ∀ i : τ, A (step S e i)

lemma reachClosed (X : Pool β τ) : Closed (Reach X) :=
  fun _ r _ m i => .next r m i

lemma transfer {A : Pool β τ → Prop} (c : Closed A)
    (h : ∀ T, A T → ¬ Disjoint X T) (r : Reach X Y) : ∀ T, A T → ¬ Disjoint Y T := by
  induction r with
  | start => exact h
  | @next S e _ miss i ih =>
    intro T t sep
    have a : Disjoint T (bank (some e)) := sep.symm.mono_right subset_union_left
    apply ih _ (c T t e a i)
    refine disjoint_union_right.mpr ⟨miss,disjoint_left.mpr ?_⟩
    intro z s u
    exact disjoint_left.mp sep (mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp u).1,s⟩))
      (mem_inter.mp u).2

lemma compatible [Nonempty τ] (whole : bank o ⊆ X) (r : Reach X Y) (s : Reach X T) :
    ¬ Disjoint Y T := by
  refine transfer (reachClosed X) ?_ r T s
  intro U k d
  obtain ⟨K,f,h⟩ := fiber whole k
  exact disjoint_left.mp d (whole ((inBank (x:=(o,f))).mpr rfl)) (h o (Or.inl rfl) f (fun _ _ => rfl))

def admissible (F : Finset (Pool β τ)) :=
  Closed (fun S => S ∈ F) ∧ (∀ S ∈ F, ∀ T ∈ F, ¬ Disjoint S T) ∧ bank none ∈ F

lemma initial [Nonempty τ] : ∃ F : Finset (Pool β τ), admissible F := by
  let P : Pool β τ := bank none
  let F := univ.filter (Reach P)
  have iff (S) : S ∈ F ↔ Reach P S := by simp [F]
  refine ⟨F,?_,?_,(iff P).mpr .start⟩
  · exact fun S s e m i => (iff _).mpr (.next ((iff S).mp s) m i)
  exact fun S s T t => compatible (o:=none) (X:=P) Subset.rfl ((iff S).mp s) ((iff T).mp t)

lemma enlarge [Nonempty τ] (u : admissible F) (whole : bank o ⊆ X)
    (h : ∀ T ∈ F, ¬ Disjoint X T) :
    ∃ G : Finset (Pool β τ), admissible G ∧ F ⊆ G ∧ X ∈ G := by
  let G := F ∪ univ.filter (Reach X)
  have iff (S) : S ∈ G ↔ S ∈ F ∨ Reach X S := by simp [G]
  refine ⟨G,⟨?_,?_,mem_union_left _ u.2.2⟩,subset_union_left,(iff _).mpr (Or.inr .start)⟩
  · intro S s e m i
    exact (iff _).mpr (((iff _).mp s).imp (fun v => u.1 S v e m i) (fun v => .next v m i))
  intro S s T t
  rcases (iff S).mp s with a|a <;> rcases (iff T).mp t with b|b
  · exact u.2.1 S a T b
  · exact fun d => transfer u.1 h b S a d.symm
  · exact transfer u.1 h a T b
  exact compatible whole a b

lemma build [Nonempty τ] :
    ∃ W : Pool β τ → Prop, mms_self_dual univ W ∧ W (bank none) ∧
    ∀ e : β, ∀ i : τ, ∀ S T, W S → W T → Disjoint S (bank (some e)) →
      Disjoint T (bank (some e)) → ¬ Disjoint (S ∩ line e i) T := by
  obtain ⟨F0,u0⟩ := initial (β:=β) (τ:=τ)
  let A := univ.filter (admissible (β:=β) (τ:=τ))
  obtain ⟨F,w,maxF⟩ := exists_max_image A card ⟨F0,mem_filter.mpr ⟨mem_univ _,u0⟩⟩
  have u := (mem_filter.mp w).2
  have ne : (univ : Pool β τ).Nonempty := ⟨(none,fun _ => Classical.arbitrary τ),mem_univ _⟩
  obtain ⟨W,dual,up⟩ := mms_intersecting_extension ne (fun S => S ∈ F)
    (fun _ _ => subset_univ _) (fun S T s t => u.2.1 S s T t)
  have core (e : β) (S) (v : W S) (d : Disjoint S (bank (some e))) :
      ∃ T ∈ F, T ⊆ S := by
    let X := univ \ S
    have whole : bank (some e) ⊆ X := by
      intro z m
      exact mem_sdiff.mpr ⟨mem_univ _,fun k => disjoint_left.mp d k m⟩
    by_contra h
    have ok : ∀ T ∈ F, ¬ Disjoint X T := by
      intro T t sep
      apply h
      refine ⟨T,t,?_⟩
      intro z m
      exact Classical.byContradiction fun n =>
        disjoint_left.mp sep (mem_sdiff.mpr ⟨mem_univ _,n⟩) m
    obtain ⟨G,g,sub,q⟩ := enlarge u whole ok
    have eq : F = G := eq_of_subset_of_card_le sub (maxF G (mem_filter.mpr ⟨mem_univ _,g⟩))
    exact (dual.2 S).mp v (up X (eq.symm ▸ q))
  refine ⟨W,dual,up _ u.2.2,?_⟩
  intro e i S T s t l r z
  obtain ⟨U,k,g⟩ := core e S s l
  apply (dual.2 T).mp t
  apply dual.1 _ _ _ (up _ (u.1 U k e (l.mono_left g) i))
  intro x a
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro b
  rcases mem_union.mp a with m|m
  · exact disjoint_left.mp r b m
  exact disjoint_left.mp z (mem_inter.mpr ⟨g (mem_inter.mp m).2,(mem_inter.mp m).1⟩) b

end
end MmsFibers

theorem mms_simultaneous_deletion_obstruction (β τ : Type)
    [Fintype β] [Fintype τ] [DecidableEq β] [DecidableEq τ] [Nonempty τ] :
    let α := Option β × (β → τ)
    ∃ (W : Finset α → Prop) (P : Finset α) (p : β → Finset α)
      (E : β → τ → Finset α),
      mms_self_dual Finset.univ W ∧ W P ∧
      (∀ e, Disjoint (p e) P) ∧ (Pairwise fun e f => Disjoint (p e) (p f)) ∧
      (∀ e, Pairwise fun i j => Disjoint (E e i) (E e j)) ∧
      (∀ e, Finset.univ.biUnion (E e) = Finset.univ) ∧
      ∀ e i S T, W S → W T → Disjoint S (p e) → Disjoint T (p e) →
        ¬ Disjoint (S ∩ E e i) T := by
  classical
  intro α
  obtain ⟨W,h,p,r⟩ := MmsFibers.build (β:=β) (τ:=τ)
  refine ⟨W,MmsFibers.bank none,fun e => MmsFibers.bank (some e),MmsFibers.line,
    h,p,?_,?_,?_,?_,r⟩
  · intro e
    simp only [Finset.disjoint_left,MmsFibers.inBank]
    grind
  · intro e f n
    simp only [Finset.disjoint_left,MmsFibers.inBank]
    grind
  · intro e i j n
    simp only [Finset.disjoint_left,MmsFibers.inLine]
    grind
  intro e
  apply Finset.eq_univ_of_forall
  intro z
  exact Finset.mem_biUnion.mpr ⟨z.2 e,Finset.mem_univ _,MmsFibers.inLine.mpr rfl⟩
