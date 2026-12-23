import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeWaySwitches
import AFTD.Kb.GameTheoryEconomics.MmsThreeWayOffers
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_three_way_trials

Topic: fair_division   Node: 6b6651092267

Provenance: helper lemma. Orthogonal arrays and switching towards OP-4106, arXiv:2612.31277 §4, in the self-dual block formulation.

Let a finite set of trials be incident to equally many labels with no two distinct trials sharing more than one label. Each label requests a class of goods with a monotone self-dual rule. If each good belongs to at most three classes and the trial count is not divisible by three, some trial admits disjoint wins for every incident label.
-/

theorem mms_three_way_trials {V L α : Type} [Fintype V] [Fintype L] [Fintype α]
    [DecidableEq V] [DecidableEq L] [DecidableEq α]
    (E : V → L → Prop)
    (uniq : ∀ ⦃x y a b⦄, x ≠ y → E x a → E y a → E x b → E y b → a = b)
    (he : Fintype.card V = Fintype.card L) (hn : ¬ 3 ∣ Fintype.card V)
    (C : L → Finset α) (W : L → Finset α → Prop)
    (hw : ∀ l, mms_self_dual (C l) (W l))
    (hs : ∀ z, (Finset.univ.filter fun l => z ∈ C l).card ≤ 3) :
    ∃ x, ∃ X : L → Finset α, Pairwise (fun a b => Disjoint (X a) (X b)) ∧
      ∀ l, E x l → X l ⊆ C l ∧ W l (X l) := by
  classical
  let I := fun z => Finset.univ.filter fun l => z ∈ C l
  choose S p q size pp qq same comp cover cover' using
    fun z => mms_three_way_offers E uniq (I z) (hs z)
  let M := fun (d : V → L) (A : Finset (Finset V)) (x : V) (l : L) =>
    (C l).filter fun z => if S z ∈ A then q z (d x) x l else p z x l
  have dis (d A x) : Pairwise (fun a b => Disjoint (M d A x a) (M d A x b)) := by
    intro a b ne
    apply Finset.disjoint_left.mpr
    intro z h k
    have ha := (Finset.mem_filter.mp h).2
    have hb := (Finset.mem_filter.mp k).2
    by_cases h' : S z ∈ A
    · rw [if_pos h'] at ha hb
      exact ne (qq z _ _ _ _ ha hb)
    · rw [if_neg h'] at ha hb
      exact ne (pp z _ _ _ ha hb)
  have paired (l : L) (X Y : Finset α) (hc : ∀ z ∈ C l, z ∈ X ∨ z ∈ Y)
      (nx : ¬ W l X) : W l Y := by
    have wx : W l (C l \ X) := Classical.byContradiction fun t => nx (((hw l).2 X).mpr t)
    refine (hw l).1 _ _ ?_ wx
    intro z hz
    obtain ⟨h,k⟩ := Finset.mem_sdiff.mp hz
    exact (hc z h).resolve_left k
  by_contra h
  have fails (d A x) : ∃ a, E x a ∧ ¬ W a (M d A x a) := by
    by_contra! n
    exact h ⟨x,M d A x,dis d A x,fun a ha => ⟨Finset.filter_subset _ _,n a ha⟩⟩
  have unique (d A x y l) (a : E x l) (b : E y l) (u : ¬ W l (M d A x l))
      (v : ¬ W l (M d A y l)) : x = y := by
    by_contra ne
    apply v
    refine paired _ _ _ ?_ u
    intro z hz
    have hm : l ∈ I z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    simp only [M,Finset.mem_filter,hz,true_and]
    by_cases e : S z ∈ A
    · simpa only [if_pos e] using cover' z x y l (d x) (d y) ne a b hm
    · simpa only [if_neg e] using cover z x y l ne a b hm
  choose g hg ng using fails
  have bij (d A) : Function.Bijective (g d A) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,he⟩
    intro x y e
    exact unique d A x y (g d A y) (e ▸ hg d A x) (hg d A y) (e ▸ ng d A x) (ng d A y)
  have exactLoss (d A x l) (hl : E x l) (nl : ¬ W l (M d A x l)) : g d A x = l := by
    obtain ⟨y,e⟩ := (bij d A).2 l
    subst l
    exact congrArg (g d A) (unique _ _ _ _ _ hl (hg _ _ _) nl (ng _ _ _))
  have nv : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero
    fun h0 => hn (by rw [h0]; simp))
  let init : V → L := fun _ => Classical.choice (Fintype.card_pos_iff.mp
    (show 0 < Fintype.card L by rw [← he]; exact Fintype.card_pos_iff.mpr nv))
  let d := g init ∅
  let F := fun A => Equiv.ofBijective (g d A) (bij d A)
  have stable (A T x) (hx : ∀ z, S z = T → x ∉ T) : F A x = F (insert T A) x := by
    have eh : M d A x = M d (insert T A) x := by
      funext l
      ext z
      by_cases e : S z = T
      · have t := same z x (by rw [e]; exact hx z e) (d x) l
        simp only [M,Finset.mem_filter,Finset.mem_insert,t]
        simp [e]
      · simp [M,e]
    apply exactLoss d A x _ (hg d (insert T A) x)
    rw [eh]
    exact ng _ _ _
  apply hn
  apply mms_three_way_switches E uniq F (fun A x => hg d A x)
  · intro A T n
    refine ⟨?_,fun x hx => stable A T x (fun _ _ => hx)⟩
    by_contra hT
    exact n (Equiv.ext fun x => stable A T x fun z e => (hT (e ▸ size z)).elim)
  · intro x
    have e : F ∅ x = d x := by
      apply exactLoss _ _ _ _ (hg init ∅ x)
      simpa [M,d] using ng init ∅ x
    refine ⟨Finset.univ,?_⟩
    rw [e]
    intro eq
    have bad := ng d Finset.univ x
    change ¬ W (F Finset.univ x) (M d Finset.univ x (F Finset.univ x)) at bad
    rw [← eq] at bad
    apply bad
    refine paired (d x) (M init ∅ x (d x)) _ ?_ (ng init ∅ x)
    intro z hz
    simpa [M,hz] using comp z x (d x) (hg init ∅ x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
