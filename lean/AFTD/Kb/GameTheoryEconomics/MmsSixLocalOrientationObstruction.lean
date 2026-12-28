import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_six_local_orientation_obstruction

Topic: fair_division   Node: 98d30084b053

Provenance: helper lemma. IN-3213, OP-4106. Test of the route from mms_five_self_dual_rainbow to subadditive_half_mms. See state/campaigns/subadditive_half_mms/six_transitions.md. Compare arXiv:2502.05141 and arXiv:2612.31277 section 4.

There exist eight mutually disjoint nonempty slots grouped as three A, three B, two C and three further rows D,E,F, each with six disjoint classes with monotone self-dual rules. No union of an A, B and C slot leaves disjoint wins for D,E,F. Yet for any ordered pair of such unions, either every D label rejects the first union augmented by the part of the second in any E class or every E label rejects the analogous offers with D columns. For two specified disjoint unions every D offer fails in both directions.
-/

theorem mms_six_local_orientation_obstruction :
    let α := (Fin 3 ⊕ Fin 3 ⊕ Fin 2) × Fin 6
    ∃ (A B : Fin 3 → Finset α) (C : Fin 2 → Finset α)
      (D E F : Fin 6 → Finset α) (W V R : Fin 6 → Finset α → Prop),
    let T := fun a b c => A a ∪ B b ∪ C c
    (∀ a, (A a).Nonempty) ∧ (∀ b, (B b).Nonempty) ∧ (∀ c, (C c).Nonempty) ∧
    Pairwise (fun a b => Disjoint (A a) (A b)) ∧
    Pairwise (fun a b => Disjoint (B a) (B b)) ∧
    Pairwise (fun a b => Disjoint (C a) (C b)) ∧
    (∀ a b, Disjoint (A a) (B b)) ∧ (∀ a c, Disjoint (A a) (C c)) ∧
    (∀ b c, Disjoint (B b) (C c)) ∧
    Pairwise (fun i j => Disjoint (D i) (D j)) ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧
    Pairwise (fun i j => Disjoint (F i) (F j)) ∧
    (∀ i, mms_self_dual (D i) (W i)) ∧ (∀ j, mms_self_dual (E j) (V j)) ∧
    (∀ k, mms_self_dual (F k) (R k)) ∧
    (∀ a b c i j k X Y Z,
      Disjoint (T a b c) X → Disjoint (T a b c) Y → Disjoint (T a b c) Z →
      Disjoint X Y → Disjoint X Z → Disjoint Y Z → W i X → V j Y → R k Z → False) ∧
    (∀ a b c a' b' c',
      (∀ i j, ¬ W i (T a b c ∪ (T a' b' c' ∩ E j))) ∨
      (∀ j i, ¬ V j (T a b c ∪ (T a' b' c' ∩ D i)))) ∧
    (∀ i j, ¬ W i (T 0 0 0 ∪ (T 1 1 1 ∩ E j)) ∧
      ¬ W i (T 1 1 1 ∪ (T 0 0 0 ∩ E j))) := by
  let I := Fin 3 ⊕ Fin 3 ⊕ Fin 2
  let α := I × Fin 6
  let slot := fun z : I => Finset.univ.filter fun x : α => x.1 = z
  let A := fun a : Fin 3 => slot (.inl a)
  let B := fun b : Fin 3 => slot (.inr (.inl b))
  let C := fun c : Fin 2 => slot (.inr (.inr c))
  let T := fun a b c => A a ∪ B b ∪ C c
  let token := fun (a : Fin 3) (i : Fin 6) => ((Sum.inl a, i) : α)
  let label := fun a i => ({token a i} : Finset α)
  let vote := fun a i (S : Finset α) => token a i ∈ S
  have nonempty (z : I) : (slot z).Nonempty :=
    ⟨(z,0), Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have sep {z w : I} (h : z ≠ w) : Disjoint (slot z) (slot w) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact h ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have internal (a) : Pairwise fun i j => Disjoint (label a i) (label a j) := by
    intro i j h
    simp [label,token,h]
  have valid (a i) : mms_self_dual (label a i) (vote a i) := by
    refine ⟨fun _ _ h hx => h hx, ?_⟩
    intro S
    simp [vote,label]
  have inside (a i b c) : token a i ∈ T a b c :=
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩))
  have silent {d e a : Fin 3} (de : d ≠ e) (da : d ≠ a)
      (b : Fin 3) (c : Fin 2) (U : Finset α) (i j : Fin 6) :
      ¬ vote d i (T a b c ∪ (U ∩ label e j)) := by
    simp [vote,T,A,B,C,slot,label,token,α,I,de,da]
  refine ⟨A,B,C,label 2,label 0,label 1,vote 2,vote 0,vote 1,
    fun _ => nonempty _, fun _ => nonempty _, fun _ => nonempty _,
    fun a b h => sep (by simp [I,h]), fun a b h => sep (by simp [I,h]),
    fun a b h => sep (by simp [I,h]), fun _ _ => sep (by simp [I]),
    fun _ _ => sep (by simp [I]), fun _ _ => sep (by simp [I]),
    internal _,internal _,internal _,valid _,valid _,valid _,?_,?_,?_⟩
  · intro a b c i j k X Y Z hx hy hz _ _ _ wx vy rz
    fin_cases a
    · exact Finset.disjoint_left.mp hy (inside 0 j b c) vy
    · exact Finset.disjoint_left.mp hz (inside 1 k b c) rz
    · exact Finset.disjoint_left.mp hx (inside 2 i b c) wx
  · intro a b c a' b' c'
    by_cases h : 2 = a
    · exact .inr (silent (by decide : (0 : Fin 3) ≠ 2) (by omega : (0 : Fin 3) ≠ a)
        b c (T a' b' c'))
    · exact .inl (silent (by decide : (2 : Fin 3) ≠ 0) h b c (T a' b' c'))
  · intro i j
    exact ⟨silent (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
      0 0 (T 1 1 1) i j,
      silent (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
      1 1 (T 0 0 0) i j⟩
