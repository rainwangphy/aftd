import AFTD.Prelude

/-!
# mms_three_way_switches

Topic: fair_division   Node: 5ec97a8bfed9

Provenance: helper lemma. Switching argument on orthogonal arrays towards the five-agent case of OP-4106, arXiv:2612.31277 §4. The bijection records the unique unsatisfied label at each trial.

Let V be a finite set of trials, each incident to some labels. Two distinct trials share at most one label. A switch setting is a collection of subsets of V and selects a bijective assignment of incident labels to trials. Switching on S has no effect, or changes the assignment only in S with S of size at most three. If every trial can change its assigned label compared to the empty setting, then the number of trials is divisible by three.
-/

namespace MmsSwitch

variable {V L : Type} [DecidableEq V] {E : V → L → Prop}
    (uniq : ∀ ⦃x y a b⦄, x ≠ y → E x a → E y a → E x b → E y b → a = b)

include uniq in
theorem cycle {f g : V ≃ L} (hf : ∀ x, E x (f x)) (hg : ∀ x, E x (g x))
    {S : Finset V} (hs : S.card ≤ 3) (off : ∀ x ∉ S, f x = g x)
    (x : V) (hx : f x ≠ g x) :
    ∃ y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S = {x,y,z} ∧
      f x = g y ∧ f y = g z ∧ f z = g x := by
  classical
  have inside (u) (h : f u ≠ g u) : u ∈ S :=
    Classical.byContradiction fun h' => h (off u h')
  obtain ⟨y,hy⟩ := g.surjective (f x)
  have xy : x ≠ y := fun h => hx (by rw [← hy,h])
  have ny : f y ≠ g y := fun h => xy (f.injective (hy.symm.trans h.symm))
  obtain ⟨z,hz⟩ := g.surjective (f y)
  have yz : y ≠ z := fun h => ny (by rw [← hz,h])
  have nz : f z ≠ g z := fun h => yz (f.injective (hz.symm.trans h.symm))
  have xz : x ≠ z := by
    intro h
    subst z
    exact hx (uniq xy (hf x) (by rw [← hy]; exact hg y) (hg x) (by rw [hz]; exact hf y))
  have sub : ({x,y,z} : Finset V) ⊆ S := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact inside _ hx
    · exact inside _ ny
    · exact inside _ nz
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa [xy,xz,yz] using hs)
  refine ⟨y,z,xy,xz,yz,eq.symm,hy.symm,hz.symm,?_⟩
  obtain ⟨w,hw⟩ := g.surjective (f z)
  have nw : f w ≠ g w := by
    intro h
    have zw := f.injective (hw.symm.trans h.symm)
    exact nz (by rw [← hw,zw])
  have hmem := inside w nw
  rw [← eq] at hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with rfl|e|e
  · exact hw.symm
  · exact (xz (f.injective (hy.symm.trans ((congrArg g e.symm).trans hw)))).elim
  · exact (nz (hw.symm.trans (congrArg g e))).elim

include uniq in
theorem full {f g : V ≃ L} (hf : ∀ x, E x (f x)) (hg : ∀ x, E x (g x))
    {S : Finset V} (hs : S.card ≤ 3) (off : ∀ x ∉ S, f x = g x)
    (ne : f ≠ g) : S.card = 3 ∧ ∀ x ∈ S, f x ≠ g x := by
  classical
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ g x := by
    by_contra! ht
    exact ne (Equiv.ext ht)
  obtain ⟨y,z,xy,xz,yz,eq,p,q,r⟩ := cycle uniq hf hg hs off x hx
  refine ⟨Finset.card_eq_three.mpr ⟨x,y,z,xy,xz,yz,eq⟩,?_⟩
  intro u hu
  rw [eq] at hu
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact hx
  · exact fun h => xy (f.injective (p.trans h.symm))
  · exact fun h => yz (f.injective (q.trans h.symm))

include uniq in
theorem rigid {f g u v : V ≃ L} (hf : ∀ x, E x (f x)) (hg : ∀ x, E x (g x))
    (hu : ∀ x, E x (u x)) (hv : ∀ x, E x (v x))
    {S : Finset V} (hs : S.card ≤ 3) (off : ∀ x ∉ S, f x = g x)
    (off' : ∀ x ∉ S, u x = v x) (x : V) (hx : f x ≠ g x)
    (a : f x = u x) (b : g x = v x) : ∀ t ∈ S, f t = u t := by
  classical
  obtain ⟨y,z,xy,xz,yz,eq,p,q,r⟩ := cycle uniq hf hg hs off x hx
  obtain ⟨j,k,xj,xk,jk,eq',p',q',r'⟩ := cycle uniq hu hv hs off' x
    (by rwa [← a,← b])
  have jy : j = y := by
    have hm : j ∈ ({x,y,z} : Finset V) := by rw [← eq,eq']; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact (xj h.symm).elim
    · exact h
    · subst j
      exact (hx (uniq xz (hf x) (by rw [a,p']; exact hv z)
        (hg x) (by rw [← r]; exact hf z))).elim
  subst j
  have kz : k = z := by
    have hm : k ∈ ({x,y,z} : Finset V) := by rw [← eq,eq']; simp
    simpa [Ne.symm xk,Ne.symm jk] using hm
  subst k
  intro t ht
  rw [eq] at ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact a
  · exact uniq yz (hf _) (by rw [q]; exact hg _) (hu _) (by rw [q']; exact hv _)
  · exact r.trans (b.trans r'.symm)

end MmsSwitch

theorem mms_three_way_switches {V L : Type} [Fintype V] [DecidableEq V]
    (E : V → L → Prop)
    (uniq : ∀ ⦃x y a b⦄, x ≠ y → E x a → E y a → E x b → E y b → a = b)
    (f : Finset (Finset V) → V ≃ L)
    (valid : ∀ A x, E x (f A x))
    (step : ∀ A S, f A ≠ f (insert S A) →
      S.card ≤ 3 ∧ ∀ x ∉ S, f A x = f (insert S A) x)
    (moves : ∀ x, ∃ A, f ∅ x ≠ f A x) : 3 ∣ Fintype.card V := by
  classical
  have info (A S) (n : f A ≠ f (insert S A)) :=
    MmsSwitch.full uniq (valid A) (valid _) (step A S n).1 (step A S n).2 n
  have same (A S) (x) (hx : x ∉ S) : f A x = f (insert S A) x := by
    by_cases n : f A = f (insert S A)
    · rw [n]
    · exact (step A S n).2 _ hx
  have outside (A S T) (n : f A ≠ f (insert S A)) (st : S ≠ T)
      (ht : T.card ≤ 3) : ∃ x ∈ S, x ∉ T := by
    by_contra! no
    exact st (Finset.eq_of_subset_of_card_le (fun _ h => no _ h)
      (ht.trans (info A S n).1.ge))
  have base (A : Finset (Finset V)) (S) (n : f A ≠ f (insert S A)) :
      f ∅ ≠ f {S} := by
    induction A using Finset.induction_on with
    | empty => exact n
    | @insert T A h ih =>
      have st : S ≠ T := by
        intro e
        subst T
        simp at n
      apply ih
      intro he
      by_cases ht : T.card ≤ 3
      · obtain ⟨x,hx,xt⟩ := outside _ _ _ n st ht
        apply (info _ _ n).2 x hx
        rw [Finset.insert_comm S T,← same A T _ xt,← same (insert S A) T _ xt,he]
      · have fixed (B) : f B = f (insert T B) :=
          Classical.byContradiction fun ne => ht (step _ _ ne).1
        exact n (by rw [Finset.insert_comm S T,← fixed A,← fixed (insert S A),he])
  let B := Finset.univ.filter fun S => f ∅ ≠ f {S}
  have pair : (B : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT st
    have ns : f ∅ ≠ f (insert S ∅) := (Finset.mem_filter.mp hS).2
    have nt : f ∅ ≠ f (insert T ∅) := (Finset.mem_filter.mp hT).2
    obtain ⟨x,hx,xt⟩ := outside ∅ S T ns st (step _ _ nt).1
    have a := same ∅ T x xt
    have b : f (insert S ∅) x = f (insert S (insert T ∅)) x := by
      rw [Finset.insert_comm S T]
      exact same _ _ _ xt
    have off (y) (hy : y ∉ S) := same (insert T ∅) S y hy
    have eq := MmsSwitch.rigid uniq (valid ∅) (valid (insert S ∅)) (valid (insert T ∅))
      (valid (insert S (insert T ∅))) (step _ _ ns).1 (step _ _ ns).2 off x
      ((info _ _ ns).2 x hx) a b
    exact Finset.disjoint_left.mpr fun y ys yt => (info _ _ nt).2 y yt (eq y ys)
  have cov : B.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨A,hA⟩ := moves x
    by_contra h
    apply hA
    clear hA
    induction A using Finset.induction_on with
    | empty => rfl
    | @insert S A _ ih =>
      refine ih.trans ?_
      by_cases he : f A = f (insert S A)
      · rw [he]
      exact same A S x fun hx => h (Finset.mem_biUnion.mpr
        ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,base _ _ he⟩,hx⟩)
  have count : Fintype.card V = B.card * 3 := by
    rw [← Finset.card_univ,← cov,Finset.card_biUnion pair]
    calc
      _ = ∑ _S ∈ B, 3 := Finset.sum_congr rfl fun S hS =>
        (info ∅ S (Finset.mem_filter.mp hS).2).1
      _ = _ := by simp
  exact ⟨B.card,by rw [count,Nat.mul_comm]⟩
