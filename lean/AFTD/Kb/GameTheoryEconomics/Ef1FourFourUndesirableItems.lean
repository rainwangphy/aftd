import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourAvoidTwoItems
import AFTD.Kb.GameTheoryEconomics.Ef1FourBlockingWalks
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourLargerAssignedBundle

/-!
# ef1_four_four_undesirable_items

Topic: fair_division   Node: 4384741e8d0f

Provenance: original. Related work: Open Question 1, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. See also the discussion of four to seven agents in Section 6 of https://hexagonmath.org/2612.03439v2. Campaign on spare bundles for three known observers.

For any natural number m of items, take four arbitrary real-valued set functions v on subsets of the items. Suppose there are four designated items a,b,c,d, allowed to coincide, such that agent 3 gives a global maximum to every bundle avoiding all four. Agent 3 can value the remaining bundles arbitrarily up to this maximum. Then there is a complete assignment of the items to the four agents such that for every i and j agent i values its own bundle at least as much as j's, either directly or after deleting one item of their union from both bundles.
-/

namespace EfFullThree
open EfVacant EfWhole Finset
set_option maxHeartbeats 1100000

variable {m : ℕ} {v : TripleProfile m} {a b c : Fin m}
  {i j k : Fin 3} {D : Bag m}

structure Board (D : Bag m) (a b c : Fin m) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  mem : ∀ g, g ∈ D ↔ g ≠ a ∧ g ≠ b ∧ g ≠ c

lemma Board.swap (p : Board D a b c) : Board D a c b :=
  ⟨p.ac,p.ab,p.bc.symm,by intro g; rw [p.mem]; tauto⟩

lemma Board.rot (p : Board D a b c) : Board D b c a :=
  ⟨p.bc,p.ab.symm,p.ac.symm,by intro g; rw [p.mem]; tauto⟩

lemma Board.out (p : Board D a b c) : Outside (insert a D) b c := by
  intro g
  by_cases ga : g = a
  · subst g; simp [p.ab,p.ac]
  simp [ga,p.mem g]

lemma Board.del (p : Board D a b c) : Short D (insert a D) :=
  .inr ⟨a,mem_insert_self _ _,(erase_insert (by simp [p.mem a])).symm⟩

lemma pair_one (ac : a ≠ c) : Short {a} {a,c} :=
  .inr ⟨c,by simp,by simp [erase_insert_of_ne ac]⟩

lemma pair_two (ac : a ≠ c) : Short {c} {a,c} :=
  .inr ⟨a,by simp,(erase_insert (by simp [ac])).symm⟩

structure Block (v : TripleProfile m) (D : Bag m) : Prop where
  low : LowOne v
  nil : ¬ ∃ R, Available v ∅ R
  out : ¬ ∃ R, Available v D R

def strong (v : TripleProfile m) (D : Bag m) (i : Fin 3) (x : Fin m) :=
  v i ∅ ≤ v i {x} ∧ v i D ≤ v i {x}

def best (v : TripleProfile m) (D : Bag m) (i : Fin 3) (a b c : Fin m) :=
  strong v D i a ∧ v i {b} ≤ v i {a} ∧ v i {c} ≤ v i {a}

lemma reverse_best (t : best v D i a b c) : best v D i a c b :=
  ⟨t.1,t.2.2,t.2.1⟩

lemma singles (p : Board D a b c) (bl : Block v D)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (u : strong v D i a) (w : strong v D j b) (z : strong v D k c) : False := by
  apply bl.out
  exact seat ij ik jk D {a} {b} {c} (by simp [p.ab]) (by simp [p.ac]) (by simp [p.bc])
    (by intro g; simp [p.mem g])
    ⟨.inl u.2,fits_test p.ab (.inl u.1),fits_test p.ac (.inl u.1)⟩
    ⟨.inl w.2,fits_test p.ab.symm (.inl w.1),fits_test p.bc (.inl w.1)⟩
    ⟨.inl z.2,fits_test p.ac.symm (.inl z.1),fits_test p.bc.symm (.inl z.1)⟩

/- One observer receives the pair containing its favorite. The second
   receives the preferred remaining singleton. The third takes the better
   of D and the empty set. -/
lemma paired (p : Board D a b c) (bl : Block v D)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (t : best v D i a b c) (w : v j {c} ≤ v j {b})
    (u : v j D ≤ v j ∅ ∨ v j D ≤ v j {b}) (z : ¬ strong v D k c) : False := by
  have pa : Disjoint ({a,c} : Bag m) {b} := by simp [p.ab.symm,p.bc]
  have pd : Disjoint ({a,c} : Bag m) D := by simp [p.mem a,p.mem c]
  have bd : Disjoint ({b} : Bag m) D := by simp [p.mem b]
  have a0 : Test (v i) {a,c} ∅ := own (by simp) (pair_one p.ac) t.1.1
  have ad : Test (v i) {a,c} D := own pd (pair_one p.ac) t.1.2
  have ab : Test (v i) {a,c} {b} := own pa (pair_one p.ac) t.2.1
  have ba : Test (v j) {b} {a,c} := rival pa.symm (pair_two p.ac) w
  have bs : Test (v j) {b} D := by
    rcases u with u|u
    · exact own bd (one b) u
    exact .inl u
  rcases le_total (v k D) (v k ∅) with lo|hi
  · have cl : v k {c} ≤ v k ∅ :=
      (lt_of_not_ge fun h => z ⟨h, lo.trans h⟩).le
    apply bl.out
    exact seat ij ik jk D {a,c} {b} ∅ pa (by simp) (by simp)
      (by intro g; simp [p.mem g]; tauto)
      ⟨ad,ab,a0⟩ ⟨bs,ba,EfWhole.take _ _⟩
      ⟨.inl lo,rival (by simp) (pair_two p.ac) cl,leave _ _⟩
  · have cl : v k {c} ≤ v k D :=
      (lt_of_not_ge fun h => z ⟨hi.trans h,h⟩).le
    apply bl.nil
    exact seat ij ik jk ∅ {a,c} {b} D pa pd bd
      (by intro g; simp [p.mem g]; tauto)
      ⟨a0,ab,ad⟩ ⟨EfWhole.take _ _,ba,bs⟩
      ⟨.inl hi,rival pd.symm (pair_two p.ac) cl,rival bd.symm (one b) hi⟩

lemma not_strong (p : Board D a b c) (bl : Block v D)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (t : best v D i a b c) (w : v j {c} ≤ v j {b}) : ¬ strong v D j b := by
  intro u
  exact paired p bl ij ik jk t w (.inr u.2) (singles p bl ij ik jk t.1 u)

lemma neither (p : Board D a b c) (bl : Block v D)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (t : best v D i a b c) : ¬ strong v D j b ∧ ¬ strong v D j c := by
  rcases le_total (v j {c}) (v j {b}) with w|w
  · have n := not_strong p bl ij ik jk t w
    exact ⟨n,fun h => n ⟨h.1.trans w,h.2.trans w⟩⟩
  · have n := not_strong p.swap bl ij ik jk (reverse_best t) w
    exact ⟨fun h => n ⟨h.1.trans w,h.2.trans w⟩,n⟩

def Big (v : TripleProfile m) (D : Bag m) (i : Fin 3) (b c : Fin m) :=
  v i ∅ ≤ v i D ∧ v i {b} ≤ v i D ∧ v i {c} ≤ v i D

lemma forced (p : Board D a b c) (bl : Block v D)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (t : best v D i a b c) : Big v D j b c := by
  have n := neither p bl ij ik jk t
  have z := neither p bl ik ij jk.symm t
  have hi : v j ∅ ≤ v j D := by
    by_contra! l
    rcases le_total (v j {c}) (v j {b}) with w|w
    · exact paired p bl ij ik jk t w (.inl l.le) z.2
    exact paired p.swap bl ij ik jk (reverse_best t) w (.inl l.le) z.1
  exact ⟨hi,(lt_of_not_ge fun l => n.1 ⟨hi.trans l,l⟩).le,
    (lt_of_not_ge fun l => n.2 ⟨hi.trans l,l⟩).le⟩

/- If D is good enough for the first observer after erasing a, the other
   two must reject the same one of the two remaining singletons. -/
lemma try_join (p : Board D a b c) (bl : Block v D)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (t : Big v D i b c) (u : Fits v j b c) (w : Fits v k c b) : False := by
  apply bl.nil
  exact seat ij ik jk ∅ (insert a D) {b} {c}
    (free p.out) (free (flip p.out)) (by simp [p.bc])
    (by intro g; simp [p.mem g]; tauto)
    ⟨own (by simp) p.del t.1,own (free p.out) p.del t.2.1,
      own (free (flip p.out)) p.del t.2.2⟩
    ⟨EfWhole.take _ _,against bl.low bl.nil p.bc p.out j,fits_test p.bc u⟩
    ⟨EfWhole.take _ _,against bl.low bl.nil p.bc.symm (flip p.out) k,fits_test p.bc.symm w⟩

lemma reject (p : Board D a b c) (bl : Block v D)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (t : Big v D i b c) :
    (¬ Fits v j b c ∧ ¬ Fits v k b c) ∨ (¬ Fits v j c b ∧ ¬ Fits v k c b) := by
  by_cases h : Fits v j b c
  · have n := try_join p bl ij ik jk t h
    exact .inr ⟨fun e => try_join p bl ik ij jk.symm t (fit_swap n) e,n⟩
  exact .inl ⟨h,fun e => try_join p bl ik ij jk.symm t e (fit_swap h)⟩

lemma finish_join (p : Board D a b c) (bl : Block v D)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (t : best v D i a b c) (u : Big v D j b c) (w : Big v D k b c)
    (fi : ¬ Fits v i c b) (fk : ¬ Fits v k c b) : False := by
  have ic : v i {c} < v i ∅ := lt_of_not_ge fun h => fi (.inl h)
  have kb : v k ∅ < v k {b} := lt_of_not_ge fun h => fk (.inr h)
  have ca : Disjoint ({b,c} : Bag m) {a} := by simp [p.ab,p.ac]
  rcases le_total (v j {b,c}) (v j D) with lo|hi
  · have ai := bad_low bl.low bl.nil p.bc.symm (flip p.out) fi
    have ak := bad_low bl.low bl.nil p.bc.symm (flip p.out) fk
    have s : Disjoint (insert a D) {b,c} := by
      simp [p.ab.symm,p.ac.symm,p.mem b,p.mem c]
    apply bl.nil
    exact seat ij ik jk ∅ ∅ (insert a D) {b,c} (by simp) (by simp) s
      (by intro g; simp [p.mem g]; tauto)
      ⟨.inl le_rfl,.inl ai,rival (by simp) (pair_two p.bc) ic.le⟩
      ⟨own (by simp) p.del u.1,own (by simp) p.del u.1,own s p.del lo⟩
      ⟨own (by simp) (pair_one p.bc) kb.le,own (by simp) (pair_one p.bc) kb.le,
        own s.symm (pair_one p.bc) (ak.trans kb.le)⟩
  · have s : Disjoint ({b,c} : Bag m) D := by simp [p.mem b,p.mem c]
    have d : Disjoint D {a} := by simp [p.mem a]
    apply bl.nil
    exact seat ij ik jk ∅ {a} {b,c} D ca.symm d.symm s
      (by intro g; simp [p.mem g]; tauto)
      ⟨.inl t.1.1,rival ca.symm (pair_two p.bc) t.2.2,.inl t.1.2⟩
      ⟨.inl (u.1.trans hi),rival ca (one a) (u.1.trans hi),.inl hi⟩
      ⟨.inl w.1,rival d (one a) w.1,rival s.symm (pair_two p.bc) w.2.2⟩

lemma no_best (p : Board D a b c) (bl : Block v D)
    (i : Fin 3) (t : best v D i a b c) : False := by
  obtain ⟨j,k,ij,ik,jk⟩ := others i
  have u := forced p bl ij ik jk t
  have w := forced p bl ik ij jk.symm t
  rcases reject p bl ij.symm jk ik u with ⟨h,g⟩|⟨h,g⟩
  · exact finish_join p.swap bl ij ik jk (reverse_best t)
      ⟨u.1,u.2.2,u.2.1⟩ ⟨w.1,w.2.2,w.2.1⟩ h g
  exact finish_join p bl ij ik jk t u w h g

lemma no_strong (p : Board D a b c) (bl : Block v D)
    (i : Fin 3) : ¬ strong v D i a := by
  intro u
  rcases le_total (v i {b}) (v i {a}) with ba|ab
  · rcases le_total (v i {c}) (v i {a}) with ca|ac
    · exact no_best p bl i ⟨u,ba,ca⟩
    exact no_best p.rot.rot bl i ⟨⟨u.1.trans ac,u.2.trans ac⟩,ac,ba.trans ac⟩
  rcases le_total (v i {c}) (v i {b}) with cb|bc
  · exact no_best p.rot bl i ⟨⟨u.1.trans ab,u.2.trans ab⟩,cb,ab⟩
  exact no_best p.rot.rot bl i ⟨⟨u.1.trans (ab.trans bc),u.2.trans (ab.trans bc)⟩,
    ab.trans bc,bc⟩

lemma compatible (v : TripleProfile m) (i : Fin 3) (a b c : Fin m) :
    (Fits v i b c ∧ Fits v i c b) ∨ (Fits v i c a ∧ Fits v i a c) ∨
    (Fits v i a b ∧ Fits v i b a) := by
  have u := le_total (v i ∅) (v i {a})
  have w := le_total (v i ∅) (v i {b})
  have z := le_total (v i ∅) (v i {c})
  unfold Fits
  tauto

lemma no_mixed (p : Board D a b c) (bl : Block v D)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (t : Big v D i b c)
    (good : Fits v j b c ∧ Fits v j c b) : False := by
  rcases reject p bl ij ik jk t with h|h
  · exact h.1 good.1
  exact h.1 good.2

lemma low_D (p : Board D a b c) (bl : Block v D) (i : Fin 3) : v i D ≤ v i ∅ := by
  by_contra! gh
  have x : v i {a} ≤ v i D :=
    (lt_of_not_ge fun h => no_strong p bl i ⟨gh.le.trans h,h⟩).le
  have y : v i {b} ≤ v i D :=
    (lt_of_not_ge fun h => no_strong p.rot bl i ⟨gh.le.trans h,h⟩).le
  have z : v i {c} ≤ v i D :=
    (lt_of_not_ge fun h => no_strong p.rot.rot bl i ⟨gh.le.trans h,h⟩).le
  obtain ⟨j,k,ij,ik,jk⟩ := others i
  rcases compatible v j a b c with g|g|g
  · exact no_mixed p bl ij ik jk ⟨gh.le,y,z⟩ g
  · exact no_mixed p.rot bl ij ik jk ⟨gh.le,z,x⟩ g
  exact no_mixed p.rot.rot bl ij ik jk ⟨gh.le,x,y⟩ g

lemma low_all (p : Board D a b c) (bl : Block v D) (i : Fin 3) : v i {a} ≤ v i ∅ :=
  (lt_of_not_ge fun h => no_strong p bl i ⟨h,(low_D p bl i).trans h⟩).le

lemma impossible (p : Board D a b c) (bl : Block v D) : False := by
  apply bl.out
  have ad : Disjoint ({a} : Bag m) D := by simp [p.mem a]
  have bd : Disjoint ({b} : Bag m) D := by simp [p.mem b]
  have cd : Disjoint ({c} : Bag m) D := by simp [p.mem c]
  exact seat (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
    D {a} {b} {c} (by simp [p.ab]) (by simp [p.ac]) (by simp [p.bc])
    (by intro g; simp [p.mem g])
    ⟨own ad (one a) (low_D p bl 0),fits_test p.ab (.inr (low_all p.rot bl 0)),
      fits_test p.ac (.inr (low_all p.rot.rot bl 0))⟩
    ⟨own bd (one b) (low_D p bl 1),fits_test p.ab.symm (.inr (low_all p bl 1)),
      fits_test p.bc (.inr (low_all p.rot.rot bl 1))⟩
    ⟨own cd (one c) (low_D p bl 2),fits_test p.ac.symm (.inr (low_all p bl 2)),
      fits_test p.bc.symm (.inr (low_all p.rot bl 2))⟩

lemma whole_three (v : TripleProfile m) (a b c : Fin m)
    (h : ∃ R, Available v univ R) :
    ∃ X R, Available v X R ∧ a ∉ X ∧ b ∉ X ∧ c ∉ X := by
  by_cases ab : a = b
  · subst b
    obtain ⟨X,R,r,l,u⟩ := EfWhole.whole v a c h
    exact ⟨X,R,r,l,l,u⟩
  by_cases ac : a = c
  · subst c
    obtain ⟨X,R,r,l,u⟩ := EfWhole.whole v a b h
    exact ⟨X,R,r,l,u,l⟩
  by_cases bc : b = c
  · subst c
    obtain ⟨X,R,r,l,u⟩ := EfWhole.whole v a b h
    exact ⟨X,R,r,l,u,u⟩
  by_cases no : ∃ R, Available v ∅ R
  · obtain ⟨R,r⟩ := no
    exact ⟨∅,R,r,by simp,by simp,by simp⟩
  let D := ((univ.erase a).erase b).erase c
  have p : Board D a b c := ⟨ab,ac,bc,by intro g; simp [D]; tauto⟩
  have e : ∃ R, Available v D R := by
    by_contra u
    exact impossible p ⟨low_one h no,no,u⟩
  obtain ⟨R,r⟩ := e
  exact ⟨D,R,r,by simp [D],by simp [D],by simp [D]⟩

end EfFullThree

namespace EfFullThree
open EfVacant EfAnchor Finset

lemma thin {m : ℕ} (v : TripleProfile m) (D : Bag m) (size : D.card ≤ 4)
    (no : ¬ ∃ T, Available v univ T) :
    ∃ X T, Available v X T ∧ (X ∩ D).card ≤ 1 := by
  obtain ⟨R,ok,q⟩ := EfPair.strong v
  have h := EfPair.use_safe ok q
  by_cases small : (rest R ∩ D).card ≤ 1
  · exact ⟨_,_,h,small⟩
  obtain ⟨g,ng,large⟩ : ∃ g, g ∉ rest R ∧ D.card ≤ ((insert g (rest R)) ∩ D).card + 1 := by
    by_cases s : D ⊆ rest R
    · obtain ⟨g,ng⟩ : ∃ g, g ∉ rest R := by
        by_contra! all
        exact no ⟨R,eq_univ_of_forall all ▸ h⟩
      refine ⟨g,ng,?_⟩
      have := card_le_card (show D ⊆ insert g (rest R) ∩ D from
        subset_inter (s.trans (subset_insert _ _)) Subset.rfl)
      omega
    obtain ⟨g,gd,ng⟩ := not_subset.mp s
    refine ⟨g,ng,?_⟩
    have b : g ∉ rest R ∩ D := fun h => ng (mem_inter.mp h).1
    have e : insert g (rest R) ∩ D = insert g (rest R ∩ D) := by
      ext x
      simp only [mem_inter,mem_insert]
      by_cases hx : x = g
      · simp [hx,gd]
      simp [hx]
    rw [e,card_insert_of_notMem b]
    omega
  obtain ⟨X,T,a,⟨i,s⟩,_⟩ := EfPair.extend ok q no g ng
  refine ⟨X,T,a,?_⟩
  have d : Disjoint (X ∩ D) (insert g (rest R) ∩ D) :=
    disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right (inter_subset_left.trans s) (apart a i))
  have sum := card_le_card (show (X ∩ D) ∪ (insert g (rest R) ∩ D) ⊆ D from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint d] at sum
  omega

end EfFullThree

open EfVacant Finset in
theorem ef1_four_four_undesirable_items (m : ℕ) (v : Fin 4 → Finset (Fin m) → ℝ)
    (a b c d : Fin m)
    (best : ∀ X Y : Finset (Fin m), a ∉ X → b ∉ X → c ∉ X → d ∉ X → v 3 Y ≤ v 3 X) :
    ∃ f : Fin m → Fin 4, ∀ i j : Fin 4,
      let A : Fin 4 → Finset (Fin m) := fun k => univ.filter (fun g => f g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  apply (reindex v).mpr
  let w : TripleProfile m := fun i => v i.castSucc
  let D : Bag m := {a,b,c,d}
  have size : D.card ≤ 4 := by
    have e := card_insert_le a ({b,c,d} : Bag m)
    have f := card_insert_le b ({c,d} : Bag m)
    have g := card_insert_le c ({d} : Bag m)
    have p := card_singleton d
    dsimp [D]
    omega
  have thin : ∃ X T, Available w X T ∧ (X ∩ D).card ≤ 1 := by
    by_cases all : ∃ T, Available w univ T
    · obtain ⟨X,T,k,ha,hb,hc⟩ := EfFullThree.whole_three w a b c all
      refine ⟨X,T,k,?_⟩
      have sub : X ∩ D ⊆ {d} := by
        intro x hx
        obtain ⟨hX,hD⟩ := mem_inter.mp hx
        simp only [D,mem_insert,mem_singleton] at hD
        rcases hD with rfl | rfl | rfl | rfl <;> simp_all only [mem_singleton]
      simpa using card_le_card sub
    exact EfFullThree.thin w D size all
  obtain ⟨X,R,h,one⟩ := thin
  refine ⟨X,R,h,fun i => ?_⟩
  by_cases hit : (X ∩ D).Nonempty
  · obtain ⟨g,hg⟩ := hit
    have gone (x : Fin m) (hx : x ∈ D) : x ∉ X.erase g := by
      intro h
      obtain ⟨ne,xt⟩ := mem_erase.mp h
      exact ne (card_le_one.mp one _ (mem_inter.mpr ⟨xt,hx⟩) _ hg)
    exact .inr ⟨g,mem_union_left _ (mem_inter.mp hg).1,best _ _
      (gone a (by simp [D])) (gone b (by simp [D])) (gone c (by simp [D])) (gone d (by simp [D]))⟩
  have gone (x : Fin m) (hx : x ∈ D) : x ∉ X := fun h => hit ⟨x,mem_inter.mpr ⟨h,hx⟩⟩
  exact .inl (best _ _ (gone a (by simp [D])) (gone b (by simp [D]))
    (gone c (by simp [D])) (gone d (by simp [D])))
