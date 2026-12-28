import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourDisjointSpare
import AFTD.Kb.GameTheoryEconomics.Ef1FourLargerAssignedBundle
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_avoid_two_items

Topic: fair_division   Node: 4e2b1c9e00d8

Provenance: original. Related work: Open Question 1, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. See also the discussion of four to seven agents in Section 6 of https://hexagonmath.org/2612.03439v2. Campaign on spare bundles for three known observers.

For m items a bundle is a subset of the item set. Take three arbitrary real-valued set functions v on bundles. A seating, written Available v X R, is a partition into four labeled slots, possibly empty. The three observers take distinct slots with respective bundles R i, the spare slot holds X, and each observer passes EF1 against every slot. The observer values the rival at most as much as their own slot, either directly or after deleting one item of their union from both sides. A shortening is the bundle itself or that bundle minus one item. For every m, every such profile v and any two items a,b (which may coincide), there are X,R with Available v X R in which neither a nor b belongs to X. The two items need not be assigned to the same observer.
-/

namespace EfPair
open Finset EfVacant EfAnchor
set_option maxHeartbeats 1200000
variable {m : ℕ} {v : TripleProfile m} {P D X Y : Bag m} {R : Row m}

def Safe (v : TripleProfile m) (R : Row m) : Prop :=
  (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
    (∀ i j, i ≠ j → ∀ Z, Z ⊂ R j → v i Z ≤ v i (R i))

lemma strong (v : TripleProfile m) :
    ∃ R, Safe v R ∧ ∀ i Z, Z ⊆ rest R → v i Z ≤ v i (R i) := by
  classical
  let F : Finset (Row m) := univ.filter (Safe v)
  have start : Safe v (fun _ => ∅) := by
    refine ⟨by simp,?_⟩
    exact fun _ _ _ _ h => False.elim (h.2 (empty_subset _))
  obtain ⟨R,hr,top⟩ := exists_max_image F (fun T => ∑ i, v i (T i))
    ⟨_,mem_filter.mpr ⟨mem_univ _,start⟩⟩
  obtain ⟨d,ok⟩ := (mem_filter.mp hr).2
  refine ⟨R,⟨d,ok⟩,?_⟩
  by_contra! bad
  let L := (rest R).powerset.filter (fun Z => ∃ i, v i (R i) < v i Z)
  obtain ⟨k,B,b,gt⟩ := bad
  obtain ⟨A,ha,mi⟩ := exists_min_image L card
    ⟨B,mem_filter.mpr ⟨mem_powerset.mpr b,k,gt⟩⟩
  obtain ⟨ar,t,rise⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp ar
  have ed i := disjoint_of_subset_left sub (rest_free R i)
  let T : Row m := fun i => if i = t then A else R i
  have up (i) : v i (R i) ≤ v i (T i) := by
    by_cases e : i = t
    · subst i; simpa [T] using rise.le
    simp [T,e]
  have new : Safe v T := by
    constructor
    · intro i j ne
      by_cases e : i = t
      · subst i; simpa [T,Ne.symm ne] using ed j
      by_cases e' : j = t
      · subst j; simpa [T,e] using (ed i).symm
      simpa [T,e,e'] using d i j ne
    intro i j ij Z hz
    refine le_trans ?_ (up i)
    by_cases e : j = t
    · rw [show T j = A from if_pos e] at hz
      by_contra! h
      exact (not_le.mpr (card_lt_card hz)) (mi Z (mem_filter.mpr
        ⟨mem_powerset.mpr (hz.1.trans sub),i,h⟩))
    rw [show T j = R j from if_neg e] at hz
    exact ok i j ij Z hz
  have gain : v t (R t) < v t (T t) := by simpa [T] using rise
  exact not_lt.mpr (top T (mem_filter.mpr ⟨mem_univ _,new⟩))
    (sum_lt_sum (fun i _ => up i) ⟨t,mem_univ _,gain⟩)

lemma use_safe (ok : Safe v R) (q : ∀ i Z, Z ⊆ rest R → v i Z ≤ v i (R i)) :
    Available v (rest R) R := by
  apply complete ok.1 (fun i => .inl (q i _ Subset.rfl))
  intro i j
  by_cases e : i = j
  · subst j; exact .inl le_rfl
  by_cases h : (R j).Nonempty
  · obtain ⟨g,hg⟩ := h
    exact (test_iff (ok.1 _ _ e)).mpr (.inl ⟨_,.inr ⟨g,hg,rfl⟩,ok.2 _ _ e _ (erase_ssubset hg)⟩)
  rw [not_nonempty_iff_eq_empty.mp h]
  exact .inl (q _ _ (empty_subset _))

/-- Insert the designated bundle strictly below the threshold class in each order. -/
noncomputable def alt (v : TripleProfile m) (P D : Bag m) : TripleProfile m := fun i Z =>
  if Z = D then level v P D i
  else if level v P D i ≤ v i Z then v i Z + 1 else v i Z

lemma jump (i : I) {A : Bag m} (na : A ≠ D) (h : level v P D i ≤ v i A) :
    alt v P D i D < alt v P D i A := by
  simp only [alt,ite_true,if_neg na,if_pos h]
  linarith

lemma lift_le (i : I) {A B : Bag m} (na : A ≠ D) (nb : B ≠ D)
    (h : v i A ≤ v i B) : alt v P D i A ≤ alt v P D i B := by
  simp only [alt,if_neg na,if_neg nb]
  split_ifs <;> linarith

lemma restore (dn : D.Nonempty) (h : Plan (alt v P D) D D R) : Plan v P D R := by
  let w := alt v P D
  have floor (i) : level v P D i ≤ v i (R i) := by
    by_cases e : R i = D
    · rw [e]; exact min_le_right _ _
    by_contra! low
    have hi := h.floor i
    rw [level,min_self] at hi
    simp only [alt,ite_true,if_neg e,if_neg (not_le.mpr low)] at hi
    exact (not_le.mpr low) hi
  refine ⟨h.apart,h.held,floor,?_⟩
  intro i j ne nn
  obtain ⟨Z,z,l⟩ := h.safe i j ne nn
  have d : Disjoint D (R j) := by
    obtain ⟨k,hk⟩ := h.held
    rw [← hk]
    exact h.apart _ _ (by rintro rfl; exact ne hk)
  have nz : Z ≠ D := by
    have sub : Z ⊆ R j := by
      rcases z with rfl|⟨_,_,rfl⟩
      · exact Subset.rfl
      exact erase_subset _ _
    intro eq
    obtain ⟨g,hg⟩ := dn
    exact disjoint_left.mp d hg (sub (eq.symm ▸ hg))
  refine ⟨Z,z,?_⟩
  by_contra! gt
  have high := (floor i).trans gt.le
  by_cases e : R i = D
  · rw [e] at l
    exact not_le.mpr (jump i nz high) l
  simp only [alt,if_neg nz,if_neg e,if_pos high,if_pos (floor i)] at l
  linarith

lemma not_eq (dn : D.Nonempty) (d : Disjoint D X) : X ≠ D := by
  obtain ⟨g,hg⟩ := dn
  rintro rfl
  exact disjoint_left.mp d hg hg

lemma pair_plan {i j : I} (dn : D.Nonempty) (ij : i ≠ j)
    (dx : Disjoint D X) (dy : Disjoint D Y) (xy : Disjoint X Y)
    (x : level v P D i ≤ v i X) (y : level v P D j ≤ v j Y)
    (a : ∀ Z, Z ⊂ Y → v i Z ≤ v i X) (b : ∀ Z, Z ⊂ X → v j Z ≤ v j Y) :
    ∃ T, Plan v P D T := by
  by_contra no
  have np : ¬ ∃ T, Plan (alt v P D) D D T := by
    rintro ⟨T,hT⟩
    exact no ⟨T,restore dn hT⟩
  have nx := not_eq dn dx
  have ny := not_eq dn dy
  rcases alternatives np ij dx dy xy (jump i nx x) (jump j ny y) with
    ⟨_,Z,z,gt⟩|⟨_,Z,z,gt⟩
  · exact (not_lt.mpr (lift_le i (not_eq dn (disjoint_of_subset_right z.1 dy)) nx
      (a Z z))) gt
  exact (not_lt.mpr (lift_le j (not_eq dn (disjoint_of_subset_right z.1 dx)) ny
    (b Z z))) gt


lemma place (_dn : D.Nonempty) (sh : Short P D)
    (no : ¬ ∃ T, Available v univ T) (start : ∃ R, Plan v P D R) :
    ∃ X T, Available v X T ∧ (∃ i, D ⊆ T i) ∧
      (∀ i Z, Z ⊆ X → v i Z ≤ v i (T i)) ∧
      ∀ i j, ∃ Z, Short Z (T j) ∧ v i Z ≤ v i (T i) := by
  by_cases h : Offers v D
  · obtain ⟨X,T,a,⟨i,s⟩,q,k⟩ := force_anchor h no
    exact ⟨X,T,a,⟨i,s.1⟩,q,k⟩
  obtain ⟨X,T,a,_,⟨i,e⟩,q,k⟩ := optimize sh h start
  exact ⟨X,T,a,⟨i,e.symm.subset⟩,q,k⟩

lemma extend (ok : Safe v R)
    (quiet : ∀ i Z, Z ⊆ rest R → v i Z ≤ v i (R i))
    (no : ¬ ∃ T, Available v univ T) (g : Fin m) (ng : g ∉ rest R) :
    ∃ X T, Available v X T ∧ (∃ i, insert g (rest R) ⊆ T i) ∧
      (∀ i Z, Z ⊆ X → v i Z ≤ v i (T i)) ∧
      ∀ i j, ∃ Z, Short Z (T j) ∧ v i Z ≤ v i (T i) := by
  let D := insert g (rest R)
  have dn := insert_nonempty g (rest R)
  have sh : Short (rest R) D := .inr ⟨g,mem_insert_self _ _,(erase_insert ng).symm⟩
  have two : ∃ i j, i ≠ j ∧ g ∉ R i ∧ g ∉ R j := by
    by_cases h : g ∈ R 0
    · exact ⟨1,2,by decide,disjoint_left.mp (ok.1 0 1 (by decide)) h,
        disjoint_left.mp (ok.1 0 2 (by decide)) h⟩
    by_cases k : g ∈ R 1
    · exact ⟨0,2,by decide,h,disjoint_left.mp (ok.1 1 2 (by decide)) k⟩
    exact ⟨0,1,by decide,h,k⟩
  obtain ⟨i,j,ij,gi,gj⟩ := two
  have low (t) : level v (rest R) D t ≤ v t (R t) :=
    (min_le_left _ _).trans (quiet t _ Subset.rfl)
  exact place dn sh no (pair_plan dn ij
    (disjoint_insert_left.mpr ⟨gi,rest_free R i⟩)
    (disjoint_insert_left.mpr ⟨gj,rest_free R j⟩) (ok.1 i j ij)
    (low i) (low j) (ok.2 i j ij) (ok.2 j i ij.symm))

lemma away {a b : Fin m} (ok : Safe v R)
    (quiet : ∀ i Z, Z ⊆ rest R → v i Z ≤ v i (R i))
    (no : ¬ ∃ T, Available v univ T)
    (g : Fin m) (ng : g ∉ rest R) (ha : a ∈ insert g (rest R)) (hb : b ∈ insert g (rest R)) :
    ∃ X T, Available v X T ∧ a ∉ X ∧ b ∉ X := by
  obtain ⟨X,T,h,⟨i,s⟩,_⟩ := extend ok quiet no g ng
  exact ⟨X,T,h,disjoint_right.mp (apart h i) (s ha),
    disjoint_right.mp (apart h i) (s hb)⟩

lemma proper (v : TripleProfile m) (a b : Fin m) (no : ¬ ∃ T, Available v univ T) :
    ∃ X T, Available v X T ∧ a ∉ X ∧ b ∉ X := by
  obtain ⟨R,ok,q⟩ := strong v
  have h := use_safe ok q
  by_cases x : a ∈ rest R
  · by_cases y : b ∈ rest R
    · obtain ⟨g,ng⟩ : ∃ g, g ∉ rest R := by
        by_contra! all
        exact no ⟨R,eq_univ_of_forall all ▸ h⟩
      exact away ok q no g ng (mem_insert_of_mem x) (mem_insert_of_mem y)
    exact away ok q no b y (mem_insert_of_mem x) (mem_insert_self _ _)
  by_cases y : b ∈ rest R
  · exact away ok q no a x (mem_insert_self _ _) (mem_insert_of_mem y)
  exact ⟨_,R,h,x,y⟩

end EfPair

namespace EfWhole
open Finset EfVacant
set_option maxHeartbeats 1200000

variable {m : ℕ} {v : TripleProfile m} {a b : Fin m}
  {i j k : Fin 3} {D : Bag m}

lemma others (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k :=
  (by decide : ∀ r : Fin 3, ∃ s t : Fin 3, r ≠ s ∧ r ≠ t ∧ s ≠ t) i

lemma seat (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (P A B C : Bag m)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (rest : ∀ g, g ∈ P ↔ g ∉ A ∧ g ∉ B ∧ g ∉ C)
    (ha : Test (v i) A P ∧ Test (v i) A B ∧ Test (v i) A C)
    (hb : Test (v j) B P ∧ Test (v j) B A ∧ Test (v j) B C)
    (hc : Test (v k) C P ∧ Test (v k) C A ∧ Test (v k) C B) :
    ∃ R, Available v P R := by
  have all (r : Fin 3) : r = i ∨ r = j ∨ r = k :=
    (by decide : ∀ x y z t : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      t = x ∨ t = y ∨ t = z) i j k r ij ik jk
  let T : Fin 3 → Bag m := fun r => if r = i then A else if r = j then B else C
  have ti : T i = A := by simp [T]
  have tj : T j = B := by simp [T, Ne.symm ij]
  have tk : T k = C := by simp [T, Ne.symm ik, Ne.symm jk]
  have h : P = EfAnchor.rest T := by
    ext g
    rw [rest]
    simp only [EfAnchor.rest, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a0,b0,c0⟩ r
      rcases all r with rfl|rfl|rfl
      · rwa [ti]
      · rwa [tj]
      · rwa [tk]
    · exact fun z => ⟨by simpa [ti] using z i, by simpa [tj] using z j,
        by simpa [tk] using z k⟩
  refine ⟨T, ?_⟩
  rw [h]
  apply EfAnchor.complete
  · intro r s ne
    rcases all r with rfl|rfl|rfl <;> rcases all s with rfl|rfl|rfl <;>
      simp only [ti,tj,tk] <;>
      first | exact (ne rfl).elim | exact ab | exact ac | exact bc | exact ab.symm |
        exact ac.symm | exact bc.symm
  · intro r
    rw [← h]
    rcases all r with rfl|rfl|rfl
    · rw [ti]; exact ha.1
    · rw [tj]; exact hb.1
    · rw [tk]; exact hc.1
  · intro r s
    rcases all r with rfl|rfl|rfl <;> rcases all s with rfl|rfl|rfl <;>
      simp only [ti,tj,tk] <;>
      first | exact .inl le_rfl | exact ha.2.1 | exact ha.2.2 | exact hb.2.1 |
        exact hb.2.2 | exact hc.2.1 | exact hc.2.2

lemma own {u : Bag m → ℝ} {X Y Z : Bag m} (d : Disjoint X Y)
    (s : Short Z X) (b : u Y ≤ u Z) : Test u X Y :=
  (test_iff d).mpr (.inr ⟨Z,s,b⟩)

lemma rival {u : Bag m → ℝ} {X Y Z : Bag m} (d : Disjoint X Y)
    (s : Short Z Y) (b : u Z ≤ u X) : Test u X Y :=
  (test_iff d).mpr (.inl ⟨Z,s,b⟩)

lemma one (x : Fin m) : Short ∅ {x} :=
  .inr ⟨x,by simp,by simp⟩

lemma take (u : Bag m → ℝ) (x : Fin m) : Test u {x} ∅ :=
  own (by simp) (one x) le_rfl

lemma leave (u : Bag m → ℝ) (x : Fin m) : Test u ∅ {x} :=
  rival (by simp) (one x) le_rfl

def LowOne (v : TripleProfile m) := ∀ (i : Fin 3) (x : Fin m),
  v i (univ.erase x) < v i ∅

lemma low_one (h : ∃ R, Available v univ R) (no : ¬ ∃ R, Available v ∅ R) :
    LowOne v := by
  obtain ⟨R,r⟩ := h
  have e (t) : R t = ∅ :=
    eq_empty_of_forall_notMem fun g hg => disjoint_left.mp (apart r t) (mem_univ g) hg
  intro t x
  by_contra! hi
  have pass (j) : Test (v t) univ (R j) := by
    rw [e]
    exact own (by simp) (.inr ⟨x,mem_univ x,rfl⟩) hi
  obtain ⟨T,a0,_⟩ := EfAnchor.swap r t pass
  rw [e] at a0
  exact no ⟨T,a0⟩

lemma single (low : LowOne v) (x : Fin m) : ∃ R, Available v (univ.erase x) R := by
  refine seat (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
    _ {x} ∅ ∅ (by simp) (by simp) (by simp) (by simp)
    ⟨own (by simp) (one x) (low 0 x).le,take _ _,take _ _⟩
    ⟨.inl (low 1 x).le,leave _ _,.inl le_rfl⟩
    ⟨.inl (low 2 x).le,leave _ _,.inl le_rfl⟩

def Outside (D : Bag m) (a b : Fin m) := ∀ x, x ∈ D ↔ x ≠ a ∧ x ≠ b

lemma flip (d : Outside D a b) : Outside D b a := by
  intro x
  rw [d x, and_comm]

lemma free (d : Outside D a b) : Disjoint D {a} := by
  simp [d a]

lemma dominant (low : LowOne v) (no : ¬ ∃ R, Available v ∅ R)
    (ab : a ≠ b) (d : Outside D a b) (hi : v i ∅ ≤ v i D) :
    v i D < v i {a} := by
  by_contra! le
  have s : Short D (univ.erase a) := by
    refine .inr ⟨b,by simp [Ne.symm ab],?_⟩
    ext x
    simp [d x, and_comm]
  obtain ⟨j,k,ij,ik,jk⟩ := others i
  apply no
  refine seat ij ik jk ∅ (univ.erase a) {a} ∅ (by simp) (by simp) (by simp)
    (by intro g; simp) ⟨own (by simp) s hi,own (by simp) s le,own (by simp) s hi⟩
    ⟨take _ _,own (by simp) (one a) (low j a).le,take _ _⟩
    ⟨.inl le_rfl,.inl (low k a).le,leave _ _⟩

def Fits (v : TripleProfile m) (i : Fin 3) (a b : Fin m) :=
  v i ∅ ≤ v i {a} ∨ v i {b} ≤ v i ∅

lemma fit_swap (f : ¬ Fits v i a b) : Fits v i b a :=
  .inl (lt_of_not_ge fun h => f (.inr h)).le

lemma fits_test (ab : a ≠ b) (f : Fits v i a b) : Test (v i) {a} {b} := by
  rcases f with x|y
  · exact rival (by simp [ab]) (one b) x
  · exact own (by simp [ab]) (one a) y

lemma against (low : LowOne v) (no : ¬ ∃ R, Available v ∅ R)
    (ab : a ≠ b) (d : Outside D a b) (i : Fin 3) : Test (v i) {a} D := by
  rcases le_total (v i D) (v i ∅) with l|u
  · exact own (free d).symm (one a) l
  · exact .inl (dominant low no ab d u).le

lemma match_pair (low : LowOne v) (no : ¬ ∃ R, Available v ∅ R)
    (ab : a ≠ b) (d : Outside D a b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (fi : Fits v i a b) (fj : Fits v j b a) (lk : v k D ≤ v k ∅) :
    ∃ R, Available v D R := by
  refine seat ij ik jk D {a} {b} ∅ (by simp [ab]) (by simp) (by simp)
    (by intro g; simp [d g])
    ⟨against low no ab d i,fits_test ab fi,take _ _⟩
    ⟨against low no (Ne.symm ab) (flip d) j,fits_test (Ne.symm ab) fj,take _ _⟩
    ⟨.inl lk,leave _ _,leave _ _⟩

lemma bad_low (low : LowOne v) (no : ¬ ∃ R, Available v ∅ R)
    (ab : a ≠ b) (d : Outside D a b) (fi : ¬ Fits v i a b) : v i D ≤ v i ∅ := by
  by_contra! big
  exact fi (.inl (big.le.trans (dominant low no ab d big.le).le))

lemma both_reject (low : LowOne v) (no : ¬ ∃ R, Available v ∅ R)
    (ab : a ≠ b) (d : Outside D a b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (fi : ¬ Fits v i a b) (fj : ¬ Fits v j a b) : ∃ R, Available v D R := by
  have li := bad_low low no ab d fi
  have lj := bad_low low no ab d fj
  by_cases fk : Fits v k a b
  · exact match_pair low no ab d ik.symm jk.symm ij fk (fit_swap fi) lj
  have lk := bad_low low no ab d fk
  have ib : v i ∅ < v i {b} := lt_of_not_ge fun e => fi (.inr e)
  have ja : v j {a} < v j ∅ := lt_of_not_ge fun e => fj (.inl e)
  have ka : v k {a} < v k ∅ := lt_of_not_ge fun e => fk (.inl e)
  have sa : Short {a} {a,b} := .inr ⟨b,by simp,by simp [erase_insert_of_ne ab]⟩
  have sb : Short {b} {a,b} := .inr ⟨a,by simp,(erase_insert (by simp [ab])).symm⟩
  have dis : Disjoint ({a,b} : Bag m) D := by simp [d a,d b]
  refine seat ij ik jk D {a,b} ∅ ∅ (by simp) (by simp) (by simp)
    (by intro g; simp [d g])
    ⟨own dis sb (li.trans ib.le),own (by simp) sb ib.le,own (by simp) sb ib.le⟩
    ⟨.inl lj,rival (by simp) sa ja.le,.inl le_rfl⟩
    ⟨.inl lk,rival (by simp) sa ka.le,.inl le_rfl⟩

lemma whole {m : ℕ} (v : TripleProfile m) (a b : Fin m) (h : ∃ R, Available v univ R) :
    ∃ X R, Available v X R ∧ a ∉ X ∧ b ∉ X := by
  by_cases no : ∃ R, Available v ∅ R
  · obtain ⟨R,p⟩ := no
    exact ⟨∅,R,p,by simp,by simp⟩
  have low := low_one h no
  by_cases ab : a = b
  · subst b
    obtain ⟨R,p⟩ := single low a
    exact ⟨_,R,p,by simp,by simp⟩
  let D := (univ.erase a).erase b
  have d : Outside D a b := by intro x; simp [D,and_comm]
  have some_low : ∃ k : Fin 3, v k D ≤ v k ∅ := by
    by_contra! big
    have ua := (dominant low no ab d (big 0).le).le
    have ub := (dominant low no (Ne.symm ab) (flip d) (big 1).le).le
    have high0 := (big 0).le.trans ua
    have high1 := (big 1).le.trans ub
    apply no
    refine seat (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
      ∅ {a} {b} D (by simp [ab]) (free d).symm (free (flip d)).symm
      (by intro g; simp [d g]; tauto)
      ⟨take _ _,fits_test ab (.inl high0),.inl ua⟩
      ⟨take _ _,fits_test (Ne.symm ab) (.inl high1),.inl ub⟩
      ⟨.inl (big 2).le,rival (free d) (one a) (big 2).le,
        rival (free (flip d)) (one b) (big 2).le⟩
  obtain ⟨k,lk⟩ := some_low
  obtain ⟨i,j,ki,kj,ij⟩ := others k
  have p : ∃ R, Available v D R := by
    by_cases fi : Fits v i a b
    · by_cases fj : Fits v j b a
      · exact match_pair low no ab d ij ki.symm kj.symm fi fj lk
      by_cases gi : Fits v i b a
      · exact match_pair low no ab d ij.symm kj.symm ki.symm (fit_swap fj) gi lk
      exact both_reject low no (Ne.symm ab) (flip d) ij ki.symm kj.symm gi fj
    by_cases fj : Fits v j a b
    · exact match_pair low no ab d ij.symm kj.symm ki.symm fj (fit_swap fi) lk
    exact both_reject low no ab d ij ki.symm kj.symm fi fj
  obtain ⟨R,r⟩ := p
  exact ⟨D,R,r,by simp [d a],by simp [d b]⟩

end EfWhole

open EfVacant Finset in
theorem ef1_four_avoid_two_items {m : ℕ} (v : TripleProfile m) (a b : Fin m) :
    ∃ X R, Available v X R ∧ a ∉ X ∧ b ∉ X := by
  by_cases h : ∃ R, Available v univ R
  · exact EfWhole.whole v a b h
  exact EfPair.proper v a b h
