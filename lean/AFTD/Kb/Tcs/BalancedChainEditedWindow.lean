import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainFinitePressure
import AFTD.Kb.Tcs.BalancedChainRecoveryTransfer
import AFTD.Kb.Tcs.BalancedChainLocalLosses
import AFTD.Kb.Tcs.BalancedChainLocalLaw
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_edited_window

Topic: combinatorics   Node: 6fdd2df95068

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444. The size gap in §7 of arXiv:2612.39219. Finite sign edits and counts of paths through central even layers.

In an even-layer family on n labels with positive set Z, take a balanced path X on a window of 2D steps starting at a. For each selected start in the first half form its past by adjoining to X at that time all labels entering height minus one since a. Assume few negative reference increments lie in the past over the next K through L steps, a distance gap at the start, size and incidence caps, and an edited path from the same root. The edits force positive every original negative outside this past that varies in a small ball. All sites the edited path adds in the next L steps must belong to the reference by its endpoint at most 2R steps away. Then L times the number of starts is bounded by twice 2K+1 times the sum over deficits zero through L of the two intermediate counts for local widths and occurrences plus AB times the number of labels observed with a lag between L and 2D.
-/

open Finset in
theorem balanced_chain_incidence_bound {α : Type*} (k : ℕ)
    (V : Finset (Set α)) (E : Set α)
    (witness : ∀ x ∈ E, ∃ S ∈ V, ∃ T ∈ V, S ⊆ T ∧ x ∈ T \ S ∧
      (T \ S).Finite ∧ (T \ S).ncard ≤ k) :
    E.Finite ∧ E.ncard ≤ k * V.card := by
  classical
  suffices aux : ∀ n : ℕ, ∀ (W : Finset (Set α)) (A : Set α), W.card ≤ n →
      (∀ x ∈ A, ∃ S ∈ W, ∃ T ∈ W, S ⊆ T ∧ x ∈ T \ S ∧
        (T \ S).Finite ∧ (T \ S).ncard ≤ k) →
      A.Finite ∧ A.ncard ≤ k * W.card from aux V.card V E le_rfl witness
  intro n
  induction n with
  | zero =>
    intro W A size hw
    have e : A = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨S,hS,_⟩ := hw x hx
      have pos := card_pos.mpr ⟨S,hS⟩
      omega
    simp [e]
  | succ n ih =>
    intro W A size hw
    rcases A.eq_empty_or_nonempty with e | ⟨x,hx⟩
    · simp [e]
    obtain ⟨S,hS,T,hT,st,xd,fd,kd⟩ := hw x hx
    let D : Set α := T \ S
    let f := fun U : Set α => U \ D
    have eq : f S = f T := by
      ext y
      change (y ∈ S ∧ y ∉ T \ S) ↔ (y ∈ T ∧ y ∉ T \ S)
      exact ⟨fun h => ⟨st h.1,h.2⟩,fun h => ⟨Classical.byContradiction fun hy => h.2 ⟨h.1,hy⟩,h.2⟩⟩
    have drop : (W.image f).card < W.card := by
      apply lt_of_le_of_ne card_image_le
      intro e
      have same : S = T := (injOn_of_card_image_eq e) hS hT eq
      exact xd.2 (by rw [same]; exact xd.1)
    have rest : ∀ y ∈ A \ D, ∃ P ∈ W.image f, ∃ Q ∈ W.image f,
        P ⊆ Q ∧ y ∈ Q \ P ∧ (Q \ P).Finite ∧ (Q \ P).ncard ≤ k := by
      intro y hy
      obtain ⟨P,hP,Q,hQ,pq,yp,fin,c⟩ := hw y hy.1
      have sub : f Q \ f P ⊆ Q \ P := fun _ h => ⟨h.1.1,fun u => h.2 ⟨u,h.1.2⟩⟩
      exact ⟨f P,mem_image_of_mem f hP,f Q,mem_image_of_mem f hQ,
        fun _ h => ⟨pq h.1,h.2⟩,⟨⟨yp.1,hy.2⟩,fun u => yp.2 u.1⟩,
        fin.subset sub,(Set.ncard_le_ncard sub fin).trans c⟩
    obtain ⟨fr,cr⟩ := ih (W.image f) (A \ D) (by omega) rest
    have sub : A ⊆ (A \ D) ∪ D := by
      intro y hy
      by_cases d : y ∈ D
      · exact Or.inr d
      exact Or.inl ⟨hy,d⟩
    have fu := fr.union fd
    refine ⟨fu.subset sub,?_⟩
    calc
      A.ncard ≤ ((A \ D) ∪ D).ncard := Set.ncard_le_ncard sub fu
      _ ≤ (A \ D).ncard + D.ncard := Set.ncard_union_le _ _
      _ ≤ k * (W.image f).card + k := Nat.add_le_add cr kd
      _ = k * ((W.image f).card + 1) := (Nat.mul_succ _ _).symm
      _ ≤ k * W.card := Nat.mul_le_mul_left _ drop

namespace BCWindow
open Finset
variable {n : ℕ}

def earlier (G : Family n) (Z : Face n) (j : ℤ) :=
  pop G Z (j-1) ∪ pop G Z j ∪ pop G Z (j+1)
def row (V : Family n) (t : ℤ) := V.filter fun x => time x = t
def touches (G : Family n) (Z : Face n) (j t : ℤ) :=
  (row (pop G Z j) t).biUnion (edge G)

lemma prev_time (G : Family n) (y z : Face n) (p : z ∈ prev G y) :
    time y = time z+1 ∧ dist y z = 2 := by
  obtain ⟨_,sub,e⟩ := mem_filter.mp p
  have c := card_sdiff_add_card_eq_card sub
  have d := dist_sub z y sub
  rw [dist_comm]
  unfold time
  omega

lemma prev_mem (G : Family n) (Z : Face n) (j : ℤ) (y z : Face n)
    (h : y ∈ pop G Z j) (p : z ∈ prev G y) : z ∈ earlier G Z j := by
  obtain ⟨g,sub,e⟩ := mem_filter.mp p
  have t := (prev_time G y z p).1
  have b := (mem_filter.mp h).2
  have r : (y ∩ Z).card ≤ (z ∩ Z).card + 2 := by
    have a : (y ∩ Z) \ (z ∩ Z) ⊆ y \ z := by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp h1).1,fun xz =>
        h2 (mem_inter.mpr ⟨xz,(mem_inter.mp h1).2⟩)⟩
    have u := card_le_card a
    have v := card_le_card_sdiff_add_card (s := y ∩ Z) (t := z ∩ Z)
    omega
  have u : (z ∩ Z).card ≤ (y ∩ Z).card := card_le_card (inter_subset_inter sub (Subset.refl _))
  have v : ht Z z = j-1 ∨ ht Z z = j ∨ ht Z z = j+1 := by
    unfold ht at b ⊢
    omega
  rcases v with e | e | e
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨g,e⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨g,e⟩))
  exact mem_union_right _ (mem_filter.mpr ⟨g,e⟩)

lemma touch_count (G : Family n) (Z : Face n) (j t : ℤ) :
    (touches G Z j t).card ≤ 2 * ((row (pop G Z j) t).card +
      (row (earlier G Z j) (t-1)).card) := by
  let V := row (pop G Z j) t ∪ row (earlier G Z j) (t-1)
  let W : Finset (Set (Fin n)) := V.image fun y : Face n => (↑y : Set (Fin n))
  have wit : ∀ x ∈ (↑(touches G Z j t) : Set (Fin n)), ∃ S ∈ W, ∃ T ∈ W,
      S ⊆ T ∧ x ∈ T \ S ∧ (T \ S).Finite ∧ (T \ S).ncard ≤ 2 := by
    intro x hx
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp hx
    obtain ⟨z,hz,mem⟩ := mem_biUnion.mp h
    have yt := (mem_filter.mp hy).2
    have eq := (prev_time G y z hz).1
    have zv : z ∈ V := mem_union_right _ (mem_filter.mpr
      ⟨prev_mem G Z j y z (mem_filter.mp hy).1 hz,by omega⟩)
    have yv : y ∈ V := mem_union_left _ hy
    obtain ⟨_,sub,e⟩ := mem_filter.mp hz
    refine ⟨↑z,mem_image_of_mem _ zv,↑y,mem_image_of_mem _ yv,sub,mem_sdiff.mp mem,?_⟩
    rw [← coe_sdiff,Set.ncard_coe_finset]
    exact ⟨finite_toSet _,e.le⟩
  have c := (balanced_chain_incidence_bound 2 W _ wit).2
  rw [Set.ncard_coe_finset] at c
  exact c.trans (Nat.mul_le_mul_left _ (card_image_le.trans (card_union_le _ _)))

lemma row_count (V : Family n) (T : Finset ℤ) (a : ℤ) :
    ∑ t ∈ T, (row V (t-a)).card ≤ V.card := by
  calc
    _ = ∑ y ∈ V, ∑ t ∈ T, if time y = t-a then (1:ℕ) else 0 := by
      rw [sum_comm]
      simp [row]
    _ ≤ ∑ _y ∈ V, 1 := by
      refine sum_le_sum fun y _ => ?_
      simp only [sum_boole,Nat.cast_id]
      exact card_le_one.mpr fun i hi j hj => by
        have u := (mem_filter.mp hi).2
        have v := (mem_filter.mp hj).2
        omega
    _ = _ := by simp

lemma touches_sum (G : Family n) (Z : Face n) (j : ℤ) (T : Finset ℤ) :
    ∑ t ∈ T, (touches G Z j t).card ≤ 2 * ((pop G Z j).card + (earlier G Z j).card) := by
  refine (sum_le_sum (fun t (_ : t ∈ T) => touch_count G Z j t)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (by simpa using row_count (pop G Z j) T 0)
    (row_count (earlier G Z j) T 1))

lemma edge_count (G : Family n) (Z : Face n) (j : ℤ) (Q A : ℕ) (hq : 4 ≤ Q) :
    ∑ y ∈ (pop G Z j).filter (fun y => (peers G Q y Z).card ≤ A), (edge G y).card ≤
      2 * ((earlier G Z j).card * A) := by
  let W := (pop G Z j).filter (fun y => (peers G Q y Z).card ≤ A)
  let V := earlier G Z j
  have e (y : Face n) : (edge G y).card ≤ 2*(prev G y).card := by
    refine card_biUnion_le.trans ?_
    simpa [mul_comm] using sum_le_sum (s := prev G y) (g := fun _ => 2)
      (f := fun z => (y \ z).card) fun z hz => (mem_filter.mp hz).2.2.le
  have col (z) : (W.filter (fun y => z ∈ prev G y)).card ≤ A := by
    rcases (W.filter (fun y => z ∈ prev G y)).eq_empty_or_nonempty with empty|⟨y,h⟩
    · simp [empty]
    obtain ⟨wy,zy⟩ := mem_filter.mp h
    obtain ⟨py,b⟩ := mem_filter.mp wy
    refine le_trans (card_le_card ?_) b
    intro x hx
    obtain ⟨wx,zx⟩ := mem_filter.mp hx
    have yj := (mem_filter.mp py).2
    have yz := prev_time G y z zy
    have xz := prev_time G x z zx
    have d := dist_tri y z x
    rw [dist_comm z x] at d
    refine mem_filter.mpr ⟨?_,by omega,by omega⟩
    rw [yj]
    exact (mem_filter.mp wx).1
  calc
    _ ≤ ∑ y ∈ W, 2*(prev G y).card := sum_le_sum fun y _ => e y
    _ = 2 * ∑ z ∈ V, (W.filter fun y => z ∈ prev G y).card := by
      rw [← mul_sum]
      congr 1
      have eq : (∑ y ∈ W, ∑ z ∈ V, if z ∈ prev G y then (1:ℕ) else 0) =
          ∑ z ∈ V, ∑ y ∈ W, if z ∈ prev G y then (1:ℕ) else 0 := sum_comm
      simp only [sum_boole,Nat.cast_id] at eq
      rw [← eq]
      apply sum_congr rfl
      intro y hy
      congr 1
      ext z
      exact ⟨fun h => mem_filter.mpr ⟨prev_mem G Z j y z (mem_filter.mp hy).1 h,h⟩,
        fun h => (mem_filter.mp h).2⟩
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa [V] using sum_le_sum (s := V) fun z _ => col z)
end BCWindow

namespace BCWindow
open Finset
variable {n : ℕ}

def path (G : Family n) (Z : Face n) (a b : ℤ) (Y : ℤ → Face n) : Prop :=
  Monotone Y ∧ ∀ t ∈ Icc a b, Y t ∈ G ∧ ((Y t).card : ℤ) = 2*t ∧ ((Y t ∩ Z).card : ℤ) = t

lemma path_time {G : Family n} {Z : Face n} {a b : ℤ} {Y : ℤ → Face n}
    (h : path G Z a b Y) (t : ℤ) (l : a ≤ t) (u : t ≤ b) :
    time (Y t) = t ∧ ht Z (Y t) = 0 ∧ (Y t \ Z).card = t.toNat ∧ 0 ≤ t := by
  obtain ⟨_,c,e⟩ := h.2 t (mem_Icc.mpr ⟨l,u⟩)
  have v := card_sdiff_add_card_inter (Y t) Z
  simp only [ht,time]
  omega

lemma step_mem {G : Family n} {Z : Face n} {a b : ℤ} {Y : ℤ → Face n}
    (h : path G Z a b Y) (t : ℤ) (l : a < t) (u : t ≤ b) :
    Y (t-1) ∈ prev G (Y t) ∧ ((Y t ∩ Z) \ (Y (t-1) ∩ Z)).card = 1 := by
  obtain ⟨_,c,e⟩ := h.2 t (mem_Icc.mpr ⟨l.le,u⟩)
  obtain ⟨p,d,f⟩ := h.2 (t-1) (mem_Icc.mpr ⟨by omega,by omega⟩)
  have sub := h.1 (show t-1 ≤ t by omega)
  refine ⟨mem_filter.mpr ⟨p,sub,?_⟩,?_⟩
  · rw [card_sdiff_of_subset sub]
    omega
  rw [card_sdiff_of_subset (inter_subset_inter sub (Subset.refl _))]
  omega

lemma edit_count (Z E F T : Face n) (d : Disjoint Z F)
    (h : ∀ x ∈ T, x ∈ E ↔ x ∈ Z ∨ x ∈ F) :
    (T ∩ E).card = (T ∩ Z).card + (T ∩ F).card := by
  have e : T ∩ E = (T ∩ Z) ∪ (T ∩ F) := by
    ext x
    by_cases u : x ∈ T
    · simp [u,h x u]
    simp [u]
  rw [e,card_union_of_disjoint (d.mono inter_subset_right inter_subset_right)]

lemma first_edit (G : Family n) (Z E F : Face n) (a s b : ℤ) (Y : ℤ → Face n)
    (as' : a ≤ s) (sb : s ≤ b) (h : path G E a b Y)
    (dz : Disjoint Z F) (init : Disjoint (Y a) F)
    (edit : ∀ x ∈ Y b, x ∈ E ↔ x ∈ Z ∨ x ∈ F)
    (avoid : ∀ t ∈ Ioc a s, Disjoint (touches G Z (-1) t) F) :
    Disjoint (Y s) F := by
  classical
  by_contra no
  let T := (Icc a s).filter fun u => ¬ Disjoint (Y u) F
  have ne : T.Nonempty := ⟨s,mem_filter.mpr ⟨mem_Icc.mpr ⟨as',le_rfl⟩,no⟩⟩
  let t := T.min' ne
  obtain ⟨it,nt⟩ := mem_filter.mp (show t ∈ T from min'_mem _ ne)
  obtain ⟨at',ts⟩ := mem_Icc.mp it
  have l : a < t := lt_of_le_of_ne at' (by intro e; exact nt (e ▸ init))
  have tb := ts.trans sb
  have ub : Disjoint (Y (t-1)) F := by
    by_contra bad
    have c : t ≤ t-1 := min'_le T (t-1) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,bad⟩)
    omega
  obtain ⟨x,xt,xf⟩ := not_disjoint_iff.mp nt
  have xp : x ∉ Y (t-1) := fun p => disjoint_left.mp ub p xf
  obtain ⟨p,c⟩ := step_mem h t l tb
  have sub : Y t ∩ F ⊆ (Y t ∩ E) \ (Y (t-1) ∩ E) := by
    intro y hy
    obtain ⟨yt,yf⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨yt,(edit y (h.1 tb yt)).mpr (.inr yf)⟩,
      fun m => disjoint_left.mp ub (mem_inter.mp m).1 yf⟩
  have lo := card_pos.mpr (show (Y t ∩ F).Nonempty from ⟨x,mem_inter.mpr ⟨xt,xf⟩⟩)
  have hi := (card_le_card sub).trans c.le
  have ce := edit_count Z E F (Y t) dz (fun y hy => edit y (h.1 tb hy))
  obtain ⟨g,_,e⟩ := h.2 t (mem_Icc.mpr ⟨l.le,tb⟩)
  have tm := (path_time h t l.le tb).1
  have lev : ht Z (Y t) = -1 := by unfold ht; omega
  have y : Y t ∈ row (pop G Z (-1)) t := mem_filter.mpr ⟨mem_filter.mpr ⟨g,lev⟩,tm⟩
  have mem : x ∈ touches G Z (-1) t := mem_biUnion.mpr ⟨Y t,y,mem_biUnion.mpr
    ⟨Y (t-1),p,mem_sdiff.mpr ⟨xt,xp⟩⟩⟩
  exact disjoint_left.mp (avoid t (mem_Ioc.mpr ⟨l,ts⟩)) mem xf
end BCWindow

namespace BCWindow
open Finset
variable {n : ℕ}

noncomputable def past (G : Family n) (Z : Face n) (X : ℤ → Face n) (a s : ℤ) :=
  X s ∪ (Ioc a s).biUnion (touches G Z (-1))

noncomputable def force (G : Family n) (Z : Face n) (X : ℤ → Face n) (a s : ℤ) (r : ℕ) :=
  (marks G (X s) r \ Z) \ past G Z X a s

lemma past_mono (G : Family n) (Z : Face n) (X : ℤ → Face n) (a : ℤ) (inc : Monotone X) :
    Monotone (past G Z X a) := by
  intro s t st x h
  rcases mem_union.mp h with h|h
  · exact mem_union_left _ (inc st h)
  obtain ⟨i,hi,p⟩ := mem_biUnion.mp h
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,Ioc_subset_Ioc_right st hi,p⟩)

lemma path_dist {G : Family n} {Z : Face n} {a b : ℤ} {Y : ℤ → Face n}
    (h : path G Z a b Y) (s t : ℤ) (l : a ≤ s) (r : s ≤ t) (u : t ≤ b) :
    (dist (Y s) (Y t) : ℤ) = 2*(t-s) := by
  have ds := dist_sub _ _ (h.1 r)
  have cs := (h.2 s (mem_Icc.mpr ⟨l,r.trans u⟩)).2.1
  have ct := (h.2 t (mem_Icc.mpr ⟨l.trans r,u⟩)).2.1
  omega

lemma paths_dist {G : Family n} {Z E : Face n} {a b : ℤ} {X Y : ℤ → Face n}
    (h : path G Z a b X) (k : path G E a b Y) (eq : X a = Y a)
    (s t : ℤ) (l : a ≤ s) (u : s ≤ b) (v : a ≤ t) (w : t ≤ b) :
    (dist (X s) (Y t) : ℤ) ≤ 4*(b-a) := by
  have ds := path_dist h a s le_rfl l u
  have dt := path_dist k a t le_rfl v w
  have tri := dist_tri (X s) (X a) (Y t)
  rw [dist_comm (X s) (X a)] at tri
  rw [← eq] at dt
  omega

lemma segment_edit (G : Family n) (Z E : Face n) (a s b : ℤ)
    (X Y : ℤ → Face n) (K L D : ℕ)
    (as' : a ≤ s) (sb : s+L ≤ b) (ba : b ≤ a+2*D)
    (h : path G Z a b X) (k : path G E a b Y) (eq : X a = Y a)
    (gap : ∀ T ∈ row (pop G Z 0) s, dist (X s) T ≤ 8*D → dist (X s) T ≤ K)
    (edit : ∀ x ∈ Y b, x ∈ E ↔ x ∈ Z ∨ x ∈ force G Z X a s (K+2*L)) :
    dist (X s) (Y s) ≤ K ∧
    (∀ x ∈ Y (s+L), x ∉ E ↔ x ∉ Z ∧ x ∈ past G Z X a s) ∧
    (∀ t ∈ Icc s (s+L), ∃ j ≤ L, ht Z (Y t) = -(j:ℤ)) := by
  let F := force G Z X a s (K+2*L)
  have miss (x) (xf : x ∈ F) : x ∉ Z ∧ x ∉ past G Z X a s :=
    ⟨(mem_sdiff.mp (mem_sdiff.mp xf).1).2,(mem_sdiff.mp xf).2⟩
  have dz : Disjoint Z F := disjoint_left.mpr fun x h e => (miss x e).1 h
  have init : Disjoint (Y a) F := by
    rw [← eq]
    exact disjoint_left.mpr fun x h1 h2 => (miss x h2).2 (mem_union_left _ (h.1 as' h1))
  have avoid (t) (ht : t ∈ Ioc a s) : Disjoint (touches G Z (-1) t) F :=
    disjoint_left.mpr fun x hx xf => (miss x xf).2
      (mem_union_right _ (mem_biUnion.mpr ⟨t,ht,hx⟩))
  have su : s ≤ b := by omega
  have safe := first_edit G Z E F a s b Y as' su k dz init edit avoid
  have atT (t) (l : s ≤ t) (u : t ≤ b) : ht Z (Y t) = -((Y t ∩ F).card : ℤ) := by
    have c := edit_count Z E F (Y t) dz (fun x hx => edit x (k.1 u hx))
    have el := (k.2 t (mem_Icc.mpr ⟨as'.trans l,u⟩)).2.2
    have tm := (path_time k t (as'.trans l) u).1
    unfold ht
    omega
  have zero := atT s le_rfl su
  rw [disjoint_iff_inter_eq_empty.mp safe,card_empty] at zero
  have rowS : Y s ∈ row (pop G Z 0) s := mem_filter.mpr ⟨mem_filter.mpr
    ⟨(k.2 s (mem_Icc.mpr ⟨as',su⟩)).1,by simpa using zero⟩,(path_time k s as' su).1⟩
  have d := gap (Y s) rowS (by
    have := paths_dist h k eq s s as' su as' su
    omega)
  refine ⟨d,?_,?_⟩
  · intro x hx
    rw [edit x (k.1 sb hx)]
    constructor
    · intro e
      refine ⟨fun m => e (.inl m),?_⟩
      by_contra no
      have bound : dist (X s) (Y (s+L)) ≤ K+2*L := by
        have m := path_dist k s (s+L) as' (by omega) sb
        have tr := dist_tri (X s) (Y s) (Y (s+L))
        omega
      have nx : x ∉ X s := fun m => no (mem_union_left _ m)
      have mv : x ∈ marks G (X s) (K+2*L) := mem_biUnion.mpr
        ⟨Y (s+L),mem_filter.mpr ⟨(k.2 _ (mem_Icc.mpr ⟨by omega,sb⟩)).1,bound⟩,
         mem_union_right _ (mem_sdiff.mpr ⟨hx,nx⟩)⟩
      exact e (.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mv,fun m => e (.inl m)⟩,no⟩))
    rintro ⟨nz,up⟩ (z|f)
    · exact nz z
    exact (miss x f).2 up
  intro t ht'
  obtain ⟨st,tb⟩ := mem_Icc.mp ht'
  refine ⟨(Y t ∩ F).card,?_,atT t st (tb.trans sb)⟩
  have sub : Y t ∩ F ⊆ (Y t ∩ E) \ (Y s ∩ E) := by
    intro x hx
    obtain ⟨xt,xf⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨xt,(edit x (k.1 (tb.trans sb) xt)).mpr (.inr xf)⟩,
      fun m => disjoint_left.mp safe (mem_inter.mp m).1 xf⟩
  refine le_trans (card_le_card sub) ?_
  rw [card_sdiff_of_subset (inter_subset_inter (k.1 st) (Subset.refl _))]
  have es := (k.2 s (mem_Icc.mpr ⟨as',su⟩)).2.2
  have et := (k.2 t (mem_Icc.mpr ⟨as'.trans st,tb.trans sb⟩)).2.2
  omega
end BCWindow

namespace BCWindow
open Finset
variable {n : ℕ}

def lag (G : Family n) (Z : Face n) (X : ℤ → Face n) (T : Finset ℤ) (l h : ℕ) :=
  T.biUnion fun t => (touches G Z (-1) t ∩ X (t+h)) \ X (t+l)

def cumulative (G : Family n) (Z : Face n) (X : ℤ → Face n) (T : Finset ℤ) (h : ℕ) :=
  ∑ t ∈ T, (touches G Z (-1) t ∩ X (t+h)).card

lemma lag_cost (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (T : Finset ℤ) (l h : ℕ) (lh : l ≤ h) (inc : Monotone X) :
    (lag G Z X T l h).card + cumulative G Z X T l ≤ cumulative G Z X T h := by
  unfold cumulative
  refine le_trans (Nat.add_le_add_right card_biUnion_le _) ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t _
  rw [card_sdiff_add_card_inter (touches G Z (-1) t ∩ X (t+h)) (X (t+l)) |>.symm]
  apply Nat.add_le_add_left
  have sub := inc (show t+(l:ℤ) ≤ t+h by omega)
  rw [inter_assoc,inter_eq_right.mpr sub]

lemma cum_mono (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (T : Finset ℤ) (inc : Monotone X) : Monotone (cumulative G Z X T) := by
  intro l h lh
  exact Nat.le_trans (Nat.le_add_left _ _) (lag_cost G Z X T l h lh inc)

lemma cum_bound (G : Family n) (Z : Face n) (X : ℤ → Face n) (T : Finset ℤ) (h : ℕ) :
    cumulative G Z X T h ≤ 2 * ((pop G Z (-1)).card + (earlier G Z (-1)).card) :=
  le_trans (sum_le_sum fun _ _ => card_le_card inter_subset_left) (touches_sum _ _ _ _)

lemma early (G : Family n) (Z : Face n) (X : ℤ → Face n) (inc : Monotone X)
    (T : Finset ℤ) (a s b : ℤ) (l h : ℕ)
    (cover : Ioc a s ⊆ T) (ba : b ≤ a+h) (x : Fin n)
    (xp : x ∈ past G Z X a s) (xb : x ∈ X b) (xs : x ∉ X (s+l)) :
    x ∈ lag G Z X T l h := by
  rcases mem_union.mp xp with old|mark
  · exact (xs (inc (by omega : s ≤ s+l) old)).elim
  obtain ⟨t,ht,m⟩ := mem_biUnion.mp mark
  obtain ⟨at',ts⟩ := mem_Ioc.mp ht
  exact mem_biUnion.mpr ⟨t,cover ht,mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨m,inc (by omega : b ≤ t+h) xb⟩,fun e => xs (inc (by omega) e)⟩⟩

lemma lag_thin (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (a₀ b₀ : ℤ) (h : path G Z a₀ b₀ X)
    (T : Finset ℤ) (K L D : ℕ) (S : Finset ℤ)
    (bad : ∀ s ∈ S, ∃ a : ℤ, a₀ ≤ s ∧ Ioc a s ⊆ T ∧ s+L ≤ a+D ∧ s+L ≤ b₀ ∧
      ∃ r : ℤ, s+K ≤ r ∧ r ≤ s+L ∧
        (r-s).toNat < 4*(((X r \ Z) \ (X s \ Z)) ∩ past G Z X a s).card) :
    S.card ≤ 8 * (lag G Z X T (K/8) D).card := by
  classical
  by_cases h0 : a₀ ≤ b₀
  case neg =>
    have e : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨_,l,_,_,u,_⟩ := bad s hs
      omega
    simp [e]
  let Y := fun t => X t \ Z
  have ym : Monotone Y := fun i j hij => sdiff_subset_sdiff (h.1 hij) (Subset.refl _)
  have size (t) (ht : t ∈ Icc a₀ b₀) : (Y t).card = t.toNat :=
    (path_time h t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2).2.2.1
  have a0 := (path_time h a₀ le_rfl h0).2.2.2
  obtain ⟨_,f,inj,hf⟩ := balanced_chain_entrance_times a₀ b₀ a0 h0 Y ym size
  let M := (lag G Z X T (K/8) D).image f
  refine le_trans (balanced_chain_marked_starts S M 8 ?_) (Nat.mul_le_mul_left 8 card_image_le)
  intro s hs
  obtain ⟨a,sl,cover,dim,su,r,l,u,c⟩ := bad s hs
  let z := s + ((K/8:ℕ):ℤ)
  let W := (Y r \ Y s) ∩ past G Z X a s
  have sc : (Y z \ Y s).card ≤ K/8 := by
    have sz : s ≤ z := by unfold z; omega
    rw [card_sdiff_of_subset (ym sz),size z (mem_Icc.mpr
        ⟨sl.trans sz,by unfold z; omega⟩),size s (mem_Icc.mpr ⟨sl,by omega⟩)]
    unfold z
    omega
  have sub : W \ Y z ⊆ Y b₀ \ Y a₀ := by
    intro x hx
    obtain ⟨w,_⟩ := mem_sdiff.mp hx
    obtain ⟨yr,ys⟩ := mem_sdiff.mp (mem_inter.mp w).1
    exact mem_sdiff.mpr ⟨ym (u.trans su) yr,fun e => ys (ym sl e)⟩
  have pay : (W \ Y z).card ≤ (Ioc s r ∩ M).card := by
    rw [← card_image_of_injOn (inj.mono (show (↑(W \ Y z) : Set (Fin n)) ⊆
      ↑(Y b₀ \ Y a₀) from sub))]
    apply card_le_card
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨w,nz⟩ := mem_sdiff.mp hx
    obtain ⟨wx,xp⟩ := mem_inter.mp w
    obtain ⟨yr,ys⟩ := mem_sdiff.mp wx
    obtain ⟨xr,neg⟩ := mem_sdiff.mp yr
    obtain ⟨xt,xp'⟩ := mem_sdiff.mp (hf x (sub hx)).2
    have rare : x ∈ lag G Z X T (K/8) D :=
      early G Z X h.1 T a s r _ D cover (u.trans dim) x xp xr
        (fun e => nz (mem_sdiff.mpr ⟨e,neg⟩))
    exact mem_inter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge fun b => ys (ym b xt),
      le_of_not_gt fun b => xp' (ym (by omega) yr)⟩,mem_image_of_mem f rare⟩
  have old : (W ∩ Y z).card ≤ K/8 := by
    refine le_trans (card_le_card ?_) sc
    intro x hx
    obtain ⟨w,y⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨y,(mem_sdiff.mp (mem_inter.mp w).1).2⟩
  have part := card_sdiff_add_card_inter W (Y z)
  change (r-s).toNat < 4*W.card at c
  have sr : s < r := by
    by_contra no
    have e : W = ∅ := by
      have : Y r ⊆ Y s := ym (by omega)
      simp [W,sdiff_eq_empty_iff_subset.mpr this]
    rw [e,card_empty] at c
    omega
  exact ⟨r,sr,by omega⟩
end BCWindow

namespace BCWindow
open Finset
variable {n : ℕ}

def group (G : Family n) (Z : Face n) (Q P : ℕ) (j : ℤ) :=
  (pop G Z j).filter fun y => (ball G y (Q+2)).card ≤ P

def locations (G : Family n) (Z : Face n) (j : ℤ) (x : Fin n) :=
  ((pop G Z j).filter fun y => x ∈ edge G y).image time

lemma locations_sum (G : Family n) (Z : Face n) (j : ℤ) :
    ∑ x : Fin n, (locations G Z j x).card ≤
      2 * ((pop G Z j).card + (earlier G Z j).card) := by
  let T := (pop G Z j).image time
  refine le_trans ?_ (touches_sum G Z j T)
  have h (x) : locations G Z j x ⊆ T.filter fun t => x ∈ touches G Z j t := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨p,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_image_of_mem _ p,mem_biUnion.mpr
      ⟨y,mem_filter.mpr ⟨p,rfl⟩,e⟩⟩
  refine (sum_le_sum (s := univ) (fun x _ => card_le_card (h x))).trans ?_
  have eq : (∑ x : Fin n, ∑ t ∈ T, if x ∈ touches G Z j t then (1:ℕ) else 0) =
      ∑ t ∈ T, ∑ x : Fin n, if x ∈ touches G Z j t then (1:ℕ) else 0 := sum_comm
  simpa using eq.le

lemma q_count (G : Family n) (Z : Face n) (j : ℤ) (Q P A A' : ℕ) :
    ((group G Z Q P j).filter fun y =>
      A < ((pop G Z j).filter fun z => dist y z ≤ Q ∧ time z = time y).card ∧
      ((pop G Z j).filter fun z => dist y z ≤ Q ∧ time z = time y).card ≤ A').card =
    stat G Z j (qLoss G Q P A A') := by
  let good := fun y => (ball G y (Q+2)).card ≤ P ∧
      A < ((pop G Z j).filter fun z => dist y z ≤ Q ∧ time z = time y).card ∧
      ((pop G Z j).filter fun z => dist y z ≤ Q ∧ time z = time y).card ≤ A'
  unfold group
  rw [filter_filter]
  change ((pop G Z j).filter good).card = _
  rw [← show (∑ y ∈ pop G Z j, if good y then (1:ℕ) else 0) =
    ((pop G Z j).filter good).card by simp]
  apply sum_congr rfl
  intro y hy
  simp only [qLoss,peers,(mem_filter.mp hy).2,good]

lemma m_count (G : Family n) (Z : Face n) (j : ℤ) (Q P A B B' : ℕ) :
    (∑ y ∈ (group G Z Q P j).filter (fun y =>
       ((pop G Z j).filter fun z => dist y z ≤ Q ∧ time z = time y).card ≤ A),
       ((edge G y).filter (fun x => B <
          (((pop G Z j).filter fun z => dist y z ≤ Q ∧ x ∈ edge G z).image time).card ∧
          (((pop G Z j).filter fun z => dist y z ≤ Q ∧ x ∈ edge G z).image time).card ≤ B')).card) =
    stat G Z j (mLoss G Q P A B B') := by
  unfold group
  rw [filter_filter,sum_filter]
  apply sum_congr rfl
  intro y hy
  simp only [mLoss,peers,seen,(mem_filter.mp hy).2]

lemma ball_count (G : Family n) (Z : Face n) (X : ℤ → Face n) (T : Finset ℤ)
    (r : ℕ) (h : ∀ s ∈ T, time (X s) = s ∧ ht Z (X s) = 0) :
    ∑ s ∈ T, (ball G (X s) r).card ≤
      (2*r+1) * ∑ j ∈ Icc (-(r:ℤ)) (r:ℤ), (pop G Z j).card := by
  let V := G.filter fun y => |ht Z y| ≤ r
  have rows : V.card ≤ ∑ j ∈ Icc (-(r:ℤ)) (r:ℤ), (pop G Z j).card := by
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro y hy
    obtain ⟨g,j⟩ := mem_filter.mp hy
    exact mem_biUnion.mpr ⟨ht Z y,mem_Icc.mpr (abs_le.mp j),mem_filter.mpr ⟨g,rfl⟩⟩
  have inj (s) (hs : s ∈ T) : ball G (X s) r ⊆ V.filter fun y =>
      s ∈ Icc (time y-r) (time y+r) := by
    intro y hy
    obtain ⟨g,d⟩ := mem_filter.mp hy
    obtain ⟨l,u⟩ := close Z _ _ r d
    obtain ⟨t,e⟩ := h s hs
    rw [t] at l
    rw [e,zero_sub,abs_neg] at u
    rw [abs_le] at l
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨g,u⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  refine le_trans (sum_le_sum fun s hs => card_le_card (inj s hs)) ?_
  have eq : (∑ s ∈ T, ∑ y ∈ V, if s ∈ Icc (time y-r) (time y+r) then (1:ℕ) else 0) =
      ∑ y ∈ V, ∑ s ∈ T, if s ∈ Icc (time y-r) (time y+r) then (1:ℕ) else 0 := sum_comm
  simp only [sum_boole,Nat.cast_id] at eq
  rw [eq]
  refine le_trans (sum_le_sum (g := fun _ => 2*r+1) ?_) ?_
  · intro y _
    refine le_trans (card_le_card (show T.filter (fun s => s ∈ Icc (time y-r) (time y+r)) ⊆
      Icc (time y-r) (time y+r) from fun s hs => (mem_filter.mp hs).2)) ?_
    rw [Int.card_Icc]
    omega
  simpa [mul_comm] using Nat.mul_le_mul_left (2*r+1) rows
end BCWindow

namespace BCWindow
open Finset
variable {n : ℕ}

def ready (G : Family n) (Z : Face n) (X : ℤ → Face n) (s : ℤ)
    (K L D R Q P A' B' : ℕ) : Prop :=
  (∀ T ∈ row (pop G Z 0) s, dist (X s) T ≤ 8*D → dist (X s) T ≤ K) ∧
  (ball G (X s) (2*Q+4)).card ≤ P ∧
  (∀ t ∈ Ioc s (s+L), ∀ k : ℕ, k ≤ L → (row (pop G Z (-(k:ℤ))) t).card ≤ A') ∧
  ∀ x ∈ X (s+2*R) \ X s, ∀ k : ℕ, k ≤ L → (locations G Z (-(k:ℤ)) x).card ≤ B'

def repair (G : Family n) (Z : Face n) (X : ℤ → Face n) (a s b : ℤ)
    (K L : ℕ) : Prop :=
  ∃ (Y : ℤ → Face n) (E : Face n), path G E a b Y ∧ X a = Y a ∧
    (∀ x ∈ Y b, x ∈ E ↔ x ∈ Z ∨ x ∈ force G Z X a s (K+2*L)) ∧
    Y (s+L) \ Y s ⊆ X b

lemma subpath {G : Family n} {Z : Face n} {a b : ℤ} {X : ℤ → Face n}
    (h : path G Z a b X) {u v : ℤ} (au : a ≤ u) (vb : v ≤ b) : path G Z u v X :=
  ⟨h.1,fun t ht => h.2 t (Icc_subset_Icc au vb ht)⟩

lemma row_level {G : Family n} {Z : Face n} {a b : ℤ} {X : ℤ → Face n}
    (h : path G Z a b X) {t : ℤ} (l : a ≤ t) (u : t ≤ b) :
    X t ∈ row (pop G Z 0) t :=
  mem_filter.mpr ⟨mem_filter.mpr ⟨(h.2 _ (mem_Icc.mpr ⟨l,u⟩)).1,(path_time h t l u).2.1⟩,
    (path_time h t l u).1⟩

lemma ball_move (G : Family n) (y z : Face n) (Q P : ℕ) (d : dist y z ≤ Q)
    (h : (ball G y (2*Q+4)).card ≤ P) : (ball G z (Q+2)).card ≤ P := by
  refine le_trans (card_le_card ?_) h
  intro w hw
  obtain ⟨g,b⟩ := mem_filter.mp hw
  have t := dist_tri y z w
  exact mem_filter.mpr ⟨g,by omega⟩
end BCWindow

open BCWindow Finset in
set_option maxHeartbeats 4500000 in
theorem balanced_chain_edited_window {n : ℕ} (G : Family n) (Z : Face n)
    (X : ℤ → Face n) (a : ℤ) (S T : Finset ℤ)
    (K L D R Q P A A' B B' : ℕ)
    (big : 4*K ≤ L) (lr : L ≤ R) (rd : 2*R ≤ D) (dq : 8*D ≤ Q)
    (h : BCWindow.path G Z a (a+2*D) X) (cover : Ioc a (a+2*D) ⊆ T)
    (starts : ∀ s ∈ S, a ≤ s ∧ s ≤ a+D ∧ ready G Z X s K L D R Q P A' B' ∧
      (∀ u : ℤ, s+K ≤ u → u ≤ s+L →
        4*(((X u \ Z) \ (X s \ Z)) ∩ past G Z X a s).card ≤ (u-s).toNat) ∧
      ∃ b : ℤ, s+L ≤ b ∧ b ≤ s+2*R ∧ repair G Z X a s b K L) :
    S.card * L ≤ 2 * (2*K+1) * ∑ k ∈ range (L+1),
      (A * B * (lag G Z X T L (2*D)).card +
        stat G Z (-(k:ℤ)) (qLoss G Q P A A') + stat G Z (-(k:ℤ)) (mLoss G Q P A B B')) := by
  classical
  let V := fun k : ℕ => pop G Z (-(k:ℤ))
  let W := fun k : ℕ => group G Z Q P (-(k:ℤ))
  let N := ball G (X a) (4*D)
  have near : ∀ y ∈ N, ∀ z ∈ N, dist y z ≤ Q := by
    intro y hy z hz
    have m := (mem_filter.mp hy).2
    have l := (mem_filter.mp hz).2
    have u := dist_tri y (X a) z
    rw [dist_comm y (X a)] at u
    omega
  let U := past G Z X a
  let M := fun t => X t \ Z
  have xm : Monotone M := fun s t st => sdiff_subset_sdiff (h.1 st) (Subset.refl _)
  have pre (s) (hs : s ∈ S) : 0 ≤ s ∧ M s ⊆ U s := by
    obtain ⟨l,u,_⟩ := starts s hs
    exact ⟨(path_time h s l (by omega)).2.2.2,sdiff_subset.trans subset_union_left⟩
  have gr (s) (hs : s ∈ S) (r) (hr : r ∈ S) (sr : s ≤ r) :
      (r-s).toNat ≤ (M r \ M s).card := by
    obtain ⟨l,u,_⟩ := starts s hs
    obtain ⟨v,w,_⟩ := starts r hr
    obtain ⟨_,_,cs,ps⟩ := path_time h s l (by omega)
    obtain ⟨_,_,cr,pr⟩ := path_time h r v (by omega)
    rw [card_sdiff_of_subset (xm sr)]
    unfold M
    omega
  have press := balanced_chain_finite_pressure Z M U (past_mono G Z X a h.1) S K L big pre
    (fun s hs => (starts s hs).2.2.2.1) gr BCWindow.time BCWindow.dist V W
    (fun k _ => filter_subset _ _) (edge G) (lag G Z X T L (2*D)) Q A A' B B' N near
  dsimp only [V,W] at press
  simp_rw [← q_count,← m_count]
  apply press
  intro s hs
  obtain ⟨sa,sd,rdys,_,b,sb,br,Y,E,pathY,eq,edit,fin⟩ := starts s hs
  obtain ⟨gap,size,rows,sites⟩ := rdys
  have ba : b ≤ a+2*D := by omega
  have xb := subpath h (le_refl a) ba
  obtain ⟨closeY,le,levels⟩ := segment_edit G Z E a s b X Y K L D sa sb ba xb pathY eq gap edit
  refine ⟨Y,E,pathY.1,?_,?_,le,?_,?_⟩
  · intro t ht'
    obtain ⟨l,u⟩ := mem_Icc.mp ht'
    exact (path_time pathY t (sa.trans l) (u.trans sb)).2.2.1
  · intro t ht'
    obtain ⟨l,u⟩ := mem_Icc.mp ht'
    exact (path_time pathY t (sa.trans l) (u.trans sb)).1
  · have sub : (X s \ Z) \ (Y s \ Z) ⊆ X s \ Y s := by
      intro x hx
      obtain ⟨x1,x2⟩ := mem_sdiff.mp hx
      obtain ⟨xs,xz⟩ := mem_sdiff.mp x1
      exact mem_sdiff.mpr ⟨xs,fun e => x2 (mem_sdiff.mpr ⟨e,xz⟩)⟩
    exact (card_le_card sub).trans ((Nat.le_add_right _ _).trans closeY)
  intro u iu x xy xe xf
  obtain ⟨st,tu⟩ := mem_Ioc.mp iu
  have au := sa.trans_lt st
  have ub := tu.trans sb
  obtain ⟨j,jl,jh⟩ := levels u (Ioc_subset_Icc_self iu)
  have gy := (pathY.2 u (mem_Icc.mpr ⟨au.le,ub⟩)).1
  have yt := (path_time pathY u au.le ub).1
  have xb' : x ∈ X b := by
    obtain ⟨w,z⟩ := mem_sdiff.mp xy
    exact fin (mem_sdiff.mpr ⟨pathY.1 tu w,fun e => z (pathY.1 (by omega : s ≤ u-1) e)⟩)
  have xx := (le x (pathY.1 tu (mem_sdiff.mp xy).1)).mp xe
  have nx : x ∉ X (s+L) := fun e => xf (mem_sdiff.mpr ⟨e,xx.1⟩)
  have rare := early G Z X h.1 T a s b L (2*D)
    ((Ioc_subset_Ioc_right (by omega : s ≤ a+2*D)).trans cover) (by omega) x xx.2 xb' nx
  have edgeX : x ∈ edge G (Y u) :=
    mem_biUnion.mpr ⟨Y (u-1),(step_mem pathY u au ub).1,xy⟩
  have d := paths_dist xb pathY eq s u sa (by omega) au.le ub
  have c : dist (X s) (Y u) ≤ Q := by omega
  have d0 := path_dist pathY a u le_rfl au.le ub
  have ny : Y u ∈ N := mem_filter.mpr ⟨gy,by rw [eq]; omega⟩
  refine ⟨j,jl,mem_filter.mpr ⟨mem_filter.mpr ⟨gy,jh⟩,ball_move G _ _ Q P c size⟩,
    ny,rare,edgeX,?_,?_⟩
  · refine le_trans (card_le_card ?_) (rows u iu j jl)
    intro z hz
    obtain ⟨g,_,timez⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨g,timez.trans yt⟩
  have xsub : x ∈ X (s+2*R) \ X s := mem_sdiff.mpr
    ⟨h.1 br xb',fun e => nx (h.1 (by omega : s ≤ s+L) e)⟩
  refine le_trans (card_le_card (image_mono BCWindow.time ?_)) (sites x xsub j jl)
  intro y hy
  obtain ⟨g,_,e⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨g,e⟩
