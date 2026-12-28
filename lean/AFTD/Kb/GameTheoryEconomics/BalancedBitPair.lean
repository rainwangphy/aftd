import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary

/-!
# balanced_bit_pair

Topic: fair_division   Node: f74671cf97d2

Provenance: helper lemma. OP-3985, IN-3145. Balanced Fair Division, arXiv:2612.29275, Theorems 2–3 and §7. Toward balanced_ef_one_one_arbitrary_valuations_exists. The paper covers identical preferences and prime-power populations. A one-reservation argument with two unrestricted observers via paths of exchanges and one shared predicate.

Given two disjoint bundles with sizes differing by at most one, a subset predicate and a real-valued set function, repartition their union preserving both sizes. Deleting zero or one item on each side can make the predicates agree. Independently, the first bundle can weakly beat the second in value and vice versa by such deletions. Each comparison can use different deletions.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open BDel Finset

namespace SatPair3145

section Graph
variable {α : Type} [DecidableEq α] {U R X Y Z : Finset α} {k : ℕ}

def vertex (U : Finset α) (k : ℕ) (X : Finset α) : Prop := X ⊆ U ∧ X.card = k
def edge (X Y : Finset α) : Prop := (X \ Y).card ≤ 1
def depth (R X : Finset α) : ℕ := (X \ R).card

lemma back (hx : vertex U k X) (hy : vertex U k Y) (e : edge X Y) : edge Y X := by
  have x := card_sdiff_add_card_inter X Y
  have y := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at y
  have a := hx.2
  have b := hy.2
  unfold edge at e ⊢
  omega

lemma reverse_edge (U : Finset α) (e : edge X Y) : edge (U \ Y) (U \ X) := by
  unfold edge at e ⊢
  apply le_trans _ e
  apply card_le_card
  intro a h
  obtain ⟨h₀,h₁⟩ := mem_sdiff.mp h
  obtain ⟨hU,hY⟩ := mem_sdiff.mp h₀
  exact mem_sdiff.mpr ⟨Classical.byContradiction fun ha => h₁ (mem_sdiff.mpr ⟨hU,ha⟩),hY⟩

lemma edge_depth (R : Finset α) (e : edge X Y) : depth R X ≤ depth R Y + 1 := by
  unfold edge at e
  unfold depth
  have sub : X \ R ⊆ (Y \ R) ∪ (X \ Y) := by
    intro t ht
    obtain ⟨tx,tr⟩ := mem_sdiff.mp ht
    by_cases h : t ∈ Y
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,tr⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨tx,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left e _))

lemma dual (sz : U.card = k + k) (hx : vertex U k X) : vertex U k (U \ X) := by
  exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hx.1,sz,hx.2]; omega⟩

lemma at_root (hr : vertex U k R) (hx : vertex U k X) (zero : depth R X = 0) :
    X = R := by
  unfold depth at zero
  have sub : X ⊆ R := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zero)
  exact eq_of_subset_of_card_le sub (hr.2.trans hx.2.symm).le

def toward (R X Z : Finset α) : Prop :=
  ∃ a ∈ X \ R, ∃ b ∈ R \ X, Z = insert b (X.erase a)

lemma choose_toward (hr : vertex U k R) (hx : vertex U k X) (h : 0 < depth R X) :
    ∃ Z, toward R X Z := by
  unfold depth at h
  obtain ⟨a,ha⟩ := card_pos.mp h
  have nb : ¬ R ⊆ X := by
    intro s
    have e := eq_of_subset_of_card_le s (hx.2.trans hr.2.symm).le
    exact (mem_sdiff.mp ha).2 (e.symm ▸ (mem_sdiff.mp ha).1)
  obtain ⟨b,hb,bx⟩ := not_subset.mp nb
  exact ⟨_,a,ha,b,mem_sdiff.mpr ⟨hb,bx⟩,rfl⟩

lemma toward_info (hr : vertex U k R) (hx : vertex U k X) (z : toward R X Z) :
    vertex U k Z ∧ depth R X = depth R Z + 1 ∧ edge Z X := by
  obtain ⟨a,ha,b,hb,rfl⟩ := z
  have ax := (mem_sdiff.mp ha).1
  obtain ⟨br,bx⟩ := mem_sdiff.mp hb
  have bn : b ∉ X.erase a := fun h => bx (erase_subset _ _ h)
  refine ⟨⟨insert_subset (hr.1 br) ((erase_subset _ _).trans hx.1),?_⟩,?_,?_⟩
  · have sz := hx.2
    have pos := card_pos.mpr ⟨a,ax⟩
    rw [card_insert_of_notMem bn,card_erase_of_mem ax]
    omega
  · have pos := card_pos.mpr ⟨a,ha⟩
    unfold depth
    rw [insert_sdiff_of_mem _ br,erase_sdiff_comm,card_erase_of_mem ha]
    omega
  · unfold edge
    apply le_trans (b := ({b} : Finset α).card) _ (by simp)
    apply card_le_card
    intro j h
    obtain ⟨ji,jn⟩ := mem_sdiff.mp h
    exact mem_singleton.mpr ((mem_insert.mp ji).resolve_right
      (fun hj => jn (erase_subset _ _ hj)))

lemma edge_bound (a : α) (h : ∀ z ∈ X, z ∉ Y → z = a) : edge X Y := by
  unfold edge
  apply card_le_one.mpr
  intro b hb c hc
  obtain ⟨bx,by'⟩ := mem_sdiff.mp hb
  obtain ⟨cx,cy⟩ := mem_sdiff.mp hc
  exact (h b bx by').trans (h c cx cy).symm

/-- For every edge not going further from the root, a chosen predecessor of
the starting point can be joined to the endpoint through one more predecessor. -/
lemma bridge (hx : vertex U k X) (hy : vertex U k Y) (xy : edge X Y)
    (dist : depth R Y ≤ depth R X) (z : toward R X Z) :
    ∃ Q, toward R X Q ∧ edge Z Q ∧ edge Q Y := by
  obtain ⟨a,ha,b,hb,rfl⟩ := z
  by_cases eq : X = Y
  · subst Y
    refine ⟨_,⟨a,ha,b,hb,rfl⟩,by simp [edge],?_⟩
    apply edge_bound b
    intro t ht nt
    exact (mem_insert.mp ht).resolve_right (fun h => nt (erase_subset _ _ h))
  have ns : ¬ X ⊆ Y := fun s => eq (eq_of_subset_of_card_le s (hy.2.trans hx.2.symm).le)
  have nt : ¬ Y ⊆ X := fun s => eq (eq_of_subset_of_card_le s (hx.2.trans hy.2.symm).le).symm
  obtain ⟨x,xX,xY⟩ := not_subset.mp ns
  obtain ⟨y,yY,yX⟩ := not_subset.mp nt
  unfold edge at xy
  have onlyX (t) (ht : t ∈ X) (no : t ∉ Y) : t = x :=
    card_le_one.mp xy t (mem_sdiff.mpr ⟨ht,no⟩) x (mem_sdiff.mpr ⟨xX,xY⟩)
  by_cases xr : x ∈ R
  · have yr : y ∈ R := by
      by_contra nyr
      have sub : X \ R ⊂ Y \ R := by
        constructor
        · intro t ht
          obtain ⟨tx,tr⟩ := mem_sdiff.mp ht
          exact mem_sdiff.mpr ⟨Classical.byContradiction fun ty => tr ((onlyX t tx ty).symm ▸ xr),tr⟩
        · intro rev
          exact yX (mem_sdiff.mp (rev (mem_sdiff.mpr ⟨yY,nyr⟩))).1
      exact (not_lt_of_ge dist) (card_lt_card sub)
    refine ⟨_,⟨a,ha,y,mem_sdiff.mpr ⟨yr,yX⟩,rfl⟩,?_,?_⟩
    · apply edge_bound b
      intro t ht no
      exact (mem_insert.mp ht).resolve_right fun h => no (mem_insert_of_mem h)
    · apply edge_bound x
      intro t ht no
      rcases mem_insert.mp ht with e|h
      · exact (no (e.symm ▸ yY)).elim
      exact onlyX t (erase_subset _ _ h) no
  refine ⟨_,⟨x,mem_sdiff.mpr ⟨xX,xr⟩,b,hb,rfl⟩,?_,?_⟩
  · apply edge_bound x
    intro t ht no
    rcases mem_insert.mp ht with e|h
    · exact (no (mem_insert.mpr (Or.inl e))).elim
    exact Classical.byContradiction fun tx => no (mem_insert_of_mem
      (mem_erase.mpr ⟨tx,erase_subset _ _ h⟩))
  · apply edge_bound b
    intro t ht no
    exact (mem_insert.mp ht).resolve_right fun h =>
      (mem_erase.mp h).1 (onlyX t (mem_erase.mp h).2 no)

/-- Signed increment about the four-cycle. -/
def turn (i j : ℤ) : ℤ := (j - i + 1) % 4 - 1

lemma triangle_int (a b c : ℤ) (ab : b ≠ (a+2)%4) (bc : c ≠ (b+2)%4)
    (ac : c ≠ (a+2)%4) (ha : 0 ≤ a ∧ a < 4) (hb : 0 ≤ b ∧ b < 4) (hc : 0 ≤ c ∧ c < 4) :
    turn a b + turn b c = turn a c := by
  obtain ⟨a₀,a₁⟩ := ha
  obtain ⟨b₀,b₁⟩ := hb
  obtain ⟨c₀,c₁⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    simp_all [turn]

lemma turn_flip (a b : ℤ) (ha : 0 ≤ a ∧ a < 4) (hb : 0 ≤ b ∧ b < 4) :
    turn ((a+2)%4) ((b+2)%4) = turn a b := by
  obtain ⟨a₀,a₁⟩ := ha
  obtain ⟨b₀,b₁⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num [turn]

def climb (p : Finset α → Finset α) (l : Finset α → ℤ) : ℕ → Finset α → ℤ
  | 0, _ => 0
  | n+1, X => climb p l n (p X) + turn (l (p X)) (l X)

/-- Integer lifts exist because the increment around each triangle is zero.
Induct on the sum of distances to check the lift along every edge. -/
lemma lift_labels (hr : vertex U k R) (l : Finset α → ℤ)
    (range_l : ∀ X, vertex U k X → 0 ≤ l X ∧ l X < 4)
    (safe : ∀ X Y, vertex U k X → vertex U k Y → edge X Y → l Y ≠ (l X+2)%4) :
    ∃ f : Finset α → ℤ, ∀ X Y, vertex U k X → vertex U k Y → edge X Y →
      f Y = f X + turn (l X) (l Y) := by
  classical
  have ex (X : Finset α) : ∃ Z, vertex U k X → 0 < depth R X → toward R X Z := by
    by_cases h : vertex U k X ∧ 0 < depth R X
    · obtain ⟨Z,z⟩ := choose_toward hr h.1 h.2
      exact ⟨Z,fun _ _ => z⟩
    exact ⟨X,fun a b => (h ⟨a,b⟩).elim⟩
  choose p hp using ex
  let f := fun X => climb p l (depth R X) X
  have tri {A B C : Finset α} (a : vertex U k A) (b : vertex U k B)
      (c : vertex U k C) (ab : edge A B) (bc : edge B C) (ac : edge A C) :
      turn (l A) (l B) + turn (l B) (l C) = turn (l A) (l C) :=
    triangle_int _ _ _ (safe _ _ a b ab) (safe _ _ b c bc) (safe _ _ a c ac)
      (range_l _ a) (range_l _ b) (range_l _ c)
  have all (n : ℕ) : ∀ X Y, vertex U k X → vertex U k Y → edge X Y →
      depth R X + depth R Y ≤ n → f Y = f X + turn (l X) (l Y) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have direct (X Y : Finset α) (hx : vertex U k X) (hy : vertex U k Y)
          (xy : edge X Y) (le : depth R Y ≤ depth R X)
          (bound : depth R X + depth R Y ≤ n) :
          f Y = f X + turn (l X) (l Y) := by
        by_cases zero : depth R X = 0
        · have eq := (at_root hr hx zero).trans (at_root hr hy (by omega)).symm
          rw [eq]
          simp [turn]
        have z := hp X hx (Nat.pos_of_ne_zero zero)
        obtain ⟨hz,dz,zx⟩ := toward_info hr hx z
        have step : f X = f (p X) + turn (l (p X)) (l X) := by
          change climb p l (depth R X) X = climb p l (depth R (p X)) (p X) + _
          rw [dz,climb]
        obtain ⟨Q,q,zq,qy⟩ := bridge hx hy xy le z
        obtain ⟨hq,dq,qx⟩ := toward_info hr hx q
        have close := edge_depth R xy
        have e1 := ih (depth R (p X) + depth R Q) (by omega) (p X) Q hz hq zq le_rfl
        have e2 := ih (depth R Q + depth R Y) (by omega) Q Y hq hy qy le_rfl
        have e3 := tri hz hq hx zq qx zx
        have e4 := tri hq hx hy qx xy qy
        omega
      intro X Y hx hy xy bound
      rcases le_total (depth R Y) (depth R X) with h|h
      · exact direct X Y hx hy xy h bound
      have e := direct Y X hy hx (back hx hy xy) h (by omega)
      have z := tri hx hy hx xy (back hx hy xy) (by simp [edge])
      have t : turn (l X) (l X) = 0 := by simp [turn]
      omega
  exact ⟨f, fun X Y hx hy xy => all _ X Y hx hy xy le_rfl⟩

lemma four_cycle (sz : U.card = k+k) (l : Finset α → ℤ)
    (range_l : ∀ X, vertex U k X → 0 ≤ l X ∧ l X < 4)
    (flip : ∀ X, vertex U k X → l (U \ X) = (l X+2)%4)
    (safe : ∀ X Y, vertex U k X → vertex U k Y → edge X Y → l Y ≠ (l X+2)%4) :
    False := by
  obtain ⟨R,sub,c⟩ := exists_subset_card_eq (show k ≤ U.card by omega)
  have hr : vertex U k R := ⟨sub,c⟩
  obtain ⟨f,hf⟩ := lift_labels hr l range_l safe
  have travel (n : ℕ) (X : Finset α) (hx : vertex U k X) (d : depth R X ≤ n) :
      f (U \ X) - f X = f (U \ R) - f R ∧
      ∃ j : ℤ, f X - f R = l X - l R + 4*j := by
    induction n generalizing X with
    | zero =>
      have eq := at_root hr hx (by omega)
      rw [eq]
      exact ⟨rfl,0,by ring⟩
    | succ n ih =>
      by_cases zero : depth R X = 0
      · rw [at_root hr hx zero]
        exact ⟨rfl,0,by ring⟩
      obtain ⟨Z,z⟩ := choose_toward hr hx (Nat.pos_of_ne_zero zero)
      obtain ⟨hz,dz,zx⟩ := toward_info hr hx z
      obtain ⟨a,j,b⟩ := ih Z hz (by omega)
      have e := hf _ _ hz hx zx
      have e' := hf _ _ (dual sz hz) (dual sz hx) (reverse_edge U (back hz hx zx))
      have g : turn (l (U \ Z)) (l (U \ X)) = turn (l Z) (l X) := by
        rw [flip Z hz,flip X hx]
        exact turn_flip _ _ (range_l _ hz) (range_l _ hx)
      rw [g] at e'
      constructor
      · omega
      · refine ⟨j - (l X - l Z + 1) / 4,?_⟩
        have q := Int.emod_add_ediv_mul (l X - l Z + 1) 4
        unfold turn at e
        omega
  have a := travel _ _ (dual sz hr) le_rfl
  rw [Finset.sdiff_sdiff_eq_self sub] at a
  obtain ⟨d,j,e⟩ := a
  have b := flip R hr
  have q := Int.emod_add_ediv_mul (l R + 2) 4
  omega

end Graph

section Pair
variable {m : ℕ}
variable (p : Finset (Fin m) → Prop) (v : Finset (Fin m) → ℝ)

def common (X Y : Finset (Fin m)) : Prop :=
  ∃ C D, near X C ∧ near Y D ∧ (p C ↔ p D)

def above (X Y : Finset (Fin m)) : Prop :=
  ∃ C D, near X C ∧ near Y D ∧ v D ≤ v C

def covered (X Y : Finset (Fin m)) : Prop :=
  common p X Y ∧ above v X Y ∧ above v Y X

lemma common_flip {X Y : Finset (Fin m)} (h : common p X Y) : common p Y X := by
  obtain ⟨C,D,a,b,c⟩ := h
  exact ⟨D,C,b,a,c.symm⟩

lemma covered_flip {X Y : Finset (Fin m)} (h : covered p v X Y) : covered p v Y X :=
  ⟨common_flip p h.1,h.2.2,h.2.1⟩

noncomputable def label (X Y : Finset (Fin m)) : ℤ := by
  classical
  exact if common p X Y then (if above v X Y then 1 else 3) else (if p X then 0 else 2)

def claims (i : ℤ) (C D : Finset (Fin m)) : Prop :=
  (i = 0 → p C ∧ ¬p D) ∧ (i = 1 → v D < v C) ∧
  (i = 2 → ¬p C ∧ p D) ∧ (i = 3 → v C < v D)

lemma label_info {X Y : Finset (Fin m)} (fail : ¬covered p v X Y) :
    (0 ≤ label p v X Y ∧ label p v X Y < 4) ∧
    label p v Y X = (label p v X Y + 2) % 4 ∧
    ∀ C D, near X C → near Y D → claims p v (label p v X Y) C D := by
  classical
  by_cases both : common p X Y
  · have rev := common_flip p both
    by_cases ge : above v X Y
    · have ng : ¬above v Y X := fun e => fail ⟨both,ge,e⟩
      have a : label p v X Y = 1 := by simp [label,both,ge]
      have b : label p v Y X = 3 := by simp [label,rev,ng]
      rw [a,b]
      refine ⟨by norm_num,by norm_num,?_⟩
      intro C D c d
      have h : v D < v C := lt_of_not_ge fun le => ng ⟨D,C,d,c,le⟩
      simpa [claims] using h
    have lt : v X < v Y := lt_of_not_ge fun le =>
      ge ⟨X,Y,self_near _,self_near _,le⟩
    have le : above v Y X := ⟨Y,X,self_near _,self_near _,lt.le⟩
    have a : label p v X Y = 3 := by simp [label,both,ge]
    have b : label p v Y X = 1 := by simp [label,rev,le]
    rw [a,b]
    refine ⟨by norm_num,by norm_num,?_⟩
    intro C D c d
    have h : v C < v D := lt_of_not_ge fun l => ge ⟨C,D,c,d,l⟩
    simpa [claims] using h
  have rev : ¬common p Y X := fun h => both (common_flip p h)
  by_cases xp : p X
  · have low (D) (d : near Y D) : ¬p D :=
      fun pd => both ⟨X,D,self_near _,d,iff_of_true xp pd⟩
    have high (C) (c : near X C) : p C := by
      by_contra pc
      exact both ⟨C,Y,c,self_near _,iff_of_false pc (low Y (self_near _))⟩
    have a : label p v X Y = 0 := by simp [label,both,xp]
    have b : label p v Y X = 2 := by simp [label,rev,low Y (self_near _)]
    rw [a,b]
    refine ⟨by norm_num,by norm_num,?_⟩
    intro C D c d
    simpa [claims] using And.intro (high C c) (low D d)
  have high (D) (d : near Y D) : p D := by
    by_contra pd
    exact both ⟨X,D,self_near _,d,iff_of_false xp pd⟩
  have low (C) (c : near X C) : ¬p C :=
    fun pc => both ⟨C,Y,c,self_near _,iff_of_true pc (high Y (self_near _))⟩
  have a : label p v X Y = 2 := by simp [label,both,xp]
  have b : label p v Y X = 0 := by simp [label,rev,high Y (self_near _)]
  rw [a,b]
  refine ⟨by norm_num,by norm_num,?_⟩
  intro C D c d
  simpa [claims] using And.intro (low C c) (high D d)

lemma not_opposite {i j : ℤ} {C D : Finset (Fin m)} (hi : 0 ≤ i ∧ i < 4)
    (a : claims p v i C D) (b : claims p v j C D) : j ≠ (i+2)%4 := by
  intro e
  have h : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
      (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) := by omega
  rcases h with ⟨u,w⟩|⟨u,w⟩|⟨u,w⟩|⟨u,w⟩
  · exact (b.2.2.1 w).1 (a.1 u).1
  · exact (lt_asymm (a.2.1 u)) (b.2.2.2 w)
  · exact (a.2.2.1 u).1 (b.1 w).1
  · exact (lt_asymm (a.2.2.2 u)) (b.2.1 w)

lemma trim_edge {X Y : Finset (Option (Fin m))} (e : edge X Y) :
    edge X.eraseNone Y.eraseNone := by
  have eq : X.eraseNone \ Y.eraseNone = (X \ Y).eraseNone := by ext; simp
  unfold edge
  rw [eq]
  exact (card_eraseNone_le _).trans e

lemma share {X Y : Finset (Option (Fin m))} (e : edge X Y) (f : edge Y X) :
    ∃ C, near X.eraseNone C ∧ near Y.eraseNone C := by
  refine ⟨X.eraseNone ∩ Y.eraseNone,⟨inter_subset_left,?_⟩,⟨inter_subset_right,?_⟩⟩
  · rw [sdiff_inter_self_left]
    exact trim_edge e
  rw [sdiff_inter_self_right]
  exact trim_edge f

lemma padded {U : Finset (Option (Fin m))} {k : ℕ} (sz : U.card = k+k) :
    ∃ X, vertex U k X ∧ covered p v X.eraseNone (U \ X).eraseNone := by
  classical
  by_contra missing
  let l := fun X : Finset (Option (Fin m)) => label p v X.eraseNone (U \ X).eraseNone
  have info (X) (hx : vertex U k X) :=
    label_info p v (X := X.eraseNone) (Y := (U \ X).eraseNone)
      (fun h => missing ⟨X,hx,h⟩)
  apply four_cycle sz l
  · exact fun X hx => (info X hx).1
  · intro X hx
    unfold l
    rw [Finset.sdiff_sdiff_eq_self hx.1]
    exact (info X hx).2.1
  intro X Y hx hy xy
  have yx := back hx hy xy
  obtain ⟨C,cx,cy⟩ := share xy yx
  obtain ⟨D,dx,dy⟩ := share (reverse_edge U yx) (reverse_edge U xy)
  exact not_opposite p v (info X hx).1 ((info X hx).2.2 C D cx dx)
    ((info Y hy).2.2 C D cy dy)

lemma trim_size (X : Finset (Option (Fin m))) :
    X.eraseNone.card ≤ X.card ∧ X.card ≤ X.eraseNone.card + 1 := by
  refine ⟨card_eraseNone_le _,?_⟩
  by_cases h : none ∈ X
  · rw [card_eraseNone_of_mem h]; omega
  rw [card_eraseNone_of_not_mem h]
  omega

lemma unpad (A B : Finset (Fin m)) (dis : Disjoint A B)
    (ab : A.card ≤ B.card + 1) (ba : B.card ≤ A.card + 1) :
    ∃ X ⊆ A ∪ B, X.card = A.card ∧ covered p v X ((A ∪ B) \ X) := by
  classical
  have total := card_union_of_disjoint dis
  obtain ⟨U,k,sz,proj⟩ :
      ∃ (U : Finset (Option (Fin m))) (k : ℕ), U.card = k+k ∧ U.eraseNone = A ∪ B := by
    by_cases eq : A.card = B.card
    · refine ⟨(A ∪ B).image some,A.card,?_,eraseNone_image_some _⟩
      rw [card_image_of_injective _ (Option.some_injective _)]
      omega
    refine ⟨(A ∪ B).insertNone,max A.card B.card,?_,eraseNone_insertNone _⟩
    rw [card_insertNone]
    omega
  obtain ⟨X,hx,ok⟩ := padded p v sz
  let Y := U \ X
  have hy : vertex U k Y := dual sz hx
  have right : (A ∪ B) \ X.eraseNone = Y.eraseNone := by
    rw [← proj]
    ext
    simp [Y]
  have left : (A ∪ B) \ Y.eraseNone = X.eraseNone := by
    rw [← proj]
    have e : U.eraseNone \ Y.eraseNone = (U \ Y).eraseNone := by ext; simp
    rw [e]
    unfold Y
    rw [Finset.sdiff_sdiff_eq_self hx.1]
  have subX : X.eraseNone ⊆ A ∪ B := by
    rw [← proj]
    intro t ht
    exact mem_eraseNone.mpr (hx.1 (mem_eraseNone.mp ht))
  have subY : Y.eraseNone ⊆ A ∪ B := by
    rw [← proj]
    intro t ht
    exact mem_eraseNone.mpr (hy.1 (mem_eraseNone.mp ht))
  have sum := card_sdiff_add_card_eq_card subX
  rw [right,total] at sum
  have xsize := trim_size X
  have ysize := trim_size Y
  have sx := hx.2
  have sy := hy.2
  by_cases eq : X.eraseNone.card = A.card
  · refine ⟨_,subX,eq,?_⟩
    rw [right]
    exact ok
  have eq' : Y.eraseNone.card = A.card := by omega
  refine ⟨_,subY,eq',?_⟩
  rw [left]
  exact covered_flip p v ok

end Pair
end SatPair3145

theorem balanced_bit_pair {m : ℕ} (A B : Finset (Fin m)) (dis : Disjoint A B)
    (ab : A.card ≤ B.card + 1) (ba : B.card ≤ A.card + 1)
    (p : Finset (Fin m) → Prop) (v : Finset (Fin m) → ℝ) :
    ∃ X ⊆ A ∪ B, X.card = A.card ∧
      (let Y := (A ∪ B) \ X
       (∃ C D, near X C ∧ near Y D ∧ (p C ↔ p D)) ∧
       (∃ C D, near X C ∧ near Y D ∧ v D ≤ v C) ∧
       (∃ C D, near X C ∧ near Y D ∧ v C ≤ v D)) := by
  obtain ⟨X,sub,c,bit,above,below⟩ := SatPair3145.unpad p v A B dis ab ba
  obtain ⟨D,C,d,a,h⟩ := below
  exact ⟨X,sub,c,bit,above,C,D,a,d,h⟩
