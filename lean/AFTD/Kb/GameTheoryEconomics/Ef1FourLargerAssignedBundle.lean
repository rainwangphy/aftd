import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_four_larger_assigned_bundle

Topic: fair_division   Node: 1655e7d213e1

Provenance: original. Related work: Open Question 1, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Related minimal envied subset argument in https://livrepository.liverpool.ac.uk/3122364/1/sicomp21EFX.pdf#page=11 for monotone goods. Here three arbitrary observers and four slots.

Fix a natural number m of items and three arbitrary real-valued set functions v on bundles of these items. A partition has four labeled slots, possibly empty. Available v X R means there is such a partition in which the three observers occupy distinct slots with respective bundles R i, the remaining slot holds X, and each observer passes EF1 against every slot. This means the rival has value at most the observer's own, either directly or after deleting one item from their union on both sides. A shortening is the bundle itself or that bundle with one item removed. Let S be a bundle and B i three pairwise disjoint bundles disjoint from S, each strictly preferred to S by its corresponding observer i. No exhaustion is required of S and B. Assume there is no R with Available v univ R, where univ is the entire item set. Then there exist X and R with Available v X R such that S is a strict subset of R i for some i, each i values every subset of X at most as much as R i, and for every ordered pair i,j there is a shortening Z of R j with v i Z ≤ v i (R i).
-/

namespace EfAnchor
open EfVacant Finset
set_option maxHeartbeats 1000000

variable {m : ℕ} {v : TripleProfile m} {S D X Y : Bag m}
abbrev I := Fin 3
abbrev Row (m : ℕ) := I → Bag m

def Offers (v : TripleProfile m) (S : Bag m) : Prop :=
  ∃ B : Row m, (∀ i, Disjoint S (B i)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, v i S < v i (B i)

def level (v : TripleProfile m) (S D : Bag m) (i : I) : ℝ :=
  min (v i S) (v i D)

/-- A partial seating with a designated bundle. Empty rivals are tested only after optimization. -/
structure Plan (v : TripleProfile m) (S D : Bag m) (R : Row m) : Prop where
  apart : ∀ i j, i ≠ j → Disjoint (R i) (R j)
  held : ∃ i, R i = D
  floor : ∀ i, level v S D i ≤ v i (R i)
  safe : ∀ i j, R j ≠ D → (R j).Nonempty → ∃ Z, Short Z (R j) ∧ v i Z ≤ v i (R i)

variable {R : Row m}

def rest (R : Row m) : Bag m := univ.filter (fun g => ∀ i, g ∉ R i)

lemma rest_free (R : Row m) (i : I) : Disjoint (rest R) (R i) :=
  disjoint_left.mpr fun _ hg => (mem_filter.mp hg).2 i

lemma complete (a : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (h : ∀ i, Test (v i) (R i) (rest R)) (k : ∀ i j, Test (v i) (R i) (R j)) :
    Available v (rest R) R := by
  let A : Fin 4 → Bag m := Fin.cons (rest R) R
  refine ⟨⟨A,?_,Fin.succ,Fin.succ_injective _,0,fun i => Fin.succ_ne_zero i,?_,?_⟩,h,k⟩
  · intro g
    by_cases p : ∃ i, g ∈ R i
    · obtain ⟨i,hi⟩ := p
      refine ⟨i.succ,by simpa [A],?_⟩
      intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · intro hg
        exact False.elim ((mem_filter.mp (show g ∈ rest R by simpa [A] using hg)).2 i hi)
      · intro hg
        have hl : g ∈ R l := by simpa [A] using hg
        exact congrArg Fin.succ (by
          by_contra ne
          exact disjoint_left.mp (a l i ne) hl hi)
    · push Not at p
      refine ⟨0,?_,?_⟩
      · simpa [A] using (show g ∈ rest R from mem_filter.mpr ⟨mem_univ _,p⟩)
      · intro j
        refine Fin.cases (fun _ => rfl) (fun l hg => ?_) j
        exact False.elim (p l (by simpa [A] using hg))
  · simp [A]
  · intro i
    simp [A]

lemma offers_or_held (mx : ¬ Offers v D)
    (a : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (d : ∀ i, R i = D ∨ Disjoint D (R i))
    (f : ∀ i, level v S D i ≤ v i (R i))
    (s : ∀ i j, R j ≠ D → (R j).Nonempty → ∃ Z, Short Z (R j) ∧ v i Z ≤ v i (R i)) :
    ∃ T, Plan v S D T ∧ ∀ i, v i (R i) ≤ v i (T i) := by
  by_cases p : ∃ i, R i = D
  · exact ⟨R,⟨a,p,f,s⟩,fun _ => le_rfl⟩
  have dd (i) := (d i).resolve_left fun e => p ⟨i,e⟩
  have lo : ∃ i, v i (R i) ≤ v i D := by
    by_contra! big
    exact mx ⟨R,dd,a,big⟩
  obtain ⟨k,hk⟩ := lo
  let T : Row m := fun i => if i = k then D else R i
  have up (i) : v i (R i) ≤ v i (T i) := by
    by_cases e : i = k
    · subst i
      simpa [T] using hk
    · simp [T,e]
  refine ⟨T,⟨?_,⟨k,by simp [T]⟩,fun i => (f i).trans (up i),?_⟩,up⟩
  · intro i j ne
    by_cases e : i = k
    · subst i
      simpa [T,Ne.symm ne] using dd j
    by_cases h : j = k
    · subst j
      simpa [T,e] using (dd i).symm
    simpa [T,e,h] using a i j ne
  · intro i j ne nj
    have h : j ≠ k := by rintro rfl; exact ne (by simp [T])
    have eq : T j = R j := if_neg h
    rw [eq] at ne nj ⊢
    obtain ⟨Z,z,hz⟩ := s i j ne nj
    exact ⟨Z,z,hz.trans (up i)⟩

lemma optimize (sub : Short S D) (mx : ¬ Offers v D)
    (h : ∃ R, Plan v S D R) :
    ∃ P T, Available v P T ∧ Disjoint D P ∧ (∃ i, T i = D) ∧
      (∀ i Z, Z ⊆ P → v i Z ≤ v i (T i)) ∧
      ∀ i j, ∃ Z, Short Z (T j) ∧ v i Z ≤ v i (T i) := by
  classical
  let opts : Finset (Row m) := univ.filter (Plan v S D)
  have ne : opts.Nonempty := by
    obtain ⟨R,hR⟩ := h
    exact ⟨R,mem_filter.mpr ⟨mem_univ _,hR⟩⟩
  obtain ⟨R,hr,best⟩ := exists_max_image opts (fun T => ∑ i, v i (T i)) ne
  have ok := (mem_filter.mp hr).2
  obtain ⟨a,ha⟩ := ok.held
  have da : Disjoint D (rest R) := ha ▸ (rest_free R a).symm
  have quiet : ∀ B ⊆ rest R, ∀ i, v i B ≤ v i (R i) := by
    by_contra! bad
    let L := (rest R).powerset.filter fun B => ∃ i, v i (R i) < v i B
    have live : L.Nonempty := by
      obtain ⟨B,b,i,hi⟩ := bad
      exact ⟨B,mem_filter.mpr ⟨mem_powerset.mpr b,i,hi⟩⟩
    obtain ⟨B,hB,small⟩ := exists_min_image L card live
    obtain ⟨b,t,ht⟩ := mem_filter.mp hB
    have br := mem_powerset.mp b
    have near (hb : B.Nonempty) (i) : ∃ Z, Short Z B ∧ v i Z ≤ v i (R i) := by
      obtain ⟨g,hg⟩ := hb
      refine ⟨B.erase g,.inr ⟨g,hg,rfl⟩,?_⟩
      by_contra! hi
      have hz : B.erase g ∈ L := mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans br),i,hi⟩
      exact (not_le.mpr (card_lt_card (erase_ssubset hg))) (small _ hz)
    let V : Row m := fun i => if i = t then B else R i
    have up (i) : v i (R i) ≤ v i (V i) := by
      by_cases e : i = t
      · subst i
        simpa [V] using ht.le
      · simp [V,e]
    have db (i) := disjoint_of_subset_left br (rest_free R i)
    have av : ∀ i j, i ≠ j → Disjoint (V i) (V j) := by
      intro i j ij
      by_cases e : i = t
      · subst i
        simpa [V,Ne.symm ij] using db j
      by_cases p : j = t
      · subst j
        simpa [V,e] using (db i).symm
      simpa [V,e,p] using ok.apart i j ij
    have dv (i) : V i = D ∨ Disjoint D (V i) := by
      by_cases e : i = t
      · right
        simpa [V,e] using disjoint_of_subset_right br da
      by_cases p : i = a
      · left
        rw [show V i = R i from if_neg e, p,ha]
      right
      rw [show V i = R i from if_neg e, ← ha]
      exact ok.apart _ _ (Ne.symm p)
    have sv : ∀ i j, V j ≠ D → (V j).Nonempty → ∃ Z, Short Z (V j) ∧ v i Z ≤ v i (V i) := by
      intro i j d n
      have w : ∃ Z, Short Z (V j) ∧ v i Z ≤ v i (R i) := by
        by_cases e : j = t
        · rw [show V j = B from if_pos e] at n ⊢
          exact near n i
        rw [show V j = R j from if_neg e] at n d ⊢
        exact ok.safe i j d n
      obtain ⟨Z,z,hz⟩ := w
      exact ⟨Z,z,hz.trans (up i)⟩
    obtain ⟨T,p,rise⟩ := offers_or_held mx av dv (fun i => (ok.floor i).trans (up i)) sv
    have ht' : v t (R t) < v t (V t) := by simpa [V] using ht
    exact (not_lt.mpr (best T (mem_filter.mpr ⟨mem_univ _,p⟩)))
      (sum_lt_sum (fun i _ => (up i).trans (rise i)) ⟨t,mem_univ _,ht'.trans_le (rise t)⟩)
  suffices safe : ∀ i j, ∃ Z, Short Z (R j) ∧ v i Z ≤ v i (R i) by
    refine ⟨_,R,complete ok.apart (fun i => .inl (quiet _ (Subset.refl _) i)) ?_,da,⟨a,ha⟩,
      fun i Z z => quiet Z z i,safe⟩
    intro i j
    by_cases e : i = j
    · subst j; exact .inl le_rfl
    exact (test_iff (ok.apart i j e)).2 (.inl (safe i j))
  intro i j
  by_cases d : R j = D
  · rw [d]
    rcases le_total (v i S) (v i D) with hs|hd
    · exact ⟨S,sub,(min_eq_left hs).symm.le.trans (ok.floor i)⟩
    exact ⟨D,.inl rfl,(min_eq_right hd).symm.le.trans (ok.floor i)⟩
  by_cases n : (R j).Nonempty
  · exact ok.safe i j d n
  rw [not_nonempty_iff_eq_empty.mp n]
  exact ⟨∅,.inl rfl,quiet ∅ (empty_subset _) _⟩

variable {p q i j : I}

def Ready (v : TripleProfile m) (S D : Bag m) (p : I) (X : Bag m) : Prop :=
  level v S D p < v p X ∧
    ∀ i, i ≠ p → X.Nonempty → ∃ Z, Short Z X ∧ v i Z ≤ level v S D i

lemma seed (pq : p ≠ q) (x : Ready v S D p X) (y : level v S D q < v q Y)
    (dx : Disjoint D X) (dy : Disjoint D Y) (xy : Disjoint X Y)
    (yh : ∀ i, i ≠ q → Y.Nonempty → ∃ Z, Short Z Y ∧
      (v i Z ≤ level v S D i ∨ (i = p ∧ v p Z ≤ v p X))) :
    ∃ R, Plan v S D R := by
  let R : Row m := fun l => if l = p then X else if l = q then Y else D
  have rx : R p = X := by simp [R]
  have ry : R q = Y := by simp [R,Ne.symm pq]
  have rd (l) (hp : l ≠ p) (hq : l ≠ q) : R l = D := by simp [R,hp,hq]
  have floor (l) : level v S D l ≤ v l (R l) := by
    by_cases hp : l = p
    · subst l; rw [rx]; exact x.1.le
    by_cases hq : l = q
    · subst l; rw [ry]; exact y.le
    rw [rd l hp hq]
    exact min_le_right _ _
  have aux : ∀ a b : I, a ≠ b → ∃ c : I, c ≠ a ∧ c ≠ b := by decide
  have uniq : ∀ a b r s : I, a ≠ b → r ≠ a → r ≠ b → s ≠ a → s ≠ b → r = s := by decide
  obtain ⟨r,rp,rq⟩ := aux p q pq
  refine ⟨R,?_,⟨r,rd _ rp rq⟩,floor,?_⟩
  · intro l k e
    by_cases lp : l = p
    · subst l; rw [rx]
      by_cases kq : k = q
      · rw [kq,ry]; exact xy
      rw [rd k (Ne.symm e) kq]; exact dx.symm
    by_cases lq : l = q
    · subst l; rw [ry]
      by_cases kp : k = p
      · rw [kp,rx]; exact xy.symm
      rw [rd k kp (Ne.symm e)]; exact dy.symm
    rw [rd l lp lq]
    by_cases kp : k = p
    · rw [kp,rx]; exact dx
    by_cases kq : k = q
    · rw [kq,ry]; exact dy
    exact False.elim (e (uniq p q l k pq lp lq kp kq))
  · intro l k ne n
    by_cases same : l = k
    · subst k; exact ⟨_,.inl rfl,le_rfl⟩
    by_cases kp : k = p
    · subst k; rw [rx] at n ⊢
      obtain ⟨Z,z,hz⟩ := x.2 l same n
      exact ⟨Z,z,hz.trans (floor _)⟩
    by_cases kq : k = q
    · subst k; rw [ry] at n ⊢
      obtain ⟨Z,z,hz⟩ := yh l same n
      refine ⟨Z,z,?_⟩
      rcases hz with h|⟨rfl,h⟩
      · exact h.trans (floor _)
      · simpa only [rx] using h
    exact False.elim (ne (rd _ kp kq))

lemma first_hit (v : TripleProfile m) (S D : Bag m) (P : I → Prop)
    (h : ∃ i Z, P i ∧ Z ⊆ X ∧ level v S D i < v i Z) :
    ∃ j T, P j ∧ T ⊆ X ∧ level v S D j < v j T ∧
      ∀ U, U ⊂ T → ∀ i, P i → v i U ≤ level v S D i := by
  classical
  let F := X.powerset.filter fun T => ∃ i, P i ∧ level v S D i < v i T
  have ne : F.Nonempty := by
    obtain ⟨i,Z,p,s,l⟩ := h
    exact ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr s,i,p,l⟩⟩
  obtain ⟨T,ht,mi⟩ := exists_min_image F card ne
  obtain ⟨t,j,p,l⟩ := mem_filter.mp ht
  have st := mem_powerset.mp t
  refine ⟨j,T,p,st,l,?_⟩
  intro U u i ip
  by_contra! bad
  exact (not_le.mpr (card_lt_card u))
    (mi U (mem_filter.mpr ⟨mem_powerset.mpr (u.1.trans st),i,ip,bad⟩))

lemma force (np : ¬ ∃ R, Plan v S D R)
    (dx : Disjoint D X) (dy : Disjoint D Y) (xy : Disjoint X Y)
    (x : Ready v S D p X)
    (h : ∃ j T, j ≠ p ∧ T ⊆ Y ∧ level v S D j < v j T) :
    ∃ U, U ⊂ Y ∧ Ready v S D p U ∧ v p X < v p U := by
  obtain ⟨j,T,jp,t,hi,lo⟩ := first_hit v S D (· ≠ p) h
  have key : ¬ ∀ i, i ≠ j → T.Nonempty → ∃ Z, Short Z T ∧
      (v i Z ≤ level v S D i ∨ (i = p ∧ v p Z ≤ v p X)) := by
    intro good
    exact np (seed (Ne.symm jp) x hi dx (disjoint_of_subset_right t dy)
      (disjoint_of_subset_right t xy) good)
  push Not at key
  obtain ⟨i,_,⟨g,hg⟩,bad⟩ := key
  let U := T.erase g
  have e : U ⊂ T := erase_ssubset hg
  have b := bad U (.inr ⟨g,hg,rfl⟩)
  have ip : i = p := by
    by_contra ne
    exact (not_lt.mpr (lo U e i ne)) b.1
  subst i
  have gain : v p X < v p U := by
    by_contra! le
    exact (not_lt.mpr le) (b.2 rfl)
  exact ⟨U,Finset.ssubset_of_ssubset_of_subset e t,
    ⟨x.1.trans gain,fun l lp _ => ⟨_,.inl rfl,lo U e l lp⟩⟩,gain⟩

def Private (v : TripleProfile m) (S : Bag m) (i : I) (X : Bag m) :=
  ∀ j, j ≠ i → ∀ Z ⊆ X, v j Z ≤ v j S

def Transfer (v : TripleProfile m) (S : Bag m) (i : I) (X Y : Bag m) :=
  Private v S i X ∧ ∃ Z, Z ⊂ Y ∧ v i X < v i Z

lemma top_ready (np : ¬ ∃ R, Plan v S D R) (ij : i ≠ j)
    (dx : Disjoint D X) (dy : Disjoint D Y) (xy : Disjoint X Y)
    (x : v i S < v i X) (y : v j S < v j Y)
    {T : Bag m} (sub : T ⊆ X) (rt : Ready v S D p T)
    (top : ∀ U ⊆ Y, Ready v S D p U → v p U ≤ v p T) :
    Transfer v S j Y X := by
  have locked : ∀ l, l ≠ p → ∀ U ⊆ Y, v l U ≤ level v S D l := by
    intro l lp U u
    by_contra! up
    obtain ⟨Z,z,hz,gt⟩ := force np (disjoint_of_subset_right sub dx) dy
      (disjoint_of_subset_left sub xy) rt ⟨l,U,lp,u,up⟩
    exact (not_lt.mpr (top Z z.1 hz)) gt
  have eq : j = p := by
    by_contra ne
    exact (not_lt.mpr ((locked j ne Y Subset.rfl).trans (min_le_left _ _))) y
  subst p
  have ry : Ready v S D j Y := ⟨(min_le_left _ _).trans_lt y,
    fun l ne _ => ⟨_,.inl rfl,locked l ne _ Subset.rfl⟩⟩
  obtain ⟨Z,z,_,gt⟩ := force np dy dx xy.symm ry
    ⟨i,X,ij,Subset.rfl,(min_le_left _ _).trans_lt x⟩
  exact ⟨fun l ne U u => (locked l ne U u).trans (min_le_left _ _),Z,z,gt⟩

lemma alternatives (np : ¬ ∃ R, Plan v S D R) (ij : i ≠ j)
    (dx : Disjoint D X) (dy : Disjoint D Y) (xy : Disjoint X Y)
    (x : v i S < v i X) (y : v j S < v j Y) :
    Transfer v S i X Y ∨ Transfer v S j Y X := by
  classical
  obtain ⟨p,T,_,tx,gt,small⟩ := first_hit (X:=X) v S D (fun _ => True)
    ⟨i,X,trivial,Subset.rfl,(min_le_left _ _).trans_lt x⟩
  have rt : Ready v S D p T := by
    refine ⟨gt,?_⟩
    rintro l _ ⟨g,hg⟩
    exact ⟨_,.inr ⟨g,hg,rfl⟩,small _ (erase_ssubset hg) l trivial⟩
  let M := (X.powerset ∪ Y.powerset).filter (Ready v S D p)
  have live : T ∈ M := mem_filter.mpr ⟨mem_union_left _ (mem_powerset.mpr tx),rt⟩
  obtain ⟨Z,hz,top⟩ := exists_max_image M (v p) ⟨T,live⟩
  obtain ⟨z,rz⟩ := mem_filter.mp hz
  rcases mem_union.mp z with a|b
  · exact Or.inr (top_ready np ij dx dy xy x y (mem_powerset.mp a) rz
      fun U u r => top _ (mem_filter.mpr ⟨mem_union_right _ (mem_powerset.mpr u),r⟩))
  · exact Or.inl (top_ready np ij.symm dy dx xy.symm y x (mem_powerset.mp b) rz
      fun U u r => top _ (mem_filter.mpr ⟨mem_union_left _ (mem_powerset.mpr u),r⟩))

def NoStart (v : TripleProfile m) (S : Bag m) :=
  ∀ g, g ∉ S → ¬ ∃ R, Plan v S (insert g S) R

lemma clash (ns : NoStart v S) (ij : i ≠ j)
    (dx : Disjoint S X) (dy : Disjoint S Y) (xy : Disjoint X Y)
    (x : v i S < v i X) (y : v j S < v j Y)
    (g : Fin m) (gs : g ∉ S) (gx : g ∉ X) (gy : g ∉ Y) :
    Transfer v S i X Y ∨ Transfer v S j Y X :=
  alternatives (ns g gs) ij (disjoint_insert_left.mpr ⟨gx,dx⟩)
    (disjoint_insert_left.mpr ⟨gy,dy⟩) xy x y

lemma blocked {k : I} {Z : Bag m} (ns : NoStart v S) (ij : i ≠ j) (ik : i ≠ k)
    (hx : Disjoint S X) (hy : Disjoint S Y) (hz : Disjoint S Z)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (x : v i S < v i X) (y : v j S < v j Y) (z : v k S < v k Z)
    (tr : Transfer v S i X Y) : False := by
  classical
  obtain ⟨priv,A,a,gt⟩ := tr
  have noY : ¬ Private v S j Y :=
    fun p => (not_lt.mpr (p i ij A a.1)) (x.trans gt)
  obtain ⟨g,gy,ga⟩ := (ssubset_iff_of_subset a.1).mp a
  have cz := clash ns ik hx hz xz x z g (disjoint_right.mp hy gy)
    (disjoint_right.mp xy gy) (disjoint_left.mp yz gy)
  have step : Transfer v S i X Z := by
    refine cz.resolve_right ?_
    rintro ⟨_,B,b,hb⟩
    exact (not_lt.mpr (priv k ik.symm B b.1)) (z.trans hb)
  obtain ⟨B,b,bg⟩ := step.2
  have noZ : ¬ Private v S k Z :=
    fun p => (not_lt.mpr (p i ik B b.1)) (x.trans bg)
  let M := (Y.powerset ∪ Z.powerset).filter (fun T => T ⊂ Y ∨ T ⊂ Z)
  have live : A ∈ M := mem_filter.mpr ⟨mem_union_left _ (mem_powerset.mpr a.1),Or.inl a⟩
  obtain ⟨U,hu,top⟩ := exists_max_image M (v i) ⟨A,live⟩
  have u : v i S < v i U := (x.trans gt).trans_le (top _ live)
  rcases (mem_filter.mp hu).2 with eq|eq
  · obtain ⟨w,wy,wu⟩ := (ssubset_iff_of_subset eq.1).mp eq
    have p := clash ns ik (disjoint_of_subset_right eq.1 hy) hz
      (disjoint_of_subset_left eq.1 yz) u z w (disjoint_right.mp hy wy)
      wu (disjoint_left.mp yz wy)
    obtain ⟨_,V,vz,lt⟩ := p.resolve_right (fun h => noZ h.1)
    exact (not_lt.mpr (top V (mem_filter.mpr
      ⟨mem_union_right _ (mem_powerset.mpr vz.1), Or.inr vz⟩))) lt
  · obtain ⟨w,wz,wu⟩ := (ssubset_iff_of_subset eq.1).mp eq
    have p := clash ns ij (disjoint_of_subset_right eq.1 hz) hy
      (disjoint_of_subset_left eq.1 yz.symm) u y w (disjoint_right.mp hz wz)
      wu (disjoint_right.mp yz wz)
    obtain ⟨_,V,vy,lt⟩ := p.resolve_right (fun h => noY h.1)
    exact (not_lt.mpr (top V (mem_filter.mpr
      ⟨mem_union_left _ (mem_powerset.mpr vy.1), Or.inl vy⟩))) lt

lemma start (hs : S ≠ univ) (offers : Offers v S) : ∃ g ∉ S, ∃ R, Plan v S (insert g S) R := by
  obtain ⟨B,d,e,p⟩ := offers
  obtain ⟨g,gs⟩ : ∃ g, g ∉ S := by by_contra! all; exact hs (eq_univ_of_forall all)
  have two : ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ g ∉ B i ∧ g ∉ B j := by
    by_cases h : g ∈ B 0
    · exact ⟨1,2,0,by decide,by decide,by decide,disjoint_left.mp (e 0 1 (by decide)) h,
        disjoint_left.mp (e 0 2 (by decide)) h⟩
    by_cases t : g ∈ B 1
    · exact ⟨0,2,1,by decide,by decide,by decide,h,disjoint_left.mp (e 1 2 (by decide)) t⟩
    exact ⟨0,1,2,by decide,by decide,by decide,h,t⟩
  obtain ⟨i,j,k,ij,ik,jk,gi,gj⟩ := two
  by_contra ns
  have nh : NoStart v S := fun x hx h => ns ⟨x,hx,h⟩
  rcases clash nh ij (d i) (d j) (e i j ij) (p i) (p j) g gs gi gj with a|a
  · exact blocked nh ij ik (d i) (d j) (d k) (e i j ij) (e i k ik) (e j k jk) (p i) (p j) (p k) a
  · exact blocked nh ij.symm jk (d j) (d i) (d k) (e j i ij.symm) (e j k jk) (e i k ik)
      (p j) (p i) (p k) a

lemma whole (h : Offers v univ) : ∃ R, Available v univ R := by
  obtain ⟨B,d,_,high⟩ := h
  have z (i) : B i = ∅ := eq_empty_of_forall_notMem (fun x hx => disjoint_left.mp (d i) (mem_univ x) hx)
  let R : Row m := fun _ => ∅
  have hr : rest R = univ := by ext; simp [rest,R]
  rw [← hr]
  refine ⟨R,complete (by simp [R]) (fun i => .inl ?_) (by intro i j; exact .inl le_rfl)⟩
  rw [hr]
  simpa [R,z i] using (high i).le

lemma force_anchor (h : Offers v S) (no : ¬ ∃ R, Available v univ R) :
    ∃ X R, Available v X R ∧ (∃ i, S ⊂ R i) ∧
      (∀ i Z, Z ⊆ X → v i Z ≤ v i (R i)) ∧
      ∀ i j, ∃ Z, Short Z (R j) ∧ v i Z ≤ v i (R i) := by
  classical
  let F : Finset (Bag m) := univ.filter fun T => S ⊆ T ∧ Offers v T
  have live : S ∈ F := mem_filter.mpr ⟨mem_univ _, Subset.rfl,h⟩
  obtain ⟨T,ht,maximal⟩ := exists_max_image F card ⟨S,live⟩
  obtain ⟨st,ok⟩ := (mem_filter.mp ht).2
  have nt : T ≠ univ := fun eq => no (whole (eq ▸ ok))
  obtain ⟨g,ng,seat⟩ := start nt ok
  have sd : S ⊆ insert g T := st.trans (subset_insert _ _)
  have mx : ¬ Offers v (insert g T) := by
    intro e
    have b := maximal _ (mem_filter.mpr ⟨mem_univ _,sd,e⟩)
    rw [card_insert_of_notMem ng] at b
    omega
  have short : Short T (insert g T) := .inr ⟨g,mem_insert_self _ _,(erase_insert ng).symm⟩
  obtain ⟨X,R,a,_,⟨i,hi⟩,quiet,safe⟩ := optimize short mx seat
  refine ⟨X,R,a,⟨i,?_⟩,quiet,safe⟩
  rw [hi]
  exact (ssubset_iff_of_subset sd).mpr ⟨g,mem_insert_self _ _,fun x => ng (st x)⟩
end EfAnchor

open EfVacant Finset in
theorem ef1_four_larger_assigned_bundle {m : ℕ} (v : TripleProfile m) (S : Bag m)
    (B : Fin 3 → Bag m) (free : ∀ i, Disjoint S (B i))
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (better : ∀ i, v i S < v i (B i))
    (no : ¬ ∃ R, Available v univ R) :
    ∃ X R, Available v X R ∧ (∃ i, S ⊂ R i) ∧
      (∀ i Z, Z ⊆ X → v i Z ≤ v i (R i)) ∧
      ∀ i j, ∃ Z, Short Z (R j) ∧ v i Z ≤ v i (R i) :=
  EfAnchor.force_anchor ⟨B,free,sep,better⟩ no
