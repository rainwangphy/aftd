import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionTest
import AFTD.Kb.Tcs.ColoringProfileProjectionMatching
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences

/-!
# coloring_profile_projection_product_cut

Topic: information   Node: abf4c7c2f7bb

Provenance: helper lemma. OP-4256, IN-3473, toward coloring_profile_nested_shared_optimum and ordered blocks. See the recurrence in arXiv:2612.27023 and the bounded-size Theorem 11 in arXiv:2612.29650. New argument recorded in state/campaigns/color3473/Pivot.md.

At m>0 let y on Fin m and real z satisfy ColoringPivot.Contact, meaning 0<z<1, each coordinate in [z,1], total product at least z and ∏ y ≤ z + (∏_{i∈A}(y_i−z)) (∏_{i∉A} y_i−z) for each proper subset A. For any count vector k, budget E and corrections f satisfying ColoringKernel.cuts z E k f, the sum over nonempty families C of f(C) times the product of y over positions outside the union of C is at most E.
-/

namespace ColoringPivot
noncomputable section
open Finset
variable {m : ℕ} {z : ℝ} {y : Fin m → ℝ}
  {A B U V H : Finset (Fin m)} {i : Fin m}

def prodY (y : Fin m → ℝ) (A : Finset (Fin m)) := ∏ i ∈ A, y i
def derivY (y : Fin m → ℝ) (A : Finset (Fin m)) :=
  ∑ i ∈ A, prodY y (A.erase i)
def below (y : Fin m → ℝ) (z : ℝ) (A : Finset (Fin m)) :=
  prodY (fun i => y i - z) A

structure Contact (y : Fin m → ℝ) (z : ℝ) : Prop where
  pos : 0 < z
  small : z < 1
  low : ∀ i, z ≤ y i
  high : ∀ i, y i ≤ 1
  mass : z ≤ prodY y univ
  down : ∀ A, (univ \ A).Nonempty →
    prodY y univ ≤ z + below y z A * (prodY y (univ \ A) - z)

lemma prod_ins (hi : i ∉ A) : prodY y (insert i A) = y i * prodY y A := prod_insert hi
lemma deriv_ins (hi : i ∉ A) :
    derivY y (insert i A) = prodY y A + y i * derivY y A := by
  rw [derivY,sum_insert hi,erase_insert hi,derivY,mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,prod_ins (notMem_mono (erase_subset ..) hi)]

lemma prod_nn (h : Contact y z) (A : Finset (Fin m)) : 0 ≤ prodY y A :=
  prod_nonneg fun i _ => h.pos.le.trans (h.low i)
lemma prod_le (h : Contact y z) (A : Finset (Fin m)) : prodY y A ≤ 1 :=
  prod_le_one (fun i _ => h.pos.le.trans (h.low i)) (fun i _ => h.high i)
lemma below_nn (h : Contact y z) (A : Finset (Fin m)) : 0 ≤ below y z A :=
  prod_nonneg fun i _ => sub_nonneg.mpr (h.low i)
lemma below_le (h : Contact y z) (A : Finset (Fin m)) : below y z A ≤ prodY y A :=
  prod_le_prod (fun i _ => sub_nonneg.mpr (h.low i)) (fun i _ => sub_le_self _ h.pos.le)

lemma prod_anti (h : Contact y z) (s : A ⊆ B) : prodY y B ≤ prodY y A := by
  have d : Disjoint A (B \ A) := disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 u
  have e : prodY y B = prodY y A * prodY y (B \ A) := by
    rw [prodY,prodY,prodY,← prod_union d,union_sdiff_of_subset s]
  rw [e]
  exact mul_le_of_le_one_right (prod_nn h _) (prod_le h _)

lemma deriv_plain (h : Contact y z) (A : Finset (Fin m)) :
    derivY y A ≤ 1 + ((A.card:ℝ)-1)*prodY y A := by
  induction A using Finset.induction_on with
  | empty => simp [derivY,prodY]
  | @insert i A hi ih =>
    rw [deriv_ins hi,prod_ins hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have a := mul_le_mul_of_nonneg_left ih (h.pos.le.trans (h.low i))
    have b := mul_nonneg (sub_nonneg.mpr (h.high i)) (sub_nonneg.mpr (prod_le h A))
    linarith only [a,b]

lemma secant_step (zp : 0 < z) (zz : z < 1)
    {p b d r x : ℝ} (bn : 0 ≤ b) (lo : z ≤ x) (hi : x ≤ 1)
    (plain : d ≤ 1 + (r-1)*p)
    (sec : z*d ≤ z^2 + (1+(r-2)*z)*(p-b)) (r1 : 1 ≤ r) :
    z*(p+x*d) ≤ z^2 + (1+(r-1)*z)*(x*p-(x-z)*b) := by
  have a := mul_le_mul_of_nonneg_left plain (sq_nonneg z)
  have e : z*(p+z*d) ≤ z^2 + (1+(r-1)*z)*(z*p-(z-z)*b) := by
    linarith only [a]
  have f : z*(p+1*d) ≤ z^2 + (1+(r-1)*z)*(1*p-(1-z)*b) := by
    linarith only [sec,mul_nonneg (mul_nonneg (sub_nonneg.mpr r1) (sq_nonneg z)) bn]
  have g := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hi)
  have k := mul_le_mul_of_nonneg_left f (sub_nonneg.mpr lo)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr zz)
  linarith only [g,k]

lemma secant (h : Contact y z) (A : Finset (Fin m)) (ne : A.Nonempty) :
    z*derivY y A ≤ z^2 + (1+((A.card:ℝ)-2)*z)*(prodY y A - below y z A) := by
  induction A using Finset.induction_on with
  | empty => simp at ne
  | @insert i A hi ih =>
    rcases A.eq_empty_or_nonempty with rfl|a
    · simp [derivY,below,prodY]; nlinarith
    rw [deriv_ins hi,prod_ins hi,below,prod_ins hi,card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,show (A.card:ℝ)+1-2 = (A.card:ℝ)-1 by ring]
    have r1 : 1 ≤ (A.card:ℝ) := by exact_mod_cast card_pos.mpr a
    exact secant_step h.pos h.small (below_nn h A)
      (h.low i) (h.high i) (deriv_plain h A) (ih a) r1

def demand (y : Fin m → ℝ) (z : ℝ) (U : Finset (Fin m)) :=
  prodY y (univ \ U) - z

lemma dem_nn (h : Contact y z) (U : Finset (Fin m)) : 0 ≤ demand y z U :=
  sub_nonneg.mpr (h.mass.trans (prod_anti h (subset_univ _)))

lemma dem_mono (h : Contact y z) (s : U ⊆ V) : demand y z U ≤ demand y z V :=
  sub_le_sub (prod_anti h (sdiff_subset_sdiff Subset.rfl s)) le_rfl

lemma dem_sum (h : Contact y z) (A : Finset (Fin m)) (ne : (univ \ A).Nonempty) :
    (∑ i ∈ A, demand y z {i}) + demand y z (univ \ A) ≤ 1-z := by
  rcases A.eq_empty_or_nonempty with rfl|a
  · simp [demand,prodY]
  let b := prodY y (univ \ A)
  have e : (∑ i ∈ A, demand y z {i}) = b * derivY y A - (A.card:ℝ)*z := by
    simp only [demand,sum_sub_distrib,sum_const,nsmul_eq_mul,derivY,mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have d : Disjoint (univ \ A) (A.erase i) :=
      disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hu).2 (mem_erase.mp hv).2
    have f : univ \ ({i} : Finset (Fin m)) = (univ \ A) ∪ (A.erase i) := by
      ext j
      simp only [mem_sdiff,mem_union,mem_erase,mem_singleton,mem_univ]
      grind
    rw [f]
    exact prod_union d
  have e' : prodY y univ = b * prodY y A := by
    have d : Disjoint (univ \ A) A :=
      disjoint_left.mpr fun _ hu => (mem_sdiff.mp hu).2
    dsimp [b,prodY]
    rw [← prod_union d,sdiff_union_of_subset (subset_univ A)]
  have small : z ≤ b := h.mass.trans (prod_anti h (subset_univ _))
  have r : 1 ≤ (A.card:ℝ) := by exact_mod_cast card_pos.mpr a
  have bnd := secant_step h.pos h.small (below_nn h A) small (prod_le h _)
    (deriv_plain h A) (secant h A a) r
  have c : 0 ≤ 1+((A.card:ℝ)-1)*z :=
    add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr r) h.pos.le)
  have d : b*prodY y A - (b-z)*below y z A ≤ z := by
    have g := h.down A ne
    rw [e'] at g
    unfold b at *
    linarith only [g]
  have rev : univ \ (univ \ A) = A := by ext; simp
  rw [e,demand,rev]
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [bnd,mul_le_mul_of_nonneg_left d c]

lemma dem_increment (a : V ⊆ U) :
    demand y z U - demand y z V = prodY y (univ \ U) * (1-prodY y (U \ V)) := by
  have d : Disjoint (univ \ U) (U \ V) :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).1
  have e : (univ \ U) ∪ (U \ V) = (univ \ V) := by
    ext i
    have t := @a i
    simp only [mem_union,mem_sdiff,mem_univ]
    tauto
  have p : prodY y (univ \ U) * prodY y (U \ V) = prodY y (univ \ V) := by
    rw [prodY,prodY,← prod_union d,e]
    rfl
  unfold demand
  linarith only [p]

lemma exchange (h : Contact y z) (u : A ⊆ U) (v : B ⊆ V) (eq : U \ A = V \ B)
    (cmp : demand y z V ≤ demand y z U) :
    demand y z A + demand y z V ≤ demand y z U + demand y z B := by
  have c : prodY y (univ \ V) ≤ prodY y (univ \ U) :=
    (sub_le_sub_iff_right z).mp cmp
  have q := mul_le_mul_of_nonneg_right c (sub_nonneg.mpr (prod_le h (U \ A)))
  have t := dem_increment (z := z) (y := y) u
  rw [eq] at q t
  linarith only [t,dem_increment (y := y) (z := z) v,q]

lemma super (h : Contact y z) (A B : Finset (Fin m)) :
    demand y z A + demand y z B ≤ demand y z (A ∪ B) + demand y z (A ∩ B) := by
  apply exchange h subset_union_left inter_subset_right _ (dem_mono h subset_union_right)
  ext
  simp only [mem_sdiff,mem_union,mem_inter]
  tauto

variable {v : Fin m → ℝ}

def pays (y : Fin m → ℝ) (z : ℝ) (v : Fin m → ℝ) :=
  ∀ U : Finset (Fin m), U.Nonempty → demand y z U ≤ ∑ j ∈ U, v j

def tight (y : Fin m → ℝ) (z : ℝ) (v : Fin m → ℝ) (U : Finset (Fin m)) :=
  U.Nonempty ∧ demand y z U = ∑ j ∈ U, v j

lemma shrink (h : Contact y z) (S : Finset (Fin m)) :
    ∃ v, pays y z v ∧ ∀ i ∈ S, ∃ U, i ∈ U ∧ tight y z v U := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,?_,by simp⟩
    intro A ha
    simp only [sum_const,nsmul_eq_mul,mul_one,demand]
    have a : 1 ≤ (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
    linarith only [a,h.pos,prod_le h (univ \ A)]
  | @insert i S hi ih =>
    obtain ⟨v,p,t⟩ := ih
    let f (A : Finset (Fin m)) := demand y z A - ∑ j ∈ A.erase i, v j
    let T := univ.filter (fun A : Finset (Fin m) => i ∈ A)
    have ne : T.Nonempty := ⟨{i},by simp [T]⟩
    obtain ⟨A,hA,b⟩ := exists_max_image T f ne
    let w := fun j => if j = i then f A else v j
    have mem : i ∈ A := (mem_filter.mp hA).2
    have off (U : Finset (Fin m)) (e : i ∉ U) : (∑ j ∈ U, w j) = ∑ j ∈ U, v j :=
      sum_congr rfl fun j hj => if_neg (ne_of_mem_of_not_mem hj e)
    have eq (U : Finset (Fin m)) (e : i ∈ U) :
        (∑ j ∈ U, w j) = f A + ∑ j ∈ U.erase i, v j := by
      rw [← add_sum_erase U w e,off (U.erase i) (notMem_erase i U),show w i = f A by simp [w]]
    have p' : pays y z w := by
      intro U u
      by_cases e : i ∈ U
      · rw [eq U e,← sub_le_iff_le_add]
        exact b U (mem_filter.mpr ⟨mem_univ _,e⟩)
      rw [off U e]
      exact p U u
    refine ⟨w,p',?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨A,mem,⟨_,mem⟩,by rw [eq A mem]; simp [f]⟩
    obtain ⟨U,u,a,e⟩ := t j hj
    refine ⟨U,u,a,le_antisymm (p' U a) ?_⟩
    rw [e]
    refine sum_le_sum fun k _ => ?_
    by_cases ki : k = i
    · subst k
      have g := p A ⟨_,mem⟩
      rw [← add_sum_erase A v mem] at g
      simp only [w,if_pos rfl,f]
      linarith only [g]
    exact (if_neg ki).le

lemma tight_union (h : Contact y z) (p : pays y z v)
    (a : tight y z v A) (b : tight y z v B) (d : (A ∩ B).Nonempty) :
    tight y z v (A ∪ B) := by
  have n := a.1.mono (show A ⊆ A ∪ B from subset_union_left)
  refine ⟨n,le_antisymm (p _ n) ?_⟩
  have e : (∑ i ∈ A ∪ B, v i) + (∑ i ∈ A ∩ B, v i) = (∑ i ∈ A, v i) + (∑ i ∈ B, v i) := sum_union_inter
  linarith only [e,p _ d,super h A B,a.2,b.2]

noncomputable def maximal (y : Fin m → ℝ) (z : ℝ) (v : Fin m → ℝ) :=
  by classical exact univ.filter (fun A : Finset (Fin m) =>
      tight y z v A ∧ ∀ B, tight y z v B → A ⊆ B → B ⊆ A)

lemma partition (h : Contact y z) (p : pays y z v)
    (t : ∀ i, ∃ U, i ∈ U ∧ tight y z v U) :
    (maximal y z v).biUnion id = univ ∧
    ∀ U ∈ maximal y z v, tight y z v U ∧ ∀ V ∈ maximal y z v, U ≠ V → Disjoint U V := by
  classical
  constructor
  · ext i
    simp only [mem_univ,iff_true,mem_biUnion,id_eq]
    let T := univ.filter (fun A => i ∈ A ∧ tight y z v A)
    have n : T.Nonempty := by
      obtain ⟨A,ha⟩ := t i
      exact ⟨A,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    obtain ⟨A,a,top⟩ := exists_max_image T Finset.card n
    obtain ⟨u,p⟩ := (mem_filter.mp a).2
    refine ⟨A,mem_filter.mpr ⟨mem_univ _,p,?_⟩,u⟩
    intro B b s
    rw [eq_of_subset_of_card_le s (top B (mem_filter.mpr ⟨mem_univ _,s u,b⟩))]
  · intro U u
    obtain ⟨a,aa⟩ := (mem_filter.mp u).2
    refine ⟨a,?_⟩
    intro V w ne
    obtain ⟨b,bb⟩ := (mem_filter.mp w).2
    by_contra bad
    obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp bad
    have q := tight_union h p a b ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩
    exact ne (Subset.antisymm (subset_union_left.trans (bb _ q subset_union_right))
      (subset_union_right.trans (aa _ q subset_union_left)))

lemma concentrate (h : Contact y z) (P : Finset (Finset (Fin m)))
    (sep : ∀ U ∈ P, U.Nonempty ∧ ∀ V ∈ P, U ≠ V → Disjoint U V)
    (big : ∀ U ∈ P, Disjoint H U ∧ demand y z U ≤ demand y z H) :
    ∃ A ⊆ P.biUnion id, (∑ U ∈ P, demand y z U) + demand y z H ≤
      (∑ i ∈ A, demand y z {i}) + demand y z ((H ∪ P.biUnion id) \ A) := by
  induction P using Finset.induction_on generalizing H with
  | empty => exact ⟨∅,empty_subset _,by simp⟩
  | @insert U P u ih =>
    have mid := mem_insert_self U P
    obtain ⟨x,hx⟩ := (sep U mid).1
    let K := H ∪ U.erase x
    have dis := (big U mid).1
    have b (V) (v : V ∈ P) : Disjoint U V :=
      (sep U mid).2 V (mem_insert_of_mem v) (ne_of_mem_of_not_mem v u).symm
    have cmp : demand y z H ≤ demand y z K := dem_mono h subset_union_left
    have left : ∀ V ∈ P, Disjoint K V ∧ demand y z V ≤ demand y z K := by
      intro V v
      obtain ⟨a,e⟩ := big V (mem_insert_of_mem v)
      exact ⟨disjoint_union_left.mpr ⟨a,(b V v).mono_left (erase_subset ..)⟩,e.trans cmp⟩
    have se (V) (v : V ∈ P) : V.Nonempty ∧ ∀ W ∈ P, V ≠ W → Disjoint V W := by
      have a := sep V (mem_insert_of_mem v)
      exact ⟨a.1,fun W w => a.2 W (mem_insert_of_mem w)⟩
    obtain ⟨A,s,d⟩ := ih se left
    have off : x ∉ P.biUnion id := by
      intro a
      obtain ⟨V,v,m⟩ := mem_biUnion.mp a
      exact disjoint_left.mp (b V v) hx m
    have nx := notMem_mono s off
    have away : x ∉ H := fun t => disjoint_left.mp dis t hx
    have e : K \ H = U \ {x} := by
      ext j
      have t : j ∈ U → j ∉ H := fun a => disjoint_right.mp dis a
      simp only [K,mem_sdiff,mem_erase,mem_union,mem_singleton]
      tauto
    have inc := exchange h (show H ⊆ K from subset_union_left) (singleton_subset_iff.mpr hx)
      e ((big U mid).2.trans cmp)
    have eq : (H ∪ (insert U P).biUnion id) \ insert x A = (K ∪ P.biUnion id) \ A := by
      ext j
      simp only [K,biUnion_insert,id_eq,mem_sdiff,mem_union,mem_insert,mem_erase]
      grind
    refine ⟨insert x A,?_,?_⟩
    · rw [biUnion_insert]
      exact insert_subset (mem_union_left _ hx) (s.trans subset_union_right)
    rw [sum_insert u,sum_insert nx,eq]
    linarith only [d,inc]

lemma paid_total (h : Contact y z) (p : pays y z v)
    (t : ∀ i, ∃ U, i ∈ U ∧ tight y z v U) (ne : (univ : Finset (Fin m)).Nonempty) :
    (∑ i, v i) = 1-z := by
  have lo := p univ ne
  have all : demand y z univ = 1-z := by simp [demand,prodY]
  rw [all] at lo
  refine le_antisymm ?_ lo
  let P := maximal y z v
  obtain ⟨full,good⟩ := partition h p t
  have eq : (∑ i, v i) = ∑ U ∈ P, demand y z U := by
    calc
      _ = ∑ i ∈ P.biUnion id, v i := by rw [show P.biUnion id = univ from full]
      _ = ∑ U ∈ P, ∑ i ∈ U, v i := by
        apply sum_biUnion
        exact fun U u V w ne => (good U u).2 V w ne
      _ = _ := sum_congr rfl fun U u => (good U u).1.2.symm
  have non : P.Nonempty := by
    by_contra e
    have emp : P = ∅ := not_nonempty_iff_eq_empty.mp e
    have a : P.biUnion id = univ := full
    rw [emp, show (∅ : Finset (Finset (Fin m))).biUnion id = ∅ by simp] at a
    exact ne.ne_empty a.symm
  obtain ⟨H,hm,big⟩ := exists_max_image P (demand y z) non
  have sep (U) (u : U ∈ P.erase H) :
      U.Nonempty ∧ ∀ V ∈ P.erase H, U ≠ V → Disjoint U V :=
    ⟨(good U (mem_erase.mp u).2).1.1,
      fun V w => (good U (mem_erase.mp u).2).2 V (mem_erase.mp w).2⟩
  have b (U) (u : U ∈ P.erase H) :
      Disjoint H U ∧ demand y z U ≤ demand y z H :=
    ⟨(good H hm).2 U (mem_erase.mp u).2 (mem_erase.mp u).1.symm,big U (mem_erase.mp u).2⟩
  obtain ⟨A,s,d⟩ := concentrate h (P.erase H) sep b
  have off : (univ \ A).Nonempty := by
    obtain ⟨i,hi⟩ := (good H hm).1.1
    refine ⟨i,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    intro a
    obtain ⟨U,u,m⟩ := mem_biUnion.mp (s a)
    exact disjoint_left.mp (b U u).1 hi m
  rw [eq,← sum_erase_add _ _ hm]
  refine d.trans ?_
  apply le_trans _ (dem_sum h A off)
  exact add_le_add le_rfl (dem_mono h (sdiff_subset_sdiff (subset_univ _) Subset.rfl))

end
end ColoringPivot

open Finset ColoringPivot in
theorem coloring_profile_projection_pivot {m : ℕ} {z : ℝ} {y : Fin m → ℝ}
    (hm : 0 < m) (h : ColoringPivot.Contact y z) :
    ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ U : Finset (Fin m), U.Nonempty →
        prodY y (univ \ U) ≤ z + (1-z) * ∑ i ∈ U, w i := by
  obtain ⟨v,p,t⟩ := shrink h univ
  have full := paid_total h p (fun i => t i (mem_univ _)) ⟨⟨0,hm⟩,mem_univ _⟩
  have a := sub_pos.mpr h.small
  refine ⟨fun i => v i / (1-z),?_,?_,?_⟩
  · intro i
    refine div_nonneg (le_trans (dem_nn h {i}) ?_) a.le
    simpa using p {i} (singleton_nonempty i)
  · rw [← sum_div,full,div_self a.ne']
  · intro U u
    rw [← sum_div,mul_div_cancel₀ _ a.ne']
    have e := p U u
    unfold demand at e
    linarith only [e]






namespace ColoringPivot
noncomputable section
open ColoringKernel Finset
variable {z E : ℝ}

def chance (z : ℝ) (k d : ℕ) : ℝ :=
  if k = 1 then (1-z)^d else if k = 0 then (d:ℝ)*z*(1-z)^(d-1) else 0

lemma chance_step (z : ℝ) (k d : ℕ) :
    chance z k (d+1) = (1-z)*chance z k d + z*chance z (k+1) d := by
  match k with
  | 0 =>
    cases d with
    | zero => simp [chance]
    | succ d =>
      simp only [chance,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
        Nat.reduceEqDiff,↓reduceIte,pow_succ]
      ring
  | 1 => simp [chance,pow_succ',Nat.reduceEqDiff]
  | k+2 => simp [chance]

lemma average {α : Type} [DecidableEq α] [Fintype α] (zp : 0 < z) (zz : z < 1)
    (p : Finset α → ℝ)
    (cuts : ∀ B : Finset α, (∑ C, if (C ∩ B).card = 1 then p C else 0) ≤ E)
    (A B : Finset α) (d : Disjoint A B) :
    (∑ C, p C * chance z (C ∩ B).card (C ∩ A).card) ≤ E := by
  induction A using Finset.induction_on generalizing B with
  | empty =>
    have e (k : ℕ) : chance z k 0 = if k = 1 then 1 else 0 := by
      unfold chance
      split_ifs <;> simp
    simpa [e,mul_ite] using cuts B
  | @insert a A ha ih =>
    have ad := disjoint_insert_left.mp d
    have d' : Disjoint A (insert a B) := disjoint_insert_right.mpr ⟨ha,ad.2⟩
    have le := add_le_add (mul_le_mul_of_nonneg_left (ih B ad.2) (sub_nonneg.mpr zz.le))
      (mul_le_mul_of_nonneg_left (ih (insert a B) d') zp.le)
    rw [show (1-z)*E + z*E = E by ring,mul_sum,mul_sum,← sum_add_distrib] at le
    refine le_trans ?_ le
    apply le_of_eq
    refine sum_congr rfl fun C _ => ?_
    by_cases h : a ∈ C
    · have ca : (C ∩ insert a A).card = (C ∩ A).card+1 := by
        rw [show C ∩ insert a A = insert a (C ∩ A) by ext; simp; grind,
          card_insert_of_notMem (by simp [ha])]
      have cb : (C ∩ insert a B).card = (C ∩ B).card+1 := by
        rw [show C ∩ insert a B = insert a (C ∩ B) by ext; simp; grind,
          card_insert_of_notMem (by simp [ad.1])]
      rw [ca,cb,chance_step]
      ring
    have ca : C ∩ insert a A = C ∩ A := by ext; simp; grind
    have cb : C ∩ insert a B = C ∩ B := by ext; simp; grind
    rw [ca,cb]
    ring

variable {m : ℕ} {y w : Fin m → ℝ} {k : Finset (Fin m) → ℕ}
    {C : Family m} {f : Family m → ℝ}

def star (i : Fin m) : Family m :=
  univ.filter fun U => i ∈ U

lemma star_count (ok : available k C) (i : Fin m) :
    (C ∩ star i).card = if i ∈ C.biUnion id then 1 else 0 := by
  split
  next h =>
    obtain ⟨U,u,a⟩ := mem_biUnion.mp h
    apply card_eq_one.mpr
    refine ⟨U,eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨u,
      mem_filter.mpr ⟨mem_univ _,a⟩⟩,?_⟩⟩
    intro V v
    by_contra ne
    exact disjoint_left.mp (ok.2 V (mem_inter.mp v).1 U u ne)
      (mem_filter.mp (mem_inter.mp v).2).2 a
  next h =>
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun U u =>
      h (mem_biUnion.mpr ⟨U,(mem_inter.mp u).1,(mem_filter.mp (mem_inter.mp u).2).2⟩)

def takeCut (z : ℝ) (C : Family m) (i : Fin m) :=
  chance z (C ∩ star i).card (C ∩ (univ \ star i)).card

lemma fixed_cut (h : Contact y z) (c : cuts z E k f) (i : Fin m) :
    (∑ C, (f C / (1-z)^(C.card-1)) * takeCut z C i) ≤ E := by
  refine average h.pos h.small _ c.2.2 _ _ ?_
  exact disjoint_left.mpr fun _ u => (mem_sdiff.mp u).2

lemma take_eq (ok : available k C) (i : Fin m) :
    takeCut z C i = (1-z)^(C.card-1) *
      (if i ∈ C.biUnion id then 1 else (C.card:ℝ)*z) := by
  have e : (C ∩ (univ \ star i)).card = C.card - (C ∩ star i).card := by
    have s : C ∩ (univ \ star i) = C \ (C ∩ star i) := by ext; simp
    rw [s,card_sdiff_of_subset inter_subset_left]
  rw [takeCut,e,star_count ok]
  split <;> simp [chance] <;> ring

lemma union_ne (ok : available k C) (ne : C.Nonempty) : (C.biUnion id).Nonempty := by
  obtain ⟨U,u⟩ := ne
  obtain ⟨i,m⟩ := (ok.1 U u).1
  exact ⟨i,mem_biUnion.mpr ⟨U,u,m⟩⟩

lemma combine (ok : available k C) (one : ∑ i, w i = 1) :
    ∑ i, w i * takeCut z C i =
      (1-z)^(C.card-1) * ((∑ i ∈ C.biUnion id, w i) +
        (C.card:ℝ)*z*(1-∑ i ∈ C.biUnion id, w i)) := by
  let T := C.biUnion id
  have a : (∑ i, if i ∈ C.biUnion id then w i else 0) =
      ∑ i ∈ C.biUnion id, w i := by rw [← sum_filter]; congr 1; ext; simp
  rw [← a,show 1 - (∑ i, if i ∈ C.biUnion id then w i else 0) =
     (∑ i, w i) - (∑ i, if i ∈ C.biUnion id then w i else 0) by rw [one]]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [take_eq ok]
  split <;> ring

lemma wm (h : Contact y z) (c : cuts z E k f)
    (pos : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1) :
    (∑ C, f C * ((∑ i ∈ C.biUnion id, w i) +
        (C.card:ℝ)*z*(1-∑ i ∈ C.biUnion id, w i))) ≤ E := by
  calc
    _ = ∑ C, ∑ i, w i * (f C / (1-z)^(C.card-1) * takeCut z C i) := by
      refine sum_congr rfl fun C _ => ?_
      by_cases b : f C = 0
      · simp [b]
      have t := combine (z := z) (c.2.1 C b) one
      have d : 0 < (1-z)^(C.card-1) := pow_pos (sub_pos.mpr h.small) _
      simp_rw [show ∀ i, w i * (f C / (1-z)^(C.card-1) * takeCut z C i) =
          f C / (1-z)^(C.card-1) * (w i * takeCut z C i) from fun i => by ring]
      rw [← mul_sum,t]
      field_simp
    _ ≤ ∑ i, w i * E := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (fixed_cut h c i) (pos i)
    _ = E := by rw [← sum_mul,one,one_mul]

end
end ColoringPivot

open Finset ColoringKernel ColoringPivot in
theorem coloring_profile_projection_product_cut {m : ℕ} {y : Fin m → ℝ}
    {z E : ℝ} {k : Finset (Fin m) → ℕ} {f : Family m → ℝ} (hm : 0 < m)
    (h : ColoringPivot.Contact y z) (c : ColoringKernel.cuts z E k f) :
    (∑ C, if C.Nonempty then f C * prodY y (univ \ C.biUnion id) else 0) ≤ E := by
  obtain ⟨w,pos,one,b⟩ := coloring_profile_projection_pivot hm h
  refine le_trans ?_ (ColoringPivot.wm h c pos one)
  refine sum_le_sum fun C _ => ?_
  by_cases cf : f C = 0
  · simp [cf]
  by_cases ne : C.Nonempty
  · rw [if_pos ne]
    refine mul_le_mul_of_nonneg_left ((b _ (ColoringPivot.union_ne (c.2.1 _ cf) ne)).trans ?_) (c.1 _)
    have g : ∑ i ∈ C.biUnion id, w i ≤ 1 := by
      rw [← one]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos i)
    have a : 1 ≤ (C.card:ℝ) := by exact_mod_cast card_pos.mpr ne
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr a) h.pos.le) (sub_nonneg.mpr g)]
  have empty : C = ∅ := not_nonempty_iff_eq_empty.mp ne
  simp [empty]
