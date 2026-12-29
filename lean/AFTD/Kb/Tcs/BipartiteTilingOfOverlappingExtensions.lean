import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# bipartite_tiling_of_overlapping_extensions

Topic: graphs   Node: 3de2785fcee9

Provenance: original. Related work: General reduction for OP-3897, arXiv:2612.27174 section 6. The hypothesis concerns extending one specified overlapping rectangle, introduced in IN-3375.

For fixed dimensions the extension property says the following. In any Boolean matrix of those dimensions with half of each row and column true, take an existing tiling by alternating rectangles and a proposed alternating rectangle between rows differing in more than half the columns. If either one horizontal pair or one vertical pair from that rectangle already lies together in a tile, some tiling contains the proposed rectangle. Other tiles may change. Assuming this property at the given dimensions and a positive number of columns, every such matrix has a tiling, encoded by two commuting partner involutions on cells which change just one coordinate and flip the bit.
-/

namespace DistantSwitch
open Finset
variable {m n : ℕ}

def half {ι : Type} (U : Finset ι) (f : ι → Bool) : Prop :=
  2 * (U.filter fun i => f i = true).card = U.card

def Regular (A : Fin m → Fin n → Bool) : Prop :=
  (∀ i, half univ (A i)) ∧ (∀ j, half univ (fun i => A i j))

def dist (A : Fin m → Fin n → Bool) (i k : Fin m) :=
  (univ.filter fun j => A i j ≠ A k j).card

def Good (A : Fin m → Fin n → Bool) (r : Fin m → Fin n → Fin m)
    (c : Fin m → Fin n → Fin n) (i : Fin m) (j : Fin n) : Prop :=
  r (r i j) j = i ∧ c i (c i j) = j ∧ r i (c i j) = r i j ∧
  c (r i j) j = c i j ∧ A (r i j) j ≠ A i j ∧ A i (c i j) ≠ A i j

def Tiles (A : Fin m → Fin n → Bool) : Prop := ∃ r c, ∀ i j, Good A r c i j

def Alt (A : Fin m → Fin n → Bool) (i k : Fin m) (p q : Fin n) : Prop :=
  A i p ≠ A k p ∧ A i q ≠ A k q ∧ A i p ≠ A i q

def Overlap (m n : ℕ) : Prop :=
  ∀ A : Fin m → Fin n → Bool, Regular A → ∀ r c, (∀ i j, Good A r c i j) →
  ∀ i k p q, n < 2 * dist A i k → Alt A i k p q →
    (c i p = q ∨ r i p = k) →
    ∃ r' c', (∀ x y, Good A r' c' x y) ∧ r' i p = k ∧ c' i p = q

def flip (A : Fin m → Fin n → Bool) (i k : Fin m) (p q : Fin n) (x : Fin m) (y : Fin n) :=
  if (x = i ∨ x = k) ∧ (y = p ∨ y = q) then !(A x y) else A x y

variable {A : Fin m → Fin n → Bool} {i j k : Fin m} {p q : Fin n} {U : Finset (Fin m)}

lemma Alt.ne (h : Alt A i k p q) : i ≠ k ∧ p ≠ q ∧ A k p ≠ A k q := by
  refine ⟨fun e => h.1 (by rw [e]),fun e => h.2.2 (by rw [e]),?_⟩
  rw [Bool.eq_not_iff.mpr h.1.symm,Bool.eq_not_iff.mpr h.2.1.symm]
  simpa using h.2.2

lemma force (H : Overlap m n) (reg : Regular A) (til : Tiles A)
    (far : n < 2 * dist A i k) (alt : Alt A i k p q) :
    ∃ r c, (∀ x y, Good A r c x y) ∧ r i p = k ∧ c i p = q := by
  obtain ⟨r,c,ok⟩ := til
  let D := univ.filter fun x => A i x ≠ A k x
  have inv : Function.Involutive (c i) := fun y => (ok i y).2.1
  have pair : ∃ a ∈ D, c i a ∈ D := by
    by_contra! bad
    have dis : Disjoint (D.image (c i)) D := by
      refine disjoint_left.mpr fun y hy h => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact bad x hx h
    have le := card_le_univ (D.image (c i) ∪ D)
    rw [card_union_of_disjoint dis,card_image_of_injective _ inv.injective,Fintype.card_fin] at le
    change n < 2 * D.card at far
    omega
  obtain ⟨a,ha,hb⟩ := pair
  have ab : Alt A i k a (c i a) :=
    ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2,(ok i a).2.2.2.2.2.symm⟩
  obtain ⟨s,t,st,sa,ta⟩ := H A reg r c ok i k a (c i a) far ab (Or.inl rfl)
  have sb : s i (c i a) = k := by rw [← ta,(st i a).2.2.1,sa]
  have step : ∃ z, s i z = k ∧ Alt A i k z p := by
    by_cases h : A i a = A i p
    · exact ⟨c i a,sb,ab.2.1,alt.1,by rw [← h]; exact ab.2.2.symm⟩
    · exact ⟨a,sa,ab.1,alt.1,h⟩
  obtain ⟨z,sz,hz⟩ := step
  obtain ⟨u,v,hv,uz,vz⟩ := H A reg s t st i k z p far hz (Or.inr sz)
  have up : u i p = k := by rw [← vz,(hv i z).2.2.1,uz]
  exact H A reg u v hv i k p q far alt (Or.inr up)

lemma flip_tiled (H : Overlap m n) (reg : Regular A) (til : Tiles A)
    (far : n < 2 * dist A i k) (alt : Alt A i k p q) : Tiles (flip A i k p q) := by
  obtain ⟨r,c,ok,ri,cp⟩ := force H reg til far alt
  have rk : r k p = i := by rw [← ri,(ok i p).1]
  have cq : c i q = p := by rw [← cp,(ok i p).2.1]
  have rq : r i q = k := by rw [← cp,(ok i p).2.2.1,ri]
  have ck : c k p = q := by rw [← ri,(ok i p).2.2.2.1,cp]
  have kr : r k q = i := by rw [← rq,(ok i q).1]
  have kc : c k q = p := by rw [← ck,(ok k p).2.1]
  have rv (x y) (h : x = i ∨ x = k) (hy : y = p ∨ y = q) :
      r x y = i ∨ r x y = k := by grind
  have cv (x y) (h : x = i ∨ x = k) (hy : y = p ∨ y = q) :
      c x y = p ∨ c x y = q := by grind
  refine ⟨r,c,fun x y => ?_⟩
  obtain ⟨rr,cc,rc,cr,vr,vc⟩ := ok x y
  have hr : ((r x y = i ∨ r x y = k) ∧ (y = p ∨ y = q)) ↔
      (x = i ∨ x = k) ∧ (y = p ∨ y = q) :=
    ⟨fun h => ⟨by simpa only [rr] using rv _ _ h.1 h.2,h.2⟩,fun h => ⟨rv _ _ h.1 h.2,h.2⟩⟩
  have hc : ((x = i ∨ x = k) ∧ (c x y = p ∨ c x y = q)) ↔
      (x = i ∨ x = k) ∧ (y = p ∨ y = q) :=
    ⟨fun h => ⟨h.1,by simpa only [cc] using cv _ _ h.1 h.2⟩,fun h => ⟨h.1,cv _ _ h.1 h.2⟩⟩
  refine ⟨rr,cc,rc,cr,?_,?_⟩
  · simp only [flip,hr]
    split <;> simp [vr]
  · simp only [flip,hc]
    split <;> simp [vc]

lemma permuteHalf {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → Bool}
    (h : half univ f) (u : Equiv.Perm ι) : half univ (fun x => f (u x)) := by
  unfold half at h ⊢
  have eq : (univ.filter fun x => f (u x) = true).card = (univ.filter fun x => f x = true).card := by
    refine card_bij (fun x _ => u x) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ e => u.injective e
    · intro x hx
      exact ⟨u.symm x, by simpa using hx,u.apply_symm_apply _⟩
  rw [eq,h]

lemma flip_reg (reg : Regular A) (alt : Alt A i k p q) : Regular (flip A i k p q) := by
  have ik := alt.ne.1
  have pq := alt.ne.2.1
  have eq1 : A k p = !A i p := Bool.eq_not_iff.mpr alt.1.symm
  have eq2 : A k q = !A i q := Bool.eq_not_iff.mpr alt.2.1.symm
  have eq3 : A i q = !A i p := Bool.eq_not_iff.mpr alt.2.2.symm
  constructor
  · intro x
    by_cases h : x = i ∨ x = k
    · have eq : flip A i k p q x = fun y => A x (Equiv.swap p q y) := by
        funext y
        by_cases y1 : y = p
        · subst y
          rcases h with rfl|rfl <;> simp [flip,eq1,eq2,eq3]
        by_cases y2 : y = q
        · subst y
          rcases h with rfl|rfl <;> simp [flip,eq1,eq2,eq3]
        simp [flip,y1,y2,Equiv.swap_apply_of_ne_of_ne y1 y2]
      rw [eq]
      exact permuteHalf (reg.1 _) _
    · have e : flip A i k p q x = A x := by funext y; simp [flip,h]
      rw [e]
      exact reg.1 x
  · intro y
    by_cases h : y = p ∨ y = q
    · have eq : (fun x => flip A i k p q x y) = fun x => A (Equiv.swap i k x) y := by
        funext x
        by_cases x1 : x = i
        · subst x
          rcases h with rfl|rfl <;> simp [flip,eq1,eq2]
        by_cases x2 : x = k
        · subst x
          rcases h with rfl|rfl <;> simp [flip,eq1,eq2]
        simp [flip,x1,x2,Equiv.swap_apply_of_ne_of_ne x1 x2]
      rw [eq]
      exact permuteHalf (reg.2 _) _
    · have e : (fun x => flip A i k p q x y) = (fun x => A x y) := by funext x; simp [flip,h]
      rw [e]
      exact reg.2 y

lemma preserved (H : Overlap m n) (reg : Regular A) (bad : ¬ Tiles A)
    (far : n < 2 * dist A i k) (alt : Alt A i k p q) : ¬ Tiles (flip A i k p q) := by
  intro ht
  have still : dist (flip A i k p q) i k = dist A i k := by
    unfold dist
    congr 1
    ext x
    simp [flip]
    <;> split <;> simp
  have a' : Alt (flip A i k p q) i k p q := by simpa [Alt,flip] using alt
  have again : flip (flip A i k p q) i k p q = A := by
    funext x y
    unfold flip
    split <;> simp
  apply bad
  rw [← again]
  exact flip_tiled H (flip_reg reg alt) ht (by rw [still]; exact far) a'

lemma countDis (A : Fin m → Fin n → Bool) (i k : Fin m) :
    dist A i k = ∑ y, if A i y = A k y then (0 : ℕ) else 1 := by
  simpa only [dist,ne_eq,ite_not,Nat.cast_id] using
    (sum_boole (R := ℕ) (fun y => A i y ≠ A k y) univ).symm

lemma countHalf {ι : Type} (D : Finset ι) (f : ι → Bool) (b : Bool) (h : half D f) :
    2 * (D.filter fun i => f i = b).card = D.card := by
  cases b
  · have eq := card_filter_add_card_filter_not (s := D) (fun a => f a = true)
    simp only [Bool.not_eq_true] at eq
    unfold half at h
    omega
  · exact h

lemma sum_dist (A : Fin m → Fin n → Bool) (i : Fin m) (U : Finset (Fin m))
    (bal : ∀ j, half U (fun k => A k j)) :
    2 * (∑ k ∈ U, dist A i k) = n * U.card := by
  simp_rw [countDis]
  rw [sum_comm,mul_sum]
  have eq (j : Fin n) : 2 * (∑ k ∈ U, if A i j = A k j then (0 : ℕ) else 1) = U.card := by
    have h := countHalf U _ (!A i j) (bal j)
    have z (k : Fin m) : (if A i j = A k j then (0 : ℕ) else 1) =
        if A k j = (!A i j) then 1 else 0 := by
      cases A i j <;> cases A k j <;> decide
    simp_rw [z]
    rw [← sum_filter]
    simpa using h
  simp_rw [eq]
  simp

lemma findThird (hi : i ∈ U) (bal : ∀ j, half U (fun k => A k j)) (lt : dist A i j < n) :
    ∃ k ∈ U, n < dist A i k + dist A j k := by
  by_contra! fail
  have rev : dist A j i = dist A i j := by simp [dist, ne_comm]
  have z : dist A i i = 0 := by simp [dist]
  have hs : ∑ k ∈ U, (dist A i k + dist A j k) < ∑ _k ∈ U, n :=
    sum_lt_sum fail ⟨i,hi,by omega⟩
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm] at hs
  have h1 := sum_dist A i U bal
  have h2 := sum_dist A j U bal
  try simp only [Nat.cast_id] at hs
  linarith only [h1,h2,hs]

lemma bothSigns (reg : Regular A) (gt : n < dist A i k + dist A j k) (v : Bool) :
    ∃ p, A i p = v ∧ A j p = v ∧ A k p ≠ v := by
  by_contra fail
  let f (x : Bool) := if x = v then (1 : ℕ) else 0
  have point (p : Fin n) :
      ((if A i p = A k p then (0 : ℕ) else 1) + (if A j p = A k p then 0 else 1)) +
        (f (A i p) + f (A j p)) ≤ 2 := by
    have h : A i p = v → A j p = v → A k p = v := by
      intro a b
      by_contra c
      exact fail ⟨p,a,b,c⟩
    unfold f
    cases v <;> cases hi : A i p <;> cases hj : A j p <;> cases hk : A k p <;>
      simp_all only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true] <;> grind
  have eq (u : Fin m) : 2 * (∑ p, f (A u p)) = n := by
    unfold f
    rw [← sum_filter]
    simpa using countHalf _ _ v (reg.1 u)
  have h := sum_le_sum (s := univ) fun p _ => point p
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← countDis,← countDis] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h
  have h1 := eq i
  have h2 := eq j
  linarith only [h1,h2,h,gt]

lemma increase (reg : Regular A) (gt : n < dist A i k + dist A j k)
    (ij : i ≠ j) (jk : j ≠ k) :
    ∃ p q, Alt A i k p q ∧ dist A i j < dist (flip A i k p q) i j := by
  obtain ⟨p,ip,jp,kp⟩ := bothSigns reg gt true
  obtain ⟨q,iq,jq,kq⟩ := bothSigns reg gt false
  have ji : j ≠ i → dist A i j < dist (flip A i k p q) i j := by
    intro nji
    apply card_lt_card
    rw [ssubset_iff_of_subset (by
      intro y h
      obtain ⟨hu,e⟩ := mem_filter.mp h
      have np : y ≠ p := by intro hp; subst y; simp [ip,jp] at e
      have nq : y ≠ q := by intro hq; subst y; simp [iq,jq] at e
      exact mem_filter.mpr ⟨hu,by simp [flip,np,nq,e]⟩)]
    exact ⟨p,by simp [flip,ip,jp,nji,jk],by simp [ip,jp]⟩
  refine ⟨p,q,⟨by grind,by grind,by grind⟩,ji ij.symm⟩

def Packed (A : Fin m → Fin n → Bool) (U : Finset (Fin m)) : Prop :=
  (∀ y, half U (fun i => A i y)) ∧
  ∃ r c, ∀ x ∉ U, ∀ y, r x y ∉ U ∧ Good A r c x y

lemma pack_flip (pack : Packed A U) (hi : i ∈ U) (hk : k ∈ U) (alt : Alt A i k p q)
    (reg : Regular A) : Packed (flip A i k p q) U := by
  obtain ⟨bal,r,c,rest⟩ := pack
  have same (x : Fin m) (hx : x ∉ U) (y : Fin n) : flip A i k p q x y = A x y := by
    have xi : x ≠ i := by grind
    have xk : x ≠ k := by grind
    simp [flip,xi,xk]
  refine ⟨?_,r,c,?_⟩
  · intro y
    let N (S : Finset (Fin m)) (B : Fin m → Fin n → Bool) :=
      (S.filter fun x => B x y = true).card
    have add (B : Fin m → Fin n → Bool) : N U B + N Uᶜ B = N univ B := by
      unfold N
      rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_compl_right),
        ← filter_union,union_compl]
    have out : N Uᶜ (flip A i k p q) = N Uᶜ A := by
      unfold N
      congr 1
      ext x
      by_cases g : x ∈ U
      · simp [g]
      · simp [g,same x g]
    have all : N univ (flip A i k p q) = N univ A := by
      have h1 : 2 * N univ (flip A i k p q) = (univ : Finset (Fin m)).card :=
        (flip_reg reg alt).2 y
      have h2 : 2 * N univ A = (univ : Finset (Fin m)).card := reg.2 y
      omega
    have e1 := add A
    have e2 := add (flip A i k p q)
    have e3 : 2 * N U A = U.card := bal y
    change 2 * N U (flip A i k p q) = U.card
    omega
  · intro x hx y
    obtain ⟨out,rr,cc,rc,cr,vr,vc⟩ := rest x hx y
    exact ⟨out,rr,cc,rc,cr,by simpa [same x hx,same _ out] using vr,
      by simpa [same x hx] using vc⟩

lemma oppositePair {f : Fin n → Bool} (h : half univ f) :
    ∃ c : Fin n → Fin n, ∀ y, c (c y) = y ∧ f (c y) ≠ f y := by
  let S := univ.filter fun y => f y = true
  have e : Fintype.card S = Fintype.card (↥(Sᶜ : Finset (Fin n))) := by
    simp only [Fintype.card_coe,card_compl]
    have h' : 2 * S.card = Fintype.card (Fin n) := by simpa [half,S] using h
    omega
  let g := Fintype.equivOfCardEq e
  let c := fun y => if hy : y ∈ S then (g ⟨y,hy⟩).val
    else (g.symm ⟨y,mem_compl.mpr hy⟩).val
  refine ⟨c,fun y => ?_⟩
  by_cases hy : y ∈ S
  · have out := mem_compl.mp (g ⟨y,hy⟩).property
    have h1 : f y = true := (mem_filter.mp hy).2
    have h2 : f (g ⟨y,hy⟩).val ≠ true := fun he => out (mem_filter.mpr ⟨mem_univ _,he⟩)
    simp [c,hy,out,h1,h2]
  · have ins := (g.symm ⟨y,mem_compl.mpr hy⟩).property
    have h1 : f y ≠ true := fun he => hy (mem_filter.mpr ⟨mem_univ _,he⟩)
    have h2 := (mem_filter.mp ins).2
    simp [c,hy,ins,h2,Ne.symm h1]

lemma pack_less (pack : Packed A U) (hi : i ∈ U) (hj : j ∈ U) (ij : i ≠ j)
    (opp : ∀ y, A i y ≠ A j y) (reg : Regular A) :
    ∃ V : Finset (Fin m), V.card < U.card ∧ Packed A V := by
  obtain ⟨bal,r,c,rest⟩ := pack
  let V := (U.erase i).erase j
  have vv (x) : x ∈ V ↔ x ≠ j ∧ x ≠ i ∧ x ∈ U := by simp [V]
  have iv : i ∉ V := by simp [vv]
  have jv : j ∉ V := by simp [vv]
  have sz : U.card = V.card + 2 := by
    have h := card_erase_add_one (mem_erase.mpr ⟨ij.symm,hj⟩ : j ∈ U.erase i)
    have g := card_erase_add_one hi
    unfold V
    omega
  obtain ⟨f,hf⟩ := oppositePair (reg.1 i)
  let r' := fun x y => if x = i then j else if x = j then i else r x y
  let c' := fun x y => if x = i ∨ x = j then f y else c x y
  refine ⟨V,by omega,?_,r',c',?_⟩
  · intro y
    have eq : U = insert i (insert j V) := by
      ext x
      simp only [mem_insert,vv]
      grind
    have ht := bal y
    unfold half at ht ⊢
    rw [sz,eq,filter_insert,filter_insert] at ht
    have jt : j ∉ V.filter (fun x => A x y = true) := fun h => jv (mem_filter.mp h).1
    have it : i ∉ V.filter (fun x => A x y = true) := fun h => iv (mem_filter.mp h).1
    change 2 * (V.filter fun x => A x y = true).card = V.card
    have h := opp y
    cases h1 : A i y <;> cases h2 : A j y <;> simp [h1,h2] at h <;>
      simp only [h1,h2,Bool.false_eq_true,if_false,if_true,card_insert_of_notMem it,
        card_insert_of_notMem jt] at ht <;> omega
  · intro x hx y
    have fy := hf y
    by_cases xi : x = i
    · subst x
      simpa [Good,r',c',ij,ij.symm,jv] using
        And.intro fy.1 (And.intro (opp y).symm fy.2)
    by_cases xj : x = j
    · subst x
      have e : A j (f y) ≠ A j y := by
        rw [Bool.eq_not_iff.mpr (opp (f y)).symm,Bool.eq_not_iff.mpr (opp y).symm]
        simpa using fy.2
      simpa [Good,r',c',ij,ij.symm,iv] using
        And.intro fy.1 (And.intro (opp y) e)
    have out : x ∉ U := fun h => hx ((vv _).mpr ⟨xj,xi,h⟩)
    obtain ⟨yout,ok⟩ := rest x out y
    have ri : r x y ≠ i := by grind
    have rj : r x y ≠ j := by grind
    have v : r x y ∉ V := fun h => yout ((vv _).mp h).2.2
    simpa [Good,r',c',xi,xj,ri,rj,v] using ok

lemma dist_comm (A : Fin m → Fin n → Bool) (i j : Fin m) :
    dist A i j = dist A j i := by simp [dist,ne_comm]

lemma dist_le (A : Fin m → Fin n → Bool) (i j : Fin m) :
    dist A i j ≤ n := by simpa [dist] using card_le_univ (univ.filter fun y => A i y ≠ A j y)

lemma improve (H : Overlap m n) (reg : Regular A) (pack : Packed A U) (bad : ¬ Tiles A)
    (hi : i ∈ U) (hj : j ∈ U) (ij : i ≠ j) (lt : dist A i j < n) :
    ∃ B : Fin m → Fin n → Bool, Regular B ∧ Packed B U ∧ ¬ Tiles B ∧ dist A i j < dist B i j := by
  obtain ⟨k,hk,gt⟩ := findThird hi pack.1 lt
  have ik : i ≠ k := by
    intro e
    subst k
    rw [dist_comm A j i] at gt
    have h : dist A i i = 0 := by simp [dist]
    omega
  have jk : j ≠ k := by
    intro e
    subst k
    have h : dist A j j = 0 := by simp [dist]
    omega
  by_cases far : n < 2 * dist A i k
  · obtain ⟨p,q,a,d⟩ := increase reg gt ij jk
    exact ⟨_,flip_reg reg a,pack_flip pack hi hk a reg,preserved H reg bad far a,d⟩
  · have far' : n < 2 * dist A j k := by omega
    obtain ⟨p,q,a,d⟩ := increase reg (show n < dist A j k + dist A i k by omega) ij.symm ik
    exact ⟨_,flip_reg reg a,pack_flip pack hj hk a reg,preserved H reg bad far' a,
      by rw [dist_comm A i j,dist_comm _ i j]; exact d⟩

end DistantSwitch

open DistantSwitch Finset in
theorem bipartite_tiling_of_overlapping_extensions {m n : ℕ} (hn : 0 < n) (H : Overlap m n)
    (A : Fin m → Fin n → Bool) (reg : Regular A) : Tiles A := by
  classical
  by_contra bad
  let W := ((univ : Finset (Fin m)).powerset).filter fun U =>
    ∃ B : Fin m → Fin n → Bool, Regular B ∧ Packed B U ∧ ¬ Tiles B
  have first : univ ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),A,reg,⟨reg.2,
      (fun x _ => x),(fun _ y => y),?_⟩,bad⟩
    exact fun x h => False.elim (h (mem_univ _))
  obtain ⟨U,hU,small⟩ := exists_min_image W card ⟨_,first⟩
  obtain ⟨B,rb,pb,nb⟩ := (mem_filter.mp hU).2
  have nu : U.Nonempty := by
    by_contra fail
    obtain ⟨_,r,c,rest⟩ := pb
    exact nb ⟨r,c,fun x y => (rest x (fun h => fail ⟨x,h⟩) y).2⟩
  obtain ⟨i,hi⟩ := nu
  have two : ∃ j ∈ U, i ≠ j := by
    by_contra! no
    have e : U = {i} := by
      ext x
      exact ⟨fun hx => mem_singleton.mpr (no x hx).symm,fun hx => (mem_singleton.mp hx).symm ▸ hi⟩
    have h := pb.1 ⟨0,hn⟩
    unfold half at h
    rw [e,card_singleton] at h
    omega
  obtain ⟨j,hj,ij⟩ := two
  let S := (univ : Finset (Fin m → Fin n → Bool)).filter fun C =>
    Regular C ∧ Packed C U ∧ ¬ Tiles C
  have hb : B ∈ S := mem_filter.mpr ⟨mem_univ _,rb,pb,nb⟩
  obtain ⟨C,hC,large⟩ := exists_max_image S (fun D => DistantSwitch.dist D i j) ⟨_,hb⟩
  obtain ⟨rc,pc,nc⟩ := (mem_filter.mp hC).2
  rcases lt_or_eq_of_le (DistantSwitch.dist_le C i j) with lt|eq
  · obtain ⟨D,rd,pd,nd,grow⟩ := improve H rc pc nc hi hj ij lt
    exact (not_lt_of_ge (large D (mem_filter.mpr ⟨mem_univ _,rd,pd,nd⟩))) grow
  have opp (y) : C i y ≠ C j y := by
    have eq' : (univ.filter fun y => C i y ≠ C j y) = univ :=
      eq_of_subset_of_card_le (filter_subset _ _) (by simpa [DistantSwitch.dist] using eq.ge)
    have h : y ∈ univ.filter fun z => C i z ≠ C j z := by rw [eq']; exact mem_univ _
    exact (mem_filter.mp h).2
  obtain ⟨V,lt,pv⟩ := pack_less pc hi hj ij opp rc
  exact (not_lt_of_ge (small V (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),C,rc,pv,nc⟩))) lt
