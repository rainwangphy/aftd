import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiOrderedPacketPoleSpacing
import AFTD.Kb.Tcs.BonsaiLeafPolynomialWindow
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.BonsaiPrimeForestInjective
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiLeafHiddenFringe
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiForestRowsInjective
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_single_stretch_window

Topic: combinatorics   Node: bdfd763d9e9b

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiment 69852. Combines the high-row bound of bonsai_leaf_polynomial_window with decoding from bonsai_ordered_packet_pole_spacing.

For natural n and K, let A and B be two relations on Fin n satisfying is_bonsai_ancestor_order. Assume 2*K+1 < n and 2*(K+1)*2^(4*(K+1))*(K+2)^(2*(K+1)*(K+2)) < n−(K+1). Assume that there exists x in Fin n such that for each natural j less than n−K some y in Fin n satisfies A x y and (bonsai_descendants A y).card + j = (bonsai_descendants A x).card. Suppose the same condition holds with B in place of A, with its own choice of x and y. Assume also that for every natural i ≤ K+1, bonsai_hook_moment A (n−i) = bonsai_hook_moment B (n−i). Then there exists a permutation f of Fin n such that for every x and y, A x y holds if and only if B (f x) (f y) holds.
-/

namespace BonsaiLong
open Polynomial Finset BonsaiLeaf
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 2500

variable {n K r : ℕ} {A B : Fin n → Fin n → Prop} {U W G T V : Finset (Fin n)}
    {L M : List (Finset (Fin n))} {x y : Fin n}

def body (A : Fin n → Fin n → Prop) (T : Finset (Fin n)) :=
  BonsaiLeaf.delta * form A T + residue T.card
def data (A : Fin n → Fin n → Prop) (T : Finset (Fin n)) :=
  BonsaiLeaf.delta * ((X-1) * H A T)
def sizeL (L : List (Finset (Fin n))) := (L.map Finset.card).sum
def width (L : List (Finset (Fin n))) := L.length + sizeL L
def top (A : Fin n → Fin n → Prop) (L : List (Finset (Fin n))) :=
  (X-1)*BonsaiRun.code A L + blank (sizeL L)
def mulL (A : Fin n → Fin n → Prop) (L : List (Finset (Fin n))) :=
  L.foldr (fun U q => X * form A U * q) (1:Plane)
def grow (m : ℕ) (F : Plane) (L : List Plane) : ℕ × Plane :=
  L.foldl (fun (s : ℕ × Plane) q =>
    (s.1+q.natDegree+1, X*(s.2*q)+residue (s.1+q.natDegree))) (m,F)
def ready : List (Finset (Fin n)) → Prop
  | [] => True
  | U::_ => U.Nonempty
def run (A : Fin n → Fin n → Prop) (r : ℕ) (x : Fin n) :=
  ∀ j < r, ∃ y, A x y ∧ (bonsai_descendants A y).card+j = (bonsai_descendants A x).card
local notation "ch" => BonsaiChain.collapse

lemma fd (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    (form A U).Monic ∧ (form A U).natDegree = U.card := by
  have e : eval₂RingHom (Int.castRingHom Base) (X:Base) = RingHom.id Base := by
    ext <;> simp [Polynomial.coe_eval₂RingHom]
  obtain ⟨m,d,-⟩ := BonsaiPrime.basic (X:Base) ha U
  rw [BonsaiPrime.imageForm,e,Polynomial.map_id] at m d
  exact ⟨m,natDegree_eq_of_degree_eq_some d⟩

lemma bm (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) : (body A U).Monic := by
  have p : (BonsaiLeaf.delta * form A U).Monic :=
    (monic_X_sub_C _).mul (fd ha U).1
  apply p.add_of_left
  apply degree_C_le.trans_lt
  rw [degree_mul,BonsaiLeaf.delta,degree_X_sub_C]
  have d := degree_eq_natDegree (fd ha U).1.ne_zero
  rw [d]
  exact lt_of_lt_of_le (by decide : (0 : WithBot ℕ) < 1) (le_add_of_nonneg_right (by simp))

lemma bd (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    (body A U).natDegree ≤ U.card+1 := by
  unfold body
  apply (natDegree_add_le _ _).trans
  have a := natDegree_mul_le (p:=BonsaiLeaf.delta) (q:=form A U)
  rw [(fd ha U).2,BonsaiLeaf.delta,natDegree_X_sub_C] at a
  exact max_le (by rw [BonsaiLeaf.delta,Nat.add_comm U.card]; exact a)
    (by rw [residue,natDegree_C]; omega)

lemma yd : (X-1:Plane).natDegree=1 := by simpa using natDegree_X_sub_C (1:Base)

lemma hd (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) : (H A U).natDegree ≤ U.card := by
  unfold H
  apply natDegree_sum_le_of_forall_le
  intro v hv
  unfold site
  apply natDegree_sum_le_of_forall_le
  intro T ht
  split_ifs
  all_goals first | simp only [natDegree_zero,Nat.zero_le] | skip
  unfold term
  apply natDegree_mul_le.trans
  rw [natDegree_pow,yd,mul_one,natDegree_C,Nat.add_zero]
  exact card_le_card (mem_powerset.mp ht)

lemma dd (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) : (data A U).natDegree ≤ U.card+2 := by
  have d : BonsaiLeaf.delta.natDegree = 1 := natDegree_X_sub_C _
  apply (natDegree_mul_le_of_le d.le (natDegree_mul_le_of_le yd.le (hd A U))).trans
  omega

lemma doRoot (ha : is_bonsai_ancestor_order A) (hx : x ∈ U) (hh : ∀ y ∈ U, A x y) :
    body A U = X * body A (U.erase x) ∧
    data A U = (X-1)*body A U - (X-1)^2 * blank U.card + data A (U.erase x) := by
  constructor
  · rw [body,body,tree_form ha hx hh,←card_erase_add_one hx]
    simp only [BonsaiLeaf.delta,residue,pow_succ,map_mul,map_sub,map_one]
    ring
  · rw [data,data,Hroot ha hx hh,body]
    simp only [residue,blank,map_mul,map_sub,map_one,BonsaiLeaf.delta]
    ring

lemma widthMore (L : List (Finset (Fin n))) (G : Finset (Fin n)) :
    width (L++[G]) = width L + G.card + 1 := by
  simp [width,sizeL]
  omega

lemma codeMore (A : Fin n → Fin n → Prop) (L : List (Finset (Fin n))) (G : Finset (Fin n)) :
    BonsaiRun.code A (L++[G]) =
      blank G.card * BonsaiRun.code A L + mulL A L * form A G := by
  induction L with
  | nil =>
    rw [List.nil_append,BonsaiRun.drop,BonsaiRun.total,BonsaiRun.empty]
    simp [mulL]
  | cons U L ih =>
    rw [List.cons_append,BonsaiRun.drop,BonsaiRun.drop,BonsaiRun.total,BonsaiRun.total,ih]
    simp only [mulL,List.foldr_cons,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,pow_add,map_mul,blank]
    ring

lemma topMore (A : Fin n → Fin n → Prop) (L : List (Finset (Fin n))) (G : Finset (Fin n)) :
    top A (L++[G]) = blank G.card * top A L + (X-1) * (mulL A L * form A G) := by
  rw [top,top,codeMore]
  simp only [sizeL,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
    blank,pow_add,map_mul]
  ring

lemma mulMore (A : Fin n → Fin n → Prop) (L : List (Finset (Fin n))) (G : Finset (Fin n)) :
    mulL A (L++[G]) = X * (mulL A L * form A G) := by
  induction L with
  | nil => simp [mulL]
  | cons U L ih =>
    change X * form A U * mulL A (L++[G]) = X * (X * form A U * mulL A L * form A G)
    rw [ih]; ring

lemma bodyReduce (A : Fin n → Fin n → Prop) (T : Finset (Fin n)) :
    ch (body A T) = (X-1)*X^T.card := by
  rw [body,map_add,map_mul,BonsaiChain.lowForm]
  simp [BonsaiLeaf.delta,BonsaiChain.collapse,residue]

lemma topReduce (A : Fin n → Fin n → Prop) (L : List (Finset (Fin n))) (hl : ready L) :
    ∃ q : Base, ch (top A L) = (X-1)*(X*q)+1 := by
  have h : X ∣ ch (BonsaiRun.code A L) := by
    cases L with
    | nil => rw [BonsaiRun.empty,map_zero]; exact dvd_zero _
    | cons U L =>
      rw [BonsaiRun.drop,map_mul,BonsaiChain.lowForm]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (card_pos.mpr hl).ne') _
  obtain ⟨q,hq⟩ := h
  refine ⟨q,?_⟩
  rw [top,map_add,map_mul,hq]
  simp [BonsaiChain.collapse,blank]

lemma rel (ha : is_bonsai_ancestor_order A) (T : Finset (Fin n)) (B : Fin n → Fin n → Prop)
    (hl : ready L) : IsRelPrime (body A T) (top B L) := by
  obtain ⟨q,hq⟩ := topReduce B L hl
  have cp : IsCoprime (ch (body A T)) (ch (top B L)) := by
    rw [bodyReduce,hq]
    apply IsCoprime.mul_left
    · exact ⟨-(X*q),1,by ring⟩
    · apply IsCoprime.pow_left
      exact ⟨-((X-1)*q),1,by ring⟩
  intro f u v
  apply isUnit_of_isUnit_leadingCoeff_of_isUnit_map (evalRingHom (1:ℤ))
    ((bm ha T).isUnit_leadingCoeff_of_dvd u)
  exact cp.isRelPrime (map_dvd ch u) (map_dvd ch v)

lemma splitProduct (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (hl : ready L) (hm : ready M)
    (eq : top A L * body A T = top B M * body B V) :
    body A T = body B V ∧ top A L = top B M := by
  have d : body A T ∣ body B V := by
    apply (rel ha T B hm).dvd_of_dvd_mul_left
    rw [←eq]
    exact dvd_mul_left _ _
  have d' : body B V ∣ body A T := by
    apply (rel hb V A hl).dvd_of_dvd_mul_left
    rw [eq]
    exact dvd_mul_left _ _
  have e := eq_of_monic_of_associated (bm ha T) (bm hb V) (associated_of_dvd_dvd d d')
  rw [e] at eq
  exact ⟨e,mul_right_cancel₀ (bm hb V).ne_zero eq⟩

lemma readBody (e : body A T = body B V) : T.card = V.card ∧ form A T = form B V := by
  have v := congrArg ch e
  rw [bodyReduce,bodyReduce] at v
  have h : (X-1:Base) ≠ 0 := by simpa using (X_sub_C_ne_zero (1:ℤ))
  have c := congrArg Polynomial.natDegree (mul_left_cancel₀ h v)
  rw [natDegree_X_pow,natDegree_X_pow] at c
  rw [body,body,c] at e
  exact ⟨c,mul_left_cancel₀ (X_sub_C_ne_zero _) (add_right_cancel e)⟩

lemma readTop (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (e : top A L = top B M) : L.map (form A) = M.map (form B) := by
  rw [top,top] at e
  have c := congrArg (Polynomial.eval (1:Base)) e
  simp only [eval_add,eval_mul,eval_sub,eval_X,eval_one,sub_self,zero_mul,zero_add,
    blank,eval_C] at c
  have g := congrArg Polynomial.natDegree c
  rw [natDegree_X_pow,natDegree_X_pow] at g
  rw [g] at e
  have h : (X-1:Plane) ≠ 0 := by simpa using (X_sub_C_ne_zero (1:Base))
  have u := mul_left_cancel₀ h (add_right_cancel e)
  have p : Prime ((3:ℤ)-1) := by norm_num
  apply BonsaiRun.readBack p ha hb
  rw [u]

lemma plusDeg {p q : Plane} {c : ℕ} (hp : p.natDegree ≤ c) (hq : q.natDegree ≤ c) :
    (p+q).natDegree ≤ c := (natDegree_add_le _ _).trans (max_le hp hq)
lemma subDeg {p q : Plane} {c : ℕ} (hp : p.natDegree ≤ c) (hq : q.natDegree ≤ c) :
    (p-q).natDegree ≤ c := (natDegree_sub_le _ _).trans (max_le hp hq)
lemma blankMul {p : Plane} {c : ℕ} (s : ℕ) (hp : p.natDegree ≤ c) :
    (blank s*p).natDegree ≤ c := by
  apply natDegree_mul_le.trans
  simpa [blank] using hp
lemma errorTwo (s : ℕ) : ((X-1)^2 * blank s).natDegree ≤ 2 := by
  apply natDegree_mul_le.trans
  rw [natDegree_pow,yd,mul_one,blank,natDegree_C,add_zero]

lemma diffDeg (A B : Fin n → Fin n → Prop) (kr : n=K+r) (hk : K+1<n)
    (he : ∀ i ≤ K+1, bonsai_hook_row A (n-i) = bonsai_hook_row B (n-i)) :
    (data A univ - data B univ).natDegree ≤ r := by
  have d : (H A univ-H B univ).natDegree ≤ r-2 := by
    rw [readH,readH,←sum_sub_distrib]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have b := mem_range.mp hj
    by_cases h : n-j ≤ K+1
    · have e := he _ h
      rw [Nat.sub_sub_self (by omega)] at e
      rw [e,sub_self,natDegree_zero]
      omega
    rw [←mul_sub,←map_sub]
    apply natDegree_mul_le.trans
    rw [natDegree_pow,yd,mul_one,natDegree_C,add_zero]
    omega
  rw [data,data,←mul_sub,←mul_sub]
  have b : BonsaiLeaf.delta.natDegree = 1 := natDegree_X_sub_C _
  exact (natDegree_mul_le_of_le b.le (natDegree_mul_le_of_le yd.le d)).trans (by omega)

local notation "desc" => bonsai_descendants

lemma ddroot (ha : is_bonsai_ancestor_order A) (x : Fin n) : x ∈ desc A x :=
  (bonsai_descendants_mem _ _ _).mpr (ha.1 x)
lemma dtop (A : Fin n → Fin n → Prop) (x : Fin n) : ∀ y ∈ desc A x, A x y :=
  fun _ => (bonsai_descendants_mem _ _ _).mp

lemma dsubset (ha : is_bonsai_ancestor_order A) (h : A x y) (ne : x ≠ y) :
    desc A y ⊆ (desc A x).erase x := by
  intro t ht
  refine mem_erase.mpr ⟨?_, bonsai_descendants_nested ha h ht⟩
  rintro rfl
  exact ne (ha.2.1 _ _ h (dtop A _ _ ht))

lemma dlt (ha : is_bonsai_ancestor_order A) (h : A x y) (ne : x ≠ y) :
    (desc A y).card < (desc A x).card :=
  lt_of_le_of_lt (card_le_card (dsubset ha h ne)) (card_lt_card (erase_ssubset (ddroot ha x)))

lemma nextRun (ha : is_bonsai_ancestor_order A) (h : run A (r+2) x) :
    ∃ y, (desc A x).erase x = desc A y ∧ run A (r+1) y := by
  obtain ⟨y,g,t⟩ := h 1 (by omega)
  have ne : x ≠ y := by rintro rfl; omega
  have d := card_erase_add_one (ddroot ha x)
  have e := eq_of_subset_of_card_le (dsubset ha g ne) (by omega)
  refine ⟨y,e.symm,?_⟩
  intro j hj
  obtain ⟨z,hz,u⟩ := h (j+1) (by omega)
  have m : z ∈ desc A y := by
    rw [e]
    exact mem_erase.mpr ⟨by rintro rfl; omega,(bonsai_descendants_mem _ _ _).mpr hz⟩
  exact ⟨z,dtop A _ _ m,by omega⟩

lemma runBounds (ha : is_bonsai_ancestor_order A) (h : run A r x) (hr : 0<r) :
    let T := desc A x
    r ≤ T.card ∧ (tips A T).card + r ≤ T.card + 1 ∧ X^r ∣ body A T ∧
    (data A T - X * body A T).natDegree + r ≤ T.card + 2 := by
  induction r using Nat.strong_induction_on generalizing x with
  | h r ih =>
    let T := desc A x
    have ax := ddroot ha x
    have sz := card_erase_add_one ax
    have g := doRoot ha ax (dtop A x)
    have bias : data A T - X * body A T =
        data A (T.erase x) - X * body A (T.erase x) - (X-1)^2 * blank T.card := by
      unfold T
      rw [g.2,g.1]; ring
    change r ≤ T.card ∧ (tips A T).card+r ≤ T.card+1 ∧ X^r ∣ body A T ∧
      (data A T-X*body A T).natDegree+r ≤ T.card+2
    change (T.erase x).card + 1 = T.card at sz
    rw [bias]
    cases r with
    | zero => omega
    | succ l =>
      cases l with
      | zero =>
        have d := card_le_card (show tips A T ⊆ T from filter_subset _ _)
        refine ⟨by omega,by omega,by rw [pow_one,g.1]; exact dvd_mul_right _ _,?_⟩
        have up : (X*body A (T.erase x)).natDegree ≤ (T.erase x).card+2 :=
          (natDegree_mul_le_of_le (natDegree_X_le (R:=Base)) (bd ha (T.erase x))).trans (by omega)
        have u := subDeg (subDeg (dd A (T.erase x)) up)
          ((errorTwo T.card).trans (by omega))
        omega
      | succ l =>
        obtain ⟨y,f,hy⟩ := nextRun ha h
        change T.erase x = desc A y at f
        obtain ⟨a,b,c,d⟩ := ih (l+1) (by omega) hy (by omega)
        rw [← f] at a b c d
        have t : tips A T = tips A (T.erase x) :=
          tipStep ha ax (dtop A x) (card_pos.mp (by omega))
        rw [t]
        refine ⟨by omega,by omega,?_,?_⟩
        · rw [pow_succ',g.1]
          exact mul_dvd_mul_left _ c
        · have v := natDegree_sub_le
            (data A (T.erase x) - X*body A (T.erase x)) ((X-1)^2 * blank T.card)
          have := errorTwo T.card
          omega

lemma extend (ha : is_bonsai_ancestor_order A) (e : (desc A y).erase y = desc A x)
    (h : run A r x) : run A r y := by
  have c := card_erase_add_one (ddroot ha y)
  rw [e] at c
  intro i hi
  cases i with
  | zero => exact ⟨y,ha.1 _,rfl⟩
  | succ i =>
    obtain ⟨z,g,t⟩ := h i (by omega)
    have hz := (bonsai_descendants_mem _ _ _).mpr g
    rw [←e] at hz
    exact ⟨z,dtop A _ _ (mem_erase.mp hz).2,by omega⟩

lemma parent (ha : is_bonsai_ancestor_order A) (x : Fin n) (hu : desc A x ≠ univ) :
    ∃ y G, (desc A y).erase y = desc A x ∪ G ∧
      apart A (desc A x) G ∧ Disjoint (desc A x) G := by
  let P := univ.filter (fun z => A z x ∧ z ≠ x)
  have np : P.Nonempty := by
    obtain ⟨z,hz⟩ := ha.2.2.2.1
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,hz x,?_⟩⟩
    rintro rfl
    apply hu
    ext u
    simp [bonsai_descendants_mem,hz]
  obtain ⟨y,hy,m⟩ := exists_min_image P (fun z => (desc A z).card) np
  obtain ⟨a,b⟩ := (mem_filter.mp hy).2
  let G := (desc A y).erase y \ desc A x
  refine ⟨y,G,(union_sdiff_of_subset (dsubset ha a b)).symm,?_,
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h⟩
  intro u hu v hv
  have ax := dtop A x u hu
  obtain ⟨ve,vx⟩ := mem_sdiff.mp hv
  have c : ¬ A x v := fun f => vx ((bonsai_descendants_mem _ _ _).mpr f)
  refine ⟨fun h => c (ha.2.2.1 _ _ _ ax h),?_⟩
  intro h
  have z := (ha.2.2.2.2 _ _ _ ax h).resolve_left c
  have cv : v ≠ x := by rintro rfl; exact c (ha.1 _)
  have k := m v (mem_filter.mpr ⟨mem_univ _,z,cv⟩)
  exact k.not_gt (dlt ha (dtop A _ _ (mem_erase.mp ve).2) (mem_erase.mp ve).1.symm)

structure Trace (A : Fin n → Fin n → Prop) (K r : ℕ)
    (T W : Finset (Fin n)) (L : List (Finset (Fin n))) : Prop where
  card : T.card + width L = W.card
  ready0 : ready L
  leaf : (tips A W).card + r ≤ W.card + 1
  calc0 : grow T.card (form A T) (L.map (form A)) = (W.card,form A W)
  first : (body A W - mulL A L * body A T).natDegree ≤ width L
  second : (data A W - X*top A L*body A T).natDegree ≤ K+2

lemma start (c : T.card ≤ r+K) (l : (tips A T).card + r ≤ T.card + 1)
    (d : (data A T - X*body A T).natDegree + r ≤ T.card + 2) :
    Trace A K r T T [] := by
  refine ⟨by simp [width,sizeL], trivial, l, rfl, by simp [mulL], ?_⟩
  simp only [top,BonsaiRun.empty, sizeL,List.map_nil,List.sum_nil,blank,pow_zero,
    map_one,mul_zero,zero_add,mul_one]
  omega

lemma appendBody (ha : is_bonsai_ancestor_order A)
    (ey : y ∈ V) (hy : ∀ x ∈ V, A y x)
    (e : V.erase y = W ∪ G) (a : apart A W G) (dis : Disjoint W G) :
    body A V = X * (form A G * body A W + residue W.card * (blank G.card - form A G)) := by
  rw [(doRoot ha ey hy).1,e,body,body,mul_form a dis,card_union_of_disjoint dis]
  simp only [residue,blank,pow_add,map_mul]
  ring

lemma appendData (ha : is_bonsai_ancestor_order A)
    (ey : y ∈ V) (hy : ∀ x ∈ V, A y x)
    (e : V.erase y = W ∪ G) (a : apart A W G) (dis : Disjoint W G) :
    data A V = (X-1)*body A V - (X-1)^2 * blank V.card +
      blank G.card * data A W + blank W.card * data A G := by
  rw [(doRoot ha ey hy).2,e,data,Hsum a dis,data,data]
  ring

lemma increase (ha : is_bonsai_ancestor_order A)
    (ey : y ∈ V) (hy : ∀ x ∈ V, A y x)
    (e : V.erase y = W ∪ G) (a : apart A W G) (dis : Disjoint W G)
    (hw : W.Nonempty) (c : width L + G.card + 1 ≤ K)
    (rd : L = [] → G.Nonempty) (t : Trace A K r T W L) :
    Trace A K r T V (L++[G]) := by
  have sz := card_erase_add_one ey
  rw [e,card_union_of_disjoint dis] at sz
  have w := widthMore L G
  have f : (body A V - mulL A (L++[G]) * body A T).natDegree ≤ width (L++[G]) := by
    have b : body A V - mulL A (L++[G])*body A T =
        X * (form A G * (body A W - mulL A L*body A T) +
          residue W.card * (blank G.card - form A G)) := by
      rw [appendBody ha ey hy e a dis,mulMore]
      ring
    rw [b,w]
    have q := (fd ha G).2.le
    have p := natDegree_mul_le_of_le q t.first
    have z : (residue W.card * (blank G.card - form A G)).natDegree ≤ G.card := by
      apply natDegree_mul_le.trans
      rw [residue,natDegree_C,zero_add]
      exact subDeg (by simp [blank]) q
    exact (natDegree_mul_le_of_le (natDegree_X_le (R:=Base))
      (plusDeg p (z.trans (by omega)))).trans (by omega)
  refine ⟨by have := t.card; omega,?_,?_,?_,f,?_⟩
  · have u := t.ready0
    cases L with
    | nil => exact rd rfl
    | cons => exact u
  · have he : (V.erase y).Nonempty := by rw [e]; exact hw.mono subset_union_left
    rw [tipStep ha ey hy he,e]
    have s : tips A (W∪G) ⊆ tips A W ∪ G := by
      intro v hv
      obtain ⟨p,q⟩ := mem_filter.mp hv
      rcases mem_union.mp p with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨h, fun u hu => q u (mem_union_left _ hu)⟩)
      exact mem_union_right _ h
    have := (card_le_card s).trans (card_union_le _ _)
    have k := t.leaf
    omega
  · rw [List.map_append,List.map_singleton,grow,List.foldl_append]
    have j := t.calc0
    unfold grow at j
    rw [j,tree_form ha ey hy,e,mul_form a dis,card_union_of_disjoint dis,←sz]
    simp only [List.foldl_cons,List.foldl_nil,(fd ha G).2,residue]
  · have b : data A V - X * top A (L++[G]) * body A T =
        (X-1) * (body A V - mulL A (L++[G]) * body A T) - (X-1)^2 * blank V.card +
        blank G.card * (data A W - X * top A L * body A T) + blank W.card * data A G := by
      rw [appendData ha ey hy e a dis,topMore,mulMore]
      ring
    rw [b]
    exact plusDeg (plusDeg
      (subDeg ((natDegree_mul_le_of_le yd.le f).trans (by omega))
        ((errorTwo V.card).trans (by omega))) (blankMul _ t.second))
      ((blankMul _ (dd A G)).trans (by omega))

lemma extract (ha : is_bonsai_ancestor_order A) (hr : 0<r) (kn : r+K=n)
    (run0 : ∃ x, run A r x) :
    ∃ T L, Trace A K r T univ L ∧ X^r ∣ body A T := by
  let R := univ.filter (run A r)
  have hn : R.Nonempty := by
    obtain ⟨x,hx⟩ := run0
    exact ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨v,hv,m⟩ := exists_max_image R (fun z => (desc A z).card) hn
  have g := (mem_filter.mp hv).2
  obtain ⟨a,b,c,d⟩ := runBounds ha g hr
  have h0 : Trace A K r (desc A v) (desc A v) [] :=
    start (by have := card_le_univ (desc A v); rw [Fintype.card_fin] at this; omega) b d
  suffices H : ∀ j x L, n - (desc A x).card = j → Trace A K r (desc A v) (desc A x) L →
      (L = [] → x = v) → ∃ M, Trace A K r (desc A v) univ M by
    obtain ⟨M,t⟩ := H _ v [] rfl h0 (fun _ => rfl)
    exact ⟨_,M,t,c⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro x L sz t p
    by_cases hx : desc A x = univ
    · rw [hx] at t
      exact ⟨L,t⟩
    obtain ⟨y,G,e,h,f⟩ := parent ha x hx
    have u := card_erase_add_one (ddroot ha y)
    rw [e,card_union_of_disjoint f] at u
    have k := card_le_univ (desc A y)
    rw [Fintype.card_fin] at k
    have rd : L = [] → G.Nonempty := by
      intro l
      by_contra q
      rw [p l,not_nonempty_iff_eq_empty.mp q,union_empty] at e
      rw [p l] at u
      have q' := m y (mem_filter.mpr ⟨mem_univ _,extend ha e g⟩)
      omega
    have z := t.card
    exact ih _ (by show n - (desc A y).card < j; omega) y (L++[G]) rfl
      (increase ha (ddroot ha y) (dtop A y) e h f ⟨x,ddroot ha x⟩ (by omega) rd t)
      (by simp)

lemma smallLeaf (t : Trace A K r T univ L) (kn : r+K=n) :
    {x | ∀ y, A x y → x=y}.ncard ≤ K+1 := by
  have eq : {x | ∀ y, A x y → x=y}.ncard = (tips A univ).card := by
    rw [←Set.ncard_coe_finset]
    congr 1
    ext
    simp [tips]
  rw [eq]
  have c := t.leaf
  rw [card_univ,Fintype.card_fin] at c
  omega

lemma high (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (kn : r+K=n) (kr : K+2 ≤ r)
    (t : Trace A K r T univ L) (u : Trace B K r V univ M)
    (c : X^r ∣ body A T) (d : X^r ∣ body B V)
    (eq : ∀ i ≤ K+1, bonsai_hook_row A (n-i) = bonsai_hook_row B (n-i)) :
    form A univ = form B univ := by
  have p : X * (top A L * body A T - top B M * body B V) = 0 := by
    by_contra ne
    have dv : X^(r+1) ∣ X * (top A L * body A T - top B M * body B V) := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ (dvd_sub (dvd_mul_of_dvd_right c _) (dvd_mul_of_dvd_right d _))
    have low := natDegree_le_of_dvd dv ne
    rw [natDegree_X_pow] at low
    have q := diffDeg A B (r:=r) (by omega) (by omega) eq
    have w := subDeg q (subDeg (t.second.trans kr) (u.second.trans kr))
    rw [show data A univ - data B univ -
        (data A univ - X*top A L*body A T - (data B univ - X*top B M*body B V)) =
        X * (top A L * body A T - top B M * body B V) by ring] at w
    omega
  have z := sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left X_ne_zero)
  obtain ⟨e,f⟩ := splitProduct ha hb t.ready0 u.ready0 z
  obtain ⟨a,b⟩ := readBody e
  have w := t.calc0
  rw [a,b,readTop ha hb f,u.calc0] at w
  exact (Prod.mk.inj w).2.symm

lemma forestIso (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (size : U.card = V.card) (h : form A U = form B V) :
    ∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑V) ∧
      ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y) := by
  apply bonsai_forest_rows_injective ha hb size
  suffices t : ∀ i j, U.card-j=i → j ≤ U.card → bonsai_forest_row A U j = bonsai_forest_row B V j
      from fun j b => t _ j rfl b
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j z b
    have u := BonsaiLeaf.readLead (A:=A) (B:=B) b size
      (fun k jk ku => ih (U.card-k) (by omega) k rfl ku) 0
    rw [h,sub_self,Polynomial.coeff_zero] at u
    exact sub_eq_zero.mp u.symm

lemma isomorph (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (e : form A univ = form B univ) :
    ∃ p : Equiv.Perm (Fin n), ∀ x y, A x y ↔ B (p x) (p y) := by
  obtain ⟨f,h,q⟩ := forestIso ha hb rfl e
  have hf : Function.Bijective f := by
    simpa using h
  exact ⟨Equiv.ofBijective f hf, fun x y => q x (mem_univ _) y (mem_univ _)⟩

end
end BonsaiLong

theorem bonsai_single_stretch_window {n K : ℕ} {A B : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (size : 2*K+1 < n)
    (large : 2*(K+1)*2^(4*(K+1))*(K+2)^(2*(K+1)*(K+2)) < n-(K+1))
    (p : ∃ x, ∀ j < n-K, ∃ y, A x y ∧
      (bonsai_descendants A y).card+j = (bonsai_descendants A x).card)
    (q : ∃ x, ∀ j < n-K, ∃ y, B x y ∧
      (bonsai_descendants B y).card+j = (bonsai_descendants B x).card)
    (he : ∀ i ≤ K+1, bonsai_hook_moment A (n-i) = bonsai_hook_moment B (n-i)) :
    ∃ f : Equiv.Perm (Fin n), ∀ x y, A x y ↔ B (f x) (f y) := by
  have kn : n-K+K=n := by omega
  obtain ⟨T,L,t,c⟩ := BonsaiLong.extract ha (by omega) kn p
  obtain ⟨V,M,u,d⟩ := BonsaiLong.extract hb (by omega) kn q
  have eq := bonsai_leaf_polynomial_window ha hb (BonsaiLong.smallLeaf t kn)
    (BonsaiLong.smallLeaf u kn) large he
  exact BonsaiLong.isomorph ha hb (BonsaiLong.high ha hb kn (by omega) t u c d eq)
