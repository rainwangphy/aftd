import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSparsePrefixFactorization
import AFTD.Kb.Tcs.BonsaiSingleStretchRecognition
import AFTD.Kb.Tcs.BonsaiSingleStretchWindow
import AFTD.Kb.Tcs.BonsaiHookRowPunctureWindow
import AFTD.Kb.Tcs.BonsaiLeafHiddenFringe
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiOrderedPacketPoleSpacing
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_raw_deweight_window

Topic: combinatorics   Node: 77699a965d2d

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386. Experiments 69910, 69914 and 69922. Combines sparse truncation, the upper chain and ordered side decoding.

For every natural leaf bound L there is a positive integer C such that for any natural n,k with 2C(k+1)<n, two inclusive rooted ancestor orders on Fin n with at most L leaves each and identical raw hook rows at deficits zero through C(k+1) have identical unweighted forest rows on the full vertex sets at deficits zero through k.
-/

namespace BonsaiDepth
open Finset Polynomial BonsaiLong BonsaiLeaf
open BonsaiRecognize (size occurs le inside meet)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
local notation "D" => bonsai_descendants
local notation "red" => BonsaiChain.collapse
variable {n k d b a s e g L R : ℕ} {A B : Fin n → Fin n → Prop} {x y z v : Fin n}
  {T U V W G : Finset (Fin n)} {l u : List (Finset (Fin n))} {c : Bool}

def factor (L : ℕ) := 2^(4*L)+2^(4*L)+L+12
def cap (L k : ℕ) := (k+1)*factor L^(2*L+2)

def pattern (A : Fin n → Fin n → Prop) (d b : ℕ) (c : Bool) :=
  occurs A (n-d) ∧ (c = true → d ≠ 0 → ¬ occurs A (n-(d-1))) ∧
    ∀ i, d < i → i ≤ b → (occurs A (n-i) ↔ c = true)

lemma tipsIn (ha : is_bonsai_ancestor_order A) (x : Fin n) :
    tips A (D A x) ⊆ tips A univ := by
  intro y h
  obtain ⟨m,g⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _,fun z _ b =>
    g z (bonsai_descendants_nested ha (dtop A _ _ m) ((bonsai_descendants_mem _ _ _).mpr b)) b⟩

lemma tipsStrict (ha : is_bonsai_ancestor_order A)
    (h : A x y) (ne : x≠y) (skip : ¬ occurs A (size A x-1)) :
    (tips A (D A y)).card < (tips A (D A x)).card := by
  let P := ((D A x).erase x).filter (fun z => A z y)
  have np : P.Nonempty :=
    ⟨y,mem_filter.mpr ⟨dsubset ha h ne (ddroot ha y),ha.1 _⟩⟩
  obtain ⟨u,hu,m⟩ := exists_max_image P (size A) np
  obtain ⟨u0,u1⟩ := mem_filter.mp hu
  have q : D A u ⊂ (D A x).erase x := by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨dsubset ha (dtop A _ _ (mem_erase.mp u0).2) (mem_erase.mp u0).1.symm,?_⟩
    intro eq
    apply skip
    refine ⟨u,?_⟩
    rw [size,size,eq,card_erase_of_mem (ddroot ha _)]
  obtain ⟨z,hz,zu⟩ := exists_of_ssubset q
  have dis : Disjoint (D A z) (D A y) := by
    apply disjoint_left.mpr
    intro t tz ty
    have w := dtop A _ _ tz
    have h0 := dtop A _ _ (bonsai_descendants_nested ha u1 ty)
    have nt : ¬ A u z := fun p => zu ((bonsai_descendants_mem _ _ _).mpr p)
    have v := (ha.2.2.2.2 _ _ _ h0 w).resolve_left nt
    have t := m z (mem_filter.mpr ⟨hz,ha.2.2.1 _ _ _ v u1⟩)
    exact t.not_gt (dlt ha v (by rintro rfl; exact nt (ha.1 _)))
  obtain ⟨w,hw,s⟩ := exists_min_image (D A z) (size A) ⟨z,ddroot ha z⟩
  have chw : w ∈ D A x :=
    bonsai_descendants_nested ha (dtop A _ _ (mem_erase.mp hz).2) hw
  apply card_lt_card
  constructor
  · intro t ht
    have i := (mem_filter.mp ht).1
    exact mem_filter.mpr ⟨bonsai_descendants_nested ha h i,
      fun r _ => (mem_filter.mp (tipsIn ha y ht)).2 r (mem_univ _)⟩
  · intro sub
    apply disjoint_left.mp dis hw
    apply (show tips A (D A y) ⊆ D A y from filter_subset _ _)
    apply sub
    refine mem_filter.mpr ⟨chw,?_⟩
    intro t _ g
    by_contra p
    exact (s t (bonsai_descendants_nested ha (dtop A _ _ hw)
      ((bonsai_descendants_mem _ _ _).mpr g))).not_gt (dlt ha g p)

lemma scale (L a : ℕ) (ha : 1≤a) : a+1 ≤ a*factor L := by
  have p : 2 ≤ factor L := by unfold factor; exact (show 2 ≤ (12:ℕ) by decide).trans (Nat.le_add_left _ _)
  have h := Nat.mul_le_mul_left a p
  omega

lemma locate (ha : is_bonsai_ancestor_order A) (hn : 2*R<n)
    (v : Fin n) (hx : size A v=n-d) (hd : d ≤ a)
    (prev : d≠0 → ¬ occurs A (n-(d-1))) (ak : k+1 ≤ a)
    (s : ℕ) (sz : (tips A (D A v)).card ≤ s)
    (room : a*factor L^(2*s+2) ≤ R) :
    ∃ d a c, k+1 ≤ a ∧ d ≤ a ∧ a*factor L ≤ R ∧ pattern A d (a*factor L) c := by
  induction s generalizing v d a with
  | zero =>
    obtain ⟨y,h,m⟩ := exists_min_image (D A v) (size A) ⟨v,ddroot ha _⟩
    have q : y ∈ tips A (D A v) := by
      refine mem_filter.mpr ⟨h,fun z hz t => ?_⟩
      by_contra f
      exact (m z hz).not_gt (dlt ha t f)
    have := card_pos.mpr (show (tips A (D A v)).Nonempty from ⟨y,q⟩)
    omega
  | succ s ih =>
    let b := a*factor L
    let e := b*factor L
    have u : e * factor L^(2*s+2) ≤ R := by
      unfold e b
      rw [mul_assoc,mul_assoc,←mul_assoc (factor L),←pow_two,←pow_add,show 2+(2*s+2) = 2*(s+1)+2 by omega]
      exact room
    have ab : a+1 ≤ b := scale L _ (by omega)
    have be : b+1 ≤ e := scale L _ (by omega)
    have er : e ≤ R :=
      (Nat.le_mul_of_pos_right e (pow_pos (by unfold factor; positivity) _)).trans u
    have o : occurs A (n-d) := ⟨_,hx⟩
    by_cases all : ∀ i, d < i → i ≤ b → occurs A (n-i)
    · exact ⟨d,a,true,ak,hd,by omega,o,fun _ => prev,fun i p q =>
        iff_of_true (all i p q) rfl⟩
    push Not at all
    obtain ⟨j,dj,jb,jmiss⟩ := all
    let I := (Icc d j).filter (fun i => occurs A (n-i))
    have hI : I.Nonempty := ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,dj.le⟩,o⟩⟩
    let p := I.max' hI
    obtain ⟨p0,p1⟩ := mem_filter.mp (show p ∈ I from I.max'_mem hI)
    obtain ⟨dp,pj⟩ := mem_Icc.mp p0
    have hgap : ∀ i, p < i → i ≤ j → ¬occurs A (n-i) := by
      intro i hi q f
      exact hi.not_ge (I.le_max' _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,q⟩,f⟩))
    by_cases found : ∃ i, j < i ∧ i ≤ e ∧ occurs A (n-i)
    · obtain ⟨l,f⟩ := Nat.find_spec found
      let t := Nat.find found
      change j < t at l
      obtain ⟨te,w,hw⟩ := f
      change t ≤ e at te
      change size A w = n-t at hw
      have prior : ¬ occurs A (n-(t-1)) := by
        by_cases h : t-1=j
        · rwa [h]
        intro g
        exact Nat.find_min found (show t-1 < Nat.find found from show t-1 < t by omega)
          ⟨by omega,by omega,g⟩
      obtain ⟨z,hz⟩ := p1
      have hvz : A v z := dtop A _ _ (inside ha (meet (by omega)) (by omega) (ddroot ha z))
      have hzw : A z w := dtop A _ _ (inside ha (meet (by omega)) (by omega) (ddroot ha w))
      have ps : p < j := lt_of_le_of_ne pj (by rintro h; rw [h] at hz; exact jmiss ⟨z,hz⟩)
      have ts := tipsStrict ha hzw (by rintro rfl; omega) (by
        rw [hz,show n-p-1=n-(p+1) by omega]
        exact hgap _ (by omega) (by omega))
      have sub : tips A (D A z) ⊆ tips A (D A v) := by
        intro x h
        exact mem_filter.mpr ⟨bonsai_descendants_nested ha hvz (mem_filter.mp h).1,
          fun t _ => (mem_filter.mp (tipsIn ha z h)).2 t (mem_univ _)⟩
      have := card_le_card sub
      exact ih w hw te (fun _ => prior) (by omega) (by omega) u
    · refine ⟨p,b,false,by omega,pj.trans jb,er,p1,by simp,?_⟩
      intro i hi l
      simp only [Bool.false_eq_true,iff_false]
      rcases le_or_gt i j with h|h
      · exact hgap _ hi h
      exact fun t => found ⟨_,h,l,t⟩

def first (c : Bool) : Plane := if c then X else X-1
def step (c : Bool) : Plane := if c then X-1 else X
def front (A : Fin n → Fin n → Prop) (l : List (Finset (Fin n))) (c : Bool) :=
  step c * BonsaiRun.code A l + blank (sizeL l)

lemma firstStep (c : Bool) : first c * step c = X*(X-1) := by
  cases c <;> simp [first,step,mul_comm]
lemma firstNZ (c : Bool) : first c ≠ 0 := by
  cases c
  · simpa [first] using (X_sub_C_ne_zero (1:Base))
  · exact X_ne_zero
lemma stepNZ (c : Bool) : step c ≠ 0 := by
  cases c
  · exact X_ne_zero
  · simpa [step] using (X_sub_C_ne_zero (1:Base))

lemma evalCode (A : Fin n → Fin n → Prop) (l : List (Finset (Fin n))) :
    (red (BonsaiRun.code A l)).eval 1 = (l.length:ℤ) := by
  induction l with
  | nil => rw [BonsaiRun.empty]; simp
  | cons U l ih =>
    rw [BonsaiRun.drop,map_mul,BonsaiChain.lowForm,map_add,map_mul,eval_mul,eval_add,eval_mul,
      ih,eval_pow,eval_X,one_pow,one_mul]
    simp [BonsaiChain.collapse,add_comm]

lemma test (A : Fin n → Fin n → Prop) (h : c=true → ready l) :
    (red (front A l c)).eval 0 ≠ 0 ∧ (red (front A l c)).eval 1 ≠ 0 := by
  cases c with
  | true =>
    obtain ⟨q,e⟩ := topReduce A l (h rfl)
    change (red (top A l)).eval 0 ≠ 0 ∧ (red (top A l)).eval 1 ≠ 0
    rw [e]
    simp
  | false =>
    change (red (X * BonsaiRun.code A l + blank (sizeL l))).eval 0 ≠ 0 ∧
      (red (X * BonsaiRun.code A l + blank (sizeL l))).eval 1 ≠ 0
    rw [map_add,map_mul,eval_add,eval_mul,eval_add,eval_mul,evalCode]
    simp [BonsaiChain.collapse,blank]
    omega

lemma taller (A : Fin n → Fin n → Prop) (l : List (Finset (Fin n))) (c : Bool)
    (G : Finset (Fin n)) :
    front A (l++[G]) c = blank G.card * front A l c +
      step c * (mulL A l * form A G) := by
  rw [front,front,codeMore]
  simp only [sizeL,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
    blank,pow_add,map_mul]
  ring

lemma degMul (ha : is_bonsai_ancestor_order A) (l : List (Finset (Fin n))) :
    (mulL A l).natDegree ≤ width l := by
  induction l using List.reverseRecOn with
  | nil => simp [mulL]
  | append_singleton l G ih =>
    rw [mulMore,widthMore]
    exact (natDegree_mul_le_of_le (natDegree_X_le (R:=Base))
      (natDegree_mul_le_of_le ih (fd ha G).2.le)).trans (by omega)

lemma degFront (ha : is_bonsai_ancestor_order A) (l : List (Finset (Fin n))) (c : Bool) :
    (front A l c).natDegree ≤ width l := by
  induction l using List.reverseRecOn with
  | nil => simp [front,BonsaiRun.empty,blank,sizeL]
  | append_singleton l G ih =>
    rw [taller,widthMore]
    have f : (step c).natDegree ≤ 1 := by cases c; exact natDegree_X_le; exact yd.le
    exact plusDeg ((blankMul _ ih).trans (by omega)) ((natDegree_mul_le_of_le f
      (natDegree_mul_le_of_le (degMul ha l) (fd ha G).2.le)).trans (by omega))

lemma readFront (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (e : front A l c=front B u c) : mulL A l = mulL B u ∧ l.map (form A) = u.map (form B) := by
  rw [front,front] at e
  have a : ∃ y : Base, (step c).eval y = 0 := by
    cases c
    · exact ⟨0,by simp [step]⟩
    · exact ⟨1,by simp [step]⟩
  obtain ⟨y,hy⟩ := a
  have t := congrArg (Polynomial.eval y) e
  simp only [eval_add,eval_mul,hy,zero_mul,zero_add,blank,eval_C] at t
  have w := congrArg Polynomial.natDegree t
  rw [natDegree_X_pow,natDegree_X_pow] at w
  rw [w] at e
  have h := mul_left_cancel₀ (stepNZ c) (add_right_cancel e)
  have p : Prime ((3:ℤ)-1) := by norm_num
  have g := BonsaiRun.readBack (L:=l) (M:=u) p ha hb (by rw [h])
  have val (A : Fin n → Fin n → Prop) (L : List (Finset (Fin n))) :
      mulL A L = (L.map (form A)).foldr (fun x r => X*x*r) (1:Plane) := by
    simp [mulL,List.foldr_map]
  exact ⟨by rw [val,val,g],g⟩

lemma gapBase (ha : is_bonsai_ancestor_order A)
    (e : size A x=n-d) (dn : d ≤ b) (bn : b < n)
    (g : pattern A d b false) :
    (data A (D A x) - first false * body A (D A x)).natDegree ≤ n-b+d+2 := by
  have h : (H A ((D A x).erase x)).natDegree ≤ n-b := by
    unfold H
    apply natDegree_sum_le_of_forall_le
    intro y hy
    have t : size A y ≤ n-b := by
      have u : size A y < size A x := dlt ha (dtop A _ _ (mem_erase.mp hy).2)
        (mem_erase.mp hy).1.symm
      by_contra! w
      have z := (g.2.2 (n-size A y) (by omega) (by omega)).mp
        ⟨y,Nat.sub_sub_self (le A y) |>.symm⟩
      contradiction
    unfold site
    apply natDegree_sum_le_of_forall_le
    intro U hU
    split_ifs with a c
    · simp
    · unfold term
      apply natDegree_mul_le.trans
      rw [natDegree_pow,yd,mul_one,natDegree_C,add_zero]
      exact (card_le_card (show U ⊆ D A y from fun z hz =>
        (bonsai_descendants_mem _ _ _).mpr (c _ hz))).trans t
    · simp
  have q : (data A ((D A x).erase x)).natDegree ≤ n-b+2 := by
    have d : BonsaiLeaf.delta.natDegree=1 := natDegree_X_sub_C _
    exact (natDegree_mul_le_of_le d.le (natDegree_mul_le_of_le yd.le h)).trans (by omega)
  rw [(doRoot ha (ddroot ha x) (dtop A x)).2,show first false = X-1 by rfl,
    show ∀ a b c : Plane, a-b+c-a = c-b from fun _ _ _ => by ring]
  exact (subDeg q ((errorTwo _).trans (by omega))).trans (by omega)

lemma stemBase (ha : is_bonsai_ancestor_order A)
    (e : size A x=n-d) (dn : d ≤ b) (bn : 2*b < n)
    (g : pattern A d b true) :
    (data A (D A x) - first true * body A (D A x)).natDegree ≤ n-b+d+2 := by
  have h : run A (b-d+1) x := by
    intro j hj
    by_cases z : j=0
    · exact ⟨x,ha.1 _,by omega⟩
    obtain ⟨y,hy⟩ := (g.2.2 (d+j) (by omega) (by omega)).mpr rfl
    have sub : D A y ⊆ D A x := inside ha (meet (by omega)) (by omega)
    exact ⟨y,dtop A _ _ (sub (ddroot ha y)),by change size A y+j=size A x; omega⟩
  have r := (runBounds ha h (by omega)).2.2.2
  change (data A (D A x)-X*body A (D A x)).natDegree+(b-d+1) ≤ size A x+2 at r
  change (data A (D A x)-X*body A (D A x)).natDegree ≤ _
  omega

def steps (s : ℕ) (l : List Plane) (j : ℕ) : ℕ × Plane :=
  l.foldl (fun w f => (w.1+f.natDegree+1, if w.1=j then f else w.2)) (s,1)

def side (A : Fin n → Fin n → Prop) (x y : Fin n) := (D A y).erase y \ D A x

def trace (A : Fin n → Fin n → Prop) (T W : Finset (Fin n))
    (l : List (Finset (Fin n))) :=
  ∀ x y, n < 2*size A x → T.card ≤ size A x → size A x < size A y → size A y ≤ W.card →
    (∀ z, size A x < size A z → size A z < size A y → False) →
    (steps T.card (l.map (form A)) (size A x)).2 = form A (side A x y)

lemma stepSize (ha : is_bonsai_ancestor_order A) (s : ℕ)
    (l : List (Finset (Fin n))) (j : ℕ) :
    (steps s (l.map (form A)) j).1 = s+width l := by
  induction l using List.reverseRecOn with
  | nil => simp [steps,width,sizeL]
  | append_singleton l G h =>
    rw [widthMore,List.map_append,List.map_singleton]
    unfold steps at *
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [h,(fd ha G).2]
    omega

lemma near (ha : is_bonsai_ancestor_order A) (h : n < 2*size A x)
    (e : size A x ≤ size A y) : A y x :=
  dtop A _ _ (inside ha (meet (by omega)) e (ddroot ha _))

lemma unique (ha : is_bonsai_ancestor_order A) (h : n < 2*size A x)
    (e : size A x = size A y) : x=y :=
  ha.2.1 _ _ (near ha (by omega) e.ge) (near ha h e.le)

lemma more (ha : is_bonsai_ancestor_order A)
    (e : (D A y).erase y = D A x ∪ G)
    (a : apart A (D A x) G) (dis : Disjoint (D A x) G)
    (bigT : n < 2*T.card) (t : trace A T (D A x) l) (w : T.card+width l=(D A x).card) :
    trace A T (D A y) (l++[G]) := by
  intro p q h low pq hi gap
  change size A q ≤ size A y at hi
  have stop (b : n < 2*size A x) (z) (g : size A x < size A z)
      (m : size A z ≤ size A y) : z=y := by
    by_contra ne
    have r : z ∈ (D A y).erase y :=
      mem_erase.mpr ⟨ne,(bonsai_descendants_mem _ _ _).mpr (near ha (by omega) m)⟩
    rw [e] at r
    rcases mem_union.mp r with s|s
    · have r : size A z ≤ size A x := card_le_card
        (bonsai_descendants_nested ha (dtop A _ _ s))
      omega
    · exact (a x (ddroot ha x) z s).2 (near ha b g.le)
  have pn : size A p ≤ size A x := by
    by_contra! z
    have b : n < 2*size A x := by unfold size; omega
    have pe := stop b p z (by omega)
    rw [pe] at pq
    omega
  have f : (steps T.card (l.map (form A)) (size A p)).1 = size A x :=
    (stepSize ha _ l _).trans w
  rw [List.map_append,List.map_singleton,steps,List.foldl_append,List.foldl_cons,List.foldl_nil]
  unfold steps at f
  simp only [f]
  split_ifs with eq
  · have rx := unique ha h eq.symm
    have ry := stop (by omega) q (by omega) hi
    subst p q
    rw [side,e,union_sdiff_cancel_left dis]
  · have m : size A q ≤ size A x := le_of_not_gt fun j => gap x (by omega) j
    exact t p q h low pq m gap

structure Survey (A : Fin n → Fin n → Prop) (T W : Finset (Fin n)) (l : List (Finset (Fin n)))
    (c : Bool) (M : ℕ) : Prop where
  card : T.card + width l = W.card
  path : trace A T W l
  rd : c=true → ready l
  first : (body A W - mulL A l * body A T).natDegree ≤ width l
  second : (data A W - BonsaiDepth.first c * front A l c * body A T).natDegree ≤ M+2

lemma liftSurvey (ha : is_bonsai_ancestor_order A) {M : ℕ}
    (ey : y ∈ V) (hy : ∀ x ∈ V, A y x)
    (e : V.erase y = W ∪ G) (a : apart A W G) (dis : Disjoint W G)
    (ext0 : trace A T V (l++[G])) (h : width l + G.card + 1 ≤ M)
    (rd : c=true → l=[] → G.Nonempty) (t : Survey A T W l c M) :
    Survey A T V (l++[G]) c M := by
  have sz := card_erase_add_one ey
  rw [e,card_union_of_disjoint dis] at sz
  have w := widthMore l G
  have f : (body A V - mulL A (l++[G]) * body A T).natDegree ≤ width (l++[G]) := by
    have b : body A V - mulL A (l++[G])*body A T =
        X * (form A G * (body A W - mulL A l*body A T) +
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
  refine ⟨by have := t.card; omega,ext0,?_,f,?_⟩
  · intro j
    have r := t.rd j
    cases l with
    | nil => exact rd j rfl
    | cons => exact r
  · have b : data A V - first c * front A (l++[G]) c * body A T =
        (X-1) * (body A V - mulL A (l++[G]) * body A T) - (X-1)^2 * blank V.card +
        blank G.card * (data A W - first c * front A l c * body A T) + blank W.card * data A G := by
      rw [appendData ha ey hy e a dis,taller,mulMore,mul_add (first c),
        ←mul_assoc (first c) (step c),firstStep]
      ring
    rw [b]
    exact plusDeg (plusDeg
      (subDeg ((natDegree_mul_le_of_le yd.le f).trans (by omega))
        ((errorTwo V.card).trans (by omega))) (blankMul _ t.second))
      ((blankMul _ (dd A G)).trans (by omega))

lemma inspect (ha : is_bonsai_ancestor_order A)
    (e : size A v=n-d) (dn : d ≤ b) (bn : 2*b < n)
    (g : pattern A d b c) : ∃ l, Survey A (D A v) univ l c (n-b+d) := by
  have h0 : Survey A (D A v) (D A v) [] c (n-b+d) := by
    refine ⟨by simp [width,sizeL],by intro p q i j l m; omega,fun _ => trivial,by simp [mulL],?_⟩
    simp only [front, BonsaiRun.empty, sizeL,List.map_nil,List.sum_nil,blank,pow_zero,
      map_one,mul_zero,zero_add,mul_one]
    cases c
    · exact gapBase ha e dn (by omega) g
    · exact stemBase ha e dn bn g
  suffices H : ∀ j x l, n-size A x = j → Survey A (D A v) (D A x) l c (n-b+d) →
      (l=[] → x=v) → ∃ u, Survey A (D A v) univ u c (n-b+d) from H _ v [] rfl h0 (fun _ => rfl)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro x l sz t p
    by_cases hx : D A x = univ
    · rw [hx] at t
      exact ⟨l,t⟩
    obtain ⟨y,G,f,a,r⟩ := BonsaiLong.parent ha x hx
    have u := card_erase_add_one (ddroot ha y)
    rw [f,card_union_of_disjoint r] at u
    have k := le A y
    have z := t.card
    unfold size at k e sz
    have rd : c=true → l = [] → G.Nonempty := by
      intro ac hl
      by_contra h
      have gx := not_nonempty_iff_eq_empty.mp h
      rw [p hl,gx,card_empty] at u
      apply g.2.1 ac (by omega)
      exact ⟨y,by unfold size; omega⟩
    exact ih (n-size A y) (by unfold size; omega) y (l++[G]) rfl
      (liftSurvey ha (ddroot ha y) (dtop A y) f a r (more ha f a r (by omega) t.path t.card)
        (by omega) rd t)
      (by simp)

lemma lowerMonic (ha : is_bonsai_ancestor_order A) (L : ℕ) (T : Finset (Fin n)) :
    let p := BonsaiLeaf.delta^L * form A T
    p.Monic ∧ T.card ≤ p.natDegree ∧ red p = (X-1)^L * X^T.card := by
  have m : (BonsaiLeaf.delta^L).Monic := (monic_X_sub_C _).pow _
  refine ⟨m.mul (fd ha T).1,?_,?_⟩
  · rw [natDegree_mul m.ne_zero (fd ha T).1.ne_zero,(fd ha T).2]
    omega
  · rw [map_mul,map_pow,BonsaiChain.lowForm]
    simp [BonsaiLeaf.delta,BonsaiChain.collapse]

lemma shapeError (ha : is_bonsai_ancestor_order A) (t : Survey A T univ l c (n-b+d))
    (w : width l=d) :
    (data A univ - first c * front A l c * (BonsaiLeaf.delta * form A T)).natDegree ≤ n-b+d+2 := by
  have q := t.second
  rw [body] at q
  have a : (first c).natDegree ≤ 1 := by cases c; exact yd.le; exact natDegree_X_le
  have g := natDegree_mul_le_of_le a (degFront ha l c)
  have p : (first c * front A l c * residue T.card).natDegree ≤ n-b+d+2 := by
    apply natDegree_mul_le.trans
    rw [residue,natDegree_C]
    omega
  simpa only [mul_add,sub_add_eq_sub_sub,sub_add_cancel] using plusDeg q p

lemma remove {p q : Plane} (h : p ≠ 0) (f : (p*q).natDegree ≤ b) : q.natDegree ≤ b := by
  by_cases z : q=0
  · simp [z]
  rw [natDegree_mul h z] at f
  omega

lemma weighted {A B : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) (bn : 2*b < n)
    (w : width l=d) (z : width u=d)
    (t : Survey A T univ l c (n-b+d)) (r : Survey B V univ u c (n-b+d))
    (h : ∀ i, n-b ≤ i → i ≤ n → bonsai_hook_row A i = bonsai_hook_row B i) (bp : 0<b) :
    (front A l c * form A T - front B u c * form B V).natDegree ≤ n-b+d+2 := by
  have v := diffDeg A B (K:=b-1) (r:=n-b+1) (by omega) (by omega)
    (fun i hi => h _ (by omega) (by omega))
  have q := subDeg (v.trans (by omega : n-b+1 ≤ n-b+d+2))
    (subDeg (shapeError ha t w) (shapeError hb r z))
  apply remove (p:=first c*BonsaiLeaf.delta)
    (mul_ne_zero (firstNZ c) (X_sub_C_ne_zero _))
  convert q using 2
  ring

lemma readOut (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (al : (tips A T).card ≤ L) (bl : (tips B V).card ≤ L)
    (bn : 2*b < n) (w : width l=d) (z : width u=d)
    (t : Survey A T univ l c (n-b+d)) (r : Survey B V univ u c (n-b+d))
    (h : ∀ i, n-b ≤ i → i ≤ n → bonsai_hook_row A i = bonsai_hook_row B i)
    (ak : k+1 ≤ a) (da : d ≤ a) (be : b=a*factor L) :
    (form A univ-form B univ).natDegree < n-k ∧ l.map (form A) = u.map (form B) := by
  have ta := t.card
  have vb := r.card
  rw [w,card_univ,Fintype.card_fin] at ta
  rw [z,card_univ,Fintype.card_fin] at vb
  have e : V.card=T.card := by omega
  have big : d*(2^(4*L)+2^(4*L))+L+12*a ≤ b := by
    rw [be,factor,Nat.mul_add a,Nat.mul_add a,Nat.mul_comm a 12]
    have o := Nat.mul_le_mul_right (2^(4*L)+2^(4*L)) da
    have j : L ≤ a*L := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have H := weighted ha hb bn w z t r h (by omega)
  have eq : front A l c = front B u c := by
    obtain ⟨p,i,ca⟩ := lowerMonic ha L T
    obtain ⟨q,j,cb⟩ := lowerMonic hb L V
    rw [e] at j cb
    obtain ⟨va,wa⟩ := test A t.rd
    obtain ⟨vb,wb⟩ := test B r.rd
    apply BonsaiScale.recover p q ca cb va wa vb wb
      (BonsaiScale.bound (BonsaiLeaf.code ha T al))
      (BonsaiScale.bound (BonsaiLeaf.code hb V bl))
      ((degFront ha l c).trans w.le) ((degFront hb u c).trans z.le) i j
    have de : (BonsaiLeaf.delta^L).natDegree = L := by
      rw [natDegree_pow,BonsaiLeaf.delta,natDegree_X_sub_C,mul_one]
    have a := natDegree_mul_le_of_le de.le H
    rw [mul_sub,mul_left_comm (BonsaiLeaf.delta^L) (front A l c),
      mul_left_comm (BonsaiLeaf.delta^L) (front B u c)] at a
    omega
  refine ⟨?_,(readFront ha hb eq).2⟩
  have nz : front B u c ≠ 0 := by
    intro f
    have x := (test B r.rd).1
    simp [f] at x
  rw [eq,←mul_sub] at H
  have q := remove nz H
  have m := degMul ha l
  have h' : (body A T - body B V).natDegree ≤ n-b+d+3 := by
    rw [body,body,e,add_sub_add_right_eq_sub,←mul_sub]
    have ds : BonsaiLeaf.delta.natDegree = 1 := natDegree_X_sub_C _
    exact (natDegree_mul_le_of_le ds.le q).trans (by omega)
  have j := natDegree_mul_le_of_le m h'
  have aa := t.first
  have cc := r.first
  rw [←(readFront ha hb eq).1] at cc
  have u0 : (body A univ - body B univ).natDegree < n-k := by
    have h1 := plusDeg (subDeg (aa.trans (by omega : width l ≤ n-k-1))
      (cc.trans (by omega))) (j.trans (by omega))
    rw [show body A univ - mulL A l*body A T - (body B univ - mulL A l*body B V) +
      mulL A l*(body A T-body B V) = body A univ - body B univ by ring] at h1
    omega
  rw [body,body,add_sub_add_right_eq_sub,←mul_sub] at u0
  exact lt_of_le_of_lt (remove (p:=BonsaiLeaf.delta) (X_sub_C_ne_zero _) le_rfl) u0

lemma carry (small : 2*R < n)
    (h : ∀ i, n-R ≤ i → i ≤ n → bonsai_hook_row A i = bonsai_hook_row B i)
    (g : pattern A d b c) (db : d ≤ b) (br : b ≤ R) : pattern B d b c := by
  have e (i : ℕ) (j : i ≤ R) : occurs B (n-i) ↔ occurs A (n-i) := by
    rw [BonsaiRecognize.fringe,BonsaiRecognize.fringe,
      (bonsai_hook_row_puncture_window h (n-i) (by omega) (by omega)).1]
  exact ⟨(e d (by omega)).mpr g.1, fun a f u => g.2.1 a f ((e _ (by omega)).mp u),
    fun i p q => (e i (by omega)).trans (g.2.2 i p q)⟩

lemma deweight (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (al : (tips A univ).card ≤ L) (bl : (tips B univ).card ≤ L)
    (small : 2*cap L k < n)
    (h : ∀ i, n-cap L k ≤ i → i ≤ n → bonsai_hook_row A i = bonsai_hook_row B i) :
    (form A univ-form B univ).natDegree < n-k ∧
    ∀ x y p q : Fin n, n-k ≤ size A x → size A x + 1 < size A y →
      (∀ z, size A x < size A z → size A z < size A y → False) →
      size A x = size B p → size A y = size B q →
      form A (side A x y) = form B (side B p q) := by
  obtain ⟨x,hx⟩ := ha.2.2.2.1
  have tx : D A x=univ := by ext; simp [bonsai_descendants_mem,hx]
  have sx : size A x = n-0 := by simp [size,tx]
  obtain ⟨d,a,c,ak,da,r,p⟩ := locate ha small x sx (Nat.zero_le (k+1)) (by simp)
    le_rfl L ((card_le_card (tipsIn ha x)).trans al) (L:=L) le_rfl
  have b := scale L a (by omega)
  have dn : d ≤ a*factor L := by omega
  have big : 2*(a*factor L) < n := by omega
  have p' := carry small h p dn r
  obtain ⟨y,hy⟩ := p.1
  obtain ⟨z,hz⟩ := p'.1
  obtain ⟨l,t⟩ := inspect ha hy dn big p
  obtain ⟨u,v⟩ := inspect hb hz dn big p'
  have w := t.card
  have g := v.card
  rw [card_univ,Fintype.card_fin] at w g
  unfold size at hy hz
  have E := readOut ha hb ((card_le_card (tipsIn ha y)).trans al)
    ((card_le_card (tipsIn hb z)).trans bl) big (by omega) (by omega) t v
    (fun i hi => h i (by omega)) ak da rfl
  refine ⟨E.1,?_⟩
  intro f j F J lo hi na px qy
  have top : n-d ≤ size A f := by
    by_contra! no
    have up := le A f
    have present := (p.2.2 (n-size A f) (by omega) (by omega)).mp
      ⟨f,(Nat.sub_sub_self up).symm⟩
    by_cases same : size A f+1 = n-d
    · exact na y (by change size A f < (D A y).card; omega)
        (by change (D A y).card < size A j; omega)
    obtain ⟨v,hv⟩ := (p.2.2 (n-(size A f+1)) (by omega) (by omega)).mpr present
    exact na v (by omega) (by omega)
  have nb : ∀ i, size B F < size B i → size B i < size B J → False := by
    intro i h1 h2
    have nh := le B i
    have u : occurs A (size B i) := by
      rw [BonsaiRecognize.fringe,(bonsai_hook_row_puncture_window h _ (by omega) nh).1,
        ←BonsaiRecognize.fringe]
      exact ⟨i,rfl⟩
    obtain ⟨o,ho⟩ := u
    exact na o (by omega) (by omega)
  have a1 := t.path f j (by omega) (by omega) (by omega)
    (by simpa only [card_univ,Fintype.card_fin] using le A j) na
  have a2 := v.path F J (by omega) (by omega) (by omega)
    (by simpa only [card_univ,Fintype.card_fin] using le B J) nb
  rw [E.2,px,hy,←hz] at a1
  exact a1.symm.trans a2

end
end BonsaiDepth

theorem bonsai_raw_deweight_window (L : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n k : ℕ}, 2*(C*(k+1)) < n →
      ∀ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
      {x | ∀ y, A x y → x=y}.ncard ≤ L → {x | ∀ y, B x y → x=y}.ncard ≤ L →
      (∀ i ≤ C*(k+1), bonsai_hook_row A (n-i) = bonsai_hook_row B (n-i)) →
      ∀ i ≤ k, bonsai_forest_row A Finset.univ (n-i) =
        bonsai_forest_row B Finset.univ (n-i) := by
  let C := BonsaiDepth.factor L^(2*L+2)
  have cp : 0<C := pow_pos (by unfold BonsaiDepth.factor; positivity) _
  refine ⟨C,cp,?_⟩
  intro n k hn A B ha hb a b h
  have c : C*(k+1) = BonsaiDepth.cap L k := Nat.mul_comm _ _
  have j := Nat.le_mul_of_pos_left (k+1) cp
  have t (A : Fin n → Fin n → Prop) :
      {x | ∀ y, A x y → x=y}.ncard = (BonsaiLeaf.tips A Finset.univ).card := by
    rw [←Set.ncard_coe_finset]
    congr 1
    ext
    simp [BonsaiLeaf.tips]
  rw [t] at a b
  rw [c] at hn h j
  have e := BonsaiDepth.deweight ha hb a b hn (fun i u v => by
    have f := h (n-i) (by omega)
    rwa [Nat.sub_sub_self v] at f)
  replace e := e.1
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro ik
    have q := BonsaiLeaf.readLead (A:=A) (B:=B) (U:=Finset.univ) (V:=Finset.univ)
      (m:=n-i) (by simp) rfl (by
        intro m hi hm
        simp only [Finset.card_univ,Fintype.card_fin] at hm
        have f := ih (n-m) (by omega) (by omega)
        rwa [Nat.sub_sub_self hm] at f) 0
    rw [pow_zero,one_mul,one_mul,zero_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (e.trans_le (by omega : n-k ≤ n-i))] at q
    exact sub_eq_zero.mp q.symm
