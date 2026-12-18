import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_leaf_hidden_fringe

Topic: combinatorics   Node: d7723caba00a

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. A restriction on hidden blocks for bonsai_leaf_bounded_delay. Experiments 67457, 67459 and 67469.

Let A and B be inclusive ancestor orders on Fin n with at most L leaves each. Suppose n/2 < m ≤ n and m > 12 L² 2^(4L+1). Assume the unintegrated hook rows of A and B agree at all orders strictly above m up through n, and their scalar hook moments agree at m. Then for every j from m to n the number of vertices having exactly j inclusive descendants is the same in A and B.
-/

namespace BonsaiChain
open BonsaiLeaf Polynomial Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 440000
set_option maxRecDepth 4000

variable {n L m : ℕ} {A : Fin n → Fin n → Prop} {U W : Finset (Fin n)}
def sz (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (x : Fin n) :=
  (U.filter (A x)).card
def out (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (x : Fin n) :=
  (U.filter (fun y => ¬ A x y ∧ ¬ A y x)).card
def model (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  ∑ x ∈ U, blank (out A U x) * (X:Plane)^sz A U x

lemma rootModel (ha : is_bonsai_ancestor_order A) {r : Fin n} (hr : r ∈ U)
    (ht : ∀ x ∈ U, A r x) :
    model A U = X^U.card + model A (U.erase r) := by
  have f : U.filter (A r) = U := filter_true_of_mem ht
  have g : U.filter (fun y => ¬ A r y ∧ ¬ A y r) = ∅ :=
    filter_eq_empty_iff.mpr fun y hy h => h.1 (ht y hy)
  rw [model,←add_sum_erase _ _ hr,model]
  congr 1
  · simp [out,sz,f,g,blank]
  apply sum_congr rfl
  intro x hx
  obtain ⟨ne,u⟩ := mem_erase.mp hx
  have z : ¬ A x r := fun e => ne (ha.2.1 _ _ e (ht x u))
  have w (P : Fin n → Prop) [DecidablePred P] (h : ¬ P r) :
      U.filter P = (U.erase r).filter P := by
    ext y
    simp only [mem_filter,mem_erase]
    exact ⟨fun a => ⟨⟨fun e => h (e ▸ a.2),a.1⟩,a.2⟩,fun a => ⟨a.1.2,a.2⟩⟩
  rw [sz,sz,out,out,w _ z,w (fun y => ¬ A x y ∧ ¬ A y x) (fun h => h.2 (ht x u))]

lemma modelSide (b : apart A U W) (t : Disjoint U W) (x : Fin n) (hx : x ∈ U) :
      blank (out A (U ∪ W) x) * (X:Plane)^sz A (U ∪ W) x =
      blank W.card * (blank (out A U x) * X^sz A U x) := by
    have h : W.filter (A x) = ∅ :=
      filter_eq_empty_iff.mpr fun y hy => (b x hx y hy).1
    have g : W.filter (fun y => ¬ A x y ∧ ¬ A y x) = W :=
      filter_true_of_mem fun y hy => b x hx y hy
    have e : sz A (U ∪ W) x = sz A U x := by rw [sz,filter_union,h,union_empty]; rfl
    have f : out A (U ∪ W) x = out A U x + W.card := by
      rw [out,filter_union,g,card_union_of_disjoint]
      · rfl
      exact Disjoint.mono_left (filter_subset _ _) t
    rw [e,f,show blank (out A U x + W.card) = blank W.card * blank (out A U x) by
      rw [Nat.add_comm]; simp only [blank,pow_add,map_mul],mul_assoc]

lemma sumModel (a : apart A U W) (d : Disjoint U W) :
    model A (U ∪ W) = blank W.card * model A U + blank U.card * model A W := by
  unfold model
  rw [sum_union d,Finset.mul_sum,Finset.mul_sum]
  refine congrArg₂ (fun p q : Plane => p+q) ?_ ?_
  · exact sum_congr rfl (modelSide a d)
  rw [union_comm]
  exact sum_congr rfl (modelSide (fun _ hx _ hy => (a _ hy _ hx).symm) d.symm)

def G (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) := form A U - X^U.card
def K (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  (X-1)*(H A U - model A U) - X*G A U

lemma rootK (ha : is_bonsai_ancestor_order A) {r : Fin n} (hr : r ∈ U)
    (ht : ∀ x ∈ U, A r x) :
    K A U = K A (U.erase r) - residue (U.erase r).card - (X-1)*blank U.card := by
  rw [K,Hroot ha hr ht,rootModel ha hr ht,K,G,G,tree_form ha hr ht,
    show U.card=(U.erase r).card+1 from (card_erase_add_one hr).symm,pow_succ]
  unfold residue
  ring

def collapse : Plane →+* Base := Polynomial.mapRingHom (evalRingHom (1:ℤ))

lemma lowForm (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :
    collapse (form A U) = X^U.card := by
  have t : collapse (form A U) = ∑ S ∈ U.powerset, (X-1:Base)^S.card := by
    simp [collapse,form,term]
  rw [t,sum_powerset]
  have row (i : ℕ) (hi : i ∈ range (U.card+1)) :
      ∑ S ∈ U.powersetCard i, (X-1:Base)^S.card =
        (X-1)^i * 1^(U.card-i) * (U.card.choose i : Base) := by
    rw [sum_congr rfl (fun S h => congrArg (fun k => (X-1:Base)^k)
      (mem_powersetCard.mp h).2),sum_const,card_powersetCard,nsmul_eq_mul,one_pow,mul_one,mul_comm]
  rw [sum_congr rfl row,←add_pow,sub_add_cancel]

def Test (L : ℕ) (ψ : Base →ₗ[ℤ] ℚ) :=
  ∀ i j : ℕ, i ≤ j+L → j ≤ i+L → |ψ (X^i) - ψ (X^j)| ≤ (L:ℚ)

lemma centered {a D : ℕ} {p : Plane} (s : Sparse a L D p)
    {ψ : Base →ₗ[ℤ] ℚ} (hψ : Test L ψ) (i : ℕ) :
    |ψ (p.coeff i) - (((p.coeff i).eval 1:ℤ):ℚ)*ψ (X^(D-i))| ≤ (2:ℚ)^a*L := by
  induction s with
  | @atom j k l d h u =>
    rw [coeff_C_mul_X_pow]
    by_cases e : i=j
    · subst i
      simpa using hψ k (d-j) (by omega) (by omega)
    simp [e]
  | add _ _ x y =>
    rw [coeff_add,map_add,eval_add,Int.cast_add,add_mul,add_sub_add_comm,pow_succ]
    exact (abs_add_le _ _).trans (by linarith only [x hψ,y hψ])
  | sub _ _ x y =>
    rw [coeff_sub,map_sub,eval_sub,Int.cast_sub,sub_mul,sub_sub_sub_comm,pow_succ]
    exact (abs_sub _ _).trans (by linarith only [x hψ,y hψ])
  | relax _ ab x =>
    exact (x hψ).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ab) (by positivity))

def cost (L : ℕ) : ℚ := 2^(4*L+1)*(L:ℚ)

lemma estimateG (ha : is_bonsai_ancestor_order A) (hl : (tips A U).card ≤ L)
    {ψ : Base →ₗ[ℤ] ℚ} (hψ : Test L ψ) (d i : ℕ) :
    |ψ ((BonsaiLeaf.delta^L*(blank d*(X*G A U))).coeff i)| ≤ cost L := by
  have a := code ha U hl
  have b := (Sparse.atom U.card 0 (k:=0) (D:=U.card) (by omega) (by omega)).mul (clear L)
  simp only [pow_zero,map_one,one_mul,Nat.zero_add] at b
  rw [mul_comm (X^U.card)] at b
  have s := a.sub ((b.wider (Nat.zero_le L)).relax (by omega))
  rw [←mul_sub] at s
  have v := (s.mul (blankCode d)).mul variableCode
  rw [show BonsaiLeaf.delta^L*(form A U-X^U.card)*blank d*X =
    BonsaiLeaf.delta^L*(blank d*(X*G A U)) by unfold G; ring] at v
  simp only [Nat.add_zero] at v
  have z : ((BonsaiLeaf.delta^L*(blank d*(X*G A U))).coeff i).eval 1 = 0 := by
    have e : collapse (BonsaiLeaf.delta^L*(blank d*(X*G A U))) = 0 := by
      rw [G,map_mul,map_mul,map_mul,map_sub,lowForm,map_pow,map_pow,
        show collapse X=X by simp [collapse],sub_self,mul_zero,mul_zero,mul_zero]
    have g := congrArg (fun p : Base => p.coeff i) e
    change ((BonsaiLeaf.delta^L*(blank d*(X*G A U))).map (evalRingHom (1:ℤ))).coeff i = (0:Base).coeff i at g
    rw [coeff_map,coeff_zero] at g
    exact g
  simpa only [z,Int.cast_zero,zero_mul,sub_zero,cost] using centered v hψ i

def takeRow (ψ : Base →ₗ[ℤ] ℚ) (L m d : ℕ) (p : Plane) :=
  ψ ((BonsaiLeaf.delta^L*(blank d*p)).coeff (L+(m+1)))

lemma shift (ψ : Base →ₗ[ℤ] ℚ) (L m d e : ℕ) (p : Plane) :
    takeRow ψ L m d (blank e*p) = takeRow ψ L m (d+e) p := by
  simp only [takeRow,blank,pow_add,map_mul,mul_assoc]

lemma eraseLow (ψ : Base →ₗ[ℤ] ℚ) (L d : ℕ) (hm : 0 < m) (x y : Base) :
    takeRow ψ L m d (C x + (X-1)*C y) = 0 := by
  have h : blank d*(C x+(X-1)*C y) = C (X^d*x)+(X-1)*C (X^d*y) := by
    rw [blank,map_mul,map_mul]; ring
  rw [takeRow,h,project _ _ _ hm,coeff_mul_C,coeff_eq_zero_of_natDegree_lt,zero_mul,map_zero]
  rw [BonsaiLeaf.delta,natDegree_pow,natDegree_X_sub_C,mul_one]
  omega

lemma row_add (ψ : Base →ₗ[ℤ] ℚ) (L m d : ℕ) (p q : Plane) :
    takeRow ψ L m d (p+q) = takeRow ψ L m d p + takeRow ψ L m d q := by
  simp only [takeRow,mul_add,coeff_add,map_add]
lemma row_sub (ψ : Base →ₗ[ℤ] ℚ) (L m d : ℕ) (p q : Plane) :
    takeRow ψ L m d (p-q) = takeRow ψ L m d p - takeRow ψ L m d q := by
  simp only [takeRow,mul_sub,coeff_sub,map_sub]

lemma estimateK (ha : is_bonsai_ancestor_order A) (hm : 0 < m)
    {ψ : Base →ₗ[ℤ] ℚ} (hψ : Test L ψ) (U : Finset (Fin n)) (u : U.Nonempty)
    (hl : (tips A U).card ≤ L) (d : ℕ) :
    |takeRow ψ L m d (K A U)| ≤ 3*(((tips A U).card - 1:ℕ):ℚ)*cost L := by
  induction U using Finset.strongInductionOn generalizing d with
  | _ U ih =>
    obtain ⟨W,w⟩ := peel ha u
    obtain ⟨r,hr,f⟩ := w.2.1
    by_cases e : W=U
    · subst W
      rw [rootK ha hr f,sub_sub, row_sub, residue,blank,eraseLow ψ L d hm,sub_zero]
      rcases (U.erase r).eq_empty_or_nonempty with v|v
      · rw [v]
        simp only [K,H,model,G,sum_empty,empty,card_empty,pow_zero,sub_self,
          mul_zero,sub_self,takeRow,coeff_zero,map_zero,abs_zero]
        unfold cost
        positivity
      rw [tipStep ha hr f v] at hl ⊢
      exact ih _ (erase_ssubset hr) v hl d
    have l : W ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨w.1,e⟩
    have g : U \ W ⊂ U := ⟨sdiff_subset,fun b => (mem_sdiff.mp (b (w.1 hr))).2 hr⟩
    have v : (U \ W).Nonempty := by
      have := card_lt_card l
      rw [←card_pos,card_sdiff_of_subset w.1]
      omega
    have a := (shape ha W ⟨r,hr⟩).1
    have b := (shape ha _ v).1
    have dj : Disjoint W (U \ W) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
    have hl' := hl
    rw [tipPart w] at hl' ⊢
    have ua := ih W l ⟨r,hr⟩ (by omega) (d+(U \ W).card)
    have ub := ih (U \ W) g v (by omega) (d+W.card)
    have uc : |takeRow ψ L m (d+(U \ W).card) (X*G A W)| ≤ cost L :=
      estimateG ha (by omega) hψ _ _
    have ud : |takeRow ψ L m (d+W.card) (X*G A (U \ W))| ≤ cost L :=
      estimateG ha (by omega) hψ _ _
    have ue : |takeRow ψ L m d (X*G A U)| ≤ cost L := estimateG ha hl hψ _ _
    have h := Hsum w.2.2 dj
    have t := sumModel w.2.2 dj
    rw [union_sdiff_of_subset w.1] at h t
    have eq : K A U = blank (U \ W).card * (K A W + X*G A W) +
        blank W.card * (K A (U \ W) + X*G A (U \ W)) - X*G A U := by
      rw [K,K,K,h,t]; ring
    rw [eq,row_sub,row_add,shift,shift,row_add,row_add]
    rw [show (tips A W).card+(tips A (U \ W)).card-1 =
      ((tips A W).card-1)+((tips A (U \ W)).card-1)+1 by omega,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    apply (abs_sub _ _).trans
    refine (add_le_add (abs_add_le _ _) ue).trans ?_
    refine (add_le_add (add_le_add (abs_add_le _ _) (abs_add_le _ _)) le_rfl).trans ?_
    linarith only [ua,ub,uc,ud]

lemma estimate (ha : is_bonsai_ancestor_order A) (hm : 0 < m)
    {ψ : Base →ₗ[ℤ] ℚ} (hψ : Test L ψ) (hl : (tips A univ).card ≤ L) :
    |ψ ((BonsaiLeaf.delta^L*((X-1)*(H A univ - model A univ))).coeff (L+(m+1)))| ≤
      3*(L:ℚ)*cost L := by
  obtain ⟨r,_⟩ := ha.2.2.2.1
  have u : (univ : Finset (Fin n)).Nonempty := ⟨r,mem_univ _⟩
  have a := (shape ha _ u).1
  have p := estimateK ha hm hψ _ u hl 0
  have q : |takeRow ψ L m 0 (X*G A univ)| ≤ cost L := estimateG ha hl hψ _ _
  have z : (X-1)*(H A univ - model A univ) = K A univ + X*G A univ := by rw [K,sub_add_cancel]
  rw [z,show K A univ + X*G A univ = blank 0*(K A univ + X*G A univ) by simp [blank]]
  change |takeRow ψ L m 0 _| ≤ _
  rw [row_add]
  refine (abs_add_le _ _).trans ((add_le_add p q).trans ?_)
  have v : (((tips A univ).card-1:ℕ):ℚ)+1 ≤ L := by exact_mod_cast (show (tips A univ).card-1+1≤L by omega)
  have pos : 0 ≤ cost L := by unfold cost; positivity
  nlinarith only [mul_le_mul_of_nonneg_right v pos,pos]

variable {B : Fin n → Fin n → Prop}
def shiftAt (A : Fin n → Fin n → Prop) (s : ℕ) : ℕ :=
  n - s - (univ.filter (fun x => s < (bonsai_descendants A x).card)).card

lemma outside (ha : is_bonsai_ancestor_order A) (x : Fin n)
    (big : n < 2*(bonsai_descendants A x).card) :
    out A univ x = shiftAt A (bonsai_descendants A x).card := by
  let D := bonsai_descendants A
  let T := univ.filter (fun y => (D x).card < (D y).card)
  have h (y : Fin n) : y ∈ T ↔ A y x ∧ ¬ A x y := by
    simp only [T,mem_filter,mem_univ,true_and]
    constructor
    · intro z
      have t : ¬ Disjoint (D x) (D y) := by
        intro d
        have e := card_le_univ (D x ∪ D y)
        rw [card_union_of_disjoint d,Fintype.card_fin] at e
        change n < 2*(D x).card at big
        omega
      have c := bonsai_descendants_comparable ha t
      have ne : ¬ A x y := fun p => z.not_ge (card_le_card (bonsai_descendants_nested ha p))
      have v : D x ⊆ D y := c.resolve_right (fun p => z.not_ge (card_le_card p))
      exact ⟨(bonsai_descendants_mem _ _ _).mp (v ((bonsai_descendants_mem _ _ _).mpr (ha.1 x))),ne⟩
    rintro ⟨a,b⟩
    exact card_lt_card ⟨bonsai_descendants_nested ha a,fun u =>
      b ((bonsai_descendants_mem _ _ _).mp (u ((bonsai_descendants_mem _ _ _).mpr (ha.1 y))))⟩
  have t : (univ.filter (fun y => ¬ A x y ∧ ¬ A y x)) = (D x ∪ T)ᶜ := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_compl,mem_union,h,D,bonsai_descendants_mem]
    tauto
  have d : Disjoint (D x) T := disjoint_left.mpr fun y hy ht =>
    (h y |>.mp ht).2 ((bonsai_descendants_mem _ _ _).mp hy)
  rw [out,t,card_compl,card_union_of_disjoint d,Fintype.card_fin,←Nat.sub_sub]
  rfl

lemma shiftSame (h : ∀ j, m<j → j≤n → bonsai_fringe_count A j = bonsai_fringe_count B j)
    (s : ℕ) (hs : m ≤ s) : shiftAt A s = shiftAt B s := by
  have u (A : Fin n → Fin n → Prop) :
      (univ.filter (fun x => s < (bonsai_descendants A x).card)).card =
        ∑ j ∈ Ioc s n, bonsai_fringe_count A j := by
    unfold bonsai_fringe_count
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    ext i
    have l : (bonsai_descendants A i).card ≤ n := by simpa using card_le_univ (bonsai_descendants A i)
    simp [l]
  have eq := sum_congr (s₁:=Ioc s n) rfl (fun j hj =>
    h j (hs.trans_lt (mem_Ioc.mp hj).1) (mem_Ioc.mp hj).2)
  rw [shiftAt,shiftAt,u,u,eq]

def col (L m : ℕ) (p : Plane) :=
  (BonsaiLeaf.delta^L*((X-1)*p)).coeff (L+(m+1))

lemma smallCol (s t : ℕ) (hs : s < m) : col L m (blank t*X^s) = 0 := by
  rw [col,show BonsaiLeaf.delta^L*((X-1)*(blank t*X^s)) = BonsaiLeaf.delta^L*(X-1)*X^s*C (X^t) by
    unfold blank; ring,coeff_mul_C,coeff_eq_zero_of_natDegree_lt,zero_mul]
  have de : (BonsaiLeaf.delta^L).natDegree=L := by rw [BonsaiLeaf.delta,natDegree_pow,natDegree_X_sub_C,mul_one]
  have df : (X-1:Plane).natDegree=1 := by simpa using natDegree_X_sub_C (1:Base)
  exact lt_of_le_of_lt (natDegree_mul_le_of_le (natDegree_mul_le_of_le de.le df.le)
    (natDegree_X_pow_le _)) (by omega)

lemma mainCol (t : ℕ) : col L m (blank t*X^m) = X^t := by
  rw [col,show BonsaiLeaf.delta^L*((X-1)*(blank t*X^m)) =
      BonsaiLeaf.delta^L*((X-1)*X^m)*C (X^t) by unfold blank; ring,coeff_mul_C]
  have de : (BonsaiLeaf.delta^L).natDegree=L := by rw [BonsaiLeaf.delta,natDegree_pow,natDegree_X_sub_C,mul_one]
  have df : (X-1:Plane).natDegree=1 := by simpa using natDegree_X_sub_C (1:Base)
  have dx : (X^m:Plane).natDegree=m := natDegree_X_pow _
  have z : (X-1:Plane).Monic := by simpa using monic_X_sub_C (1:Base)
  have e := ((monic_X_sub_C (X:Base)).pow L).coeff_natDegree
  change (BonsaiLeaf.delta^L).coeff (BonsaiLeaf.delta^L).natDegree = 1 at e
  have f := z.coeff_natDegree
  rw [de] at e
  rw [df] at f
  rw [show m+1=1+m by omega,
    coeff_mul_add_eq_of_natDegree_le de.le (natDegree_mul_le_of_le df.le dx.le),
    coeff_mul_add_eq_of_natDegree_le df.le dx.le,e,f,coeff_X_pow_self,one_mul,one_mul,one_mul]

lemma grouped (ha : is_bonsai_ancestor_order A) (big : n < 2*m) (L : ℕ) :
    col L m (model A univ) =
      ∑ s ∈ range (n+1), bonsai_fringe_count A s •
        col L m (blank (shiftAt A s)*X^s) := by
  have f (v : Fin n) (_ : v ∈ (univ : Finset (Fin n))) :
      (bonsai_descendants A v).card ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ (bonsai_descendants A v)))
  simp only [model,col,Finset.mul_sum,finsetSum_coeff]
  rw [←sum_fiberwise_of_maps_to (g:=fun v => (bonsai_descendants A v).card) f]
  apply sum_congr rfl
  intro s _
  rw [bonsai_fringe_count,←sum_const]
  apply sum_congr rfl
  intro x hx
  have t := (mem_filter.mp hx).2
  change col L m (blank (out A univ x)*X^(bonsai_descendants A x).card) =
    col L m (blank (shiftAt A s)*X^s)
  rw [t]
  by_cases h : s < m
  · rw [smallCol _ _ h,smallCol _ _ h]
  rw [outside ha x (by omega),t]

lemma difference (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (big : n < 2*m) (mn : m ≤ n)
    (h : ∀ j, m<j → j≤n → bonsai_fringe_count A j = bonsai_fringe_count B j) (L : ℕ) :
    col L m (model A univ) - col L m (model B univ) =
      bonsai_fringe_count A m • (X^shiftAt A m:Base) -
      bonsai_fringe_count B m • (X^shiftAt A m:Base) := by
  rw [grouped ha big,grouped hb big,←sum_sub_distrib,sum_eq_single_of_mem m
    (mem_range.mpr (Nat.lt_succ_of_le mn)),mainCol,mainCol,shiftSame h m le_rfl]
  intro j hj ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · rw [smallCol _ _ lt,smallCol _ _ lt,smul_zero,smul_zero,sub_zero]
  rw [h j lt (Nat.le_of_lt_succ (mem_range.mp hj)),shiftSame h j lt.le,sub_self]

def weights (n m : ℕ) : Base →ₗ[ℤ] ℚ :=
  lsum fun i => LinearMap.toSpanSingleton ℤ ℚ ((m:ℚ)^2 / ((max m (n-i):ℕ):ℚ))

lemma weighs (i : ℕ) :
    weights n m (X^i) = (m:ℚ)^2 / ((max m (n-i):ℕ):ℚ) := by
  rw [weights,lsum_apply,←monomial_one_right_eq_X_pow,sum_monomial_index]
  · simp
  simp

lemma valid (n L : ℕ) (hm : 0 < m) : Test L (weights n m) := by
  intro i j h k
  rw [weighs,weighs]
  let a := max m (n-i)
  let b := max m (n-j)
  have a1 : (m:ℚ) ≤ a := by exact_mod_cast (le_max_left m (n-i))
  have b1 : (m:ℚ) ≤ b := by exact_mod_cast (le_max_left m (n-j))
  have p : (0:ℚ) < m := by exact_mod_cast hm
  have pa := p.trans_le a1
  have pb := p.trans_le b1
  have d : |(b:ℚ)-a| ≤ L := by
    have x : (b:ℚ) ≤ a + (L:ℚ) := by exact_mod_cast (show b ≤ a+L by unfold a b; omega)
    have y : (a:ℚ) ≤ b + (L:ℚ) := by exact_mod_cast (show a ≤ b+L by unfold a b; omega)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  change |(m:ℚ)^2/a-(m:ℚ)^2/b| ≤ (L:ℚ)
  rw [div_sub_div _ _ pa.ne' pb.ne',mul_comm (a:ℚ) ((m:ℚ)^2),←mul_sub,abs_div,abs_mul,
      abs_of_pos (mul_pos pa pb),abs_of_nonneg (sq_nonneg _),div_le_iff₀ (mul_pos pa pb)]
  calc
    _ ≤ (m:ℚ)^2*L := mul_le_mul_of_nonneg_left d (sq_nonneg _)
    _ ≤ _ := by
      rw [sq,mul_comm (L:ℚ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul a1 b1 p.le pa.le) (by positivity)

lemma readWeight (ha : is_bonsai_ancestor_order A) (m : ℕ) :
    weights n m (bonsai_hook_row A m) = (m:ℚ)^2 * bonsai_hook_moment A m := by
  rw [bonsai_hook_row,bonsai_hook_moment,map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro S hS
  let P := univ.filter (fun x => ∀ y ∈ S, A x y)
  let R := univ.filter (fun x => ∀ y ∈ S, ¬ A x y)
  have h : {x | ∀ y ∈ S, A x y}.ncard = P.card := by rw [←Set.ncard_coe_finset]; congr 1; ext; simp [P]
  have g : {x | ∃ y ∈ S, A x y}.ncard = n - R.card := by
    have e : {x | ∃ y ∈ S, A x y} = ((Rᶜ : Finset (Fin n)) : Set (Fin n)) := by
      ext x; simp [R]
    rw [e,Set.ncard_coe_finset,card_compl,Fintype.card_fin]
  have t : S ⊆ Rᶜ := fun x hx => mem_compl.mpr (fun hr => (mem_filter.mp hr).2 x hx (ha.1 x))
  have d := card_le_card t
  rw [(mem_powersetCard.mp hS).2,card_compl,Fintype.card_fin] at d
  suffices t : weights n m (C (P.card:ℤ)*X^R.card) =
      (m:ℚ)^2 * ((P.card:ℚ) / ((n-R.card:ℕ):ℚ)) by
    rw [h,g,←t]
    unfold P R
    congr!
  rw [show C (P.card:ℤ)*X^R.card = P.card • (X^R.card:Base) by
    rw [nsmul_eq_mul,map_natCast],map_nsmul,weighs,max_eq_right d,nsmul_eq_mul]
  ring

lemma detect {a b t : ℕ} (mn : m ≤ n) (big : n < 2*m) (large : 12*L*(2^(4*L+1)*L) < m)
    (v : |(a:ℚ)*weights n m (X^t) - (b:ℚ)*weights n m (X^t)| ≤ 6*(L:ℚ)*cost L) :
    a=b := by
  have hm : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  let r := max m (n-t)
  have hp : (m:ℚ) ≤ r := by exact_mod_cast le_max_left m (n-t)
  have u : (r:ℚ) < 2*m := by exact_mod_cast (show r < 2*m by unfold r; omega)
  have g : (m:ℚ)/2 < weights n m (X^t) := by
    rw [weighs,lt_div_iff₀ (hm.trans_le hp)]
    nlinarith only [mul_lt_mul_of_pos_left u hm]
  have h : 12*(L:ℚ)*cost L < m := by unfold cost; exact_mod_cast large
  have lo : 6*(L:ℚ)*cost L < weights n m (X^t) := by linarith
  have pos : 0 < weights n m (X^t) := by linarith
  rcases lt_trichotomy a b with ab|eq|ba
  · have e : (a:ℚ)+1≤b := by exact_mod_cast ab
    linarith only [(abs_le.mp v).1,lo,mul_le_mul_of_nonneg_right e pos.le]
  · exact eq
  have e : (b:ℚ)+1≤a := by exact_mod_cast ba
  linarith only [(abs_le.mp v).2,lo,mul_le_mul_of_nonneg_right e pos.le]

lemma step (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (p : (tips A univ).card ≤ L) (q : (tips B univ).card ≤ L)
    (mn : m ≤ n) (big : n < 2*m) (large : 12*L*(2^(4*L+1)*L) < m)
    (earlier : ∀ j, m<j → j≤n → bonsai_fringe_count A j = bonsai_fringe_count B j)
    (eq : weights n m (col L m (H A univ) - col L m (H B univ)) = 0) :
    bonsai_fringe_count A m = bonsai_fringe_count B m := by
  have hm : 0 < m := by omega
  have e := estimate ha hm (valid n L hm) p
  have f := estimate hb hm (valid n L hm) q
  have g := abs_sub _ _ |>.trans (add_le_add f e)
  have t : weights n m (col L m (model A univ) - col L m (model B univ)) =
      weights n m ((BonsaiLeaf.delta^L*((X-1)*(H B univ - model B univ))).coeff (L+(m+1))) -
      weights n m ((BonsaiLeaf.delta^L*((X-1)*(H A univ - model A univ))).coeff (L+(m+1))) := by
    simp only [col,map_sub,mul_sub,coeff_sub] at eq ⊢
    linarith only [eq]
  rw [difference ha hb big mn earlier,map_sub,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at t
  apply detect (t:=shiftAt A m) mn big large
  rw [t]
  exact g.trans (by linarith)

end
end BonsaiChain

open BonsaiLeaf BonsaiChain Finset in
theorem bonsai_leaf_hidden_fringe {n L m : ℕ} {A B : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (p : {x | ∀ y, A x y → x=y}.ncard ≤ L)
    (q : {x | ∀ y, B x y → x=y}.ncard ≤ L)
    (mn : m ≤ n) (big : n < 2*m) (large : 12*L*(2^(4*L+1)*L) < m)
    (above : ∀ j, m<j → j≤n → bonsai_hook_row A j = bonsai_hook_row B j)
    (eq : bonsai_hook_moment A m = bonsai_hook_moment B m) :
    ∀ j, m≤j → j≤n → bonsai_fringe_count A j = bonsai_fringe_count B j := by
  have t (A : Fin n → Fin n → Prop) :
      {x | ∀ y, A x y → x=y}.ncard = (tips A univ).card := by
    rw [←Set.ncard_coe_finset]
    congr 1; ext; simp [tips]
  rw [t] at p q
  suffices u : ∀ i j, n-j = i → m≤j → j≤n → bonsai_fringe_count A j = bonsai_fringe_count B j from
    fun j a b => u _ j rfl a b
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j e a b
    apply BonsaiChain.step ha hb p q b (by omega) (by omega)
    · intro k jk kn
      exact ih (n-k) (by omega) k rfl (by omega) kn
    rw [col,col,←Polynomial.coeff_sub,highest (by omega) b (fun s js sn => above s (by omega) sn) L]
    rcases eq_or_lt_of_le a with z|z
    · subst j
      rw [map_sub,readWeight ha,readWeight hb,eq,sub_self]
    rw [above j z b,sub_self,map_zero]
