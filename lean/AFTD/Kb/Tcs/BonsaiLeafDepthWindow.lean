import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookQuietIntervals
import AFTD.Kb.Tcs.BonsaiTerminalLeafWidth
import AFTD.Kb.Tcs.BonsaiTerminalRankOneIdeals
import AFTD.Kb.Tcs.BonsaiLeafChainWindow
import AFTD.Kb.Tcs.BonsaiSingleStretchRecognition
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# bonsai_leaf_depth_window

Topic: combinatorics   Node: c87985c74cd6

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2536. Uniform additive-depth recovery from an arbitrary high interval of scalar moments, using bonsai_hook_quiet_intervals and the forest form.

For every natural L there exists a natural C such that for all n and all rooted ancestor orders A,B on Fin n, if A has at most L leaves, then for every natural m the following holds. If the hook moments of A and B agree at each positive order k with m≤k≤n, then at every natural d with m+C≤d≤n the two orders have the same number of vertices with exactly d ancestors, counting the vertex itself.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiPieces
open Polynomial Finset BonsaiLeaf
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {n L m G d e k l N : ℕ}
variable {A B : Fin n → Fin n → Prop} {U V : Finset (Fin n)}
variable {p q : Plane}

/-- All monomials have total degrees between d-L and d. -/
def layer (L d : ℕ) (p : Plane) : Prop :=
  ∀ i : ℕ, (BonsaiIdeals.stretch p).coeff i ≠ 0 → d ≤ i+L ∧ i ≤ d

lemma layer.mul (f : layer k d p) (g : layer l e q) : layer (k+l) (d+e) (p*q) := by
  intro i hi
  rw [map_mul,coeff_mul] at hi
  by_contra bad
  apply hi
  refine sum_eq_zero ?_
  rintro ⟨a,b⟩ hab
  have s : a+b=i := mem_antidiagonal.mp hab
  change (BonsaiIdeals.stretch p).coeff a * (BonsaiIdeals.stretch q).coeff b = 0
  by_contra ne
  have x := f a (left_ne_zero_of_mul ne)
  have y := g b (right_ne_zero_of_mul ne)
  omega

lemma layer.cell (f : layer L d p) (i j : ℕ) (ne : (p.coeff i).coeff j ≠ 0) :
    d ≤ i+j+L ∧ i+j ≤ d := by
  apply f (i+j)
  intro z
  rw [← BonsaiIdeals.entry_add,z,coeff_zero] at ne
  exact ne rfl

lemma blank_layer (d : ℕ) : layer 0 d (blank d) :=
  fun _ h => BonsaiIdeals.row_band (blankCode d) h

lemma X_layer : layer 0 1 X :=
  fun _ h => BonsaiIdeals.row_band variableCode h

lemma forest_layer (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    layer (tips A U).card U.card (form A U - blank U.card) := by
  intro i hi
  rw [map_sub,coeff_sub] at hi
  by_cases f : (BonsaiIdeals.stretch (form A U)).coeff i = 0
  · rw [f,zero_sub] at hi
    have := blank_layer U.card i (neg_ne_zero.mp hi)
    omega
  exact BonsaiIdeals.forest_band ha le_rfl f

lemma forest_factor (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :
    (X-1 : Plane) ∣ form A U - blank U.card := by
  have h := X_sub_C_dvd_sub_C_eval (p:=form A U) (a:=(1 : Base))
  simpa only [map_one,BonsaiCentroid.unit_form,blank] using h

/-- A sum with signs of at most k pieces, each having a double root at one
and supported in a layer of width L with top degree at most N. -/
inductive Pieces (L : ℕ) : ℕ → ℕ → Plane → Prop
  | zero {N k : ℕ} : Pieces L N k 0
  | single {N d : ℕ} {p : Plane} (hd : d ≤ N) (f : layer L d p)
      (h : (X-1)^2 ∣ p) : Pieces L N 1 p
  | add {N k l : ℕ} {p q : Plane} (f : Pieces L N k p) (g : Pieces L N l q) :
      Pieces L N (k+l) (p+q)
  | sub {N k l : ℕ} {p q : Plane} (f : Pieces L N k p) (g : Pieces L N l q) :
      Pieces L N (k+l) (p-q)
  | weaken {N N' k k' : ℕ} {p : Plane} (f : Pieces L N k p)
      (h : N ≤ N') (w : k ≤ k') : Pieces L N' k' p

lemma Pieces.shift (f : Pieces L N k p) (r : ℕ) : Pieces L (N+r) k (blank r*p) := by
  induction f with
  | zero => rw [mul_zero]; exact .zero
  | single hd b h =>
    have a := (blank_layer r).mul b
    rw [zero_add] at a
    exact .single (by omega) a (dvd_mul_of_dvd_right h _)
  | add _ _ x y => rw [mul_add]; exact x.add y
  | sub _ _ x y => rw [mul_sub]; exact x.sub y
  | weaken _ h w x => exact x.weaken (by omega) w

lemma join_piece (ha : is_bonsai_ancestor_order A)
    (hl : (tips A U).card + (tips A V).card ≤ L) :
    Pieces L (U.card+V.card+1) 1
      (X*((form A U - blank U.card)*(form A V - blank V.card))) := by
  have f := X_layer.mul ((forest_layer ha U).mul (forest_layer ha V))
  rw [zero_add, Nat.add_comm 1] at f
  refine .single le_rfl (fun i hi => ?_) ?_
  · have := f i hi
    omega
  · rw [pow_two]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (forest_factor A U) (forest_factor A V)) _

/-- A cap costs only a linear term. Each disjoint union adds one piece. -/
lemma decompose (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) (hu : U.Nonempty)
    (hl : (tips A U).card ≤ L) :
    ∃ c : Base, Pieces L (U.card+1) ((tips A U).card-1) (J A U + (X-1)*C c) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨W,w⟩ := peel ha hu
    obtain ⟨r,hr,f⟩ := w.2.1
    by_cases e : W=U
    · subst W
      rw [Jroot ha hr f]
      rcases (U.erase r).eq_empty_or_nonempty with v|v
      · refine ⟨1,?_⟩
        rw [v,show J A ∅ = 0 by simp [J,H,BonsaiLeaf.empty,blank],
          card_empty,blank,pow_zero,sub_add_cancel]
        exact .zero
      rw [tipStep ha hr f v] at hl ⊢
      obtain ⟨c,g⟩ := ih _ (erase_ssubset hr) v hl
      refine ⟨X^(U.erase r).card+c,?_⟩
      rw [blank,map_add,mul_add (X-1),← add_assoc,sub_add_cancel]
      exact g.weaken (Nat.add_le_add_right (card_le_card (erase_subset _ _)) 1) le_rfl
    have l : W ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨w.1,e⟩
    have g : U \ W ⊂ U := ⟨sdiff_subset,fun b => (mem_sdiff.mp (b (w.1 hr))).2 hr⟩
    have v : (U \ W).Nonempty := by
      have := card_lt_card l
      rw [←card_pos,card_sdiff_of_subset w.1]
      omega
    rw [tipPart w] at hl ⊢
    obtain ⟨c,cc⟩ := ih _ l ⟨r,hr⟩ (by omega)
    obtain ⟨b,bb⟩ := ih _ g v (by omega)
    have dj : Disjoint W (U \ W) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
    have card := card_union_of_disjoint dj
    rw [union_sdiff_of_subset w.1] at card
    have z := Jsum w.2.2 dj
    rw [union_sdiff_of_subset w.1] at z
    have x := cc.shift (U \ W).card
    have y := bb.shift W.card
    have a := join_piece ha hl
    rw [show W.card+1+(U \ W).card=U.card+1 by omega] at x
    rw [show (U \ W).card+1+W.card=U.card+1 by omega] at y
    rw [← card] at a
    have t := (x.add y).sub a
    have h₁ := (shape ha W ⟨r,hr⟩).1
    have h₂ := (shape ha _ v).1
    rw [show (tips A W).card-1+((tips A (U \ W)).card-1)+1 =
          (tips A W).card+(tips A (U \ W)).card-1 by omega] at t
    refine ⟨X^(U \ W).card*c + X^W.card*b,?_⟩
    rw [z]
    simp only [blank,map_add,map_mul] at t ⊢
    convert t using 1
    ring

/-- The centered derivative of the tail of one column. -/
def moment (N j M k : ℕ) (p : Plane) : ℤ :=
  ∑ i ∈ Icc k N, ((i:ℤ)-(M:ℤ)) * (p.coeff i).coeff j

lemma moment_add (N j M k : ℕ) (p q : Plane) :
    moment N j M k (p+q) = moment N j M k p + moment N j M k q := by
  simp only [moment,coeff_add,mul_add,sum_add_distrib]

lemma moment_sub (N j M k : ℕ) (p q : Plane) :
    moment N j M k (p-q) = moment N j M k p - moment N j M k q := by
  simp only [moment,coeff_sub,mul_sub,sum_sub_distrib]

lemma entire (j M : ℕ) (h : (X-1)^2 ∣ p) :
    ∑ i ∈ p.support, ((i:ℤ)-(M:ℤ)) * (p.coeff i).coeff j = 0 := by
  have v : p.eval 1 = 0 := by
    obtain ⟨q,e⟩ := h
    rw [e]
    simp
  have u : p.derivative.eval 1 = 0 := by
    obtain ⟨q,e⟩ := h
    rw [e,pow_two,derivative_mul,derivative_mul]
    simp
  have a := congrArg (fun z : Base => z.coeff j) v
  have b := congrArg (fun z : Base => z.coeff j) u
  change (p.eval 1).coeff j = (0 : Base).coeff j at a
  change (p.derivative.eval 1).coeff j = (0 : Base).coeff j at b
  rw [eval_eq_sum,Polynomial.sum] at a
  rw [derivative_eval,Polynomial.sum] at b
  simp only [one_pow,mul_one,finsetSum_coeff,coeff_zero,coeff_mul_natCast] at a b
  simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,a,mul_zero,sub_zero]
  simpa only [mul_comm] using b

lemma outside (j M c : ℕ) (hd : d ≤ N) (f : layer L d p) (h : (X-1)^2 ∣ p)
    (hc : c ∉ Icc (d-j-L) (d-j)) : moment N j M c p = 0 := by
  by_cases hi : d-j < c
  · unfold moment
    apply sum_eq_zero
    intro i hmem
    have := (mem_Icc.mp hmem).1
    have zero : (p.coeff i).coeff j = 0 := by
      by_contra bad
      have z := f.cell i j bad
      omega
    rw [zero,mul_zero]
  have lo : c < d-j-L := by
    by_contra! bad
    exact hc (mem_Icc.mpr ⟨bad,le_of_not_gt hi⟩)
  let val (i : ℕ) := ((i:ℤ)-(M:ℤ)) * (p.coeff i).coeff j
  calc
    moment N j M c p = ∑ i ∈ Icc c N ∪ p.support, val i := by
      unfold moment
      refine sum_subset subset_union_left ?_
      intro i _ hmem
      have zero : (p.coeff i).coeff j = 0 := by
        by_contra bad
        have z := f.cell i j bad
        exact hmem (mem_Icc.mpr ⟨by omega,by omega⟩)
      simp [val,zero]
    _ = ∑ i ∈ p.support, val i := by
      symm
      refine sum_subset subset_union_right ?_
      intro i _ hmem
      simp [val,Polynomial.notMem_support_iff.mp hmem]
    _ = 0 := entire j M h

lemma Pieces.exceptions (f : Pieces L N k p) (j M D : ℕ) (hD : N ≤ D) :
    ∃ T : Finset ℕ, T.card ≤ k*(L+1) ∧ ∀ c ∉ T, moment D j M c p = 0 := by
  induction f with
  | zero => exact ⟨∅,by simp,by simp [moment]⟩
  | @single N d p hd a b =>
    refine ⟨Icc (d-j-L) (d-j),?_,fun c hc => outside j M c (hd.trans hD) a b hc⟩
    rw [Nat.card_Icc,one_mul]
    omega
  | add _ _ x y =>
    obtain ⟨S,hs,u⟩ := x hD
    obtain ⟨T,ht,v⟩ := y hD
    refine ⟨S ∪ T,?_,?_⟩
    · rw [add_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hs ht)
    intro c hc
    rw [moment_add,u c (fun b => hc (mem_union_left _ b)),
      v c (fun b => hc (mem_union_right _ b)),zero_add]
  | sub _ _ x y =>
    obtain ⟨S,hs,u⟩ := x hD
    obtain ⟨T,ht,v⟩ := y hD
    refine ⟨S ∪ T,?_,?_⟩
    · rw [add_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hs ht)
    intro c hc
    rw [moment_sub,u c (fun b => hc (mem_union_left _ b)),
      v c (fun b => hc (mem_union_right _ b)),sub_self]
  | weaken _ h w x =>
    obtain ⟨T,ht,u⟩ := x (h.trans hD)
    exact ⟨T,ht.trans (Nat.mul_le_mul_right _ w),u⟩

lemma low_term (N j M k : ℕ) (hk : 2 ≤ k) (a : Base) : moment N j M k ((X-1)*C a) = 0 := by
  have deg : (X-1 : Plane).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : Base)
  unfold moment
  apply sum_eq_zero
  intro i hi
  have h := (mem_Icc.mp hi).1
  have small : (X-1 : Plane).natDegree < i := by omega
  rw [coeff_mul_C,coeff_eq_zero_of_natDegree_lt small,
    zero_mul,coeff_zero,mul_zero]

lemma one_side (ha : is_bonsai_ancestor_order A) (hl : (tips A univ).card ≤ L)
    (j M : ℕ) : ∃ T : Finset ℕ, T.card ≤ L*(L+1) ∧
      ∀ c ∉ T, 2 ≤ c → moment (n+1) j M c (J A univ) = 0 := by
  obtain ⟨r,_⟩ := ha.2.2.2.1
  obtain ⟨a,e⟩ := decompose ha univ ⟨r,mem_univ _⟩ hl
  rw [card_univ,Fintype.card_fin] at e
  obtain ⟨T,ht,f⟩ := e.exceptions j M (n+1) le_rfl
  refine ⟨T,ht.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
  intro c hc h
  have g := f c hc
  rwa [moment_add,low_term _ _ _ _ h,add_zero] at g

/-- A column has a common cut in any interval longer than the two layer budgets.
At that cut both corrections vanish for any prescribed affine row weight. -/
theorem cut (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (hl : (tips A univ).card ≤ L) (hr : (tips B univ).card ≤ L)
    (j M : ℕ) (hm : 2 ≤ m) (hg : 2*L*(L+1) < G) :
    ∃ k, m ≤ k ∧ k < m+G ∧
      (∑ i ∈ Icc k (n+1), ((i:ℤ)-(M:ℤ)) *
        (((X-1)*(H A univ-H B univ)).coeff i).coeff j) =
       ∑ i ∈ Icc k (n+1), ((i:ℤ)-(M:ℤ)) *
        ((X*(form A univ-form B univ)).coeff i).coeff j := by
  obtain ⟨S,hs,u⟩ := one_side ha hl j M
  obtain ⟨T,ht,v⟩ := one_side hb hr j M
  have sub : ¬ Ico m (m+G) ⊆ S ∪ T := by
    intro h
    have b := (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add hs ht))
    rw [Nat.card_Ico,Nat.add_sub_cancel_left] at b
    rw [two_mul,add_mul] at hg
    omega
  obtain ⟨k,hk,ne⟩ := Finset.not_subset.mp sub
  obtain ⟨a,b⟩ := mem_Ico.mp hk
  have x := u k (fun z => ne (mem_union_left _ z)) (hm.trans a)
  have y := v k (fun z => ne (mem_union_right _ z)) (hm.trans a)
  have z : moment (n+1) j M k (J A univ - J B univ) = 0 := by
    rw [moment_sub,x,y,sub_self]
  have e : J A univ - J B univ =
      (X-1)*(H A univ-H B univ) - X*(form A univ-form B univ) := by
    unfold J
    ring
  rw [e,moment_sub] at z
  exact ⟨k,a,b,sub_eq_zero.mp z⟩

end
end BonsaiPieces

namespace BonsaiPole
open Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

lemma clear_window (n : ℕ) (J : Finset ℕ) (x : ℕ → ℤ)
    (lt : ∀ j ∈ J, j < n)
    (zero : ∑ j ∈ J, (x j:ℚ)/((n:ℚ)-j) = 0) :
    (∑ j ∈ J, x j * ∏ i ∈ J.erase j, ((n:ℤ)-i)) = 0 := by
  have hq : ((∑ j ∈ J, x j * ∏ i ∈ J.erase j, ((n:ℤ)-i) : ℤ) : ℚ) = 0 := by
    push_cast
    trans (∑ j ∈ J, (x j:ℚ)/((n:ℚ)-j)) * ∏ i ∈ J, ((n:ℚ)-i)
    · rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      have ne : (n:ℚ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (lt j hj).ne')
      rw [← mul_prod_erase J (fun i => (n:ℚ)-i) hj, ← mul_assoc, div_mul_cancel₀ _ ne]
    · rw [zero, zero_mul]
  exact_mod_cast hq

lemma window_dvd (n m d : ℕ) (J : Finset ℕ) (x : ℕ → ℤ) (hd : m+d = n) (hm : m ∈ J)
    (zero : (∑ j ∈ J, x j * ∏ i ∈ J.erase j, ((n:ℤ)-i)) = 0) :
    (d:ℤ) ∣ x m * ∏ i ∈ J.erase m, ((m:ℤ)-i) := by
  have one : (∑ j ∈ J, x j * ∏ i ∈ J.erase j, ((n:ℤ)-i)) ≡
      x m * ∏ i ∈ J.erase m, ((n:ℤ)-i) [ZMOD (d:ℤ)] := by
    apply Int.sum_modEq_single (a := m)
    · intro hn
      exact (hn hm).elim
    · intro j _ ne
      apply Int.modEq_zero_iff_dvd.mpr
      apply dvd_mul_of_dvd_right
      have h := dvd_prod_of_mem (fun i : ℕ => (n:ℤ)-i)
        (show m ∈ J.erase j from mem_erase.mpr ⟨ne.symm, hm⟩)
      rw [show (d:ℤ) = (n:ℤ)-m by omega]
      exact h
  rw [zero] at one
  have shift : (∏ i ∈ J.erase m, ((m:ℤ)-i)) ≡
      ∏ i ∈ J.erase m, ((n:ℤ)-i) [ZMOD (d:ℤ)] := by
    apply Int.ModEq.prod
    intro i _
    apply Int.modEq_iff_dvd.mpr
    rw [show (n:ℤ)-i-((m:ℤ)-i) = d by omega] <;> exact dvd_refl _
  exact Int.modEq_zero_iff_dvd.mp ((shift.mul_left (x m)).trans one.symm)

lemma window_bound (R m : ℕ) :
    |∏ i ∈ (Icc (m-R) (m+R)).erase m, ((m:ℤ)-i)| ≤ ((R:ℤ)+1)^(2*R+1) := by
  rw [abs_prod]
  have hc : ((Icc (m-R) (m+R)).erase m).card ≤ 2*R+1 := by
    apply card_erase_le.trans
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ ∏ _i ∈ (Icc (m-R) (m+R)).erase m, ((R:ℤ)+1) := by
      apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro i hi
      obtain ⟨lo, up⟩ := mem_Icc.mp (mem_of_mem_erase hi)
      exact abs_le.mpr ⟨by omega, by omega⟩
    _ ≤ ((R:ℤ)+1)^(2*R+1) := by
      rw [prod_const]
      exact pow_le_pow_right₀ (by omega) hc

lemma separate (R B : ℕ) : ∃ C : ℕ, ∀ {n d : ℕ}, C ≤ d → d ≤ n →
    ∀ x : ℕ → ℤ, (∀ j, |x j| ≤ (B:ℤ)) →
    (∀ j, j + R < n-d ∨ n-d + R < j → x j = 0) →
    (∑ j ∈ range (n+1), (x j:ℚ)/((n:ℚ)-j)) = 0 → x (n-d) = 0 := by
  refine ⟨R + B*(R+1)^(2*R+1) + 1, ?_⟩
  intro n d large hd x bound supp zero
  let m := n-d
  let J := Icc (m-R) (m+R)
  have md : m+d = n := Nat.sub_add_cancel hd
  have hm : m ∈ J := mem_Icc.mpr ⟨by omega, by omega⟩
  have lt (j : ℕ) (hj : j ∈ J) : j < n := by
    have := (mem_Icc.mp hj).2
    omega
  have eq : ∑ j ∈ J, (x j:ℚ)/((n:ℚ)-j) = 0 := by
    trans ∑ j ∈ range (n+1), (x j:ℚ)/((n:ℚ)-j)
    · apply sum_subset
      · intro j hj
        exact mem_range.mpr (Nat.lt_succ_of_lt (lt j hj))
      intro j _ hj
      have out : ¬(m-R ≤ j ∧ j ≤ m+R) := fun h => hj (mem_Icc.mpr h)
      have zj := supp j (by omega)
      simp [zj]
    · exact zero
  have dv := window_dvd n m d J x md hm (clear_window n J x lt eq)
  have small : |x m * ∏ i ∈ J.erase m, ((m:ℤ)-i)| < (d:ℤ) := by
    rw [abs_mul]
    calc
      _ ≤ (B:ℤ) * ((R:ℤ)+1)^(2*R+1) :=
        mul_le_mul (bound m) (window_bound R m) (abs_nonneg _) (by omega)
      _ < (d:ℤ) := by exact_mod_cast (show B*(R+1)^(2*R+1) < d by omega)
  have ne : (∏ i ∈ J.erase m, ((m:ℤ)-i)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hi).1.symm)
  exact (mul_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd dv small)).resolve_right ne

end BonsaiPole

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiTails
open Finset Polynomial BonsaiLeaf BonsaiWindow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n L d lo hi G R : ℕ} {A B : Fin n → Fin n → Prop}

lemma cell (ha : is_bonsai_ancestor_order A) (hl : (tips A univ).card ≤ L)
    {i j : ℕ} (h : ((BonsaiLeaf.form A univ).coeff i).coeff j ≠ 0) :
    n ≤ i+j+L ∧ i+j ≤ n := by
  have ne : (BonsaiIdeals.stretch (BonsaiLeaf.form A univ)).coeff (i+j) ≠ 0 := by
    intro z
    rw [← BonsaiIdeals.entry_add,z,coeff_zero] at h
    exact h rfl
  simpa only [card_univ,Fintype.card_fin] using BonsaiIdeals.forest_band ha hl ne

lemma band (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (hl : (tips A univ).card ≤ L) (hr : (tips B univ).card ≤ L)
    {i j : ℕ} (h : ((X*(BonsaiLeaf.form A univ - BonsaiLeaf.form B univ)).coeff i).coeff j ≠ 0) :
    n+1 ≤ i+j+L ∧ i+j ≤ n+1 := by
  cases i with
  | zero => simp [coeff_X_mul_zero] at h
  | succ i =>
    rw [coeff_X_mul,coeff_sub,coeff_sub] at h
    by_cases e : ((BonsaiLeaf.form A univ).coeff i).coeff j = 0
    · rw [e,zero_sub] at h
      have := cell hb hr (neg_ne_zero.mp h)
      omega
    have := cell ha hl e
    omega

lemma gap (f : ℕ → ℤ) {a b : ℕ} (le : a ≤ b)
    (zero : ∀ i, a ≤ i → i < b → i ≤ n+1 → f i = 0) :
    ∑ i ∈ Icc a (n+1), f i = ∑ i ∈ Icc b (n+1), f i := by
  symm
  refine sum_subset (fun i hi => ?_) ?_
  · obtain ⟨u,v⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨le.trans u,v⟩
  intro i h ne
  obtain ⟨u,v⟩ := mem_Icc.mp h
  exact zero i u (lt_of_not_ge (fun b => ne (mem_Icc.mpr ⟨b,v⟩))) v

lemma segment (f : ℕ → ℤ) (a : lo ≤ hi) (b : hi ≤ n+2) :
    (∑ i ∈ Ico lo hi, f i) + (∑ i ∈ Icc hi (n+1), f i) = ∑ i ∈ Icc lo (n+1), f i := by
  have dj : Disjoint (Ico lo hi) (Icc hi (n+1)) := by
    refine disjoint_left.mpr ?_
    intro i u v
    exact (mem_Ico.mp u).2.not_ge (mem_Icc.mp v).1
  have eq : Ico lo hi ∪ Icc hi (n+1) = Icc lo (n+1) := by
    ext i
    simp only [mem_union,mem_Ico,mem_Icc]
    omega
  rw [← sum_union dj,eq]

/-- Between two gaps a centered column sum agrees with the whole forest
sum at the corresponding exponent and vanishes outside the prescribed radius. -/
lemma localize (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (hl : (tips A univ).card ≤ L) (hr : (tips B univ).card ≤ L)
    (hd : d ≤ n) (hlo : 2 ≤ lo) (hhi : hi ≤ n+2)
    (dl : lo+G+L ≤ d+1) (dh : d+1 < hi)
    (rl : d+L ≤ lo+R) (rh : hi+G+L ≤ d+R) (hg : 2*L*(L+1) < G)
    (j : ℕ)
    (blank : ∀ i, (lo ≤ i ∧ i < lo+G ∨ hi ≤ i ∧ i < hi+G) →
      i ≤ n+1 → ((formDiff A B).coeff i).coeff j = 0) :
    let x := ∑ i ∈ Ico lo hi, ((i:ℤ)-(d:ℤ)) * (((formDiff A B).coeff i).coeff j)
    (j = n-d → x = ∑ i ∈ range (n+2), ((i:ℤ)-(d:ℤ)) *
      (((X*(BonsaiLeaf.form A univ - BonsaiLeaf.form B univ)).coeff i).coeff j)) ∧
    (j + R < n-d ∨ n-d + R < j → x = 0) := by
  let f (i : ℕ) := ((i:ℤ)-(d:ℤ)) * (((formDiff A B).coeff i).coeff j)
  let g (i : ℕ) := ((i:ℤ)-(d:ℤ)) * (((X*(BonsaiLeaf.form A univ - BonsaiLeaf.form B univ)).coeff i).coeff j)
  change (j = n-d → (∑ i ∈ Ico lo hi, f i) = ∑ i ∈ range (n+2), g i) ∧
    (j + R < n-d ∨ n-d + R < j → (∑ i ∈ Ico lo hi, f i) = 0)
  obtain ⟨a,la,ua,ca⟩ := BonsaiPieces.cut ha hb hl hr j d hlo hg
  obtain ⟨b,lb,ub,cb⟩ := BonsaiPieces.cut (m:=hi) ha hb hl hr j d (by omega) hg
  have low : (∑ i ∈ Icc lo (n+1), f i) = ∑ i ∈ Icc a (n+1), g i := by
    refine (gap (n:=n) f la ?_).trans ca
    intro i u v w
    have z := blank i (.inl ⟨u,v.trans ua⟩) w
    simp only [f,z,mul_zero]
  have high : (∑ i ∈ Icc hi (n+1), f i) = ∑ i ∈ Icc b (n+1), g i := by
    refine (gap (n:=n) f lb ?_).trans cb
    intro i u v w
    have z := blank i (.inr ⟨u,v.trans ub⟩) w
    simp only [f,z,mul_zero]
  have sub : Icc b (n+1) ⊆ Icc a (n+1) := by
    intro i h
    obtain ⟨u,v⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨by omega,v⟩
  let T := Icc a (n+1) \ Icc b (n+1)
  have mem (i : ℕ) : i ∈ T ↔ a ≤ i ∧ i < b ∧ i ≤ n+1 := by
    simp only [T,mem_sdiff,mem_Icc]
    omega
  have e : (∑ i ∈ Ico lo hi, f i) = ∑ i ∈ T, g i := by
    have t := segment f (show lo ≤ hi by omega) hhi
    rw [high,low] at t
    exact add_right_cancel (t.trans (Finset.sum_sdiff sub (f:=g)).symm)
  have bound (i : ℕ) (h : g i ≠ 0) : n+1 ≤ i+j+L ∧ i+j ≤ n+1 := by
    unfold g at h
    exact band ha hb hl hr (right_ne_zero_of_mul h)
  rw [e]
  constructor
  · intro hj
    refine sum_subset ?_ ?_
    · intro i h
      have := (mem i).mp h
      exact mem_range.mpr (by omega)
    intro i _ ne
    by_contra h
    have z := bound i h
    exact ne ((mem i).mpr (by omega))
  intro hj
  obtain ⟨r,_⟩ := ha.2.2.2.1
  have pos : 0 < L := lt_of_lt_of_le (shape ha univ ⟨r,mem_univ _⟩).1 hl
  refine sum_eq_zero ?_
  intro i h
  have w := (mem i).mp h
  by_contra nz
  have z := bound i nz
  omega

end
end BonsaiTails

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace BonsaiLevels
open Finset Polynomial BonsaiLeaf BonsaiWindow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {n m d lo hi L G D R : ℕ} {A B : Fin n → Fin n → Prop}

def cell (A B : Fin n → Fin n → Prop) (lo hi d j : ℕ) :=
  ∑ i ∈ Ico lo hi, ((i:ℤ)-(d:ℤ)) * (((formDiff A B).coeff i).coeff j)

lemma size (left : d ≤ lo+R) (right : hi ≤ d+R)
    (bd : ∀ i ∈ Ico lo hi, ∀ j, |((formDiff A B).coeff i).coeff j| ≤ (D:ℤ)) (j : ℕ) :
    |cell A B lo hi d j| ≤ ((2*R*(R*D):ℕ):ℤ) := by
  unfold cell
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Ico lo hi, (R:ℤ)*D := by
      refine sum_le_sum fun i ei => ?_
      obtain ⟨a,b⟩ := mem_Ico.mp ei
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by omega,by omega⟩) (bd i ei j)
        (abs_nonneg _) (by omega)
    _ ≤ _ := by
      rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right (R*D) (show hi-lo ≤ 2*R by omega))

lemma weighted (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (eq : ∀ k, m ≤ k → 1 ≤ k → k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k)
    (left : m+1 ≤ lo) (hi d : ℕ) :
    ∑ j ∈ range (n+1), (cell A B lo hi d j:ℚ)/((n:ℚ)-j) = 0 := by
  simp only [cell,Int.cast_sum,Int.cast_mul,Finset.sum_div,mul_div_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun i hi' => ?_
  have li := (mem_Ico.mp hi').1
  rw [← Finset.mul_sum, BonsaiDeep.hookWeight ha hb i (fun k e => eq k (by omega)),mul_zero]

lemma counts (L : ℕ) : ∃ C : ℕ, 2 ≤ C ∧
    ∀ {n m : ℕ} {A B : Fin n → Fin n → Prop},
    is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
    (tips A univ).card ≤ L → (tips B univ).card ≤ L →
    (∀ k, m ≤ k → 1 ≤ k → k ≤ n → bonsai_hook_moment A k = bonsai_hook_moment B k) →
    ∀ d, m+C ≤ d → d ≤ n →
    (univ.filter fun z => (univ.filter fun u => A u z).card = d).card =
    (univ.filter fun z => (univ.filter fun u => B u z).card = d).card := by
  let G := 2*L*(L+1)+1
  have hg : 2*L*(L+1) < G := Nat.lt_succ_self _
  obtain ⟨D,gd,rows⟩ := BonsaiArray.blocks L G (by omega)
  let R := 2*D+2*L+G+5
  obtain ⟨M,sep⟩ := BonsaiPole.separate R (2*R*(R*D))
  refine ⟨M+2*D+L+3,by omega,?_⟩
  intro n m A B ha hb hl hr eq d large hd
  have row := rows ha hb hl hr eq
  obtain ⟨lo,ml,ul,ll,bl⟩ := (row (d-L) (by omega) (by omega)).2
  have up : ∃ hi, hi ≤ n+2 ∧ d+1 < hi ∧ hi ≤ d+D+3 ∧
      ∀ i, hi ≤ i → i < hi+G → i ≤ n+1 →
        ∀ j, ((formDiff A B).coeff i).coeff j = 0 := by
    by_cases h : d+D+3 ≤ n+1
    · obtain ⟨hi,_,u,l,b⟩ := (row (d+D+3) (by omega) h).2
      exact ⟨hi,by omega,by omega,by omega,fun i a c _ => b i a c⟩
    · exact ⟨n+2,by omega,by omega,by omega,fun i a _ c => by omega⟩
  obtain ⟨hi,hu,hdh,hb',bh⟩ := up
  have bd (i : ℕ) (e : i ∈ Ico lo hi) :
      ∀ j, |((formDiff A B).coeff i).coeff j| ≤ (D:ℤ) := by
    obtain ⟨a,b⟩ := mem_Ico.mp e
    exact (row i (by omega) (by omega)).1
  have loc (j : ℕ) := BonsaiTails.localize (lo:=lo) (R:=R) ha hb hl hr hd (by omega) hu
    (by omega) hdh (by unfold R; omega) (by unfold R; omega) hg j
    (fun i a b => a.elim (fun e => bl i e.1 e.2 j) (fun e => bh i e.1 e.2 b j))
  have z := sep (n:=n) (d:=d) (by omega) hd (cell A B lo hi d)
    (size (by unfold R; omega) (by unfold R; omega) bd)
    (fun j => (loc j).2) (weighted ha hb eq (by omega) hi d)
  have jt := ((loc (n-d)).1 rfl).symm.trans z
  rw [BonsaiDeep.depthRead A B d (by omega : n-d ≤ n),Nat.sub_sub_self hd, sub_eq_zero] at jt
  exact_mod_cast jt

lemma read (A : Fin n → Fin n → Prop) (d : ℕ) :
    {z : Fin n | {u : Fin n | A u z}.ncard = d}.ncard =
      (univ.filter fun z => (univ.filter fun u => A u z).card = d).card := by
  have e (z : Fin n) : {u : Fin n | A u z}.ncard = (univ.filter fun u => A u z).card := by
    rw [←Set.ncard_coe_finset]
    congr 1
    ext
    simp
  rw [←Set.ncard_coe_finset]
  congr 1
  ext
  simp [e]

end
end BonsaiLevels

theorem bonsai_leaf_depth_window :
    ∀ L : ℕ, ∃ C : ℕ, ∀ {n : ℕ} {A B : Fin n → Fin n → Prop},
    is_bonsai_ancestor_order A → is_bonsai_ancestor_order B →
    {x | ∀ y, A x y → x=y}.ncard ≤ L →
    ∀ m : ℕ, (∀ k : ℕ, m ≤ k → 1 ≤ k → k ≤ n →
      bonsai_hook_moment A k = bonsai_hook_moment B k) →
    ∀ d : ℕ, m+C ≤ d → d ≤ n →
    {z : Fin n | {u : Fin n | A u z}.ncard = d}.ncard =
    {z : Fin n | {u : Fin n | B u z}.ncard = d}.ncard := by
  intro L
  obtain ⟨C,g,f⟩ := BonsaiLevels.counts L
  refine ⟨C,?_⟩
  intro n A B ha hb a m eq d lo hi
  have b := (BonsaiRecognize.leafEq ha hb (by omega)
    (eq (n-1) (by omega) (by omega) (by omega))).symm.le.trans a
  have t (F : Fin n → Fin n → Prop) :
      {x | ∀ y, F x y → x=y}.ncard = (BonsaiLeaf.tips F Finset.univ).card := by
    rw [←Set.ncard_coe_finset]
    congr 1
    ext
    simp [BonsaiLeaf.tips]
  rw [t] at a b
  rw [BonsaiLevels.read,BonsaiLevels.read]
  exact f ha hb a b eq d lo hi
