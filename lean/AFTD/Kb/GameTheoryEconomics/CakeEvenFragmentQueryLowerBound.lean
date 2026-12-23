import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourAttachedBonusQueryObstruction
import AFTD.Kb.GameTheoryEconomics.CakeUniquePayoffCriterion
import AFTD.Kb.GameTheoryEconomics.CakeFourConnectedBonusQueryObstruction
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.CakeFourRationalBonusObstruction
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_even_fragment_query_lower_bound

Topic: fair_division   Node: 9ad162788238

Provenance: original. Related work: Partial result on OP-4191. The finite-query impossibility for connected shares on the line (https://walterstromquist.com/FiniteMethodsDSP.pdf) excludes the minimum number of cuts. See the question about bounded protocols with a linear number of physical cuts at https://www.cs.toronto.edu/~nisarg/publication.html. Here we consider a fixed bound on queries, quantify the excess over the minimum and allow arbitrary disconnected shares. IN-2644, experiment 75818. Uses the finite transcript construction in cake_four_connected_bonus_query_obstruction and summation by parts from cake_unique_payoff_criterion.

Let n,K,T be natural numbers with n positive. For every decision tree p of type RwCakeProtocol 2 satisfying rw_cake_queries_le T p there exists a profile μ of two measures satisfying is_cake_profile such that on each [x,y] with 0 ≤ x ≤ y ≤ 1, the first measure (index 0) has real value y−x and the second has real value between (100/101)(y−x) and (101/100)(y−x), inclusive. There exists a legal run on this profile with the following lower bound at its leaf.
At Eval(i,x,y) follow the child at the real value of [x,y] under μ i. At Cut(i,x,r) one may choose any y with x ≤ y ≤ 1 and real value r for [x,y] under μ i and follow the child at some y. Exactly when no such y exists, follow the child at none.
For the leaf with fields m,t,owner ignore m and owner. Set S = {0,1} ∪ {t(j) : 0 ≤ j ≤ K}. For every natural number k, all sequences s : ℕ → ℝ with 0 = s(0) < s(1) < ... < s(k+1) = 1 and all these entries in S, and every pair of functions c : ℕ → Fin 2 and o : ℕ → Fin n, assign each interval j from s(j) to s(j+1), 0 ≤ j ≤ k, to recipient (c(j),o(j)). There are n recipients of each of the two types. Write V(i,j) for four times the real value of [0,s(j)] under μ i and payoff(i,h,v) for the sum of V(i,j+1)−V(i,j) over the assigned intervals of (h,v). If payoff(i,h,v) ≤ payoff(i,i,u) for all types i,h and all u,v in Fin n, then 3n ≤ k+2. Thus every such envy-free division uses at least 3n−1 positive intervals in total.
-/

open Finset
namespace CakeRuns
noncomputable section
set_option maxHeartbeats 1200000
variable {n k : ℕ}

def own (k : ℕ) (c : ℕ → Fin 2) (o : ℕ → Fin n) (i : Fin 2) (u : Fin n) :=
  (range k).filter (fun j => c j = i ∧ o j = u)

def val (k : ℕ) (c : ℕ → Fin 2) (o : ℕ → Fin n) (x : ℕ → ℝ) (i : Fin 2) (u : Fin n) :=
  ∑ j ∈ own k c o i u, (x (j+1)-x j)

def links (k : ℕ) (c : ℕ → Fin 2) (i : Fin 2) :=
  (range k).filter (fun j => c j = i ∧ c (j+1) = i)

lemma labels (hn : 0 < n) (s : Finset ℕ) (o : ℕ → Fin n) (few : s.card + 1 < n) :
    ∃ g : Fin n → ℚ, (∑ a, g a) = 0 ∧ (∀ a, g a ≠ 0) ∧ (∀ j ∈ s, g (o j) = g (o (j+1))) := by
  classical
  let a : Fin n := ⟨0,hn⟩
  let mask (f : Fin n → Bool) : Bool × (↥s → Bool) :=
    (f a,fun j => f (o j) ^^ f (o (j.val+1)))
  have h : Fintype.card (Bool × (↥s → Bool)) < Fintype.card (Fin n → Bool) := by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_fin]
    rw [mul_comm,← pow_succ]
    exact pow_lt_pow_right₀ (by decide) few
  obtain ⟨f,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt mask h
  let w (u : Fin n) : ℚ := if f u=b u then 0 else 1
  have same : f a=b a := congrArg Prod.fst e
  have w0 : w a=0 := if_pos same
  obtain ⟨z,hz⟩ := Function.ne_iff.mp ne
  have w1 : w z=1 := if_neg hz
  let t := ∑ u, w u
  have pos : 0 < t := sum_pos' (fun u _ => by unfold w; split <;> norm_num)
    ⟨z,mem_univ _,by rw [w1]; norm_num⟩
  have lt : t < n := by
    have k : (∑ u, w u) < ∑ _u : Fin n, (1:ℚ) :=
      sum_lt_sum (fun u _ => by unfold w; split <;> norm_num)
        ⟨a,mem_univ _,by rw [w0]; norm_num⟩
    simpa using k
  refine ⟨fun u => n*w u - t,?_,?_,?_⟩
  · rw [sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact sub_self _
  · intro u
    dsimp only [w]
    split <;> linarith
  intro j hj
  have k : (f (o j) ^^ f (o (j+1))) = (b (o j) ^^ b (o (j+1))) :=
    congrFun (congrArg Prod.snd e) ⟨j,hj⟩
  have iff' : f (o j)=b (o j) ↔ f (o (j+1))=b (o (j+1)) := by
    revert k
    generalize f (o j) = x
    generalize b (o j) = y
    generalize f (o (j+1)) = v
    generalize b (o (j+1)) = r
    decide +revert
  simp only [w,iff']

def Freedom (k : ℕ) (x : Fin 2 → ℕ → ℝ) :=
  ∀ S ⊆ range k, S.Nonempty → ∃ j ∈ S, ∃ i : Fin 2,
    x i (j+1) ∉ Submodule.span ℚ (insert 1 ((fun l => x i (l+1)) '' (↑(S.erase j) : Set ℕ)))

lemma weighted (k : ℕ) (c : ℕ → Fin 2) (o : ℕ → Fin n) (x : ℕ → ℝ)
    (i : Fin 2) (g : Fin n → ℚ) (s : (∑ a, g a) = 0)
    (h : ∀ u v, val k c o x i u = val k c o x i v) (hn : 0 < n) :
    ∑ j ∈ range k, (if c j = i then g (o j) else 0) • (x (j+1)-x j) = 0 := by
  have z : (∑ a, g a • val k c o x i a) = 0 := by
    rw [sum_congr (s₁:=univ) (f:=fun a => g a • val k c o x i a) rfl (g:=fun a => g a • val k c o x i ⟨0,hn⟩) (fun a _ => by rw [h a ⟨0,hn⟩])]
    rw [← sum_smul,s,zero_smul]
  unfold val own at z
  simp only [sum_filter,Finset.smul_sum,smul_ite,smul_zero] at z
  rw [sum_comm] at z
  refine Eq.trans (sum_congr rfl (fun j _ => ?_)) z
  by_cases e : c j = i
  · simp [e]
  simp [e]

lemma linked {c : ℕ → Fin 2} {o : ℕ → Fin n}
    {x : Fin 2 → ℕ → ℝ} (hn : 0 < n)
    (h0 : ∀ i, x i 0 = 0) (h1 : ∀ i, x i (k+1) = 4)
    (free : Freedom k x)
    (tie : ∀ i u v, val (k+1) c o (x i) i u = val (k+1) c o (x i) i v)
    (both : ∀ i, ∃ j ≤ k, c j = i) :
    ∃ i, n ≤ (links k c i).card + 1 := by
  classical
  by_contra! few
  choose g sum zero eq using fun i => labels hn (links k c i) o (few i)
  let w (i : Fin 2) (j : ℕ) : ℚ := if c j = i then g i (o j) else 0
  let S := (range k).filter (fun j => c j ≠ c (j+1))
  have ne : S.Nonempty := by
    by_contra ns
    have chain (j : ℕ) (l : j ≤ k) : c j = c 0 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have same : c j = c (j+1) := by
          by_contra e
          exact ns ⟨j,mem_filter.mpr ⟨mem_range.mpr l,e⟩⟩
        exact same.symm.trans (ih (by omega))
    obtain ⟨j,l,e⟩ := both 0
    obtain ⟨a,b,q⟩ := both 1
    exact (show (0:Fin 2) ≠ 1 by decide) (e.symm.trans ((chain j l).trans ((chain a b).symm.trans q)))
  obtain ⟨j,m,i,fresh⟩ := free S (filter_subset _ _) ne
  have m0 := (mem_filter.mp m).1
  have nz : w i (j+1)-w i j ≠ 0 := by
    have dif := (mem_filter.mp m).2
    have h : c j = i ∨ c (j+1) = i := by omega
    unfold w
    rcases h with a|a
    · simp [a,show c (j+1) ≠ i from (a ▸ dif : i ≠ c (j+1)).symm,zero]
    simp [a,show c j ≠ i from a ▸ dif,zero]
  let L := Submodule.span ℚ (insert 1 ((fun l => x i (l+1)) '' (↑(S.erase j) : Set ℕ)))
  have tail : (∑ l ∈ (range k).erase j, (w i (l+1) - w i l) • x i (l+1)) ∈ L := by
    apply L.sum_mem
    intro l ml
    obtain ⟨lj,hl⟩ := mem_erase.mp ml
    by_cases z : c l = c (l+1)
    · have fix : w i (l+1) = w i l := by
        by_cases a : c l = i
        · have b := z.symm.trans a
          exact (if_pos b).trans ((eq i l (mem_filter.mpr ⟨hl,a,b⟩)).symm.trans (if_pos a).symm)
        simp [w,←z,a]
      rw [fix,sub_self,zero_smul]
      exact L.zero_mem
    apply L.smul_mem
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _
      (mem_erase.mpr ⟨lj,mem_filter.mpr ⟨hl,z⟩⟩)))
  have u : ∑ l ∈ range (k+1), w i l • (x i (l+1)-x i l) = 0 :=
    weighted _ _ _ _ _ _ (sum i) (tie i) hn
  rw [CakePay.parts _ _ (h0 i) k,sub_eq_zero,← sum_erase_add _ _ m0] at u
  have term : w i k • x i (k+1) ∈ L := by
    rw [h1 i]
    apply L.smul_mem
    have e : (1:ℝ) ∈ L := Submodule.subset_span (Set.mem_insert _ _)
    simpa using L.smul_mem (4:ℚ) e
  apply fresh
  apply (L.smul_mem_iff nz).mp
  rw [u] at term
  exact (L.add_mem_iff_right tail).mp term


def cells (k : ℕ) (c : ℕ → Fin 2) (i : Fin 2) := (range k).filter (fun j => c j = i)
def qsum (k : ℕ) (c : ℕ → Fin 2) (o : ℕ → Fin n) (q : ℕ → ℤ) (i : Fin 2) (u : Fin n) :=
  ∑ j ∈ own k c o i u, (q (j+1)-q j)

lemma count (k : ℕ) (c : ℕ → Fin 2) (o : ℕ → Fin n) (i : Fin 2) :
    ∑ u, ((own k c o i u).card:ℤ) = ((cells k c i).card:ℤ) := by
  simp only [own,cells,← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  by_cases e : c j = i <;> simp [e]

lemma total {G : Type} [AddCommMonoid G]
    (k : ℕ) (c : ℕ → Fin 2) (o : ℕ → Fin n) (i : Fin 2) (x : ℕ → G) :
    ∑ u, ∑ j ∈ own k c o i u, x j = ∑ j ∈ cells k c i, x j := by
  simp only [own,cells,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  by_cases e : c j = i <;> simp [e]

lemma together {G : Type} [AddCommGroup G]
    (k : ℕ) (c : ℕ → Fin 2) (o : ℕ → Fin n) (i h : Fin 2) (ne : i ≠ h) (x : ℕ → G) :
    (∑ u, ∑ j ∈ own k c o i u, (x (j+1)-x j)) +
    (∑ u, ∑ j ∈ own k c o h u, (x (j+1)-x j)) = x k - x 0 := by
  rw [total,total,← sum_range_sub x k]
  unfold cells
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  by_cases e : c j = i
  · simp [e,ne]
  simp [show c j = h by omega,Ne.symm ne]

lemma runs (k : ℕ) (c : ℕ → Fin 2) (i : Fin 2) (q : ℕ → ℤ)
    (bit : ∀ j, 0 ≤ q j ∧ q j ≤ 1) :
    (∑ j ∈ cells (k+1) c i, (q (j+1)-q j)) + ((links k c i).card:ℤ) +
      (if c k = i then 1 - q (k+1) else 0) ≤ ((cells (k+1) c i).card:ℤ) := by
  simp only [cells,links,sum_filter,← sum_boole]
  induction k with
  | zero =>
    simp only [sum_range_succ,sum_range_zero,zero_add]
    by_cases e : c 0=i <;> simp only [e,if_true,if_false] <;> have := bit 0 <;> omega
  | succ k ih =>
    rw [sum_range_succ (n:=k+1),sum_range_succ (n:=k+1),
      sum_range_succ (fun j => if c j = i ∧ c (j+1) = i then (1:ℤ) else 0) k]
    have := bit (k+1)
    by_cases a : c k=i <;> by_cases b : c (k+1)=i <;> simp only [a,b,if_true,if_false,
      true_and,false_and] at ih ⊢ <;> omega

lemma price {c : ℕ → Fin 2} {o : ℕ → Fin n} {q : ℕ → ℤ}
    (bit : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (even : q (k+1) = q 0)
    (hit : ∀ i u, (own (k+1) c o i u).Nonempty)
    (ones : ∀ i u, (own (k+1) c o i u).card = 1 → qsum (k+1) c o q i u ≠ 0)
    (i h : Fin 2) (ne : i ≠ h) (many : n ≤ (links k c i).card + 1)
    (win : ∀ u v, qsum (k+1) c o q h v ≤ qsum (k+1) c o q i u) :
    3*n ≤ k+2 := by
  have cnt : (cells (k+1) c i).card + (cells (k+1) c h).card = k+1 := by
    have e (j : ℕ) : c j = h ↔ ¬c j=i := by omega
    simp only [cells,e,card_filter_add_card_filter_not,card_range]
  let X := qsum (k+1) c o q
  have hi : (∑ u, X i u) + ((links k c i).card:ℤ) ≤ ((cells (k+1) c i).card:ℤ) := by
    unfold X qsum
    rw [total]
    have t := runs k c i q bit
    have b := bit (k+1)
    split at t <;> omega
  have lo : (n:ℤ) ≤ ((cells (k+1) c h).card:ℤ) := by
    rw [← count _ _ o]
    have e : (∑ _ : Fin n, (1:ℤ)) = n := by simp
    rw [← e]
    exact sum_le_sum (fun u _ => by exact_mod_cast card_pos.mpr (hit h u))
  by_cases full : 2*n ≤ (cells (k+1) c i).card + 1
  · omega
  have neg (v) : X h v ≤ 0 := by
    by_contra! t
    have a : (n:ℤ) ≤ ∑ u, X i u := by
      have e : (∑ _ : Fin n, (1:ℤ)) = n := by simp
      rw [← e]
      exact sum_le_sum (fun u _ => (show (1:ℤ) ≤ X h v by omega).trans (win u v))
    omega
  have low (v) : 2 - ((own (k+1) c o h v).card:ℤ) ≤ -X h v := by
    have non := card_pos.mpr (hit h v)
    have off := neg v
    have a : (own (k+1) c o h v).card = 1 → X h v ≠ 0 := ones h v
    omega
  have l := sum_le_sum (s:=univ) (fun v _ => low v)
  rw [sum_sub_distrib,count,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_neg_distrib] at l
  have balance : (∑ u, X i u) + (∑ u, X h u) = 0 := by
    simpa only [X,qsum,even,sub_self] using together (k+1) c o i h ne q
  omega


lemma abstractBound {c : ℕ → Fin 2} {o : ℕ → Fin n} {q : ℕ → ℤ}
    (bit : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (even : q (k+1) = q 0)
    (hit : ∀ i u, (own (k+1) c o i u).Nonempty)
    (ones : ∀ i u, (own (k+1) c o i u).card = 1 → qsum (k+1) c o q i u ≠ 0)
    (win : ∀ u v, qsum (k+1) c o q 0 v ≤ qsum (k+1) c o q 1 u)
    (many : ∃ i, n ≤ (links k c i).card + 1) :
    3*n ≤ k+2 := by
  obtain ⟨i,hi⟩ := many
  fin_cases i
  · let r (j : ℕ) := 1 - q j
    have neg (i a) : qsum (k+1) c o r i a = -qsum (k+1) c o q i a := by
      unfold qsum
      rw [← sum_neg_distrib]
      exact sum_congr rfl (fun j _ => by unfold r; omega)
    refine price (q:=r) ?_ (by simp [r,even]) hit ?_ 0 1 (by decide) hi ?_
    · intro j; unfold r; have := bit j; omega
    · intro i a h
      rw [neg]
      exact neg_ne_zero.mpr (ones _ _ h)
    intro u v
    rw [neg,neg]
    exact neg_le_neg (win v u)
  exact price bit even hit ones 1 0 (by decide) hi win

lemma deviation {ε : ℝ} {S : Finset ℕ} (p : 0 ≤ ε) (h : S ⊆ range k)
    {x : ℕ → ℝ} (err : ∀ j ≤ k, |x j| ≤ ε) :
    |∑ j ∈ S, (x (j+1)-x j)| ≤ 2*k*ε := by
  have t : (S.card:ℝ) ≤ k := by exact_mod_cast ((card_le_card h).trans (card_range k).le)
  calc
    _ ≤ ∑ j ∈ S, |x (j+1)-x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ S, 2*ε := by
      apply sum_le_sum
      intro j m
      have a := mem_range.mp (h m)
      exact (abs_sub _ _).trans (by linarith [err (j+1) a,err j a.le])
    _ ≤ 2*k*ε := by
      rw [sum_const,nsmul_eq_mul]
      nlinarith

def EF (k : ℕ) (c : ℕ → Fin 2) (o : ℕ → Fin n) (x : Fin 2 → ℕ → ℝ) :=
  ∀ i u h v, val k c o (x i) h v ≤ val k c o (x i) i u

lemma order {c : ℕ → Fin 2} {o : ℕ → Fin n} {x : Fin 2 → ℕ → ℝ} {q : ℕ → ℤ}
    {ε D : ℝ} (pd : 0 < D) (pe : 0 ≤ ε) (gap : 4*k*ε < D)
    (err : ∀ j ≤ k, |x 1 j-x 0 j-D*q j| ≤ ε) (h : EF k c o x) :
    ∀ u v, qsum k c o q 0 v ≤ qsum k c o q 1 u := by
  have est (i a) : |val k c o (x 1) i a-val k c o (x 0) i a-D*qsum k c o q i a| ≤ 2*k*ε := by
    refine le_trans (le_of_eq ?_) (deviation (x:=fun j => x 1 j-x 0 j-D*q j) (S:=own k c o i a) pe (filter_subset _ _) err)
    unfold val qsum own
    push_cast
    rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  intro u v
  by_contra! bad
  have ge : (qsum k c o q 1 u:ℝ)+1 ≤ qsum k c o q 0 v := by exact_mod_cast bad
  linarith [abs_le.mp (est 1 u),abs_le.mp (est 0 v),h 0 v 1 u,h 1 u 0 v,
    mul_le_mul_of_nonneg_left ge pd.le]

lemma widthBound {c : ℕ → Fin 2} {o : ℕ → Fin n} {x : Fin 2 → ℕ → ℝ}
    (_hn : 0 < n) (h : EF k c o x) (a : x 0 0 = 0) (b : x 0 k = 4)
    {D : ℝ} (pd : 0 < D) (err : ∀ j ≤ k, |x 1 j-x 0 j| ≤ 2*D) (i : Fin 2) (u : Fin n) :
    |(n:ℝ)/2 * val k c o (x 0) i u - 1| ≤ n*(4*k*D) := by
  let A := val k c o (x 0) 0 u
  let C := 4*k*D
  have pos : 0 ≤ C := by unfold C; positivity
  have est (r v) : |val k c o (x 1) r v-val k c o (x 0) r v| ≤ C := by
    have e := deviation (S:=own k c o r v) (x:=fun j => x 1 j-x 0 j) (by positivity : 0 ≤ 2*D)
      (filter_subset _ _) err
    rw [show C=2*k*(2*D) by unfold C; ring]
    unfold val own
    rw [←sum_sub_distrib]
    refine le_trans (le_of_eq ?_) e
    congr 1
    exact sum_congr rfl (fun j _ => by ring)
  have lo (r v) : A-2*C ≤ val k c o (x 0) r v := by
    fin_cases r
    · exact le_trans (sub_le_self A (by positivity)) (h 0 v 0 u)
    change _ ≤ val k c o (x 0) 1 v
    have w : val k c o (x 1) 0 u ≤ val k c o (x 1) 1 v := h 1 v 0 u
    dsimp only [A]
    linarith [abs_le.mp (est 0 u),abs_le.mp (est 1 v)]
  have hi (r v) : val k c o (x 0) r v ≤ A := h 0 u r v
  have tot : (∑ v, val k c o (x 0) 0 v) + (∑ v, val k c o (x 0) 1 v) = 4 := by
    simpa only [val,a,b,sub_zero] using together k c o 0 1 (by decide) (x 0)
  have low (r) : n*(A-2*C) ≤ ∑ v, val k c o (x 0) r v := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun v _ => lo r v)
  have high (r) : (∑ v, val k c o (x 0) r v) ≤ n*A := by
    simpa using sum_le_sum (s:=univ) (fun v _ => hi r v)
  change |_ - 1| ≤ n*C
  apply abs_le.mpr
  constructor <;> linarith [low 0,low 1,high 0,high 1,
    mul_le_mul_of_nonneg_left (lo i u) (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left (hi i u) (Nat.cast_nonneg (α:=ℝ) n)]


lemma constrained {c : ℕ → Fin 2} {o : ℕ → Fin n} {x : Fin 2 → ℕ → ℝ}
    (hn : 0 < n) (h : EF (k+1) c o x)
    (a : ∀ i, x i 0 = 0) (b : ∀ i, x i (k+1) = 4) (fr : Freedom k x)
    {ε D : ℝ} (pd : 0 < D) (pe : 0 ≤ ε) (gap : 4*(↑(k+1) : ℝ)*ε < D)
    (small : (n:ℝ)*(4*(↑(k+1) : ℝ)*D) < 1)
    (q : ℕ → ℤ) (bit : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (even : q (k+1) = q 0)
    (err : ∀ j ≤ k+1, |x 1 j-x 0 j-D*q j| ≤ ε)
    (unit : ∀ j ≤ k, |(n:ℝ)/2*(x 0 (j+1)-x 0 j)-1| ≤ n*(4*(↑(k+1) : ℝ)*D) →
      q (j+1) ≠ q j) :
    3*n ≤ k+2 := by
  have coarse (j) (l : j ≤ k+1) : |x 1 j-x 0 j| ≤ 2*D := by
    have r : q j = 0 ∨ q j = 1 := by have := bit j; omega
    have u := abs_le.mp (err j l)
    have le : ε ≤ D := by
      have h' : (1:ℝ) ≤ ↑(k+1) := by exact_mod_cast (show 1 ≤ k+1 by omega)
      nlinarith
    rcases r with r|r <;> rw [r] at u <;> norm_num at u <;> apply abs_le.mpr <;> constructor <;> linarith
  have approx := widthBound hn h (a 0) (b 0) pd coarse
  have hit (i u) : (own (k+1) c o i u).Nonempty := by
    by_contra no
    have z := approx i u
    rw [val,not_nonempty_iff_eq_empty.mp no,sum_empty] at z
    norm_num at z
    exact small.not_ge (by simpa only [Nat.cast_add,Nat.cast_one] using z)
  have ones (i u) (l : (own (k+1) c o i u).card = 1) :
      qsum (k+1) c o q i u ≠ 0 := by
    obtain ⟨j,m⟩ := card_eq_one.mp l
    have p := approx i u
    have mj : j ∈ own (k+1) c o i u := by simp [m]
    have lj : j ≤ k := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp mj).1)
    rw [val,m,sum_singleton] at p
    rw [qsum,m,sum_singleton]
    exact sub_ne_zero.mpr (unit j lj p)
  have tie (i u v) : val (k+1) c o (x i) i u = val (k+1) c o (x i) i v :=
    le_antisymm (h i v i u) (h i u i v)
  have both (i) : ∃ j ≤ k, c j = i := by
    obtain ⟨j,l⟩ := hit i ⟨0,hn⟩
    obtain ⟨m,z,_⟩ := mem_filter.mp l
    exact ⟨j,Nat.le_of_lt_succ (mem_range.mp m),z⟩
  exact abstractBound bit even hit ones (order pd pe gap err h) (linked hn a b fr tie both)
end
end CakeRuns

open MeasureTheory Finset Filter Topology CakeHoles CakeMoving
namespace CakeSignal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400

def Indep (P : Graph) :=
  ∀ S ⊆ P, S.Nonempty → (∀ p ∈ S, p ≠ (0,0) ∧ p ≠ (4,4)) →
    ∃ p ∈ S, ∃ i, coord i p ∉ Submodule.span ℚ (insert 1 (coord i '' (↑(S.erase p) : Set Pt)))

def avoidSpan (P : Graph) (i : Fin 2) : Set ℝ :=
  ↑(Submodule.span ℚ (insert 1 (coord i '' (↑P : Set Pt))))

lemma countAvoid (P : Graph) (i : Fin 2) : (avoidSpan P i).Countable := by
  let S := insert 1 (coord i '' (↑P : Set Pt))
  have h : S.Finite := ((P.finite_toSet).image _).insert _
  have : Countable S := h.countable.to_subtype
  change ((Submodule.span ℚ S : Submodule ℚ ℝ) : Set ℝ).Countable
  apply Set.countable_coe_iff.mp
  change Countable ↥(Submodule.span ℚ S)
  rw [← Subtype.range_coe (s:=S)]
  infer_instance

lemma extend {P : Graph} (f : Indep P) (a : Pt) (i : Fin 2) (g : coord i a ∉ avoidSpan P i) :
    Indep (insert a P) := by
  intro S subS ne inner
  by_cases m : a ∈ S
  · refine ⟨a,m,i,fun eq => g (Submodule.span_mono (Set.insert_subset_insert
      (Set.image_mono ?_)) eq)⟩
    intro p n
    obtain ⟨v,h⟩ := mem_erase.mp n
    exact (mem_insert.mp (subS h)).resolve_left v
  exact f S (fun p n => (mem_insert.mp (subS n)).resolve_left (fun e => m (e ▸ n))) ne inner

lemma pick {s : Set ℝ} (cnt : s.Countable) (a b : ℝ) (lt : a < b) :
    ∃ y : ℝ, a < y ∧ y < b ∧ y ∉ s := by
  by_contra! no
  exact lt.not_ge (Cardinal.Real.Ioo_countable_iff.mp
    (cnt.mono (fun x (m : x ∈ Set.Ioo a b) => no x m.1 m.2)))

lemma fresh {P : Graph} {x r : ℝ} (posr : 0 < r) (tg : Tight P)
    (free : ∀ p ∈ P, p.1 ≠ x) (s : ℝ) (band : ∀ p ∈ P, |p.2-p.1-s| < r)
    (skip : Set ℝ) (cnt : skip.Countable) :
    ∃ y : ℝ, y ∉ skip ∧ |y-x-s| < r ∧ ∀ p ∈ P, Near p (x,y) := by
  rcases P.eq_empty_or_nonempty with e|ne
  · obtain ⟨y,l,h,u⟩ := pick cnt (x+s-r) (x+s+r) (by linarith)
    exact ⟨y,u,abs_lt.mpr (by constructor <;> linarith),by simp [e]⟩
  obtain ⟨a,ma,l⟩ := P.exists_max_image (fun p => botY p x) ne
  obtain ⟨b,mb,h⟩ := P.exists_min_image (fun p => topY p x) ne
  have r1 : botY a x < x+s+r := by
    have k := abs_lt.mp (band _ ma)
    unfold botY
    rcases le_total a.1 x with v|v
    · linarith [min_le_left (100*(x-a.1)/101) (101*(x-a.1)/100)]
    linarith [min_le_right (100*(x-a.1)/101) (101*(x-a.1)/100)]
  have r2 : x+s-r < topY b x := by
    have k := abs_lt.mp (band _ mb)
    unfold topY
    rcases le_total b.1 x with v|v
    · linarith [le_max_right (100*(x-b.1)/101) (101*(x-b.1)/100)]
    linarith [le_max_left (100*(x-b.1)/101) (101*(x-b.1)/100)]
  have gap : max (botY a x) (x+s-r) < min (topY b x) (x+s+r) :=
    max_lt (lt_min (room (tg _ ma _ mb) (free _ ma)) r1) (lt_min r2 (by linarith))
  obtain ⟨y,ll,hh,out⟩ := pick cnt _ _ gap
  obtain ⟨l1,l2⟩ := max_lt_iff.mp ll
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hh
  refine ⟨y,out,abs_lt.mpr (by constructor <;> linarith),fun p m => ?_⟩
  exact between ((l p m).trans_lt l1) (h1.trans_le (h p m))

lemma selectPt {P : Graph} {x ε s : ℝ} {i : Fin 2} (skip : Graph)
    (p : 0 < ε) (tg : Tight P) (free : ∀ a ∈ P, coord i a ≠ x)
    (band : ∀ a ∈ P, |a.2-a.1-s| < ε) :
    ∃ a : Pt, coord i a = x ∧ (∃ h, coord h a ∉ avoidSpan skip h) ∧
      |a.2-a.1-s| < ε ∧ ∀ u ∈ P, Near u a := by
  by_cases z : i = 0
  · obtain ⟨y,a,b,c⟩ := fresh p tg (x:=x) (by simpa [z,coord] using free) s band _ (countAvoid skip 1)
    exact ⟨(x,y),by simp [z,coord],⟨1,a⟩,b,c⟩
  have old (u : Pt) (m : u ∈ P.image Prod.swap) : u.1 ≠ x := by
    obtain ⟨q,k,rfl⟩ := mem_image.mp m
    simpa [coord,z] using free q k
  have rev (u : Pt) (m : u ∈ P.image Prod.swap) : |u.2-u.1- -s| < ε := by
    obtain ⟨q,k,rfl⟩ := mem_image.mp m
    simp only [Prod.fst_swap,Prod.snd_swap,abs_lt]
    constructor <;> linarith [abs_lt.mp (band q k)]
  obtain ⟨y,a,b,c⟩ := fresh p (revT tg) old (-s) rev _ (countAvoid skip 0)
  refine ⟨(y,x),by simp [z,coord],⟨0,a⟩,abs_lt.mpr ?_,?_⟩
  · dsimp; constructor <;> linarith [abs_lt.mp b]
  intro u m
  rcases c _ (mem_image_of_mem _ m) with e|e|e
  · exact .inl (congrArg Prod.swap e)
  · exact .inr (.inl e.symm)
  exact .inr (.inr e.symm)


open CakeBands (window shiftWindow parity)
structure Live (n : ℕ) (D ε M : ℝ) (P : Graph) : Prop where
  hn : 0 < n
  p : 0 < ε
  size : 4*(3*(n:ℝ)+1)*ε < D
  margin : 1000*(n:ℝ)*(3*n+1)*D ≤ M
  small : M ≤ 1/16
  start : ((0,0) : Pt) ∈ P
  stop : ((4,4) : Pt) ∈ P
  ind : Indep P
  tight : Tight P
  frame : ∃ (b : ℝ) (z : Pt → ℤ), z (0,0) = 0 ∧ z (4,4) = 2*n ∧
    ∀ p ∈ P, window b M ((n:ℝ)/2*p.1) (z p) ∧ |p.2-p.1-D*CakeBands.bit (z p)| < ε

variable {n k : ℕ} {D ε M : ℝ} {P : Graph}

lemma Live.lt (g : Live n D ε M P) : ε < D := by
  have pos := g.p
  have h : (0:ℝ) < n := by exact_mod_cast g.hn
  nlinarith [g.size]
lemma Live.dp (g : Live n D ε M P) : 0 < D := g.p.trans g.lt
lemma Live.bound (g : Live n D ε M P) : 1000*(n:ℝ)*D ≤ M := by
  nlinarith [g.margin,mul_nonneg (sq_nonneg (n:ℝ)) g.dp.le]
lemma Live.pos (g : Live n D ε M P) : 0 < M := by
  have := g.hn
  have := g.dp
  exact lt_of_lt_of_le (by positivity) g.bound

lemma initLive (hn : 0 < n) (p : 0 < ε) (s : 4*(3*(n:ℝ)+1)*ε < D)
    (lo : 1000*(n:ℝ)*(3*n+1)*D ≤ M) (hi : M ≤ 1/16) :
    Live n D ε M {(0,0),(4,4)} := by
  let z (x : Pt) : ℤ := if x.1=0 then 0 else 2*n
  refine ⟨hn,p,s,lo,hi,by simp,by simp,?_,?_, -1/2,z,by simp [z],by norm_num [z],?_⟩
  · intro S l ne inner
    obtain ⟨a,m⟩ := ne
    have i := inner a m
    rcases mem_insert.mp (l m) with e|e
    · exact (i.1 e).elim
    exact (i.2 (mem_singleton.mp e)).elim
  · intro a ma b mb
    simp only [mem_insert,mem_singleton] at ma mb
    rcases ma with rfl|rfl <;> rcases mb with rfl|rfl <;> norm_num [Near,Edge]
  intro a ma
  simp only [mem_insert,mem_singleton] at ma
  have k : ((2:ℤ)*n)%2=0 := by omega
  rcases ma with rfl|rfl <;> norm_num [z,window,CakeBands.bit,k] <;> repeat' first | constructor | linarith

lemma slim (g : Live n D ε (4*M) P) (lo : 1000*(n:ℝ)*(3*n+1)*D ≤ M) :
    Live n D ε M P := by
  have p := g.pos
  obtain ⟨b,z,l,h,u⟩ := g.frame
  refine ⟨g.hn,g.p,g.size,lo,by linarith [g.small],g.start,g.stop,g.ind,g.tight,b,z,l,h,?_⟩
  intro q m
  exact ⟨⟨by linarith [(u q m).1.1],by linarith [(u q m).1.2]⟩,(u q m).2⟩

lemma coarse {x y : ℝ} {j : ℤ} (d : 0 < D) (l : ε < D) (e : |y-x-D*CakeBands.bit j| < ε) :
    |y-x| < 2*D := by
  rcases parity j with h|h <;> rw [h] at e <;>
    exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp e])

lemma apart {x y : Pt} {b : ℝ} {j k : ℤ}
    (hn : (0:ℝ) < n) (d : 0 < D) (lo : 1000*(n:ℝ)*D ≤ M)
    (ex : |x.2-x.1| < 2*D) (ey : |y.2-y.1| < 2*D)
    (wx : window b M ((n:ℝ)/2*x.1) j) (wy : window b M ((n:ℝ)/2*y.1) k) (h : j < k) :
    Edge x y := by
  have u : (j:ℝ)+1 ≤ k := by exact_mod_cast h
  have sep : 1000*D < y.1-x.1 := by
    apply lt_of_mul_lt_mul_left _ hn.le
    linarith [wx.2,wy.1,mul_pos hn d]
  unfold Edge
  constructor <;> linarith [abs_lt.mp ex,abs_lt.mp ey]

lemma obs (g : Live n D ε (4*M) P) (lo : 1000*(n:ℝ)*(3*n+1)*D ≤ M)
    (i : Fin 2) (x : ℝ) :
    ∃ Q : Graph, Live n D ε M Q ∧ P ⊆ Q ∧ ∃ a ∈ Q, coord i a = x := by
  have w := slim g lo
  by_cases old : ∃ a ∈ P, coord i a = x
  · exact ⟨P,w,Subset.rfl,old⟩
  push Not at old
  obtain ⟨b,z,h0,h4,t⟩ := g.frame
  obtain ⟨c,j,sh,xj⟩ := shiftWindow b M ((n:ℝ)/2*x) w.pos w.small
  let S := P.filter (fun q => z q = j)
  have tg : Tight S := fun _ m _ v => g.tight _ (mem_filter.mp m).1 _ (mem_filter.mp v).1
  have raw (q) (m : q ∈ S) : |q.2-q.1-D*CakeBands.bit j| < ε := by
    rw [← (mem_filter.mp m).2]
    exact (t q (mem_filter.mp m).1).2
  obtain ⟨a,ax,⟨r,fresh'⟩,err,near⟩ := selectPt P g.p tg (i:=i) (x:=x)
    (fun q m => old _ (mem_filter.mp m).1) raw
  have hn : (0:ℝ) < n := by exact_mod_cast g.hn
  have ea := coarse g.dp g.lt err
  have wa : window c M ((n:ℝ)/2*a.1) j := by
    have v : |x-a.1| < 2*D := by
      rw [← ax]
      unfold coord
      split
      · simpa using (show 0 < 2*D by linarith [g.dp])
      exact ea
    have l := mul_lt_mul_of_pos_left (abs_lt.mp v).1 hn
    have u := mul_lt_mul_of_pos_left (abs_lt.mp v).2 hn
    unfold window
    constructor <;> linarith [w.bound,xj.1,xj.2]
  have wp (q) (m : q ∈ P) : window c M ((n:ℝ)/2*q.1) (z q) := by
    unfold window
    constructor <;> linarith [abs_le.mp sh,(t q m).1.1,(t q m).1.2,w.pos]
  have good (q) (m : q ∈ P) : Near q a := by
    have eq := coarse g.dp g.lt (t q m).2
    rcases lt_trichotomy (z q) j with u|u|u
    · exact .inr (.inl (apart hn g.dp w.bound eq ea (wp q m) wa u))
    · exact near q (mem_filter.mpr ⟨m,u⟩)
    exact .inr (.inr (apart hn g.dp w.bound ea eq wa (wp q m) u))
  let y := Function.update z a j
  have yz (q) (m : q ∈ P) : y q = z q := Function.update_of_ne
    (show q ≠ a from fun h => old q m (h.symm ▸ ax)) _ _
  refine ⟨insert a P,⟨g.hn,g.p,g.size,lo,w.small,mem_insert_of_mem g.start,mem_insert_of_mem g.stop,
    extend g.ind a r fresh',?_,c,y,(yz _ g.start).trans h0,(yz _ g.stop).trans h4,?_⟩,
    subset_insert _ _,a,mem_insert_self _ _,ax⟩
  · intro p mp q mq
    rcases mem_insert.mp mp with u|u <;> rcases mem_insert.mp mq with v|v
    · exact .inl (u.trans v.symm)
    · rw [u]; exact CakeHoles.sym (good q v)
    · rw [v]; exact good p u
    exact g.tight p u q v
  intro q m
  rcases mem_insert.mp m with r|r
  · rw [r,show y a = j from Function.update_self _ _ _]
    exact ⟨wa,err⟩
  rw [yz q r]
  exact ⟨wp q r,(t q r).2⟩


lemma lower {s : ℕ → Pt} (g : Live n D ε M P)
    (z : s 0 = (0,0)) (endp : s (k+1) = (4,4))
    (ms : ∀ j ≤ k+1, s j ∈ P) (str : ∀ j ≤ k, (s j).1 < (s (j+1)).1)
    (c : ℕ → Fin 2) (o : ℕ → Fin n)
    (fair : CakeRuns.EF (k+1) c o (fun i j => coord i (s j))) :
    3*n ≤ k+2 := by
  by_contra! bad
  have lt (i j : ℕ) (ij : i < j) (jm : j ≤ k+1) : (s i).1 < (s j).1 := by
    induction j,ij using Nat.le_induction with
    | base => exact str i (by omega)
    | succ j h ih => exact (ih (by omega)).trans (str j (by omega))
  have fr : CakeRuns.Freedom k (fun i j => coord i (s j)) := by
    intro S subS ne
    let f (j : ℕ) := s (j+1)
    have subP : S.image f ⊆ P := by
      intro u m
      obtain ⟨j,v,rfl⟩ := mem_image.mp m
      exact ms (j+1) (by have := mem_range.mp (subS v); omega)
    have inner (p) (m : p ∈ S.image f) : p ≠ (0,0) ∧ p ≠ (4,4) := by
      obtain ⟨j,v,rfl⟩ := mem_image.mp m
      have hj := mem_range.mp (subS v)
      exact ⟨fun e => (lt 0 (j+1) (by omega) (by omega)).ne (congrArg Prod.fst (z.trans e.symm)),
        fun e => (lt (j+1) (k+1) (by omega) le_rfl).ne (congrArg Prod.fst (e.trans endp.symm))⟩
    obtain ⟨p,m,i,new⟩ := g.ind _ subP (ne.image f) inner
    obtain ⟨j,v,rfl⟩ := mem_image.mp m
    refine ⟨j,v,i,fun h => new (Submodule.span_mono (Set.insert_subset_insert ?_) h)⟩
    rintro _ ⟨l,ml,rfl⟩
    obtain ⟨lj,u⟩ := mem_erase.mp ml
    have tl := mem_range.mp (subS u)
    have tj := mem_range.mp (subS v)
    have nf : f l ≠ f j := by
      rcases lt_or_gt_of_ne lj with a|a
      · exact fun e => (lt (l+1) (j+1) (by omega) (by omega)).ne (congrArg Prod.fst e)
      exact fun e => (lt (j+1) (l+1) (by omega) (by omega)).ne (congrArg Prod.fst e.symm)
    exact ⟨f l,mem_erase.mpr ⟨nf,mem_image_of_mem f u⟩,rfl⟩
  obtain ⟨b,r,r0,rN,w⟩ := g.frame
  let q (j : ℕ) := r (s j) % 2
  have bits (j) : 0 ≤ q j ∧ q j ≤ 1 := by unfold q; omega
  have eq : q (k+1) = q 0 := by unfold q; rw [z,endp,r0,rN]; omega
  have hn : (0:ℝ) < n := by exact_mod_cast g.hn
  have num : (↑(k+1):ℝ) < 3*(n:ℝ)+1 := by exact_mod_cast (show k+1 < 3*n+1 by omega)
  have d := g.dp
  have gap : 4*(↑(k+1):ℝ)*ε < D := by
    linarith [g.size,mul_lt_mul_of_pos_right num g.p]
  have bound : (n:ℝ)*(4*(↑(k+1):ℝ)*D) < M := by
    have a := mul_lt_mul_of_pos_right num (mul_pos hn d)
    have t : 0 < (n:ℝ)*(3*n+1)*D := by positivity
    linarith [g.margin]
  have u : (n:ℝ)*(4*(↑(k+1):ℝ)*D) < 1 := by linarith [g.small]
  have lim : 3*n ≤ k+2 := by
    refine CakeRuns.constrained g.hn fair (by simp [coord,z]) (by simp [coord,endp]) fr d
      g.p.le gap u q bits eq ?_ ?_
    · intro j hj
      simpa [coord,CakeBands.bit,q] using (w _ (ms _ hj)).2.le
    intro j hj length
    change |(n:ℝ)/2*((s (j+1)).1-(s j).1)-1| ≤ _ at length
    have v := (w _ (ms j (by omega))).1
    have l := (w _ (ms (j+1) (by omega))).1
    have e : r (s (j+1)) = r (s j)+1 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with h|h
      · have h' : (r (s (j+1)):ℝ) ≤ r (s j) := by
          exact_mod_cast (show r (s (j+1)) ≤ r (s j) by omega)
        linarith [v.1,l.2,abs_le.mp length,g.pos]
      have h' : (r (s j):ℝ)+2 ≤ r (s (j+1)) := by
        exact_mod_cast (show r (s j)+2 ≤ r (s (j+1)) by omega)
      linarith [v.2,l.1,abs_le.mp length,g.pos]
    unfold q
    omega
  exact bad.not_ge lim

lemma buildModel (g : Live n D ε M P) (i : Fin 2) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ ν (Set.Icc 0 1) = 1 ∧
      (∀ p ∈ P, ∀ q ∈ P, ν.real (Set.Icc (pos p) (pos q)) = max 0 (amt i q - amt i p)) ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
        lo i*(y-x) ≤ ν.real (Set.Icc x y) ∧ ν.real (Set.Icc x y) ≤ hi i*(y-x) := by
  classical
  have ne : P.Nonempty := ⟨_,g.start⟩
  let f (x : ℝ) := P.sup' ne (fun p => ramp i p x)
  have cont : Continuous f := by
    exact Continuous.finset_sup'_apply (f:=ramp i) ne fun p _ => by unfold ramp; fun_prop
  have touch (p : Pt) (hp : p ∈ P) : f (pos p) = coord i p/4 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun q hq => contact i (g.tight q hq p hp))
    exact le_trans (show coord i p/4 ≤ ramp i p (pos p) by simp [ramp])
      (Finset.le_sup' (fun q => ramp i q (pos p)) hp)
  have bound (x y : ℝ) (xy : x ≤ y) :
      lo i*(y-x) ≤ f y - f x ∧ f y - f x ≤ hi i*(y-x) := by
    constructor
    · obtain ⟨p,hp,e⟩ := Finset.exists_mem_eq_sup' ne (fun p => ramp i p x)
      have a : f x = ramp i p x := e
      have b : ramp i p y ≤ f y := Finset.le_sup' (fun p => ramp i p y) hp
      linarith [(bump i p x y xy).1]
    obtain ⟨p,hp,e⟩ := Finset.exists_mem_eq_sup' ne (fun p => ramp i p y)
    have a : f y = ramp i p y := e
    have b : ramp i p x ≤ f x := Finset.le_sup' (fun p => ramp i p x) hp
    linarith [(bump i p x y xy).2]
  have mono : Monotone f := by
    intro x y xy
    have nonneg : 0 ≤ lo i := by unfold lo; split <;> norm_num
    exact sub_nonneg.mp ((mul_nonneg nonneg (sub_nonneg.mpr xy)).trans (bound x y xy).1)
  have f0 : f 0 = 0 := by simpa [pos,coord] using touch _ g.start
  have f1 : f 1 = 1 := by have h := touch _ g.stop; norm_num [pos,coord] at h; exact h
  let v (x : ℝ) := max 0 (min 1 (f x))
  have inc : Monotone v := fun _ _ xy => max_le_max le_rfl (min_le_min le_rfl (mono xy))
  have c : Continuous v := by unfold v; fun_prop
  have unit (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1) : v x = f x := by
    unfold v
    rw [min_eq_right ((mono b).trans_eq f1),max_eq_right (f0.symm.trans_le (mono a))]
  have v0 : v 0 = 0 := (unit 0 le_rfl zero_le_one).trans f0
  have v1 : v 1 = 1 := (unit 1 zero_le_one le_rfl).trans f1
  let G : StieltjesFunction ℝ := ⟨v,inc,fun _ => c.continuousAt.continuousWithinAt⟩
  have bot : Tendsto G atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    exact le_antisymm (le_max_left _ _) ((inc hx).trans_eq v0)
  have top : Tendsto G atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact le_antisymm (v1.symm.trans_le (inc hx)) (max_le zero_le_one (min_le_left _ _))
  have meas (x y : ℝ) : G.measure (Set.Icc x y) = ENNReal.ofReal (v y - v x) := by
    have a : Function.leftLim G x = G x :=
      (show ContinuousWithinAt G (Set.Iic x) x from c.continuousAt.continuousWithinAt).leftLim_eq
    rw [G.measure_Icc,a]
  refine ⟨G.measure,⟨by rw [G.measure_univ bot top]; simp⟩,⟨?_⟩,?_,?_,?_⟩
  · intro x
    rw [← Set.Icc_self,meas]
    simp
  · rw [meas,v0,v1]
    simp
  · intro p hp q hq
    rw [Measure.real,meas,ENNReal.toReal_ofReal',max_comm]
    unfold v
    rw [touch _ hp,touch _ hq]
    rfl
  intro x y a b d
  rw [Measure.real,meas,ENNReal.toReal_ofReal (sub_nonneg.mpr (inc b)),
    unit x a (b.trans d), unit y (a.trans b) d]
  exact bound x y b

lemma realize (g : Live n D ε M P) :
    ∃ μ, is_cake_profile μ ∧ Regular μ ∧ Matches P μ := by
  choose μ h using buildModel g
  refine ⟨μ,fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1⟩,?_,fun i => (h i).2.2.2.1⟩
  intro x y a b c
  have t := (h 0).2.2.2.2 x y a b c
  have u := (h 1).2.2.2.2 x y a b c
  norm_num [lo,hi] at t u
  exact ⟨by linarith,by linarith,by linarith⟩


lemma amtInside (g : Live n D ε M P) {p : Pt} (m : p ∈ P)
    (l : 0 ≤ pos p) (u : pos p ≤ 1) (i : Fin 2) :
    amt i p = coord i p / 4 := by
  have a := coord_le (g.tight _ g.start _ m) i (by simpa [pos] using l)
  have b := coord_le (g.tight _ m _ g.stop) i (by simpa [pos] using u)
  simp only [coord,ite_self] at a b
  have t : 0 ≤ coord i p ∧ coord i p ≤ 4 := ⟨a,b⟩
  unfold amt CakeMoving.lim
  rw [min_eq_right (by linarith : coord i p / 4 ≤ 1),max_eq_right (by linarith : 0 ≤ coord i p / 4)]

lemma prefixVal (g : Live n D ε M P) {p : Pt} (m : p ∈ P)
    {μ} (matchP : Matches P μ) (l : 0 ≤ pos p) (u : pos p ≤ 1) (i : Fin 2) :
    4 * (μ i).real (Set.Icc 0 (pos p)) = coord i p := by
  have a := matchP i _ g.start _ m
  have b : 0 ≤ amt i p := le_max_left _ _
  rw [show pos (0,0) = 0 by norm_num [pos],show amt i (0,0) = 0 by simp [amt,CakeMoving.lim,coord],
    sub_zero,max_eq_right b,amtInside g m l u i] at a
  rw [a]
  ring

def reserve (n : ℕ) (D : ℝ) : ℕ → ℝ
  | 0 => 1000*(n:ℝ)*(3*n+1)*D
  | k+1 => 4 * reserve n D k

lemma enough (n : ℕ) (p : 0 < D) (k : ℕ) :
    1000*(n:ℝ)*(3*n+1)*D ≤ reserve n D k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [reserve]
    have t : 0 ≤ 1000*(n:ℝ)*(3*n+1)*D := by positivity
    linarith

abbrev Room (n : ℕ) (D ε : ℝ) (k : ℕ) (P : Graph) := Live n D ε (reserve n D k) P

lemma reduce (g : Room n D ε (k+1) P) : Room n D ε k P := slim g (enough n g.dp k)
lemma mark (g : Room n D ε (k+1) P) (i : Fin 2) (x : ℝ) :
    ∃ Q : Graph, Room n D ε k Q ∧ P ⊆ Q ∧ ∃ a ∈ Q, coord i a = x :=
  obs g (enough n g.dp k) i x
lemma atReal {D : ℝ} {k : ℕ} {P : Graph} (g : Room n D ε (k+1) P) (x : ℝ) :
    ∃ Q : Graph, Room n D ε k Q ∧ P ⊆ Q ∧ ∃ a ∈ Q, pos a = x := by
  obtain ⟨Q,r,s,a,m,h⟩ := mark g 0 (4*x)
  change a.1 = 4*x at h
  exact ⟨Q,r,s,a,m,by unfold pos; linarith⟩

lemma atList {D : ℝ} {P : Graph} (k : ℕ) (t : ℕ → ℝ) (g : Room n D ε (k+1) P) :
    ∃ Q : Graph, Room n D ε 0 Q ∧ P ⊆ Q ∧ ∀ j ≤ k, ∃ a ∈ Q, pos a = t j := by
  induction k generalizing P with
  | zero =>
    obtain ⟨Q,r,s,m⟩ := atReal g (t 0)
    exact ⟨Q,r,s,fun j h => by simpa [Nat.eq_zero_of_le_zero h] using m⟩
  | succ k ih =>
    obtain ⟨Q,r,s,m⟩ := atReal g (t (k+1))
    obtain ⟨S,u,v,n⟩ := ih r
    refine ⟨S,u,s.trans v,?_⟩
    intro j h
    rcases (Nat.lt_or_eq_of_le h) with l|l
    · exact n j (by omega)
    subst j
    obtain ⟨a,ha,e⟩ := m
    exact ⟨a,v ha,e⟩
lemma move {D : ℝ} {k : ℕ} {P : Graph} (g : Room n D ε (k+1) P) {p : Pt} (mp : p ∈ P) (i : Fin 2) (r : ℝ)
    (x1 : pos p ≤ 1) (lr : 0 ≤ r) (hr : r ≤ 1 - amt i p) :
    ∃ Q : Graph, Room n D ε k Q ∧ P ⊆ Q ∧ ∃ b ∈ Q, pos p ≤ pos b ∧ pos b ≤ 1 ∧
      ∀ μ, Matches Q μ → (μ i).real (Set.Icc (pos p) (pos b)) = r := by
  rcases lr.eq_or_lt with eq|posr
  · subst r
    exact ⟨P,reduce g,Subset.rfl,p,mp,le_rfl,x1,fun μ m => by rw [m i _ mp _ mp]; simp⟩
  have l : 0 ≤ amt i p := le_max_left _ _
  have xx : coord i p / 4 ≤ 1 := by
    have a := coord_le (g.tight _ mp _ g.stop) i (by simpa [pos] using x1)
    rw [show coord i (4,4) = 4 by simp [coord]] at a
    linarith
  have low : coord i p / 4 ≤ amt i p := by
    unfold amt CakeMoving.lim
    rw [min_eq_right xx]
    exact le_max_right _ _
  obtain ⟨Q,u,v,b,mb,e⟩ := mark g i (4*(amt i p+r))
  have pb := coord_lt (u.tight _ (v mp) _ mb) i (by linarith)
  have b1 : pos b ≤ 1 := by
    by_contra! h
    have first : (4:ℝ) < b.1 := by unfold pos at h; linarith
    have second : (4:ℝ) < b.2 := by
      have w := u.tight _ u.stop _ mb
      rcases w with c|c|c
      · exact (first.ne (congrArg Prod.fst c)).elim
      all_goals unfold Edge at c; dsimp at c; linarith
    have k : 4 < coord i b := by unfold coord; split <;> assumption
    linarith
  refine ⟨Q,u,v,b,mb,pb.le,b1,?_⟩
  intro μ m
  rw [m i _ (v mp) _ mb]
  have t : amt i b = amt i p + r := by
    change max 0 (min 1 (coord i b /4)) = _
    rw [show coord i b/4 = amt i p+r by linarith,
        min_eq_right (by linarith : amt i p+r ≤ 1),max_eq_right (by linarith : 0 ≤ amt i p+r)]
  rw [t,add_sub_cancel_left,max_eq_right lr]


def Fail (μ : Fin 2 → Measure ℝ) (n K : ℕ) : RwCakeProtocol 2 → Prop :=
    RwCakeProtocol.rec (motive := fun _ : RwCakeProtocol 2 => Prop)
      (fun _ t _ =>
        let S := insert (0:ℝ) (insert 1 ((Finset.range (K+1)).image t))
        ∀ (k : ℕ) (s : ℕ → ℝ) (c : ℕ → Fin 2) (o : ℕ → Fin n),
          s 0 = 0 → s (k+1) = 1 → (∀ j ≤ k+1, s j ∈ S) →
          (∀ j ≤ k, s j < s (j+1)) →
          let V (i : Fin 2) (j : ℕ) := 4 * (μ i).real (Set.Icc 0 (s j))
          let payoff (i h : Fin 2) (v : Fin n) :=
            ∑ j ∈ (Finset.range (k+1)).filter (fun j => c j = h ∧ o j = v), (V i (j+1)-V i j)
          (∀ (i : Fin 2) (u : Fin n) (h : Fin 2) (v : Fin n), payoff i h v ≤ payoff i i u) →
          3*n ≤ k+2)
      (fun i x y _ next => next ((μ i).real (Set.Icc x y)))
      (fun i x r _ next =>
        (∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = r ∧ next (some y)) ∨
        ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ r) ∧ next none))
lemma leaf {K : ℕ} (g : Room n D ε (K+1) P)
    (l : ℕ) (t : ℕ → ℝ) (owner : Fin l → Fin 2) :
    ∃ μ, is_cake_profile μ ∧ Regular μ ∧ Matches P μ ∧ Fail μ n K (.leaf l t owner) := by
  obtain ⟨Q,G,subq,lst⟩ := atList K t g
  obtain ⟨μ,prof,R,mat⟩ := realize G
  refine ⟨μ,prof,R,sub subq mat,?_⟩
  let S := insert (0:ℝ) (insert 1 ((Finset.range (K+1)).image t))
  intro k s c o z e memS str V payoff fair
  let p (j : ℕ) : Pt := (V 0 j,V 1 j)
  have mono (i j : ℕ) (a : i ≤ j) (b : j ≤ k+1) : s i ≤ s j := by
    induction j,a using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih => exact (ih (by omega)).trans (str j (by omega)).le
  have get (j : ℕ) (hj : j ≤ k+1) : p j ∈ Q ∧ (p j).1 = 4*s j := by
    have l : 0 ≤ s j := z.symm.trans_le (mono 0 j (by omega) hj)
    have u : s j ≤ 1 := (mono j (k+1) hj le_rfl).trans_eq e
    obtain ⟨q,m,posv⟩ : ∃ q ∈ Q, pos q = s j := by
      rcases mem_insert.mp (memS j hj) with w|w
      · exact ⟨_,G.start,by rw [w]; norm_num [pos]⟩
      rcases mem_insert.mp w with w|w
      · exact ⟨_,G.stop,by rw [w]; norm_num [pos]⟩
      obtain ⟨i,mi,v⟩ := mem_image.mp w
      rw [← v]
      exact lst i (by simpa using mem_range.mp mi)
    rw [← posv] at l u
    have E : p j = q := by
      unfold p V
      rw [←posv,prefixVal G m mat l u 0,prefixVal G m mat l u 1]
      simp [coord]
    rw [E,← posv]
    exact ⟨m,by unfold pos; ring⟩
  have h0 := get 0 (by omega)
  have h1 := get (k+1) le_rfl
  have start : p 0 = (0,0) := pin (G.tight _ h0.1 _ G.start) (by rw [h0.2,z]; norm_num)
  have finish : p (k+1) = (4,4) := pin (G.tight _ h1.1 _ G.stop) (by rw [h1.2,e]; norm_num)
  refine lower G start finish (fun j h => (get j h).1) ?_ c o ?_
  · intro j h
    rw [(get j (by omega)).2,(get (j+1) (by omega)).2]
    linarith [str j h]
  intro i u h v
  fin_cases i
  · exact fair 0 u h v
  exact fair 1 u h v
lemma force (p : RwCakeProtocol 2) {T K : ℕ} {D : ℝ} {P : Graph}
    (budget : rw_cake_queries_le T p) (g : Room n D ε (K+1+2*T) P) :
    ∃ μ, is_cake_profile μ ∧ Regular μ ∧ Matches P μ ∧ Fail μ n K p := by
  induction p generalizing P T with
  | leaf k t o =>
    have weak {l m : ℕ} (le : m ≤ l) (g' : Room n D ε l P) : Room n D ε m P := by
      induction le with
      | refl => exact g'
      | step _ ih => exact ih (reduce g')
    exact leaf (weak (by omega) g) k t o
  | eval i x y next ih =>
    cases T with
    | zero => exact False.elim budget
    | succ T =>
      rw [show K+1+2*(T+1)=K+1+2*T+1+1 by omega] at g
      obtain ⟨Q,r,s,a,ma,rfl⟩ := atReal g x
      obtain ⟨S,u,v,b,mb,rfl⟩ := atReal r y
      obtain ⟨μ,h,R,M,B⟩ := ih (max 0 (amt i b-amt i a)) (budget _) u
      refine ⟨μ,h,R,sub (s.trans v) M,?_⟩
      change Fail μ n K (next ((μ i).real (Set.Icc (pos a) (pos b))))
      rwa [M i _ (v ma) _ mb]
  | cut i x r next ih =>
    cases T with
    | zero => exact False.elim budget
    | succ T =>
      rw [show K+1+2*(T+1)=K+1+2*T+1+1 by omega] at g
      obtain ⟨Q,u,v,a,ma,rfl⟩ := atReal g x
      by_cases ok : pos a ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 - amt i a
      · obtain ⟨S,w,t,b,_,l,hb,m⟩ := move u ma i r ok.1 ok.2.1 ok.2.2
        obtain ⟨μ,h,R,M,B⟩ := ih (some (pos b)) (budget _) w
        exact ⟨μ,h,R,sub (v.trans t) M,.inl ⟨_,l,hb,m μ M,B⟩⟩
      obtain ⟨μ,h,R,M,B⟩ := ih none (budget _) (reduce u)
      refine ⟨μ,h,R,sub v M,.inr ⟨?_,B⟩⟩
      intro y l m e
      apply ok
      have := (h i).1
      have k := M i a ma _ u.stop
      have up : amt i a ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [show pos (4,4) = 1 by norm_num [pos],show amt i (4,4) = 1 by norm_num [amt,CakeMoving.lim,coord],
          max_eq_right (sub_nonneg.mpr up)] at k
      rw [← e,← k]
      exact ⟨l.trans m,measureReal_nonneg,measureReal_mono (Set.Icc_subset_Icc le_rfl m)⟩

lemma first (hn : 0 < n) (k : ℕ) : ∃ D ε, Room n D ε k {(0,0),(4,4)} := by
  have small (a : ℕ) (r : ℝ) (p : 0 < r) : ∃ D : ℝ, 0 < D ∧ reserve n D a ≤ r := by
    induction a generalizing r with
    | zero =>
      have h : 0 < 1000*(n:ℝ)*(3*n+1) := by positivity
      refine ⟨r/(1000*n*(3*n+1)),by positivity,?_⟩
      rw [reserve,mul_div_cancel₀ r h.ne']
    | succ a ih =>
      obtain ⟨D,l,u⟩ := ih (r/4) (by positivity)
      exact ⟨D,l,by rw [reserve]; linarith⟩
  obtain ⟨D,h,m⟩ := small k (1/16) (by norm_num)
  have e : 0 < 4*(3*(n:ℝ)+1) := by positivity
  refine ⟨D,(D/2)/(4*(3*n+1)),initLive hn (by positivity) ?_ (enough n h k) m⟩
  rw [mul_div_cancel₀ _ e.ne']
  linarith
end
end CakeSignal

theorem cake_even_fragment_query_lower_bound (n K T : ℕ) (hn : 0 < n)
    (p : RwCakeProtocol 2) (budget : rw_cake_queries_le T p) :
    ∃ μ : Fin 2 → MeasureTheory.Measure ℝ, is_cake_profile μ ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      (μ 0).real (Set.Icc x y) = y-x ∧
      100*(y-x) ≤ 101*(μ 1).real (Set.Icc x y) ∧
      100*(μ 1).real (Set.Icc x y) ≤ 101*(y-x)) ∧
    RwCakeProtocol.rec (motive := fun _ : RwCakeProtocol 2 => Prop)
      (fun _ t _ =>
        let S := insert (0:ℝ) (insert 1 ((Finset.range (K+1)).image t))
        ∀ (k : ℕ) (s : ℕ → ℝ) (c : ℕ → Fin 2) (o : ℕ → Fin n),
          s 0 = 0 → s (k+1) = 1 → (∀ j ≤ k+1, s j ∈ S) →
          (∀ j ≤ k, s j < s (j+1)) →
          let V (i : Fin 2) (j : ℕ) := 4 * (μ i).real (Set.Icc 0 (s j))
          let payoff (i h : Fin 2) (v : Fin n) :=
            ∑ j ∈ (Finset.range (k+1)).filter (fun j => c j = h ∧ o j = v), (V i (j+1)-V i j)
          (∀ (i : Fin 2) (u : Fin n) (h : Fin 2) (v : Fin n), payoff i h v ≤ payoff i i u) →
          3*n ≤ k+2)
      (fun i x y _ next => next ((μ i).real (Set.Icc x y)))
      (fun i x r _ next =>
        (∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = r ∧ next (some y)) ∨
        ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ r) ∧ next none)) p := by
  obtain ⟨D,ε,g⟩ := CakeSignal.first hn (K+1+2*T)
  obtain ⟨μ,h,s,_,m⟩ := CakeSignal.force p (K:=K) budget g
  exact ⟨μ,h,s,m⟩
