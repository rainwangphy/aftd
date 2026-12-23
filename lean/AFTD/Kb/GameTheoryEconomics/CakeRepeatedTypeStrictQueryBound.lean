import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeEvenFragmentQueryLowerBound
import AFTD.Kb.GameTheoryEconomics.CakeUniquePayoffCriterion
import AFTD.Kb.GameTheoryEconomics.CakeFourConnectedBonusQueryObstruction
import AFTD.Kb.GameTheoryEconomics.CakeFourAttachedBonusQueryObstruction
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.CakeFourRationalBonusObstruction

/-!
# cake_repeated_type_strict_query_bound

Topic: fair_division   Node: 32ac7011edec

Provenance: original. Related work: OP-4191, IN-2644. The query lower bounds at https://proceedings.neurips.cc/paper_files/paper/2022/file/f7a7bb369e48f10e85fce85b67d8c516-Paper-Conference.pdf address perfect allocations and other fairness conditions. This asks when just one indifference can be imposed on an envy-free division. See also https://openreview.net/pdf?id=nq4hnk2NNV. Follows up the two-stock allocation experiments 76043 and 76045.

For all natural numbers K and T and every two-type decision tree p of type RwCakeProtocol 2 satisfying rw_cake_queries_le T p, there exists a pair μ of measures satisfying is_cake_profile. On every interval [x,y] contained in [0,1] the first measure, indexed 0, has real value y−x and the second has real value between (100/101)(y−x) and (101/100)(y−x), inclusive. The second values [0,1/4] strictly above 1/4. There exists a legal run of p with the following property.
At Eval(i,x,y) follow the child at the real value of [x,y] under μ i. At Cut(i,x,r) choose any y with x ≤ y ≤ 1 and real value r for [x,y] under μ i and follow the child at some y. If and only if no such y exists, follow the child at none.
At a leaf with fields m,t,owner ignore m and owner. Let S consist of 0,1 and the points t(j) for natural j ≤ K. For every natural n and k, every sequence s : ℕ → ℝ with 0 = s(0) < s(1) < ... < s(k+1) = 1 and all these entries in S, every owner map o : ℕ → Fin n and every type map c : Fin n → Fin 2, put V(i,j) = 4 times the real value of [0,s(j)] for μ i. Let payoff(i,v) be the sum of V(i,j+1)−V(i,j) over 0 ≤ j ≤ k with o(j) = v. Suppose payoff(c(u),v) ≤ payoff(c(u),u) for all recipients u,v. Then for any recipients u and a with c(u) ≠ c(a), if some v ≠ a has c(v) = c(a), one has payoff(c(u),a) < payoff(c(u),u).
-/

open MeasureTheory Finset Filter Topology CakeHoles CakeMoving CakeSignal
namespace CakeNoTie
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000
variable {n k : ℕ} {D ε M : ℝ} {P : Graph}

lemma incompatible {x : Fin 2 → ℕ → ℝ} (h0 : ∀ i, x i 0 = 0)
    (h1 : ∀ i, x i (k+1) = 4) (free : CakeRuns.Freedom k x)
    (w : Fin 2 → ℕ → ℚ) (nz0 : ∃ i, w i 0 ≠ 0)
    (sync : ∀ i j l, w i l = w i (l+1) → w j l = w j (l+1))
    (ties : ∀ i, ∑ l ∈ range (k+1), w i l • (x i (l+1) - x i l) = 0) : False := by
  classical
  let S := (range k).filter (fun j => w 0 j ≠ w 0 (j+1))
  have ne : S.Nonempty := by
    by_contra ns
    obtain ⟨i,ni⟩ := nz0
    have chain (j : ℕ) (l : j ≤ k) : w i j = w i 0 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have same : w 0 j = w 0 (j+1) := by
          by_contra e
          exact ns ⟨j,mem_filter.mpr ⟨mem_range.mpr l,e⟩⟩
        exact (sync 0 i j same).symm.trans (ih (by omega))
    have e := ties i
    rw [CakePay.parts _ _ (h0 i) k,h1 i,chain k le_rfl] at e
    have z : (∑ j ∈ range k, (w i (j+1)-w i j) • x i (j+1)) = 0 := by
      apply sum_eq_zero
      intro j m
      have l := mem_range.mp m
      rw [chain (j+1) (by omega),chain j (by omega),sub_self,zero_smul]
    rw [z,sub_zero] at e
    exact (smul_ne_zero ni (by norm_num : (4:ℝ) ≠ 0)) e
  obtain ⟨j,m,i,fresh⟩ := free S (filter_subset _ _) ne
  have m0 := (mem_filter.mp m).1
  have nz : w i (j+1)-w i j ≠ 0 :=
    sub_ne_zero.mpr (fun e => (mem_filter.mp m).2 (sync i 0 j e.symm))
  let L := Submodule.span ℚ (insert 1 ((fun l => x i (l+1)) '' (↑(S.erase j) : Set ℕ)))
  have tail : (∑ l ∈ (range k).erase j, (w i (l+1) - w i l) • x i (l+1)) ∈ L := by
    apply L.sum_mem
    intro l ml
    obtain ⟨lj,hl⟩ := mem_erase.mp ml
    by_cases z : w 0 l = w 0 (l+1)
    · rw [sync 0 i l z,sub_self,zero_smul]
      exact L.zero_mem
    apply L.smul_mem
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _
      (mem_erase.mpr ⟨lj,mem_filter.mpr ⟨hl,z⟩⟩)))
  have u := ties i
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

def pay (k : ℕ) (o : ℕ → Fin n) (x : ℕ → ℝ) (a : Fin n) :=
  ∑ l ∈ (range (k+1)).filter (fun l => o l = a), (x (l+1)-x l)
def others (c : Fin n → Fin 2) (a : Fin n) (i : Fin 2) :=
  univ.filter (fun b => b ≠ a ∧ c b = i)
def wt (c : Fin n → Fin 2) (a : Fin n) (i : Fin 2) (b : Fin n) : ℚ :=
  if b = a then -((others c a i).card:ℚ) else if c b = i then 1 else 0

lemma balance (o : ℕ → Fin n) (x : ℕ → ℝ) (c : Fin n → Fin 2) (a : Fin n)
    (i : Fin 2) (eq : ∀ b, c b = i → pay k o x b = pay k o x a) :
    ∑ l ∈ range (k+1), wt c a i (o l) • (x (l+1)-x l) = 0 := by
  have e : ∑ b ∈ others c a i, pay k o x b = ((others c a i).card:ℚ) • pay k o x a := by
    rw [sum_congr (s₁:=others c a i) (f:=pay k o x) rfl (g:=fun _ => pay k o x a)
        (fun b m => eq b (mem_filter.mp m).2.2)]
    rw [sum_const, Nat.cast_smul_eq_nsmul]
  rw [← sub_eq_zero] at e
  simp only [pay,sum_filter] at e
  rw [sum_comm,Finset.smul_sum,←sum_sub_distrib] at e
  refine Eq.trans (sum_congr rfl (fun l _ => ?_)) e
  by_cases h : o l = a
  · simp [h,others,wt]
  simp [wt,h,others]

lemma forbid {x : Fin 2 → ℕ → ℝ} (h0 : ∀ i, x i 0 = 0)
    (h1 : ∀ i, x i (k+1) = 4) (free : CakeRuns.Freedom k x)
    (o : ℕ → Fin n) (c : Fin n → Fin 2) (a : Fin n)
    (both : ∀ i, ∃ b, b ≠ a ∧ c b = i)
    (eq : ∀ i b, c b = i → pay k o (x i) b = pay k o (x i) a) : False := by
  have pos (i : Fin 2) : 0 < ((others c a i).card:ℚ) := by
    obtain ⟨b,v⟩ := both i
    exact_mod_cast card_pos.mpr (show (others c a i).Nonempty from
      ⟨b,mem_filter.mpr ⟨mem_univ _,v⟩⟩)
  refine incompatible h0 h1 free (fun i j => wt c a i (o j)) ?_ ?_
    (fun i => balance o (x i) c a i (eq i))
  · refine ⟨c (o 0),?_⟩
    by_cases h : o 0 = a
    · simp [wt,h,(pos _).ne']
    simp [wt,h]
  intro i j l
  dsimp only [wt]
  have neg := neg_neg_of_pos (pos i)
  by_cases u : o l = a <;> by_cases v : o (l+1) = a
  · simp [u,v]
  · simp only [if_pos u,if_neg v]
    split <;> intro h <;> linarith
  · simp only [if_neg u,if_pos v]
    split <;> intro h <;> linarith
  simp only [if_neg u,if_neg v]
  by_cases e : c (o l) = c (o (l+1))
  · simp [e]
  have q : c (o l) = i ∨ c (o (l+1)) = i := by omega
  rcases q with h|h
  · simp [h,show c (o (l+1)) ≠ i by omega]
  simp [h,show c (o l) ≠ i by omega]

lemma lifted {s : ℕ → Pt} (g : Live n D ε M P)
    (z : s 0 = (0,0)) (endp : s (k+1) = (4,4))
    (ms : ∀ j ≤ k+1, s j ∈ P) (str : ∀ j ≤ k, (s j).1 < (s (j+1)).1)
    : CakeRuns.Freedom k (fun i j => coord i (s j)) := by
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
  exact fr

def Safe (μ : Fin 2 → Measure ℝ) (K : ℕ) : RwCakeProtocol 2 → Prop :=
    RwCakeProtocol.rec (motive := fun _ : RwCakeProtocol 2 => Prop)
      (fun _ t _ =>
        let S := insert (0:ℝ) (insert 1 ((Finset.range (K+1)).image t))
        ∀ (n k : ℕ) (s : ℕ → ℝ) (o : ℕ → Fin n) (c : Fin n → Fin 2),
          s 0 = 0 → s (k+1) = 1 → (∀ j ≤ k+1, s j ∈ S) →
          (∀ j ≤ k, s j < s (j+1)) →
          let V (i : Fin 2) (j : ℕ) := 4 * (μ i).real (Set.Icc 0 (s j))
          let payoff (i : Fin 2) (v : Fin n) :=
            ∑ j ∈ (Finset.range (k+1)).filter (fun j => o j = v), (V i (j+1)-V i j)
          (∀ u v, payoff (c u) v ≤ payoff (c u) u) →
          ∀ u a, c u ≠ c a → (∃ v, v ≠ a ∧ c v = c a) →
            payoff (c u) a < payoff (c u) u)
      (fun i x y _ next => next ((μ i).real (Set.Icc x y)))
      (fun i x r _ next =>
        (∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = r ∧ next (some y)) ∨
        ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ r) ∧ next none))
lemma leaf {K : ℕ} (g : Room n D ε (K+1) P)
    (l : ℕ) (t : ℕ → ℝ) (owner : Fin l → Fin 2) :
    ∃ μ, is_cake_profile μ ∧ Regular μ ∧ Matches P μ ∧ Safe μ K (.leaf l t owner) := by
  obtain ⟨Q,G,subq,lst⟩ := atList K t g
  obtain ⟨μ,prof,R,mat⟩ := realize G
  refine ⟨μ,prof,R,sub subq mat,?_⟩
  let S := insert (0:ℝ) (insert 1 ((Finset.range (K+1)).image t))
  intro n k s o c z e memS str V payoff fair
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

  intro u a ua twin
  by_contra! hup
  have eq : payoff (c u) a = payoff (c u) u := le_antisymm (fair u a) hup
  have both (i : Fin 2) : ∃ b, b ≠ a ∧ c b = i := by
    obtain ⟨v,ne,eqv⟩ := twin
    by_cases h : i = c a
    · exact ⟨v,ne,eqv.trans h.symm⟩
    exact ⟨u,fun h => ua (congrArg c h),by omega⟩
  have fr := lifted G start finish (fun j h => (get j h).1) (by
    intro j h
    rw [(get j (by omega)).2,(get (j+1) (by omega)).2]
    linarith [str j h])
  apply forbid (by simp [coord,start]) (by simp [coord,finish]) fr o c a both
  have e (i : Fin 2) (b : Fin n) (hb : c b = i) : payoff i b = payoff i a := by
    refine le_antisymm ?_ (by simpa only [hb] using fair b a)
    by_cases h : c a = i
    · simpa only [h] using fair a b
    have hi : c u = i := by omega
    rw [←hi,eq]
    exact fair u b
  intro i b hb
  fin_cases i
  · exact e 0 b hb
  exact e 1 b hb

lemma force (p : RwCakeProtocol 2) {T K : ℕ} {D : ℝ} {P : Graph}
    (budget : rw_cake_queries_le T p) (g : Room n D ε (K+1+2*T) P) :
    ∃ μ, is_cake_profile μ ∧ Regular μ ∧ Matches P μ ∧ Safe μ K p := by
  induction p generalizing P T with
  | leaf k t o =>
    have weak {l m : ℕ} (le : m ≤ l) (g' : Room n D ε l P) : Room n D ε m P := by
      induction le with
      | refl => exact g'
      | step _ ih => exact ih (reduce g')
    exact CakeNoTie.leaf (weak (by omega) g) k t o
  | eval i x y next ih =>
    cases T with
    | zero => exact False.elim budget
    | succ T =>
      rw [show K+1+2*(T+1)=K+1+2*T+1+1 by omega] at g
      obtain ⟨Q,r,s,a,ma,rfl⟩ := atReal g x
      obtain ⟨S,u,v,b,mb,rfl⟩ := atReal r y
      obtain ⟨μ,h,R,M,B⟩ := ih (max 0 (amt i b-amt i a)) (budget _) u
      refine ⟨μ,h,R,sub (s.trans v) M,?_⟩
      change Safe μ K (next ((μ i).real (Set.Icc (pos a) (pos b))))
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


end
end CakeNoTie

theorem cake_repeated_type_strict_query_bound (K T : ℕ)
    (p : RwCakeProtocol 2) (budget : rw_cake_queries_le T p) :
    ∃ μ : Fin 2 → MeasureTheory.Measure ℝ, is_cake_profile μ ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      (μ 0).real (Set.Icc x y) = y-x ∧
      100*(y-x) ≤ 101*(μ 1).real (Set.Icc x y) ∧
      100*(μ 1).real (Set.Icc x y) ≤ 101*(y-x)) ∧
    (1:ℝ)/4 < (μ 1).real (Set.Icc 0 (1/4)) ∧
    RwCakeProtocol.rec (motive := fun _ : RwCakeProtocol 2 => Prop)
      (fun _ t _ =>
        let S := insert (0:ℝ) (insert 1 ((Finset.range (K+1)).image t))
        ∀ (n k : ℕ) (s : ℕ → ℝ) (o : ℕ → Fin n) (c : Fin n → Fin 2),
          s 0 = 0 → s (k+1) = 1 → (∀ j ≤ k+1, s j ∈ S) →
          (∀ j ≤ k, s j < s (j+1)) →
          let V (i : Fin 2) (j : ℕ) := 4 * (μ i).real (Set.Icc 0 (s j))
          let payoff (i : Fin 2) (v : Fin n) :=
            ∑ j ∈ (Finset.range (k+1)).filter (fun j => o j = v), (V i (j+1)-V i j)
          (∀ u v, payoff (c u) v ≤ payoff (c u) u) →
          ∀ u a, c u ≠ c a → (∃ v, v ≠ a ∧ c v = c a) →
            payoff (c u) a < payoff (c u) u)
      (fun i x y _ next => next ((μ i).real (Set.Icc x y)))
      (fun i x r _ next =>
        (∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = r ∧ next (some y)) ∨
        ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ r) ∧ next none)) p := by
  obtain ⟨D,ε,g⟩ := CakeSignal.first (n:=2) (by decide) (K+1+2*T+1)
  obtain ⟨Q,G,_,a,ma,ap⟩ := CakeSignal.atReal g (1/4)
  obtain ⟨μ,h,s,m,f⟩ := CakeNoTie.force p (K:=K) budget G
  refine ⟨μ,h,s,?_,f⟩
  have v := CakeSignal.prefixVal G ma m (by rw [ap]; norm_num) (by rw [ap]; norm_num) 1
  rw [ap] at v
  change _ = a.2 at v
  obtain ⟨b,z,z0,_,w⟩ := G.frame
  have lo := (w _ G.start).1
  obtain ⟨hi,d⟩ := w _ ma
  have ax : a.1 = 1 := by unfold pos at ap; linarith
  rw [z0] at lo
  rw [ax] at hi
  norm_num [CakeBands.window] at lo hi
  have q : z a = 1 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with l|l
    · have le : (z a:ℝ) ≤ 0 := by exact_mod_cast (show z a ≤ 0 by omega)
      linarith [lo.1,hi.2,G.pos]
    have le : (2:ℝ) ≤ z a := by exact_mod_cast (show 2 ≤ z a by omega)
    linarith [lo.2,hi.1,G.pos]
  rw [q,ax] at d
  norm_num [CakeBands.bit] at d
  linarith [(abs_lt.mp d).1,G.lt]
