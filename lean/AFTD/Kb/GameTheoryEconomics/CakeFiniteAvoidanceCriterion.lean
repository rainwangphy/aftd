import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeCountableOrderAutomorphismCriterion
import AFTD.Kb.GameTheoryEconomics.CakeCountableFieldReduction
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.HasBoundedEnvyFreeIntervalProtocol
import AFTD.Kb.Tcs.Order
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_finite_avoidance_criterion

Topic: fair_division   Node: 6423947c288a

Provenance: original. Related work: OP-4191. Strengthens the ordered-field reduction to allow finite lists of exceptional values, for instance those inducing ties in comparisons between intervals.

Fix a positive natural number n. A single bounded deterministic query protocol on real nonatomic probability cakes producing a complete envy-free allocation with at most two intervals per agent for all valid query answers exists if and only if the following holds. For each countable linearly ordered field K there are functions B_i from finite subsets of K to finite subsets of K, one per agent. Consider any n order automorphisms E_i of K fixing 0 and 1, with E_0 the identity. Assume there is a surjection x from the natural numbers onto K such that at the first occurrence j of each element x(j) strictly between 0 and 1, some agent c is exempt and for every i different from c, E_i(x(j)) lies outside B_i applied to the set of E_i(x(k)) for k<j. Then there exist a natural m, a sequence t from the naturals into K with t(0)=0 and t(m)=1 and t(l) ≤ t(l+1) for l<m, and a map of the m intervals to the n agents with at most two indices per owner. For each i,j the sum of E_i(t(l+1)) minus E_i(t(l)) over intervals l owned by j must not exceed the corresponding sum for those owned by i.
-/

namespace CakeAvoid
noncomputable section
open CakeStrict Filter
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K]

lemma shift {a b x y : K} (p : a < x ∧ x < b) (q : a < y ∧ y < b) :
    ∃ H : K ≃o K, H x = y ∧ ∀ t, ¬ (a < t ∧ t < b) → H t = t := by
  classical
  let P := Set.Ioo a b
  haveI : Nonempty P := ⟨⟨x,p⟩⟩
  let e : P ≃o K := Classical.choice (Order.iso_of_countable_dense P K)
  let d := e ⟨y,q⟩ - e ⟨x,p⟩
  let T (s : P) : P := e.symm (e s + d)
  let F (t : K) := if h : t ∈ P then (T ⟨t,h⟩).val else t
  have inside (t) (h : t ∈ P) : F t = (T ⟨t,h⟩).val := dif_pos h
  have out (t) (h : t ∉ P) : F t = t := dif_neg h
  have strict : StrictMono F := by
    intro u v h
    by_cases r : u ∈ P
    · rw [inside _ r]
      by_cases s : v ∈ P
      · rw [inside _ s]
        exact e.symm.strictMono (add_lt_add_left (e.strictMono
          (show (⟨u,r⟩ : P) < ⟨v,s⟩ from h)) d)
      rw [out _ s]
      exact (T ⟨u,r⟩).property.2.trans_le (le_of_not_gt fun i => s ⟨r.1.trans h,i⟩)
    rw [out _ r]
    by_cases s : v ∈ P
    · rw [inside _ s]
      exact lt_of_le_of_lt (le_of_not_gt fun i => r ⟨i,h.trans s.2⟩) (T ⟨v,s⟩).property.1
    rwa [out _ s]
  have surj : Function.Surjective F := by
    intro t
    by_cases s : t ∈ P
    · let u := e.symm (e ⟨t,s⟩ - d)
      refine ⟨u.val,?_⟩
      rw [inside _ u.property]
      simp [T,u]
    exact ⟨t,out _ s⟩
  refine ⟨{toEquiv := Equiv.ofBijective F ⟨strict.injective,surj⟩, map_rel_iff' := strict.le_iff_le},?_,out⟩
  change F x = y
  rw [inside _ p]
  simp [T,d]

lemma isolate {D : Type} [LinearOrder D] [DenselyOrdered D] (S : Finset D) (w a b : D)
    (ha : a < w) (hb : w < b) (hw : w ∉ S) :
    ∃ u v, a ≤ u ∧ u < w ∧ w < v ∧ v ≤ b ∧ ∀ y ∈ S, ¬ (u < y ∧ y < v) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨a,b,le_rfl,ha,hb,le_rfl,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨u,v,au,uw,wv,vb,e⟩ := ih (fun h => hw (Finset.mem_insert_of_mem h))
    rcases lt_or_gt_of_ne (show i ≠ w by rintro rfl; simp at hw) with h|h
    · refine ⟨max u i,v,au.trans (le_max_left _ _),max_lt uw h,wv,vb,?_⟩
      intro y hy p
      rcases Finset.mem_insert.mp hy with rfl|z
      · exact (le_max_right _ _).not_gt p.1
      exact e y z ⟨lt_of_le_of_lt (le_max_left _ _) p.1,p.2⟩
    refine ⟨u,min v i,au,uw,lt_min wv h,(min_le_left _ _).trans vb,?_⟩
    intro y hy p
    rcases Finset.mem_insert.mp hy with rfl|z
    · exact (min_le_right _ _).not_gt p.2
    exact e y z ⟨p.1,lt_of_lt_of_le p.2 (min_le_left _ _)⟩

lemma alter (S B : Finset (L K)) (w : L K)
    (hw : w ∉ S) (lo : 0 < w) (hi : w < 1) :
    ∃ H : L K ≃o L K, H w ∉ B ∧ (∀ t ∈ S, H t = t) ∧
      H 0 = 0 ∧ H 1 = 1 ∧ ∀ t, st (H t) = st t := by
  classical
  obtain ⟨d,pos,l,r,q⟩ := flexible w lo hi
  obtain ⟨a,b,ea,aw,wb,be,out⟩ := isolate S w (w-d) (w+d)
    (sub_lt_self w pos) (lt_add_of_pos_right w pos) hw
  obtain ⟨y,hy,e⟩ := (Set.Ioo_infinite (aw.trans wb)).exists_notMem_finset B
  obtain ⟨H,p,f⟩ := shift (x:=w) (y:=y) ⟨aw,wb⟩ hy
  have a0 := l.trans_le ea
  have b1 := be.trans_lt r
  have fa : H a = a := f a (by simp)
  have fb : H b = b := f b (by simp)
  have same (x) (hx : a < x ∧ x < b) : st x = st w := by
    have u := smono l.le (ea.trans hx.1.le) (hx.2.le.trans b1.le)
    have v := smono (a0.le.trans hx.1.le) (hx.2.le.trans be) r.le
    rw [map_sub,q,sub_zero] at u
    rw [map_add,q,add_zero] at v
    exact le_antisymm v u
  refine ⟨H,by rwa [p],fun t ht => f t (out t ht),f _ (fun h => a0.asymm h.1),
    f _ (fun h => b1.asymm h.2),?_⟩
  intro t
  by_cases h : a < t ∧ t < b
  · exact (same (H t) ⟨fa.symm.trans_lt (H.strictMono h.1),
      (H.strictMono h.2).trans_eq fb⟩).trans (same _ h).symm
  rw [f _ h]

variable {n : ℕ}
abbrev Family (K : Type) [LinearOrder K] (n : ℕ) := Fin n → K ≃o K
abbrev Ban (K : Type) (n : ℕ) := Fin n → Finset K → Finset K

def earlier (f : K ≃o K) (x : ℕ → K) (j : ℕ) :=
  (Finset.range j).image (fun k => f (x k))

lemma mem_earlier {t : K} {f : K ≃o K} {x : ℕ → K} {j : ℕ} :
    t ∈ earlier f x j ↔ ∃ k, k < j ∧ f (x k) = t := by
  simp [earlier]

lemma eq_earlier {f g : K ≃o K} {x y : ℕ → K} {j : ℕ}
    (h : ∀ k < j, f (x k) = g (y k)) : earlier f x j = earlier g y j := by
  apply Finset.image_congr
  exact fun _ a => h _ (Finset.mem_range.mp a)

def Free (B : Ban K n) (E : Family K n) (x : ℕ → K) (j : ℕ) : Prop :=
  0 < x j → x j < 1 → (∀ k < j, x k ≠ x j) →
  ∃ c : Fin n, ∀ i ≠ c, E i (x j) ∉ B i (earlier (E i) x j)

def Good (E : Family K n) := ∀ i, E i 0 = 0 ∧ E i 1 = 1
def Keeps (P E : Family (L K) n) := ∀ i x, st (E i x) = st (P i x)

lemma avoid (P E : Family (L K) n) (B : Ban (L K) n)
    (e : Good E) (p : Keeps P E) (x : ℕ → L K) (j : ℕ) (c : Fin n) (u : L K) :
    ∃ D : Family (L K) n, Good D ∧ Keeps P D ∧ D c u = E c u ∧
      (∀ i, ∀ k < j, D i (x k) = E i (x k)) ∧
      (0 < u → u < 1 → (∀ k < j, x k ≠ u) →
        ∀ i ≠ c, D i u ∉ B i (earlier (E i) x j)) := by
  classical
  by_cases ok : 0 < u ∧ u < 1 ∧ ∀ k < j, x k ≠ u
  · let S (i : Fin n) := earlier (E i) x j
    have pick (i : Fin n) : ∃ D : L K ≃o L K, D 0 = 0 ∧ D 1 = 1 ∧
        (∀ t, st (D t) = st (P i t)) ∧
        (i = c → D u = E i u) ∧ (∀ k < j, D (x k) = E i (x k)) ∧
        (i ≠ c → D u ∉ B i (S i)) := by
      by_cases h : i=c
      · exact ⟨E i,(e i).1,(e i).2,p i,fun _ => rfl,fun _ _ => rfl,fun ne => (ne h).elim⟩
      have fresh : E i u ∉ S i := by
        intro w
        obtain ⟨k,hk,he⟩ := mem_earlier.mp w
        exact ok.2.2 _ hk ((E i).injective he)
      obtain ⟨H,a,b,z,t,m⟩ := alter (S i) (B i (S i)) (E i u) fresh
        ((e i).1.symm.trans_lt ((E i).strictMono ok.1))
        (((E i).strictMono ok.2.1).trans_eq (e i).2)
      exact ⟨(E i).trans H,by simpa only [OrderIso.trans_apply,(e i).1] using z,
        by simpa only [OrderIso.trans_apply,(e i).2] using t,
        fun r => (m _).trans (p i r),fun v => (h v).elim,
        fun k hk => b _ (mem_earlier.mpr ⟨k,hk,rfl⟩),fun _ => a⟩
    choose D h using pick
    exact ⟨D,fun i => ⟨(h i).1,(h i).2.1⟩,fun i => (h i).2.2.1,(h c).2.2.2.1 rfl,
      fun i => (h i).2.2.2.2.1,fun _ _ _ i => (h i).2.2.2.2.2⟩
  exact ⟨E,e,p,rfl,fun _ _ _ => rfl,fun a b d => (ok ⟨a,b,d⟩).elim⟩

structure Stage (P : Family (L K) n) where
  E : Family (L K) n
  x : ℕ → L K
  e : Good E
  p : Keeps P E

variable {P : Family (L K) n}
def Step (B : Ban (L K) n) (j : ℕ) (r : Option (Fin n) × L K) (s t : Stage P) : Prop :=
  (∀ k < j, t.x k = s.x k) ∧
  (∀ i, ∀ k < j, t.E i (s.x k) = s.E i (s.x k)) ∧ Free B t.E t.x j ∧
  match r.1 with
  | none => t.x j = r.2
  | some c => t.E c (t.x j) = r.2

lemma step (c₀ : Fin n) (B : Ban (L K) n) (j : ℕ) (r : Option (Fin n) × L K)
    (s : Stage P) : ∃ t, Step B j r s t := by
  classical
  let c := r.1.getD c₀
  let u := match r.1 with
    | none => r.2
    | some i => (s.E i).symm r.2
  obtain ⟨D,g,h,a,b,e⟩ := avoid P s.E B s.e s.p s.x j c u
  let t : Stage P := ⟨D,Function.update s.x j u,g,h⟩
  have prev (k) (hk : k < j) : t.x k = s.x k := Function.update_of_ne hk.ne _ _
  have cur : t.x j = u := Function.update_self _ _ _
  refine ⟨t,prev,b,?_,?_⟩
  · unfold Free
    rw [cur]
    intro l w f
    refine ⟨c,fun i hi => ?_⟩
    have old : earlier (t.E i) t.x j = earlier (s.E i) s.x j := by
      apply eq_earlier
      intro k hk
      rw [prev k hk]
      exact b i k hk
    rw [old]
    exact e l w (fun k hk => by rw [← prev k hk]; exact f k hk) i hi
  split
  · rename_i hr
    rw [cur]
    simp [u,hr]
  rename_i i hr
  have ci : i=c := by simp [c,hr]
  rw [cur,ci]
  exact a.trans (by simp [c,u,hr])

lemma generic (c₀ : Fin n) (P : Family (L K) n) (g : Good P) (B : Ban (L K) n) :
    ∃ (E : Family (L K) n) (x : ℕ → L K), Good E ∧ Keeps P E ∧
      Function.Surjective x ∧ ∀ j, Free B E x j := by
  classical
  obtain ⟨r,hr⟩ := exists_surjective_nat (Option (Fin n) × L K)
  let a : Stage P := ⟨P,fun _ => 0,g,fun _ _ => rfl⟩
  let s : ℕ → Stage P := Nat.rec a (fun j t => (step c₀ B j (r j) t).choose)
  have link (j) : Step B j (r j) (s j) (s (j+1)) := (step c₀ B j (r j) (s j)).choose_spec
  let x (j) := (s (j+1)).x j
  have prev (j d : ℕ) (h : j+1 ≤ d) : (s d).x j = x j := by
    induction d,h using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ((link k).1 _ hk).trans ih
  have fixed (i : Fin n) (j d : ℕ) (h : j+1 ≤ d) :
      (s d).E i (x j) = (s (j+1)).E i (x j) := by
    induction d,h using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have q := (link k).2.1 i j hk
      rw [prev j k hk] at q
      exact q.trans ih
  have onto : Function.Surjective x := by
    intro u
    obtain ⟨j,e⟩ := hr (none,u)
    have q := (link j).2.2.2
    rw [e] at q
    exact ⟨j,q⟩
  have lim (i : Fin n) (u : L K) : ∃ v, ∀ᶠ d in atTop, (s d).E i u = v := by
    obtain ⟨k,rfl⟩ := onto u
    exact ⟨_,(eventually_ge_atTop (k+1)).mono (fun d h => fixed i k d h)⟩
  choose f hf using lim
  have strict (i) : StrictMono (f i) := by
    intro u v h
    obtain ⟨d,p,q⟩ := ((hf i u).and (hf i v)).exists
    rw [← p,← q]
    exact ((s d).E i).strictMono h
  have seen (i j) : f i (x j) = (s (j+1)).E i (x j) := by
    obtain ⟨d,p,q⟩ := ((hf i (x j)).and (eventually_ge_atTop (j+1))).exists
    exact p.symm.trans (fixed i j d q)
  have surj (i) : Function.Surjective (f i) := by
    intro u
    obtain ⟨j,e⟩ := hr (some i,u)
    have q := (link j).2.2.2
    rw [e] at q
    exact ⟨x j,(seen i j).trans q⟩
  let E (i) : L K ≃o L K := {toEquiv := Equiv.ofBijective (f i) ⟨(strict i).injective,surj i⟩, map_rel_iff' := (strict i).le_iff_le}
  refine ⟨E,x,?_,?_,onto,?_⟩
  · intro i
    obtain ⟨d,p,q⟩ := ((hf i 0).and (hf i 1)).exists
    exact ⟨p.symm.trans ((s d).e i).1,q.symm.trans ((s d).e i).2⟩
  · intro i u
    obtain ⟨d,p⟩ := (hf i u).exists
    exact (congrArg st p.symm).trans ((s d).p i u)
  intro j l r' fresh
  have b (k : ℕ) (hk : k < j) : (s (j+1)).x k ≠ (s (j+1)).x j := by
    rw [prev k (j+1) (by omega)]
    exact fresh k hk
  obtain ⟨c,hc⟩ := (link j).2.2.1 l r' b
  refine ⟨c,fun i hi => ?_⟩
  have eq : earlier (E i) x j = earlier ((s (j+1)).E i) (s (j+1)).x j := by
    apply eq_earlier
    intro k hk
    rw [prev k (j+1) (by omega)]
    exact (seen i k).trans (fixed i k (j+1) (by omega)).symm
  rw [eq,show E i (x j) = _ from seen i j]
  exact hc i hi

lemma standardize (B : Ban K n) (E : Family K n) (c : Fin n) (g : Good E)
    (x : ℕ → K) (s : Function.Surjective x) (a : ∀ j, Free B E x j)
    (h : ∀ D : Family K n, D c = OrderIso.refl K → Good D →
      (∃ z : ℕ → K, Function.Surjective z ∧ ∀ j, Free B D z j) →
      CakeBack.Solved (fun i => ⇑(D i))) : CakeBack.Solved (fun i => ⇑(E i)) := by
  let D (i) := (E c).symm.trans (E i)
  let z (j) := E c (x j)
  have d (i j) : D i (z j) = E i (x j) := by simp [D,z]
  have r : D c = OrderIso.refl K := by ext; simp [D]
  have u : (E c).symm 0 = 0 := (E c).symm_apply_eq.mpr (g c).1.symm
  have v : (E c).symm 1 = 1 := (E c).symm_apply_eq.mpr (g c).2.symm
  have f (i) : D i 0 = 0 ∧ D i 1 = 1 := by
    change E i ((E c).symm 0) = 0 ∧ E i ((E c).symm 1) = 1
    rw [u,v]
    exact g i
  have b (j) : Free B D z j := by
    intro l r' fresh
    have l' : 0 < x j := (E c).lt_iff_lt.mp ((g c).1.trans_lt l)
    have r'' : x j < 1 := (E c).lt_iff_lt.mp (r'.trans_eq (g c).2.symm)
    obtain ⟨i,hi⟩ := a j l' r'' (fun k hk e => fresh k hk (congrArg (E c) e))
    exact ⟨i,fun t ht => by simpa only [earlier,d] using hi t ht⟩
  obtain ⟨m,t,o,l,r',inc,cnt,ef⟩ := h D r f ⟨z,(E c).surjective.comp s,b⟩
  exact ⟨m,fun j => (E c).symm (t j),o,by simp only [l,u],by simp only [r',v],
    fun j hj => (E c).symm.monotone (inc j hj),cnt,ef⟩

lemma project_solution (F : Fin n → K → K) (E : Family (L K) n)
    (e : Good E) (p : ∀ i x, 0 ≤ x → x ≤ 1 → st (E i x) = F i (st x))
    (sol : CakeBack.Solved (fun i => ⇑(E i))) : CakeBack.Solved F := by
  have a (i) := (e i).1
  have b (i) := (e i).2
  obtain ⟨m,t,o,z,u,inc,cnt,ef⟩ := sol
  have lo (j) (hj : j ≤ m) : 0 ≤ t j := by
    induction j with
    | zero => exact z.ge
    | succ j ih => exact (ih (by omega)).trans (inc j hj)
  have hi (j) (hj : j ≤ m) : t j ≤ 1 := by
    induction hj using Nat.decreasingInduction with
    | self => exact u.le
    | of_succ j h ih => exact (inc j h).trans ih
  refine ⟨m,fun j => st (t j),o,by simp [z],by simp [u,s1],?_,cnt,?_⟩
  · exact fun l h => smono (lo _ h.le) (inc l h) (hi _ h)
  intro i j
  let pay (q : Fin n) := ∑ l : Fin m,
    if o l = q then E i (t (l.val+1)) - E i (t l.val) else 0
  have clean (j) (h : j ≤ m) : bare (E i (t j)) :=
    finite _ ((a i).symm.trans_le ((E i).monotone (lo j h)))
      (((E i).monotone (hi j h)).trans_eq (b i))
  have valid (q) : bare (pay q) := by
    intro k hk
    unfold pay
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro l _
    split
    · rw [map_sub,clean _ l.isLt k hk,clean _ l.isLt.le k hk,sub_zero]
    rw [map_zero]
  have pay_eq (q) : st (pay q) = ∑ l : Fin m,
      if o l=q then F i (st (t (l.val+1))) - F i (st (t l.val)) else 0 := by
    unfold pay
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    split
    · rw [map_sub,p i _ (lo _ l.isLt) (hi _ l.isLt),
        p i _ (lo _ l.isLt.le) (hi _ l.isLt.le)]
    rw [map_zero]
  rw [← pay_eq j,← pay_eq i]
  exact project (valid j) (valid i) (ef i j)

end
end CakeAvoid

theorem cake_finite_avoidance_criterion {n : ℕ} (hn : 0 < n) :
    has_bounded_envy_free_interval_protocol n 2 ↔
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K],
      ∃ B : Fin n → Finset K → Finset K, ∀ E : Fin n → K ≃o K, E ⟨0,hn⟩ = OrderIso.refl K →
      (∀ i, E i 0 = 0 ∧ E i 1 = 1) →
      (∃ x : ℕ → K, Function.Surjective x ∧
        ∀ j, 0 < x j → x j < 1 → (∀ k < j, x k ≠ x j) →
          ∃ c : Fin n, ∀ i ≠ c, E i (x j) ∉ B i ((Finset.range j).image (fun k => E i (x k)))) →
      ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin n), t 0 = 0 ∧ t m = 1 ∧
        (∀ l < m, t l ≤ t (l+1)) ∧
        (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
        ∀ i j, (∑ l : Fin m, if o l = j then E i (t (l.val+1)) - E i (t l.val) else 0) ≤
          ∑ l : Fin m, if o l = i then E i (t (l.val+1)) - E i (t l.val) else 0 := by
  classical
  constructor
  · intro h K _ _ _ _
    exact ⟨fun _ _ => ∅,fun E e f _ =>
      (cake_countable_order_automorphism_criterion hn).mp h K E e f⟩
  intro h
  apply cake_countable_field_reduction hn
  intro K _ _ _ _ F g m
  choose P a b p using fun i => CakeStrict.lift_map (F i)
    ⟨(g i).1,(g i).2.1,(g i).2.2,m i⟩
  obtain ⟨B,H⟩ := h (CakeStrict.L K)
  obtain ⟨E,x,e,k,s,u⟩ := CakeAvoid.generic ⟨0,hn⟩ P (fun i => ⟨a i,b i⟩) B
  have sol := CakeAvoid.standardize B E ⟨0,hn⟩ e x s u H
  exact CakeAvoid.project_solution F E e
    (fun i t l r => (k i t).trans (p i t l r)) sol
