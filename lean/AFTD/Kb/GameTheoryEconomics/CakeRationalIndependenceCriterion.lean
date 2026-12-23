import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFiniteAvoidanceCriterion
import AFTD.Kb.GameTheoryEconomics.CakeCountableOrderAutomorphismCriterion
import AFTD.Kb.GameTheoryEconomics.CakeCountableFieldReduction
import AFTD.Kb.GameTheoryEconomics.HasBoundedEnvyFreeIntervalProtocol
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion

/-!
# cake_rational_independence_criterion

Topic: fair_division   Node: 2164ecf6abcd

Provenance: original. Related work: OP-4191. Replaces finite forbidden sets with rational linear spans in the order automorphism reduction. Applies simultaneously at arbitrary finite sets of cuts.

Fix a positive integer n. A deterministic bounded-query protocol on real nonatomic probability cakes giving a complete envy-free division into at most two intervals per agent for all legal replies exists if and only if the following holds. Consider any countable linearly ordered field K and any n order automorphisms E_i of K fixing zero and one, with E_0 the identity. Suppose each nonempty finite set P of interior points has a point y and an agent c such that for every i other than c, E_i(y) is outside the rational linear span of one and the values E_i(z) for z in P other than y. Then there exist a natural number m, a sequence t from the naturals to K weakly increasing from t(0)=0 to t(m)=1, and owners o from Fin m to Fin n with at most two indices per owner. For all i,j the sum of E_i(t(l+1)) minus E_i(t(l)) over indices l owned by j is at most the corresponding sum over indices owned by i.
-/

namespace CakeRational
open CakeStrict CakeAvoid Filter
noncomputable section

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma coeff_pow (i j : ℕ) : coord (i+1 : ℕ) ((tiny K)^(j+1)) = if j=i then 1 else 0 := by
  change ((HahnSeries.single (1:ℤ) (1:K))^(j+1)).coeff ((i+1:ℕ):ℤ) = _
  rw [HahnSeries.single_pow, HahnSeries.coeff_single]
  simp [eq_comm]

lemma independent (d : L K) (hd : d ≠ 0) :
    LinearIndependent ℚ (fun j : ℕ => d * (tiny K)^(j+1)) := by
  rw [linearIndependent_iff']
  intro s g e i hi
  have w : (∑ j ∈ s, g j • (tiny K)^(j+1)) = 0 := by
    apply mul_left_cancel₀ hd
    rw [mul_zero, Finset.mul_sum]
    simpa only [mul_smul_comm] using e
  have h := congrArg (coord ↑(i+1)) w
  rw [map_sum,map_zero] at h
  simp only [map_rat_smul, coeff_pow, smul_ite, smul_zero] at h
  rw [Finset.sum_ite_eq' _ i,if_pos hi] at h
  simpa [Rat.smul_def] using h

lemma choose_outside (B : Finset (L K)) (a b : L K) (hab : a < b) :
    ∃ y ∈ Set.Ioo a b, y ∉ Submodule.span ℚ (↑B : Set (L K)) := by
  classical
  by_contra! bad
  obtain ⟨c,l,r⟩ := exists_between hab
  let d := b - c
  have dp : 0 < d := sub_pos.mpr r
  have small (k : ℕ) : c+d*(tiny K)^(k+1) ∈ Set.Ioo a b := by
    have p := mul_pos dp (pow_pos (eps_pos (K:=K)) (k+1))
    have q := mul_lt_of_lt_one_right dp
      (pow_lt_one₀ (eps_pos (K:=K)).le eps_lt (Nat.succ_ne_zero k))
    exact ⟨l.trans (lt_add_of_pos_right _ p),by dsimp [d] at *; linarith⟩
  apply not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ)
  apply LinearIndependent.finite_of_le_span_finite _ (independent d dp.ne') (↑B : Set (L K))
  rintro _ ⟨k,rfl⟩
  have h := (Submodule.span ℚ (↑B : Set (L K))).sub_mem (bad _ (small k)) (bad c ⟨l,r⟩)
  rwa [add_sub_cancel_left] at h

variable [Countable K]
lemma perturb (S : Finset (L K)) (w : L K)
    (hw : w ∉ S) (lo : 0 < w) (hi : w < 1) :
    ∃ H : L K ≃o L K, H w ∉ Submodule.span ℚ (insert 1 (↑S : Set (L K))) ∧ (∀ t ∈ S, H t = t) ∧
      H 0 = 0 ∧ H 1 = 1 ∧ ∀ t, st (H t) = st t := by
  classical
  obtain ⟨d,pos,l,r,q⟩ := flexible w lo hi
  obtain ⟨a,b,ea,aw,wb,be,out⟩ := isolate S w (w-d) (w+d)
    (sub_lt_self w pos) (lt_add_of_pos_right w pos) hw
  obtain ⟨y,hy,e⟩ := choose_outside (insert 1 S) _ _ (aw.trans wb)
  rw [Finset.coe_insert] at e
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
def Fresh (E : Family K n) (x : ℕ → K) (j : ℕ) : Prop :=
  0 < x j → x j < 1 → (∀ k < j, x k ≠ x j) →
  ∃ c : Fin n, ∀ i ≠ c, E i (x j) ∉ Submodule.span ℚ (insert 1 (↑(earlier (E i) x j) : Set _))

lemma adjust (P E : Family (L K) n)
    (e : Good E) (p : Keeps P E) (x : ℕ → L K) (j : ℕ) (c : Fin n) (u : L K) :
    ∃ D : Family (L K) n, Good D ∧ Keeps P D ∧ D c u = E c u ∧
      (∀ i, ∀ k < j, D i (x k) = E i (x k)) ∧
      (0 < u → u < 1 → (∀ k < j, x k ≠ u) →
        ∀ i ≠ c, D i u ∉ Submodule.span ℚ (insert 1 (↑(earlier (E i) x j) : Set _))) := by
  classical
  by_cases ok : 0 < u ∧ u < 1 ∧ ∀ k < j, x k ≠ u
  · let S (i : Fin n) := earlier (E i) x j
    have pick (i : Fin n) : ∃ D : L K ≃o L K, D 0 = 0 ∧ D 1 = 1 ∧
        (∀ t, st (D t) = st (P i t)) ∧
        (i = c → D u = E i u) ∧ (∀ k < j, D (x k) = E i (x k)) ∧
        (i ≠ c → D u ∉ Submodule.span ℚ (insert 1 (↑(S i) : Set _))) := by
      by_cases h : i=c
      · exact ⟨E i,(e i).1,(e i).2,p i,fun _ => rfl,fun _ _ => rfl,fun ne => (ne h).elim⟩
      have fresh : E i u ∉ S i := by
        intro w
        obtain ⟨k,hk,he⟩ := mem_earlier.mp w
        exact ok.2.2 _ hk ((E i).injective he)
      obtain ⟨H,a,b,z,t,m⟩ := perturb (S i) (E i u) fresh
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

variable {P : Family (L K) n}
def Advance (j : ℕ) (r : Option (Fin n) × L K) (s t : Stage P) : Prop :=
  (∀ k < j, t.x k = s.x k) ∧
  (∀ i, ∀ k < j, t.E i (s.x k) = s.E i (s.x k)) ∧ Fresh t.E t.x j ∧
  match r.1 with
  | none => t.x j = r.2
  | some c => t.E c (t.x j) = r.2

lemma advance (c₀ : Fin n) (j : ℕ) (r : Option (Fin n) × L K)
    (s : Stage P) : ∃ t, Advance j r s t := by
  classical
  let c := r.1.getD c₀
  let u := match r.1 with
    | none => r.2
    | some i => (s.E i).symm r.2
  obtain ⟨D,g,h,a,b,e⟩ := adjust P s.E s.e s.p s.x j c u
  let t : Stage P := ⟨D,Function.update s.x j u,g,h⟩
  have prev (k) (hk : k < j) : t.x k = s.x k := Function.update_of_ne hk.ne _ _
  have cur : t.x j = u := Function.update_self _ _ _
  refine ⟨t,prev,b,?_,?_⟩
  · unfold Fresh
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

lemma construct (c₀ : Fin n) (P : Family (L K) n) (g : Good P) :
    ∃ (E : Family (L K) n) (x : ℕ → L K), Good E ∧ Keeps P E ∧
      Function.Surjective x ∧ ∀ j, Fresh E x j := by
  classical
  obtain ⟨r,hr⟩ := exists_surjective_nat (Option (Fin n) × L K)
  let a : Stage P := ⟨P,fun _ => 0,g,fun _ _ => rfl⟩
  let s : ℕ → Stage P := Nat.rec a (fun j t => (advance c₀ j (r j) t).choose)
  have link (j) : Advance j (r j) (s j) (s (j+1)) := (advance c₀ j (r j) (s j)).choose_spec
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

omit [Countable K] in
lemma normalize (E : Family K n) (c : Fin n) (g : Good E)
    (x : ℕ → K) (s : Function.Surjective x) (a : ∀ j, Fresh E x j)
    (h : ∀ D : Family K n, D c = OrderIso.refl K → Good D →
      (∃ z : ℕ → K, Function.Surjective z ∧ ∀ j, Fresh D z j) →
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
  have b (j) : Fresh D z j := by
    intro l r' fresh
    have l' : 0 < x j := (E c).lt_iff_lt.mp ((g c).1.trans_lt l)
    have r'' : x j < 1 := (E c).lt_iff_lt.mp (r'.trans_eq (g c).2.symm)
    obtain ⟨i,hi⟩ := a j l' r'' (fun k hk e => fresh k hk (congrArg (E c) e))
    exact ⟨i,fun t ht => by simpa only [earlier,d] using hi t ht⟩
  obtain ⟨m,t,o,l,r',inc,cnt,ef⟩ := h D r f ⟨z,(E c).surjective.comp s,b⟩
  exact ⟨m,fun j => (E c).symm (t j),o,by simp only [l,u],by simp only [r',v],
    fun j hj => (E c).symm.monotone (inc j hj),cnt,ef⟩

lemma last_mark {E : Family K n} {x : ℕ → K} (h : Function.Surjective x)
    (f : ∀ j, Fresh E x j) :
    ∀ P : Finset K, P.Nonempty → (∀ z ∈ P, 0 < z ∧ z < 1) →
        ∃ y ∈ P, ∃ c : Fin n, ∀ i ≠ c, E i y ∉
          Submodule.span ℚ (insert 1 (E i '' (↑(P.erase y) : Set K))) := by
  classical
  intro P ne hp
  let rk (z : K) := Nat.find (h z)
  have hit (z) : x (rk z) = z := Nat.find_spec (h z)
  obtain ⟨y,hy,mx⟩ := P.exists_max_image rk ne
  obtain ⟨c,hc⟩ := f (rk y) (by rw [hit]; exact (hp y hy).1)
    (by rw [hit]; exact (hp y hy).2) (by
      intro j hj
      rw [hit]
      exact Nat.find_min (h y) hj)
  refine ⟨y,hy,c,?_⟩
  intro i hi a
  apply hc i hi
  rw [hit]
  refine Submodule.span_mono (Set.insert_subset_insert ?_) a
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨zy,pz⟩ := Finset.mem_erase.mp hz
  have lt : rk z < rk y := lt_of_le_of_ne (mx _ pz) (fun e => zy (by rw [← hit z,e,hit y]))
  exact mem_earlier.mpr ⟨rk z,lt,by rw [hit]⟩

end
end CakeRational

theorem cake_rational_independence_criterion {n : ℕ} (hn : 0 < n) :
    has_bounded_envy_free_interval_protocol n 2 ↔
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K],
      ∀ E : Fin n → K ≃o K, E ⟨0,hn⟩ = OrderIso.refl K →
      (∀ i, E i 0 = 0 ∧ E i 1 = 1) →
      (∀ P : Finset K, P.Nonempty → (∀ z ∈ P, 0 < z ∧ z < 1) →
        ∃ y ∈ P, ∃ c : Fin n, ∀ i ≠ c, E i y ∉
          Submodule.span ℚ (insert 1 (E i '' (↑(P.erase y) : Set K)))) →
      ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin n), t 0 = 0 ∧ t m = 1 ∧
        (∀ l < m, t l ≤ t (l+1)) ∧
        (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
        ∀ i j, (∑ l : Fin m, if o l = j then E i (t (l.val+1)) - E i (t l.val) else 0) ≤
          ∑ l : Fin m, if o l = i then E i (t (l.val+1)) - E i (t l.val) else 0 := by
  classical
  constructor
  · intro h K _ _ _ _ E e f _
    exact (cake_countable_order_automorphism_criterion hn).mp h K E e f
  intro h
  apply cake_countable_field_reduction hn
  intro K _ _ _ _ F g m
  choose P a b p using fun i => CakeStrict.lift_map (F i)
    ⟨(g i).1,(g i).2.1,(g i).2.2,m i⟩
  obtain ⟨E,x,e,k,s,u⟩ := CakeRational.construct ⟨0,hn⟩ P (fun i => ⟨a i,b i⟩)
  apply CakeAvoid.project_solution F E e (fun i t l r => (k i t).trans (p i t l r))
  apply CakeRational.normalize E ⟨0,hn⟩ e x s u
  rintro D z d ⟨w,o,j⟩
  exact h (CakeStrict.L K) D z d (CakeRational.last_mark o j)
