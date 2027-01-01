import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# efx_failure_critical_rows

Topic: fair_division   Node: 695c80ace783

Provenance: original. Related work: OP-7, IN-3824. Work after the ordered decrease in the column test of efx_additive_failure_tie_test. Compare efx_tight_vacancy_lottery and efx_minimal_support_vacancy_balance for one row at a time. This uses arbitrary prescribed prices and one table simultaneously for all rows, with the order of the agents controlling which other agents pass exactly.

Suppose n agents have nonnegative additive values for m goods with no complete EFX assignment. Prescribe a set S of allowed agent-good positions containing every strictly positive entry, and any nonnegative prices p for all positions. There exists a single nonnegative value table w supported inside S, with no complete EFX assignment, satisfying the following conditions. For an allocation write d(i,j,x) for the value to i of j's seat after removing x minus the value to i of her own seat, counting every j different from i and every member x of j's seat, including zero-value items. Every complete assignment has some d at least one. Take any agent i and any signed real vector b on goods, zero at positions outside S in her row and nonpositive wherever her w entry vanishes. Assume either p(i) dot b is positive, or it is zero and the first nonzero entry of b in goods order is positive. Then there is a complete assignment on which all deletion deficits d in earlier rows are strictly less than one, every later row passes all EFX tests, and the maximum d in row i equals one and is attained. For every deletion attaining this maximum the sum of b over the remaining part of the rival seat strictly exceeds its sum over i's own seat.
-/

set_option maxHeartbeats 700000
namespace EfxCritical
open Finset
variable {n m : ℕ}
abbrev Mat (n m : ℕ) := Fin n → Fin m → ℝ
abbrev Bag (m : ℕ) := Finset (Fin m)
abbrev Test (n m : ℕ) := Fin n × (Fin m ⊕ (Bag m × Bag m))
abbrev Assign (n m : ℕ) := Fin m → Fin n
abbrev cvalue (w : Fin m → ℝ) := additive_valuation w
abbrev diff (w : Fin m → ℝ) (D A : Bag m) := cvalue w D - cvalue w A
abbrev gap (w : Mat n m) (σ : Assign n m) (i j : Fin n) (x : Fin m) :=
  diff (w i) ((bundle_of σ j).erase x) (bundle_of σ i)
def Rule {n m : ℕ} (σ : Assign n m) (i j : Fin n) (x : Fin m) :=
  i ≠ j ∧ x ∈ bundle_of σ j
def Cover (w : Mat n m) :=
  ∀ σ : Assign n m, ∃ i j x, Rule σ i j x ∧ 1 ≤ gap w σ i j x
def Fits (S : Finset (Fin n × Fin m)) (w : Mat n m) :=
  (∀ i x, 0 ≤ w i x) ∧ (∀ i x, (i,x) ∉ S → w i x = 0) ∧ Cover w
noncomputable def lit (w : Mat n m) (t : Test n m) : ℝ :=
  Sum.elim (w t.1) (fun a => diff (w t.1) a.1 a.2) t.2
noncomputable def rhs (t : Test n m) : ℝ := Sum.elim (fun _ => 0) (fun _ => 1) t.2
noncomputable def mask (w : Mat n m) := univ.filter fun t => lit w t = rhs t
def Rigid (w : Mat n m) :=
  ∀ y : Mat n m, (∀ t ∈ mask w, lit y t = 0) → y = 0

noncomputable def code (p w : Fin m → ℝ) : Fin (m+1) → ℝ :=
  Fin.cases (dotProduct p w) w
noncomputable def rank (p w : Mat n m) : Lex (Fin n → Lex (Fin (m+1) → ℝ)) :=
  toLex fun i => toLex (code (p i) (w i))

lemma code_zero (p : Fin m → ℝ) : code p 0 = 0 := by
  funext k
  refine Fin.cases ?_ (fun x => ?_) k <;> simp [code]

lemma code_sub (p w y : Fin m → ℝ) (t : ℝ) (k) :
    code p (w - t • y) k = code p w k - t * code p y k := by
  refine Fin.cases ?_ (fun x => ?_) k <;> simp [code,dotProduct_sub,dotProduct_smul]

lemma code_inj (p : Fin m → ℝ) : Function.Injective (code p) := by
  intro a b h
  funext x
  simpa [code] using congrFun h x.succ

lemma rank_inj (p : Mat n m) : Function.Injective (rank p) := by
  intro u v h
  funext i
  exact code_inj (p i) (congrFun (congrArg ofLex h) i |> congrArg ofLex)

lemma fall {p w y : Mat n m} (h : rank p 0 < rank p y) {t : ℝ} (ht : 0 < t) :
    rank p (w - t • y) < rank p w := by
  obtain ⟨i,earlier,k,before,up⟩ := h
  refine ⟨i,?_,k,?_,?_⟩
  · intro j hj
    have eq : (0 : Fin m → ℝ) = y j := code_inj (p j) (congrArg ofLex (earlier j hj))
    change toLex (code (p j) ((w - t • y) j)) = toLex (code (p j) (w j))
    simp only [Pi.sub_apply,Pi.smul_apply,← eq,smul_zero,sub_zero]
  · intro l hl
    have eq := before l hl
    change code (p i) 0 l = code (p i) (y i) l at eq
    rw [code_zero,Pi.zero_apply] at eq
    change code (p i) (w i - t • y i) l = code (p i) (w i) l
    rw [code_sub,← eq,mul_zero,sub_zero]
  · change code (p i) 0 k < code (p i) (y i) k at up
    rw [code_zero,Pi.zero_apply] at up
    change code (p i) (w i - t • y i) k < _
    rw [code_sub]
    exact sub_lt_self _ (mul_pos ht up)

lemma positive_coord {p y : Mat n m} (hp : ∀ i x, 0 ≤ p i x)
    (h : rank p 0 < rank p y) : ∃ i x, 0 < y i x := by
  obtain ⟨i,_,k,_,up⟩ := h
  change code (p i) 0 k < code (p i) (y i) k at up
  rw [code_zero,Pi.zero_apply] at up
  by_contra! neg
  revert up
  refine Fin.cases ?_ (fun x => ?_) k
  · simp only [code,Fin.cases_zero]
    apply not_lt_of_ge
    exact sum_nonpos (fun x _ => mul_nonpos_of_nonneg_of_nonpos (hp i x) (neg i x))
  · simpa [code] using neg i x

lemma sub_diff (u v : Fin m → ℝ) (a : ℝ) (D A : Bag m) :
    diff (u - a • v) D A = diff u D A - a * diff v D A := by
  simp only [diff,cvalue,additive_valuation,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sum_sub_distrib,← mul_sum]
  ring

lemma sub_lit (u v : Mat n m) (a : ℝ) (t : Test n m) :
    lit (u - a • v) t = lit u t - a * lit v t := by
  rcases t with ⟨i,x|b⟩
  · rfl
  exact sub_diff (u i) (v i) a b.1 b.2

lemma unique {u v : Mat n m} (rig : Rigid u) (same : mask u = mask v) : u = v := by
  suffices u - (1 : ℝ) • v = 0 by simpa [sub_eq_zero] using this
  apply rig
  intro t ht
  have up := (mem_filter.mp ht).2
  have vp := (mem_filter.mp (same ▸ ht : t ∈ mask v)).2
  rw [sub_lit,up,vp,one_mul,sub_self]

lemma sign {p y : Mat n m} (ne : y ≠ 0) :
    rank p 0 < rank p y ∨ rank p 0 < rank p (-y) := by
  rcases lt_or_gt_of_ne ((rank_inj p).ne ne) with h | h
  · right
    obtain ⟨i,ee,k,bb,lt⟩ := h
    have eq (j) (l) : code (p j) ((-y) j) l = -code (p j) (y j) l := by
      have q := code_sub (p j) 0 (y j) 1 l
      simpa [code_zero] using q
    refine ⟨i,?_,k,?_,?_⟩
    · intro j hj
      have z : y j = 0 := code_inj (p j) (congrArg ofLex (ee j hj))
      change toLex (code (p j) ((0 : Mat n m) j)) = toLex (code (p j) ((-y) j))
      simp only [Pi.neg_apply,z,neg_zero,Pi.zero_apply]
    · intro l hl
      have a := bb l hl
      change code (p i) (y i) l = code (p i) 0 l at a
      change code (p i) 0 l = code (p i) ((-y) i) l
      rw [eq,a,code_zero]; simp
    · change code (p i) (y i) k < code (p i) 0 k at lt
      change code (p i) 0 k < code (p i) ((-y) i) k
      rw [eq,code_zero]; rw [code_zero] at lt
      exact neg_pos.mpr lt
  · exact Or.inl h

variable {S : Finset (Fin n × Fin m)} {p u v y : Mat n m}

lemma equip (h : Fits S u) (st : ∀ t ∈ mask u, lit y t = 0)
    (a : ℝ) (b : ∀ t, rhs t ≤ lit u t → rhs t ≤ lit (u - a • y) t) :
    Fits S (u - a • y) := by
  refine ⟨fun i x => b (i,.inl x) (h.1 i x),?_,?_⟩
  · intro i x r
    have eq : y i x = 0 :=
      st (i,.inl x) (mem_filter.mpr ⟨mem_univ _,h.2.1 i x r⟩)
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,eq,h.2.1 i x r,mul_zero,sub_zero]
  · intro σ
    obtain ⟨i,j,x,k,w⟩ := h.2.2 σ
    exact ⟨i,j,x,k,b (i,.inr ((bundle_of σ j).erase x,bundle_of σ i)) w⟩

lemma pivot (hp : ∀ i x, 0 ≤ p i x) (h : Fits S u) (r : rank p 0 < rank p y)
    (st : ∀ t ∈ mask u, lit y t = 0) :
    ∃ v, Fits S v ∧ rank p v < rank p u ∧ mask u ⊂ mask v := by
  classical
  let F := univ.filter fun t => rhs t ≤ lit u t ∧ 0 < lit y t
  let d t := (lit u t - rhs t) / lit y t
  obtain ⟨i,x,pos⟩ := positive_coord hp r
  have ini : (i,Sum.inl x) ∈ F := mem_filter.mpr ⟨mem_univ _,h.1 i x,pos⟩
  obtain ⟨t,tm,mn⟩ := F.exists_min_image d ⟨_,ini⟩
  obtain ⟨le,gt⟩ := (mem_filter.mp tm).2
  have lt : rhs t < lit u t := le.lt_of_ne (by
    intro e
    exact gt.ne' (st t (mem_filter.mpr ⟨mem_univ _,e.symm⟩)))
  have ds : 0 < d t := div_pos (sub_pos.mpr lt) gt
  have b (k) (hk : rhs k ≤ lit u k) : rhs k ≤ lit (u - d t • y) k := by
    rw [sub_lit,le_sub_comm]
    by_cases ky : 0 < lit y k
    · exact (le_div_iff₀ ky).mp (mn k (mem_filter.mpr ⟨mem_univ _,hk,ky⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos ds.le (not_lt.mp ky)).trans (sub_nonneg.mpr hk)
  refine ⟨_,equip h st (d t) b,fall r ds,?_,?_⟩
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,by rw [sub_lit,st k hk,mul_zero,sub_zero,(mem_filter.mp hk).2]⟩
  · intro back
    have newt : t ∈ mask (u - d t • y) := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [sub_lit,show d t * lit y t = lit u t - rhs t from div_mul_cancel₀ _ gt.ne',
        sub_sub_cancel]
    exact lt.ne (mem_filter.mp (back newt)).2.symm

lemma rigid_le (hp : ∀ i x, 0 ≤ p i x) (h : Fits S u) :
    ∃ v, Fits S v ∧ rank p v ≤ rank p u ∧ Rigid v := by
  classical
  let A := {L : Finset (Test n m) | ∃ w, Fits S w ∧ rank p w ≤ rank p u ∧ mask w = L}
  have ini : mask u ∈ A := ⟨u,h,le_rfl,rfl⟩
  obtain ⟨L,hl,maxi⟩ := univ.exists_max_image
    (fun x : A => x.val.card) ⟨⟨_,ini⟩,mem_univ _⟩
  obtain ⟨w,f,wle,wl⟩ := L.property
  refine ⟨w,f,wle,?_⟩
  have impossible {z : Mat n m} (r : rank p 0 < rank p z)
      (st : ∀ t ∈ mask w, lit z t = 0) : False := by
    obtain ⟨v,vf,k,sub⟩ := pivot hp f r st
    have vm : mask v ∈ A := ⟨v,vf,k.le.trans wle,rfl⟩
    have opp := maxi ⟨_,vm⟩ (mem_univ _)
    change (mask v).card ≤ L.val.card at opp
    rw [← wl] at opp
    exact (card_lt_card sub).not_ge opp
  intro y st
  by_contra ne
  rcases sign (p := p) ne with r|r
  · exact impossible r st
  · apply impossible r
    intro t ht
    have q := sub_lit (0 : Mat n m) y 1 t
    have z : lit (0 : Mat n m) t = 0 := by
      rcases t with ⟨i,x|b⟩ <;> simp [lit,diff,cvalue,additive_valuation]
    simpa [z,st t ht] using q

lemma optimum (hp : ∀ i x, 0 ≤ p i x) (h : Fits S u) :
    ∃ w, Fits S w ∧ ∀ v, Fits S v → rank p w ≤ rank p v := by
  classical
  let A := {w : Mat n m | Fits S w ∧ Rigid w}
  have fin : A.Finite := Set.Finite.of_injOn (f := mask)
    (Set.mapsTo_univ _ _) (fun a ha _ _ h => unique ha.2 h) (Set.finite_univ)
  obtain ⟨v,vf,_,vr⟩ := rigid_le hp h
  obtain ⟨w,hw,mini⟩ := fin.toFinset.exists_min_image (rank p)
    ⟨v,fin.mem_toFinset.mpr ⟨vf,vr⟩⟩
  refine ⟨w,(fin.mem_toFinset.mp hw).1,?_⟩
  intro z f
  obtain ⟨q,qf,le,qr⟩ := rigid_le hp f
  exact (mini q (fin.mem_toFinset.mpr ⟨qf,qr⟩)).trans le

def Needs (w : Mat n m) (i : Fin n) (σ : Assign n m) :=
  (∀ k, k < i → ∀ j x, Rule σ k j x → gap w σ k j x < 1) ∧
  (∀ k, i < k → ∀ j x, Rule σ k j x → gap w σ k j x ≤ 0)
def Wins (w : Mat n m) (i : Fin n) (σ : Assign n m) (b : Fin m → ℝ) :=
  Needs w i σ ∧ (∀ j x, Rule σ i j x → gap w σ i j x ≤ 1) ∧
    (∃ j x, Rule σ i j x ∧ gap w σ i j x = 1) ∧
    ∀ j x, Rule σ i j x → gap w σ i j x = 1 →
      0 < diff b ((bundle_of σ j).erase x) (bundle_of σ i)

lemma scale (w : Mat n m) : ∃ N : ℝ, 0 < N ∧
    ∀ i (D A : Bag m), 0 < diff (w i) D A → 1 ≤ diff (N • w i) D A := by
  let α := Fin n × Bag m × Bag m
  let cost (a : α) : ℝ := |1 / diff (w a.1) a.2.1 a.2.2|
  have p (j) (_ : j ∈ univ) : 0 ≤ cost j := abs_nonneg _
  let N := (∑ j, cost j) + 1
  refine ⟨N,add_pos_of_nonneg_of_pos (sum_nonneg p) one_pos,?_⟩
  intro i D A ht
  have bound : 1 / diff (w i) D A ≤ N := (le_abs_self _).trans
    ((single_le_sum p (mem_univ (i,D,A))).trans (le_add_of_nonneg_right zero_le_one))
  simpa only [diff,cvalue,additive_valuation,Pi.smul_apply,smul_eq_mul,
    ← mul_sum,mul_sub] using (div_le_iff₀ ht).mp bound

lemma small (w b : Fin m → ℝ) (hw : ∀ x, 0 ≤ w x) (bz : ∀ x, w x = 0 → b x ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ x, 0 ≤ (w - t • b) x) ∧
      ∀ D A, 1 ≤ diff w D A → (diff w D A = 1 → diff b D A ≤ 0) →
        1 ≤ diff (w - t • b) D A := by
  classical
  let F := fun (a : Fin m ⊕ (Bag m × Bag m)) =>
    Sum.elim w (fun v => diff w v.1 v.2 - 1) a
  let G := fun (a : Fin m ⊕ (Bag m × Bag m)) =>
    Sum.elim b (fun v => diff b v.1 v.2) a
  let c := fun i => |G i / F i|
  have cp i (_ : i ∈ univ) : 0 ≤ c i := abs_nonneg _
  let C := (∑ i, c i) + 1
  have pos : 0 < C := add_pos_of_nonneg_of_pos (sum_nonneg cp) one_pos
  have bound (i) (hi : 0 ≤ F i) (z : F i = 0 → G i ≤ 0) : (1/C)*G i ≤ F i := by
    rcases hi.eq_or_lt with hi|hi
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (z hi.symm)).trans hi.le
    have q : G i / F i ≤ C := (le_abs_self _).trans
      ((single_le_sum cp (mem_univ i)).trans (le_add_of_nonneg_right zero_le_one))
    rw [one_div,inv_mul_le_iff₀ pos]
    exact (div_le_iff₀ hi).mp q
  refine ⟨1/C,by positivity,?_,?_⟩
  · intro x
    exact sub_nonneg.mpr (bound (.inl x) (hw x) (fun z => bz x z))
  · intro D A h hz
    rw [sub_diff,le_sub_comm]
    exact bound (.inr (D,A)) (sub_nonneg.mpr h) (fun z => hz (sub_eq_zero.mp z))

lemma lowerRow (p w b : Fin m → ℝ) (t : ℝ) (ht : 0 < t)
    (dir : 0 < dotProduct p b ∨ dotProduct p b = 0 ∧
      ∃ x, 0 < b x ∧ ∀ z, z < x → b z = 0) :
    toLex (code p (w - t • b)) < toLex (code p w) := by
  rcases dir with h | ⟨d,x,bx,prev⟩
  · refine ⟨0,fun j hj => False.elim (Fin.not_lt_zero _ hj),?_⟩
    change code p (w - t • b) 0 < code p w 0
    rw [code_sub]
    exact sub_lt_self _ (mul_pos ht (by simpa [code] using h))
  · refine ⟨x.succ,?_,?_⟩
    · intro j hj
      change code p (w - t • b) j = code p w j
      rw [code_sub]
      have z : code p b j = 0 := by
        revert hj
        refine Fin.cases (by simp [code,d]) (fun y hy => ?_) j
        simpa [code] using prev y (Fin.succ_lt_succ_iff.mp hy)
      rw [z,mul_zero,sub_zero]
    · change code p (w - t • b) x.succ < code p w x.succ
      rw [code_sub]
      exact sub_lt_self _ (mul_pos ht (by simpa [code] using bx))

lemma response (h : Fits S u) (opt : ∀ v, Fits S v → rank p u ≤ rank p v)
    (i : Fin n) (b : Fin m → ℝ) (bs : ∀ x, (i,x) ∉ S → b x = 0) (bz : ∀ x, u i x = 0 → b x ≤ 0)
    (dir : 0 < dotProduct (p i) b ∨ dotProduct (p i) b = 0 ∧
      ∃ x, 0 < b x ∧ ∀ z, z < x → b z = 0) :
    ∃ σ, Wins u i σ b := by
  classical
  by_contra bad
  have choose (σ) (need : Needs u i σ) :
      ∃ j x, Rule σ i j x ∧ 1 ≤ gap u σ i j x ∧
        (gap u σ i j x = 1 → diff b ((bundle_of σ j).erase x) (bundle_of σ i) ≤ 0) := by
    by_contra nw
    have top (j x) (r : Rule σ i j x) : gap u σ i j x ≤ 1 :=
      le_of_not_gt (fun gt => nw ⟨j,x,r,gt.le,fun eq => (gt.ne' eq).elim⟩)
    obtain ⟨k,j,x,r,q⟩ := h.2.2 σ
    have eq : k = i := by
      rcases lt_trichotomy k i with lt | e | gt
      · exact ((need.1 k lt j x r).not_ge q).elim
      · exact e
      exact (one_pos.not_ge (q.trans (need.2 k gt j x r))).elim
    subst k
    apply bad
    exact ⟨σ,need,top,⟨j,x,r,le_antisymm (top j x r) q⟩,
      fun k y a e => lt_of_not_ge (fun d => nw ⟨k,y,a,e.ge,fun _ => d⟩)⟩
  obtain ⟨t,pt,tn,keep⟩ := small (u i) b (h.1 i) bz
  obtain ⟨N,pn,scaleN⟩ := scale u
  let w : Mat n m := fun k => if k < i then u k else if k = i then u i - t • b else N • u k
  have first (k) (ki : k < i) : w k = u k := if_pos ki
  have self : w i = u i - t • b := by simp [w]
  have last (k) (ik : i < k) : w k = N • u k := by simp [w,ik.ne',ik.not_gt]
  have f : Fits S w := by
    refine ⟨?_,?_,?_⟩
    · intro k x
      rcases lt_trichotomy k i with lt | rfl | gt
      · rw [first k lt]; exact h.1 k x
      · rw [self]; exact tn x
      rw [last k gt]; exact mul_nonneg pn.le (h.1 k x)
    · intro k x nk
      have z := h.2.1 k x nk
      rcases lt_trichotomy k i with lt | rfl | gt
      · rw [first k lt]; exact z
      · rw [self]; simp [z,bs _ nk]
      rw [last k gt]; simp [z]
    · intro σ
      by_cases ok : Needs u i σ
      · obtain ⟨j,x,q,le,exc⟩ := choose σ ok
        refine ⟨i,j,x,q,?_⟩
        unfold gap; rw [self]
        exact keep _ _ le exc
      unfold Needs at ok
      rw [not_and_or] at ok
      rcases ok with early|late
      · push Not at early
        obtain ⟨k,ki,j,x,r,v⟩ := early
        refine ⟨k,j,x,r,?_⟩
        unfold gap; rw [first k ki]; exact v
      push Not at late
      obtain ⟨k,ik,j,x,r,v⟩ := late
      refine ⟨k,j,x,r,?_⟩
      unfold gap; rw [last k ik]; exact scaleN _ _ _ v
  apply (opt w f).not_gt
  refine ⟨i,fun j hj => ?_,?_⟩
  · change toLex (code (p j) (w j)) = toLex (code (p j) (u j))
    rw [first j hj]
  · change toLex (code (p i) (w i)) < toLex (code (p i) (u i))
    rw [self]
    exact lowerRow (p i) (u i) b t pt dir

lemma start (u : Mat n m) (hu : ∀ i x, 0 ≤ u i x) (no : ¬ ∃ σ, is_efx_goods u σ)
    (hs : ∀ i x, (i,x) ∉ S → u i x = 0) :
    ∃ w, Fits S w := by
  obtain ⟨N,pn,sc⟩ := scale u
  refine ⟨fun i => N • u i,fun i x => mul_nonneg pn.le (hu i x),
    fun i x z => ?_,?_⟩
  · simp [hs _ _ z]
  intro σ
  have bad : ¬ is_efx_goods u σ := fun f => no ⟨σ,f⟩
  unfold is_efx_goods at bad
  push Not at bad
  obtain ⟨i,j,ij,x,hx,lt⟩ := bad
  exact ⟨i,j,x,⟨ij,hx⟩,sc i _ _ (sub_pos.mpr lt)⟩

lemma no_fits (h : Fits S u) : ¬ ∃ σ, is_efx_goods u σ := by
  rintro ⟨σ,f⟩
  obtain ⟨i,j,x,r,d⟩ := h.2.2 σ
  exact one_pos.not_ge (d.trans (sub_nonpos.mpr (f i j r.1 x r.2)))

end EfxCritical

open EfxCritical Finset

theorem efx_failure_critical_rows {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (no : ¬ ∃ σ, is_efx_goods u σ)
    (S : Finset (Fin n × Fin m)) (hs : ∀ i x, (i,x) ∉ S → u i x = 0)
    (p : Fin n → Fin m → ℝ) (hp : ∀ i x, 0 ≤ p i x) :
    ∃ w : Fin n → Fin m → ℝ,
      (∀ i x, 0 ≤ w i x) ∧ (∀ i x, (i,x) ∉ S → w i x = 0) ∧ (¬ ∃ σ, is_efx_goods w σ) ∧
      let d := fun (σ : Fin m → Fin n) i j x =>
        additive_valuation (w i) ((bundle_of σ j).erase x) -
          additive_valuation (w i) (bundle_of σ i)
      (∀ σ, ∃ i j x, (i ≠ j ∧ x ∈ bundle_of σ j) ∧ 1 ≤ d σ i j x) ∧
      ∀ i (b : Fin m → ℝ), (∀ x, (i,x) ∉ S → b x = 0) → (∀ x, w i x = 0 → b x ≤ 0) →
        (0 < dotProduct (p i) b ∨ dotProduct (p i) b = 0 ∧
          ∃ x, 0 < b x ∧ ∀ z, z < x → b z = 0) →
        ∃ σ,
          ((∀ k, k < i → ∀ j x, (k ≠ j ∧ x ∈ bundle_of σ j) → d σ k j x < 1) ∧
           (∀ k, i < k → ∀ j x, (k ≠ j ∧ x ∈ bundle_of σ j) → d σ k j x ≤ 0)) ∧
          (∀ j x, (i ≠ j ∧ x ∈ bundle_of σ j) → d σ i j x ≤ 1) ∧
          (∃ j x, (i ≠ j ∧ x ∈ bundle_of σ j) ∧ d σ i j x = 1) ∧
          ∀ j x, (i ≠ j ∧ x ∈ bundle_of σ j) → d σ i j x = 1 →
            0 < additive_valuation b ((bundle_of σ j).erase x) -
              additive_valuation b (bundle_of σ i) := by
  obtain ⟨v,f⟩ := EfxCritical.start u hu no hs
  obtain ⟨w,h,opt⟩ := EfxCritical.optimum hp f
  exact ⟨w,h.1,h.2.1,no_fits h,h.2.2,EfxCritical.response h opt⟩
