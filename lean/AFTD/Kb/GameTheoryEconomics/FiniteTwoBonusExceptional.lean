import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteOneExceptionAssignment
import AFTD.Kb.GameTheoryEconomics.FiniteAssignmentTwoSupportedColumns
import AFTD.Kb.GameTheoryEconomics.FiniteUniqueSourceAccess

/-!
# finite_two_bonus_exceptional

Topic: fair_division   Node: 6dedec996d12

Provenance: helper lemma. OP-7, first conditions stage for n ≥ 5. Extends the old AFTD two-good permutation argument. Compare the universal boundary of https://hexagonmath.org/2612.11073v1 and the four-agent free observer result reported there in §1, reference 12. This statement allows arbitrary agent counts with two arrivals.

For a finite type indexing both rows and columns of an arbitrary real matrix, a designated row and two row-dependent nonnegative bonuses, one can permute columns and give each bonus to one row, possibly the same row. Every row gets at least its diagonal value. Each other row compares its own total favorably with the column carrying either bonus after removal of that bonus. The designated row compares its own total favorably with both bonus-bearing columns even without removal.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace EfxArrival
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (w : α → α → ℝ) (f : α → ℝ) (e : α) (a b : α → ℝ)
def one (c i j : α) := w i j + if j = c then a i else 0
def two (c t i j : α) := one w a c i j + if j = t then b i else 0
def eligible (c t i j : α) : Prop :=
  f i ≤ two w a b c t i j ∧
  w i c + (if c = t then b i else 0) ≤ two w a b c t i j ∧
  w i t + (if t = c then a i else 0) ≤ two w a b c t i j ∧
  (i = e → two w a b c t i c ≤ two w a b c t i j ∧
           two w a b c t i t ≤ two w a b c t i j)
def done : Prop :=
  ∃ (c t : α) (p : Equiv.Perm α), ∀ i, eligible w f e a b c t i (p i)
lemma flip (h : done w f e a b) : done w f e b a := by
  obtain ⟨c,t,p,h⟩ := h
  refine ⟨t,c,p,fun i => ?_⟩
  have sw (j) : two w b a t c i j = two w a b c t i j := by
    simp only [two,one]; ring
  unfold eligible
  simp only [sw]
  obtain ⟨h1,h2,h3,h4⟩ := h i
  exact ⟨h1,h3,h2,fun he => (h4 he).symm⟩

lemma choice (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (c t i j : α)
    (hf : f i = w i j) :
    eligible w f e a b c t i j ∨ eligible w f e a b c t i c ∨ eligible w f e a b c t i t := by
  let U := two w a b c t i
  have lc : w i c + (if c = t then b i else 0) ≤ U c := by
    simp only [U,two,one,ite_true,le_add_iff_nonneg_right,add_le_add_iff_right]
    linarith [ha i]
  have lt : w i t + (if t = c then a i else 0) ≤ U t := by
    simp [U,two,one,hb i]
  have le : f i ≤ U j := by
    rw [hf]; dsimp [U,two,one]; split_ifs <;> linarith [ha i,hb i]
  have ok (k : α) (h1 : U j ≤ U k) (h2 : U c ≤ U k) (h3 : U t ≤ U k) :
      eligible w f e a b c t i k :=
    ⟨le.trans h1,lc.trans h2,lt.trans h3,fun _ => ⟨h2,h3⟩⟩
  rcases le_total (U c) (U t) with ct|tc
  · rcases le_total (U j) (U t) with jt|tj
    · exact Or.inr (Or.inr (ok t jt ct le_rfl))
    exact Or.inl (ok j le_rfl (ct.trans tj) tj)
  rcases le_total (U j) (U c) with jc|cj
  · exact Or.inr (Or.inl (ok c jc le_rfl tc))
  exact Or.inl (ok j le_rfl cj (tc.trans cj))

lemma separated (D : α → ℝ) (c t : α) (h : c ≠ t)
    (hf : ∀ i, f i ≤ D i) (hc : ∀ i, w i c ≤ D i) (ht : ∀ i, w i t ≤ D i)
    (q : Equiv.Perm α) (hnew : ∀ i, D i ≤ two w a b c t i (q i))
    (hec : two w a b c t e c ≤ two w a b c t e (q e))
    (het : two w a b c t e t ≤ two w a b c t e (q e)) :
    done w f e a b := by
  refine ⟨c,t,q,fun i => ⟨(hf i).trans (hnew i),?_,?_,?_⟩⟩
  · rw [if_neg h,add_zero]
    exact (hc i).trans (hnew i)
  · rw [if_neg (Ne.symm h),add_zero]
    exact (ht i).trans (hnew i)
  rintro rfl
  exact ⟨hec,het⟩

lemma bridge (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (o : Equiv.Perm α) (ho : ∀ i, f i = w i (o i))
    (D : α → ℝ) (c t : α) (h : c ≠ t)
    (hf : ∀ i, f i ≤ D i) (hc : ∀ i, w i c ≤ D i) (ht : ∀ i, w i t ≤ D i)
    (old : ∀ i, i ≠ c → D i = w i i)
    (q : Equiv.Perm α) (he : q e = t)
    (hnew : ∀ i, i ≠ e → D i ≤ one w a c i (q i))
    (hec : w e c + a e ≤ D e) : done w f e a b := by
  have low (i) (hi : i ≠ e) : D i ≤ two w a b c t i (q i) := by
    unfold two
    exact (hnew i hi).trans (le_add_of_nonneg_right (by split <;> simp [hb _]))
  have cut : two w a b c t e c ≤ D e := by simpa [two,one,h] using hec
  rcases le_total (D e) (two w a b c t e t) with up|down
  · apply separated w f e a b D c t h hf hc ht q
    · intro i; by_cases hi : i = e
      · subst i; rwa [he]
      exact low i hi
    · rw [he];exact cut.trans up
    rw [he]
  have good (i j : α) (hi : D i ≤ two w a b c t i j) : eligible w f e a b c t i j := by
    refine ⟨(hf i).trans hi,?_,?_,?_⟩
    · rw [if_neg h,add_zero]; exact (hc i).trans hi
    · rw [if_neg (Ne.symm h),add_zero];exact (ht i).trans hi
    rintro rfl
    exact ⟨cut.trans hi,down.trans hi⟩
  refine ⟨c,t,finite_assignment_two_supported_columns (eligible w f e a b c t) c t
    o (Equiv.refl _) q (fun i => choice w f e a b ha hb c t i (o i) (ho i)) ?_ ?_⟩
  · intro i hi
    apply good
    rw [old i hi]
    change w i i ≤ two w a b c t i i
    unfold two one
    split_ifs <;> linarith [ha i,hb i]
  · intro i hi
    exact good i _ (low i (fun h => hi (h.symm ▸ he)))
end EfxArrival
namespace EfxArrival
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (w : α → α → ℝ) (f : α → ℝ) (e : α) (x y : α → ℝ) (c : α)
def feasible (p : Equiv.Perm α) : Prop :=
  (∀ i, f i ≤ one w x c i (p i)) ∧ (∀ i, w i c ≤ one w x c i (p i)) ∧
    w e c + x e ≤ one w x c e (p e)

lemma finish (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (o : Equiv.Perm α) (ho : ∀ i, f i = w i (o i))
    (hf : ∀ i, f i ≤ one w x c i i)
    (hc : ∀ i, w i c ≤ one w x c i i)
    (he : w e c + x e ≤ one w x c e e)
    (opt : ∀ (a : α → ℝ), a = x ∨ a = y → ∀ p : Equiv.Perm α,
      (∀ i, one w x c i i ≤ one w a c i (p i)) →
      (∃ i, one w x c i i < one w a c i (p i)) →
      w e c + a e ≤ one w a c e (p e) → False) :
    done w f e x y := by
  classical
  let U := one w x c
  let D := fun i => U i i
  let plain := fun t => t ≠ c ∧ ∀ i, w i t ≤ D i
  let W := fun (i j : α) => if i = e ∧ plain j then U i j + y i else U i j
  have diag (i) (h : i ≠ c) : D i = w i i := by simp [D,U,one,h]
  have more (i j) : U i j ≤ W i j := by unfold W; split <;> simp [hy i]
  have normal (i j) (h : i ≠ e) : W i j = U i j := by simp [W,h]
  have base (i) : W i c = w i c + x i := by simp [W,plain,U,one]
  have yen (q : Equiv.Perm α) (t) (ht : plain t)
      (h : ∀ i, D i ≤ two w x y c t i (q i)) (he' : w e t + y e ≤ two w x y c t e (q e)) :
      done w f e x y := by
    refine separated w f e x y D c t (Ne.symm ht.1) hf hc ht.2 q h ?_ ?_
    · simpa [two,one,Ne.symm ht.1] using he.trans (h e)
    simpa [two,one,ht.1] using he'
  by_contra no
  have easy (t) (ht : plain t) (h : t = e ∨ w e t + y e ≤ D e) : False := by
    have g (i : α) : D i ≤ two w x y c t i i := by
      unfold two
      exact le_add_of_nonneg_right (by split <;> simp [hy i])
    apply no
    refine yen (Equiv.refl _) t ht g ?_
    rcases h with rfl|le
    · simp [two,one,ht.1]
    exact le.trans (g e)
  have ne : ¬ plain e := fun h => easy e h (Or.inl rfl)
  have same (i) : W i i = D i := by
    by_cases h : i = e
    · subst i; simp [W,ne,D]
    exact normal _ _ h
  have noimp (q : Equiv.Perm α) (h : ∀ i, W i i ≤ W i (q i))
      (hk : ∃ i, W i i < W i (q i)) : False := by
    by_cases ht : plain (q e)
    · apply no
      apply yen q _ ht
      · intro i
        rw [← same]
        apply (h i).trans
        by_cases hi : i = e
        · subst i; simp [W,two,U,ht]
        rw [normal _ _ hi]
        exact le_add_of_nonneg_right (by split <;> simp [hy i])
      simp [two,one,ht.1]
    have off (i) : W i (q i) = U i (q i) := by
      by_cases hi : i = e
      · subst i; simp [W,ht]
      exact normal _ _ hi
    simp only [same,off] at h hk
    exact opt x (Or.inl rfl) q h hk (he.trans (h e))
  have envies (j) (hj : j ≠ c) : ∃ i, W i i < W i j := by
    by_cases hp : plain j
    · refine ⟨e,?_⟩
      rw [same,show W e j = w e j + y e by simp [W,U,one,hp,hj]]
      exact lt_of_not_ge (fun h => easy j hp (Or.inr h))
    have hh : ¬ ∀ i, w i j ≤ D i := fun h => hp ⟨hj,h⟩
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    exact ⟨i,lt_of_lt_of_le (by simpa [same,U,one,hj] using hi : W i i < U i j) (more i j)⟩
  obtain ⟨hsource,path⟩ := finite_unique_source_access W c noimp envies
  have orig (i) : w i c + x i ≤ D i := by simpa only [base,same] using hsource i
  have access (j) : ∃ p : Equiv.Perm α, p j = c ∧ ∀ i, i ≠ j → D i ≤ W i (p i) := by
    simpa only [same] using path j
  obtain ⟨q,hqe,reach⟩ := access e
  have qle (i) (hi : i ≠ e) : D i ≤ one w y c i (q i) := by
    have h := reach i hi
    rw [normal _ _ hi] at h
    have nc : q i ≠ c := fun h => hi (q.injective (h.trans hqe.symm))
    simpa [U,one,nc] using h
  have pe : w e c + y e ≤ D e := by
    by_contra! greater
    have eq : one w y c e (q e) = w e c + y e := by simp [one,hqe]
    rw [← eq] at greater
    exact opt y (Or.inr rfl) q (fun i => by
      by_cases hi : i = e
      · subst i; exact greater.le
      exact qle i hi) ⟨e,greater⟩ (le_of_eq eq.symm)
  have alt (r) : w r c + y r ≤ D r := by
    by_contra! bigger
    have ne : r ≠ e := by rintro rfl;exact (not_lt_of_ge pe) bigger
    obtain ⟨p,hpr,go⟩ := access r
    have gt : D r < one w y c r (p r) := by simpa only [one,hpr,ite_true] using bigger
    have ok (i) (hi : i ≠ e) : D i ≤ one w y c i (p i) := by
      by_cases hr : i = r
      · subst i; exact gt.le
      have h := go i hr
      rw [normal _ _ hi] at h
      have nc : p i ≠ c := fun h => hr (p.injective (h.trans hpr.symm))
      simpa [U,one,nc] using h
    by_cases pt : plain (p e)
    · exact no (flip w f e y x (bridge w f e y x hy hx o ho D c (p e)
        (Ne.symm pt.1) hf hc pt.2 diag p rfl ok pe))
    have cle : D e ≤ one w y c e (p e) := by
      have n : p e ≠ c := fun h => ne (p.injective (hpr.trans h.symm))
      simpa [W,U,one,n,pt] using go e (Ne.symm ne)
    exact opt y (Or.inr rfl) p (fun i => by
      by_cases hi : i = e
      · subst i; exact cle
      exact ok i hi) ⟨r,gt⟩ (pe.trans cle)
  have stack (p : Equiv.Perm α)
      (new : ∀ i, D i ≤ two w x y c c i (p i))
      (safe : two w x y c c e c ≤ two w x y c c e (p e)) : False := by
    apply no
    refine ⟨c,c,p,fun i => ⟨(hf i).trans (new i),?_,?_,?_⟩⟩
    · rw [if_pos rfl];exact (alt i).trans (new i)
    · rw [if_pos rfl];exact (orig i).trans (new i)
    rintro rfl;exact ⟨safe,safe⟩
  rcases le_total (two w x y c c e c) (D e) with le|le
  · have h (i) : D i ≤ two w x y c c i i := by
      unfold two
      exact le_add_of_nonneg_right (by split <;> simp [hy i])
    exact stack (Equiv.refl _) h (le.trans (h e))
  apply stack q _ (by rw [hqe])
  intro i
  by_cases hi : i = e
  · subst i; rw [hqe]; exact le
  have nc : q i ≠ c := fun h => hi (q.injective (h.trans hqe.symm))
  simpa [one,two,nc] using qle i hi
end EfxArrival
namespace EfxArrival
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
lemma produce (w : α → α → ℝ) (e : α) (a b : α → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    done w (fun i => w i i) e a b := by
  classical
  let f := fun i => w i i
  let g := fun t : Bool => if t then b else a
  have pos (t) : ∀ i, 0 ≤ g t i := by cases t <;> simp [g,ha,hb]
  let X := Bool × α × Equiv.Perm α
  let S : Finset X := univ.filter (fun z : X => feasible w f e (g z.1) z.2.1 z.2.2)
  have hS : S.Nonempty := by
    obtain ⟨p,s,ir,ord,exc⟩ := finite_one_exception_assignment w e (a e) (ha e)
    refine ⟨(false,p s,p),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change feasible w f e a (p s) p
    refine ⟨fun i => ?_,fun i => ?_,?_⟩
    · change w i i ≤ w i (p i) + if p i = p s then a i else 0
      apply (ir i).trans
      by_cases h : i = s
      · subst i;by_cases z : s = e
        · subst s; simp
        simp [z,ha s]
      simp [h,Ne.symm h]
    · by_cases hi : i = s
      · subst i;simp [one,ha s]
      simpa [one,hi] using ord i hi
    by_cases h : e = s
    · subst s;simp [one]
    simpa [one,h] using exc h
  obtain ⟨⟨t,k,p⟩,hm,opt⟩ := S.exists_max_image
    (fun z => ∑ i, one w (g z.1) z.2.1 i (z.2.2 i)) hS
  let v := fun i j => w i (p j)
  let c := p.symm k
  have eq (x : α → ℝ) (i j) : one v x c i j = one w x k i (p j) := by
    simp [one,c,v,Equiv.eq_symm_apply]
  have id : ∀ i, v i c = w i k := fun i => by simp [v,c]
  have hs : feasible w f e (g t) k p := (mem_filter.mp hm).2
  have fe : ∀ i, f i ≤ one v (g t) c i i := fun i => by rw [eq]; exact hs.1 i
  have co : ∀ i, v i c ≤ one v (g t) c i i := fun i => by rw [eq,id];exact hs.2.1 i
  have ob : v e c + g t e ≤ one v (g t) c e e := by rw [eq,id];exact hs.2.2
  have perm : ∀ i, f i = v i (p.symm i) := fun i => by simp [v,f]
  have ans : done v f e (g t) (g (!t)) := by
    apply finish v f e (g t) (g (!t)) c (pos _) (pos _) p.symm perm fe co ob
    intro z hz q le lt hobs
    obtain ⟨r,hr⟩ : ∃ r : Bool, z = g r := hz.elim (fun h => ⟨t,h⟩) (fun h => ⟨!t,h⟩)
    subst z
    have hq : (r,k,q.trans p) ∈ S := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change feasible w f e (g r) k (q.trans p)
      refine ⟨fun i => ?_,fun i => ?_,?_⟩
      · rw [Equiv.trans_apply,← eq]; exact (fe i).trans (le i)
      · rw [Equiv.trans_apply,← eq,← id];exact (co i).trans (le i)
      rw [Equiv.trans_apply,← eq,← id]
      exact hobs
    have hlt : (∑ i, one v (g t) c i i) < ∑ i, one v (g r) c i (q i) :=
      sum_lt_sum (fun i _ => le i) (by obtain ⟨i,hi⟩ := lt;exact ⟨i,mem_univ _,hi⟩)
    simp only [eq] at hlt
    exact (not_lt_of_ge (opt _ hq)) hlt
  have d : done v f e a b := by
    cases t
    · exact ans
    exact flip v f e b a ans
  obtain ⟨j,l,r,hr⟩ := d
  refine ⟨p j,p l,r.trans p,fun i => ?_⟩
  simpa [eligible,two,one,v] using hr i
end EfxArrival

theorem finite_two_bonus_exceptional {α : Type*} [Fintype α] [DecidableEq α]
    (e : α) (w : α → α → ℝ) (a b : α → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∃ (p : Equiv.Perm α) (r s : α),
      (∀ i, w i i ≤ w i (p i) + (if i = r then a i else 0) + (if i = s then b i else 0)) ∧
      (∀ i, i ≠ r → w i (p r) + (if r = s then b i else 0) ≤
        w i (p i) + (if i = r then a i else 0) + (if i = s then b i else 0)) ∧
      (∀ i, i ≠ s → w i (p s) + (if s = r then a i else 0) ≤
        w i (p i) + (if i = r then a i else 0) + (if i = s then b i else 0)) ∧
      (w e (p r) + a e + (if r = s then b e else 0) ≤
        w e (p e) + (if e = r then a e else 0) + (if e = s then b e else 0)) ∧
      (w e (p s) + (if s = r then a e else 0) + b e ≤
        w e (p e) + (if e = r then a e else 0) + (if e = s then b e else 0)) := by
  obtain ⟨c,t,p,hp⟩ := EfxArrival.produce w e a b ha hb
  simp only [EfxArrival.eligible,EfxArrival.two,EfxArrival.one] at hp
  refine ⟨p,p.symm c,p.symm t,fun i => ?_,fun i _ => ?_,fun i _ => ?_,?_,?_⟩
  · simpa [Equiv.eq_symm_apply] using (hp i).1
  · simpa [Equiv.eq_symm_apply] using (hp i).2.1
  · simpa [Equiv.eq_symm_apply] using (hp i).2.2.1
  · simpa [Equiv.eq_symm_apply] using ((hp e).2.2.2 rfl).1
  simpa [Equiv.eq_symm_apply] using ((hp e).2.2.2 rfl).2
