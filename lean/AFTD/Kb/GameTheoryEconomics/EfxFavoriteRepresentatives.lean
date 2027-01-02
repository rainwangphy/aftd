import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwoThreeTail
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_favorite_representatives

Topic: fair_division   Node: 836199b35982

Provenance: helper lemma. OP-7, IN-4034. Steps 84, 86 and 87, with the earlier column test. Compare arXiv:2001.09838 Theorem 4.4 for ratio at most two, arXiv:2612.45371 Sections 4 and 7 and the n+5 result at https://github.com/jb11206/EFX_five-more-goods-than-agents. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103203, 103209 and 103251.

Consider just the distinct favorite representatives D and the released representatives C. Each row has every nonfavorite good covered by every pair. Stock consists of one distinct designated favorite for each agent in D and regular goods R excluding all these. A regular good can be a designated favorite only for rows covering every singleton by any pair. The same holds for rows of C designating a reserved good as favorite. Suppose 2|C| ≤ |R| ≤ |D|+3|C|+b where b is zero or one and if b=1 the last inequality is equality. Then EfxFavorite.Plan holds for these agents and goods with marker b and count |C|, with regular buffer R or, when |R|=2|C|, any buffer W.
-/

set_option maxHeartbeats 1400000
namespace EfxFavorite
open Finset EfxTwin
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {f : Fin n → Fin m}
  {S : Finset (Fin n)} {T R : Bag m} {b c : ℕ}

def Light (u : Fin n → Fin m → ℝ) (i : Fin n) :=
  ∀ x, ∀ P : Bag m, P.card = 2 → u i x ≤ EfxTwin.V (u i) P

def Safe (u : Fin n → Fin m → ℝ) (f : Fin n → Fin m) (i : Fin n) (x : Fin m) :=
  x ≠ f i ∨ Light u i

/-- Only triples from the regular stock. A leftover pair is individually
available at a regular pair. A single leftover certifies an all-pair packing. -/
def Plan (u : Fin n → Fin m → ℝ) (f : Fin n → Fin m)
    (S : Finset (Fin n)) (T R : Bag m) (b c : ℕ) : Prop :=
  ∃ (X : Fin n → Bag m) (U : Bag m),
    (∀ i ∈ S, X i ⊆ T ∧ ((X i).card ≤ 2 ∨ (X i ⊆ R ∧ (X i).card = 3)) ∧
      ∀ x, Safe u f i x → u i x ≤ EfxTwin.V (u i) (X i)) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (X i) (X j) ∧ Pass (u i) (X i) (X j)) ∧
    U ⊆ R ∧ (∀ i ∈ S, Disjoint U (X i) ∧ EfxTwin.V (u i) U ≤ EfxTwin.V (u i) (X i)) ∧
    (∀ g ∈ T, g ∈ U ∨ ∃ i ∈ S, g ∈ X i) ∧
    ((b = 0 ∧ U = ∅) ∨
     (b = 1 ∧ c = 0 ∧ U.card = 1 ∧ ∀ i ∈ S, (X i).card = 2 ∧
       ∀ x, u i x ≤ EfxTwin.V (u i) (X i)) ∨
     (b = 1 ∧ U.card = 2 ∧ ∃ j ∈ S, X j ⊆ R ∧ (X j).card = 2 ∧
       ∀ g ∈ U, ∀ i ∈ S, i ≠ j → Pass (u i) (X i) (insert g (X j))))

def Small (u : Fin n → Fin m → ℝ) (f : Fin n → Fin m) :=
  ∀ i x, x ≠ f i → ∀ P : Bag m, P.card = 2 → u i x ≤ EfxTwin.V (u i) P

lemma paySafe (pair : Small u f) (i : Fin n) (x : Fin m) (h : Safe u f i x)
    (P : Bag m) (sz : P.card = 2) : u i x ≤ EfxTwin.V (u i) P :=
  h.elim (fun ne => pair i x ne P sz) (fun all => all x P sz)

lemma easy {P Q : Bag m} {v : Fin m → ℝ} (nn : ∀ x, 0 ≤ v x)
    (le : Q.card ≤ 2)
    (pay : Q.card = 2 → ∀ x ∈ Q, v x ≤ EfxTwin.V v P) : Pass v P Q := by
  intro x hx
  have r := card_erase_add_one hx
  by_cases h : Q.erase x = ∅
  · rw [h,EfxTwin.V,additive_valuation,sum_empty]
    exact sum_nonneg fun a _ => nn a
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (Q.erase x).card = 1 by omega)
  have yq := mem_of_mem_erase (show y ∈ Q.erase x by rw [hy];simp)
  rw [hy,EfxTwin.V,additive_valuation,sum_singleton]
  exact pay (by omega) y yq

lemma extend {i : Fin n} {P : Bag m} {R' : Bag m} {c' : ℕ}
    (hu : ∀ i g, 0 ≤ u i g)
    (absent : i ∉ S) (rt : R ⊆ T) (more : R ⊆ R') (apart : Disjoint P T)
    (size : P.card ≤ 2) (other : P.card = 2 → ∀ j ∈ S, ∀ x ∈ P, Safe u f j x)
    (own : ∀ x, Safe u f i x → u i x ≤ EfxTwin.V (u i) P)
    (each : ∀ x ∈ T, u i x ≤ EfxTwin.V (u i) P)
    (two : ∀ A : Bag m, A ⊆ R → A.card = 2 → EfxTwin.V (u i) A ≤ EfxTwin.V (u i) P)
    (one : b = 1 → c = 0 → c' = 0 ∧ P.card = 2 ∧ ∀ x, u i x ≤ EfxTwin.V (u i) P)
    (rest : Plan u f S T R b c) :
    Plan u f (insert i S) (P ∪ T) R' b c' := by
  classical
  obtain ⟨X,U,d,s,ur,a,full,last⟩ := rest
  have triple (Q : Bag m) (sub : Q ⊆ R) (sz : Q.card = 3) : Pass (u i) P Q :=
    fun y h => two _ ((erase_subset _ _).trans sub) (by rw [card_erase_of_mem h,sz])
  have pay : EfxTwin.V (u i) U ≤ EfxTwin.V (u i) P := by
    rcases last with ⟨_,rfl⟩|⟨_,_,sz,_⟩|⟨_,sz,_⟩
    · rw [EfxTwin.V,additive_valuation,sum_empty]
      exact sum_nonneg fun x _ => hu i x
    · obtain ⟨x,rfl⟩ := card_eq_one.mp sz
      rw [EfxTwin.V,additive_valuation,sum_singleton]
      exact each x (rt (ur (mem_singleton_self _)))
    · exact two _ ur sz
  let Y j := if j = i then P else X j
  have yi : Y i = P := if_pos rfl
  have yj (j) (js : j ∈ S) : Y j = X j := if_neg (fun e : j = i => absent (e ▸ js))
  refine ⟨Y,U,?_,?_,ur.trans more,?_,?_,?_⟩
  · intro j js
    rcases mem_insert.mp js with rfl|h
    · rw [yi]
      exact ⟨subset_union_left,.inl size,own⟩
    rw [yj _ h]
    refine ⟨(d j h).1.trans subset_union_right,?_,(d j h).2.2⟩
    exact (d j h).2.1.imp_right fun ⟨sub,sz⟩ => ⟨sub.trans more,sz⟩
  · intro j js k ks ne
    rcases mem_insert.mp js with rfl|jh
    · have kh := (mem_insert.mp ks).resolve_left ne.symm
      rw [yi,yj _ kh]
      have dk := d _ kh
      refine ⟨apart.mono_right dk.1,?_⟩
      rcases dk.2.1 with sz|⟨sub,sz⟩
      · exact easy (hu _) sz fun _ x hx => each x (dk.1 hx)
      exact triple _ sub sz
    rw [yj _ jh]
    rcases mem_insert.mp ks with rfl|kh
    · rw [yi]
      exact ⟨(apart.mono_right (d j jh).1).symm,easy (hu j) size
        fun sz x hx => (d j jh).2.2 x (other sz _ jh x hx)⟩
    rw [yj _ kh]
    exact s _ jh _ kh ne
  · intro j js
    rcases mem_insert.mp js with rfl|jh
    · rw [yi]
      exact ⟨(apart.mono_right (ur.trans rt)).symm,pay⟩
    rw [yj _ jh]
    exact a _ jh
  · intro g gm
    rcases mem_union.mp gm with gp|gt
    · exact .inr ⟨i,mem_insert_self _ _,by rwa [yi]⟩
    rcases full g gt with gu|⟨j,jh,gj⟩
    · exact .inl gu
    exact .inr ⟨j,mem_insert_of_mem jh,by rwa [yj _ jh]⟩
  rcases last with done|⟨be,ce,sz,p⟩|⟨be,sz,j,jh,sub,js,ok⟩
  · exact .inl done
  · obtain ⟨co,ps,pu⟩ := one be ce
    refine .inr (.inl ⟨be,co,sz,?_⟩)
    intro j jm
    rcases mem_insert.mp jm with rfl|jh
    · rw [yi]
      exact ⟨ps,pu⟩
    rw [yj _ jh]
    exact p _ jh
  refine .inr (.inr ⟨be,sz,j,mem_insert_of_mem jh,?_,?_,?_⟩)
  · rw [yj _ jh]
    exact sub.trans more
  · rwa [yj _ jh]
  intro g gu k km ne
  rw [yj _ jh]
  rcases mem_insert.mp km with rfl|kh
  · rw [yi]
    have ng := disjoint_left.mp (a j jh).1 gu
    exact triple _ (insert_subset (ur gu) sub) (by rw [card_insert_of_notMem ng,js])
  rw [yj _ kh]
  exact ok _ gu _ kh ne

end EfxFavorite

namespace EfxFavorite
open Finset EfxTwin
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {f : Fin n → Fin m}

lemma endgame (hu : ∀ i g, 0 ≤ u i g) (pair : Small u f) (C : Finset (Fin n))
    (R : Bag m) (reg : ∀ i, ∀ x ∈ R, Safe u f i x) (b : ℕ) (bs : b ≤ 1)
    (lo : 2*C.card ≤ R.card) (hi : R.card ≤ 3*C.card+b)
    (up : b = 1 → R.card = 3*C.card+1) : Plan u f C R R b C.card := by
  classical
  by_cases ce : C = ∅
  · subst C
    simp only [card_empty] at hi up ⊢
    refine ⟨fun _ => ∅,R,by simp,by simp,Subset.rfl,by simp,fun _ h => .inl h,?_⟩
    rcases (show b = 0 ∨ b = 1 by omega) with z|o
    · exact .inl ⟨z,card_eq_zero.mp (by omega)⟩
    exact .inr (.inl ⟨o,rfl,by omega,by simp⟩)
  have rule : ∀ i ∈ C, ∀ x ∈ R, ∀ P : Bag m, P ⊆ R → P.card = 2 →
      u i x ≤ EfxTwin.V (u i) P :=
    fun i _ x hx P _ sz => paySafe pair i x (reg i x hx) P sz
  obtain ⟨X,U,s,d,ur,low,full,last⟩ := efx_two_three_tail u C R hu rule lo (by omega)
    (fun _ => nonempty_iff_ne_empty.mpr ce)
  refine ⟨X,U,?_,d,ur,low,full,?_⟩
  · intro i hm
    obtain ⟨xt,lb,ub⟩ := s i hm
    refine ⟨xt,or_iff_not_imp_left.mpr (fun _ => ⟨xt,by omega⟩),?_⟩
    intro x ne
    obtain ⟨P,px,sz⟩ := exists_subset_card_eq lb
    exact (paySafe pair i x ne P sz).trans (sum_le_sum_of_subset_of_nonneg px (fun a _ _ => hu i a))
  rcases last with ⟨z,e⟩|⟨z,sz,j,jc,js,ok⟩
  · exact .inl ⟨by omega,e⟩
  exact .inr (.inr ⟨by omega,sz,j,jc,(s _ jc).1,js,ok⟩)

lemma repChoice (hu : ∀ i g, 0 ≤ u i g) (best : ∀ i x, u i x ≤ u i (f i))
    (i : Fin n) (R : Bag m) (reg : f i ∉ R) (k : ℕ) (lo : k ≤ R.card) :
    ∃ P Q : Bag m, Q ⊆ R ∧ Disjoint P Q ∧ P ∪ Q = insert (f i) R ∧
      P ⊆ insert (f i) R ∧ P.card ≤ 2 ∧ (k < R.card → P.card = 2) ∧
      Q.card = max k (R.card-1) ∧ (∀ x, u i x ≤ EfxTwin.V (u i) P) ∧
      (k < R.card → ∀ A : Bag m, A ⊆ Q → A.card = 2 → EfxTwin.V (u i) A ≤ EfxTwin.V (u i) P) := by
  classical
  by_cases e : k = R.card
  · refine ⟨{f i},R,Subset.rfl,disjoint_singleton_left.mpr reg,by simp,
      by simp,by simp,by omega,by omega,?_,?_⟩
    · intro x
      simpa [EfxTwin.V,additive_valuation] using best i x
    -- A singleton is used only when the remaining stock is entirely needed for pairs.
    exact fun lt => (lt.ne e).elim
  obtain ⟨x,xr,top⟩ := R.exists_max_image (u i) (card_pos.mp (by omega))
  have ne : f i ≠ x := fun h => reg (h ▸ xr)
  have sz : ({f i,x} : Bag m).card = 2 := by simp [ne]
  have val : EfxTwin.V (u i) {f i,x} = u i (f i) + u i x := by
    simp [EfxTwin.V,additive_valuation,ne]
  refine ⟨{f i,x},R.erase x,erase_subset _ _,?_,?_,by simp [xr],sz.le,fun _ => sz,?_,?_,?_⟩
  · simp [reg,ne]
  · ext y
    simp only [mem_union,mem_insert,mem_singleton,mem_erase]
    grind
  · rw [card_erase_of_mem xr]
    omega
  · intro y
    rw [val]
    exact (best i y).trans (le_add_of_nonneg_right (hu i x))
  intro _ A sub h
  obtain ⟨y,z,d,rfl⟩ := card_eq_two.mp h
  rw [val]
  have zr := mem_of_mem_erase (sub (show z ∈ ({y,z} : Bag m) by simp))
  simpa [EfxTwin.V,additive_valuation,d] using add_le_add (best i y) (top z zr)

lemma emptyBuffer (hu : ∀ i g, 0 ≤ u i g) (pair : Small u f) (C : Finset (Fin n))
    (R W : Bag m) (reg : ∀ i, ∀ x ∈ R, Safe u f i x) (dim : R.card = 2*C.card) :
    Plan u f C R W 0 C.card := by
  obtain ⟨X,L,p⟩ := EfxTail.pick u C R 2 dim.ge
  have e : L = ∅ := card_eq_zero.mp (by have := p.count; omega)
  refine ⟨X,∅,?_,?_,empty_subset _,?_,?_,.inl ⟨rfl,rfl⟩⟩
  · intro i ic
    obtain ⟨s,t,_⟩ := p.seat _ ic
    exact ⟨s,.inl t.le,fun x ne => paySafe pair i x ne _ t⟩
  · intro i ic j jc ne
    refine ⟨p.apart _ ic _ jc ne,easy (hu i) (p.seat _ jc).2.1.le ?_⟩
    exact fun _ x hx => paySafe pair i x (reg i x ((p.seat _ jc).1 hx)) _ (p.seat _ ic).2.1
  · intro i _
    exact ⟨disjoint_empty_left _,sum_le_sum_of_subset_of_nonneg (empty_subset _)
      (fun x _ _ => hu i x)⟩
  intro x xr
  simpa only [e] using p.full x xr

end EfxFavorite
open Finset EfxTwin EfxFavorite

theorem efx_favorite_representatives {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → Fin m)
    (C D : Finset (Fin n)) (R W : Bag m) (b : ℕ)
    (hu : ∀ i g, 0 ≤ u i g) (best : ∀ i x, u i x ≤ u i (f i)) (pair : Small u f)
    (sep : Disjoint D C) (inj : Set.InjOn f ↑D)
    (cross : ∀ i ∈ D, ∀ j ∈ C, Safe u f j (f i)) (keep : ∀ i ∈ D, f i ∉ R) (reg : ∀ i, ∀ x ∈ R, Safe u f i x)
    (bs : b ≤ 1) (lo : 2*C.card ≤ R.card) (hi : R.card ≤ D.card+3*C.card+b)
    (up : b = 1 → R.card = D.card+3*C.card+1)
    (buf : 2*C.card < R.card → W = R) :
    Plan u f (D ∪ C) (D.image f ∪ R) W b C.card := by
  classical
  induction D using Finset.induction_on generalizing R W with
  | empty =>
    simp only [card_empty, zero_add] at hi up
    simp only [empty_union, image_empty]
    rcases lo.eq_or_lt with e|lt
    · have z : b = 0 := by omega
      rw [z]
      exact emptyBuffer hu pair C R W reg e.symm
    rw [buf lt]
    exact endgame hu pair C R reg b bs lo hi up
  | @insert i D id ih =>
    rw [card_insert_of_notMem id] at hi up
    have out : i ∉ D ∪ C := fun h => (mem_union.mp h).elim id
      (disjoint_left.mp sep (mem_insert_self i D))
    have distinct (j) (h : j ∈ D) : f j ≠ f i := fun e =>
      id ((inj (mem_insert_of_mem h) (mem_insert_self i D) e) ▸ h)
    obtain ⟨P,Q,qr,dis,split,pq,sz,ps,dim,single,two⟩ := repChoice hu best i R (keep _ (mem_insert_self _ _)) _ lo
    let L : Bag m := if 2*C.card < R.card then Q else ∅
    have lq : L ⊆ Q := by simp only [L];split <;> simp
    have lw : L ⊆ W := by
      unfold L
      split
      next t => rwa [buf t]
      exact empty_subset _
    have diff (j) (h : j ∈ D ∪ C) (x) (hx : x ∈ P) : Safe u f j x := by
      rcases mem_insert.mp (pq hx) with rfl|xr
      · rcases mem_union.mp h with jd|jc
        · exact .inl (distinct j jd).symm
        exact cross i (mem_insert_self _ _) _ jc
      exact reg _ _ xr
    have apart : Disjoint P (D.image f ∪ Q) := by
      refine disjoint_union_right.mpr ⟨disjoint_right.mpr ?_,dis⟩
      intro x hx
      obtain ⟨j,jd,rfl⟩ := mem_image.mp hx
      exact fun h => (mem_insert.mp (pq h)).elim (distinct j jd)
        (keep _ (mem_insert_of_mem jd))
    have next := ih Q L (sep.mono_left (subset_insert _ _))
      (fun _ j _ k => inj (mem_insert_of_mem j) (mem_insert_of_mem k))
      (fun j h => cross j (mem_insert_of_mem h))
      (fun j h t => keep j (mem_insert_of_mem h) (qr t))
      (fun j x h => reg j x (qr h)) (by omega) (by omega)
      (fun be => by have := up be; omega)
      (fun lt => if_pos (show 2*C.card < R.card by omega))
    have eq : (insert i D).image f ∪ R = P ∪ (D.image f ∪ Q) := by
      rw [image_insert, insert_union, union_comm (D.image f) R, ← insert_union, ← split]
      ac_rfl
    rw [insert_union,eq]
    refine extend hu out (lq.trans subset_union_right) lw apart sz (fun _ => diff)
      (fun x _ => single x) (fun x _ => single x) ?_ (fun e ce => ⟨ce,ps (by omega),single⟩) next
    intro A al t
    by_cases lt : 2*C.card < R.card
    · exact two lt A (al.trans lq) t
    simp only [L,if_neg lt,subset_empty] at al
    simp [al] at t
