import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_two_three_tail

Topic: fair_division   Node: ddc8a5ef7434

Provenance: helper lemma. OP-7, IN-4034. Steps 84, 86 and 87, with the earlier column test. Compare arXiv:2001.09838 Theorem 4.4 for ratio at most two, arXiv:2612.45371 Sections 4 and 7 and the n+5 result at https://github.com/jb11206/EFX_five-more-goods-than-agents. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103203, 103209 and 103251.

On a group C of agents with at least twice and at most three times its size plus one regular goods, suppose values are nonnegative and every pair of regular goods covers every regular singleton in every group row. Exclude the case of a single good and no agents. Then a disjoint EFX allocation of pairs and triples exists covering everything if the count is at most three times the group size. At one more it has a pool of two, affordable by everyone, with a common recipient holding a pair at which either unused good can be inserted separately.
-/

set_option maxHeartbeats 1400000
open Finset EfxTwin
set_option maxHeartbeats 1200000
namespace EfxTail
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {C D : Finset (Fin n)}
  {R Q L M U : Bag m} {k : ℕ} {X Y : Fin n → Bag m}

structure Pick (u : Fin n → Fin m → ℝ) (C : Finset (Fin n)) (R : Bag m)
    (k : ℕ) (X : Fin n → Bag m) (L : Bag m) : Prop where
  sub : L ⊆ R
  count : L.card + k*C.card = R.card
  seat : ∀ i ∈ C, X i ⊆ R ∧ (X i).card = k ∧ Disjoint (X i) L
  apart : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (X i) (X j)
  full : ∀ x ∈ R, x ∈ L ∨ ∃ i ∈ C, x ∈ X i
  best : ∀ i ∈ C, ∀ S : Bag m, S ⊆ L → S.card = k →
    EfxTwin.V (u i) S ≤ EfxTwin.V (u i) (X i)

lemma pick (u : Fin n → Fin m → ℝ) (C : Finset (Fin n)) (R : Bag m)
    (k : ℕ) (size : k*C.card ≤ R.card) :
    ∃ X L, Pick u C R k X L := by
  classical
  induction C using Finset.induction_on generalizing R with
  | empty => exact ⟨fun _ => ∅,R,Subset.rfl,by simp,by simp,by simp,
      fun _ h => .inl h,by simp⟩
  | @insert i C ic ih =>
    rw [card_insert_of_notMem ic,Nat.mul_succ] at size
    obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (s:=R) (n:=k) (by omega)
    obtain ⟨A,ha,top⟩ := (powersetCard k R).exists_max_image (EfxTwin.V (u i))
      ⟨S,mem_powersetCard.mpr ⟨sub,sz⟩⟩
    obtain ⟨ar,ak⟩ := mem_powersetCard.mp ha
    have rest : (R \ A).card = R.card-k := by rw [card_sdiff_of_subset ar,ak]
    obtain ⟨X,L,r⟩ := ih (R \ A) (by omega)
    let Y (j) := if j = i then A else X j
    have atI : Y i = A := if_pos rfl
    have old (j) (jc : j ∈ C) : Y j = X j := if_neg (fun e : j = i => ic (e ▸ jc))
    have out : Disjoint A (R \ A) :=
      disjoint_right.mpr fun _ h => (mem_sdiff.mp h).2
    refine ⟨Y,L,r.sub.trans sdiff_subset,?_,?_,?_,?_,?_⟩
    · rw [card_insert_of_notMem ic,Nat.mul_succ]
      have := r.count
      omega
    · intro j hj
      rcases mem_insert.mp hj with rfl|jc
      · rw [atI]
        exact ⟨ar,ak,out.mono_right r.sub⟩
      rw [old _ jc]
      exact ⟨(r.seat _ jc).1.trans sdiff_subset,(r.seat _ jc).2⟩
    · intro a ac b bc ne
      rcases mem_insert.mp ac with rfl|am <;> rcases mem_insert.mp bc with rfl|bm
      · exact (ne rfl).elim
      · rw [atI,old _ bm]
        exact out.mono_right (r.seat _ bm).1
      · rw [old _ am,atI]
        exact (out.mono_right (r.seat _ am).1).symm
      rw [old _ am,old _ bm]
      exact r.apart _ am _ bm ne
    · intro x xr
      by_cases xa : x ∈ A
      · exact .inr ⟨i,mem_insert_self _ _,by rw [atI];exact xa⟩
      rcases r.full _ (mem_sdiff.mpr ⟨xr,xa⟩) with h|⟨j,jc,h⟩
      · exact .inl h
      exact .inr ⟨j,mem_insert_of_mem jc,by rw [old _ jc];exact h⟩
    intro j jc T tl tk
    rcases mem_insert.mp jc with rfl|jc
    · rw [atI]
      exact top _ (mem_powersetCard.mpr ⟨tl.trans (r.sub.trans sdiff_subset),tk⟩)
    rw [old _ jc]
    exact r.best _ jc T tl tk

def Late (Q L W : Bag m) := W ⊆ Q ∧ W.card = 2 ∧ ∃ x ∈ W, x ∈ L

def Priced (v : Fin m → ℝ) (Q L S : Bag m) :=
  ∀ W, Late Q L W → EfxTwin.V v W ≤ EfxTwin.V v S

def Ready (Q L S : Bag m) :=
  ∀ W : Bag m, W ⊆ S → W.card = 2 → Late Q L W

lemma twoLate {W : Bag m} (p : Late Q L W) :
    ∃ x ∈ L, ∃ y ∈ Q, x ≠ y ∧ W = {x,y} := by
  obtain ⟨wq,sz,x,xw,xl⟩ := p
  obtain ⟨y,ey⟩ := card_eq_one.mp (show (W.erase x).card = 1 by
    rw [card_erase_of_mem xw,sz])
  have h := mem_erase.mp (show y ∈ W.erase x by simp [ey])
  exact ⟨x,xl,y,wq h.2,h.1.symm,by rw [← insert_erase xw,ey]⟩

lemma lateOf {S : Bag m} {x : Fin m} (sub : S ⊆ Q)
    (rest : ∀ y ∈ S, y ≠ x → y ∈ L) : Ready Q L S := by
  intro W ws sz
  refine ⟨ws.trans sub,sz,?_⟩
  obtain ⟨a,am,b,bm,ne⟩ := one_lt_card.mp (show 1 < W.card by omega)
  by_cases e : a = x
  · exact ⟨b,bm,rest _ (ws bm) (by rw [← e];exact ne.symm)⟩
  exact ⟨a,am,rest _ (ws am) e⟩

lemma passPair {v : Fin m → ℝ} {S T : Bag m}
    (hu : ∀ x, 0 ≤ v x)
    (pair : ∀ x ∈ R, ∀ P : Bag m, P ⊆ R → P.card = 2 → v x ≤ EfxTwin.V v P)
    (sub : S ⊆ R) (lo : 2 ≤ S.card) (tr : T ⊆ R) (size : T.card = 2) : Pass v S T := by
  intro x hx
  obtain ⟨y,eq⟩ := card_eq_one.mp (show (T.erase x).card = 1 by
    rw [card_erase_of_mem hx,size])
  have yr := tr (mem_erase.mp (show y ∈ T.erase x by simp [eq])).2
  obtain ⟨P,ps,sz⟩ := exists_subset_card_eq lo
  rw [eq,EfxTwin.V,additive_valuation,sum_singleton]
  exact (pair _ yr P (ps.trans sub) sz).trans
    (sum_le_sum_of_subset_of_nonneg ps (fun _ _ _ => hu _))

lemma passThree {v : Fin m → ℝ} {S T : Bag m} (p : Priced v Q L S)
    (ready : Ready Q L T) (sz : T.card = 3) : Pass v S T :=
  fun x hx => p _ (ready _ (erase_subset _ _) (by rw [card_erase_of_mem hx,sz]))

structure Layer (u : Fin n → Fin m → ℝ) (D : Finset (Fin n))
    (Q L M R U : Bag m) (Z : Fin n → Bag m) : Prop where
  left : U ⊆ M
  seat : ∀ i ∈ D, Z i ⊆ Q ∧ (Z i).card = 3 ∧ Disjoint U (Z i) ∧
    Priced (u i) R L (Z i) ∧ Ready R L (Z i)
  apart : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (Z i) (Z j)
  full : ∀ x ∈ Q, x ∈ L \ M ∨ x ∈ U ∨ ∃ i ∈ D, x ∈ Z i
  miss : ∀ x ∈ L \ M, ∀ i ∈ D, x ∉ Z i

lemma triples {A : Bag m}
    (pair : ∀ i ∈ D, ∀ x ∈ A, ∀ P : Bag m, P ⊆ A → P.card = 2 → u i x ≤ EfxTwin.V (u i) P)
    (f : Pick u D Q 1 X L) (g : Pick u D M 2 Y U)
    (ml : M ⊆ L) (qr : Q ⊆ R) (ra : R ⊆ A) :
    Layer u D Q L M R U (fun i => X i ∪ Y i) := by
  have late (i) (h : i ∈ D) : Y i ⊆ L := (g.seat i h).1.trans ml
  have cross (i) (h : i ∈ D) (j) (a : j ∈ D) : Disjoint (X i) (Y j) :=
    (f.seat i h).2.2.mono_right (late j a)
  refine ⟨g.sub,?_,?_,?_,?_⟩
  · intro i h
    have iq := (f.seat i h).1
    have yq := (late i h).trans f.sub
    have both : X i ∪ Y i ⊆ Q := union_subset iq yq
    refine ⟨both,?_,?_,?_,?_⟩
    · rw [card_union_of_disjoint (cross i h i h),(f.seat i h).2.1,(g.seat i h).2.1]
    · exact disjoint_union_right.mpr ⟨((f.seat i h).2.2.mono_right
        (g.sub.trans ml)).symm,(g.seat i h).2.2.symm⟩
    · intro W hw
      obtain ⟨x,xl,y,yr,ne,rfl⟩ := twoLate hw
      have a := f.best i h {x} (singleton_subset_iff.mpr xl) (card_singleton _)
      have b := pair i h y (ra yr) (Y i) (yq.trans (qr.trans ra)) (g.seat i h).2.1
      simp only [EfxTwin.V,additive_valuation,sum_singleton] at a
      unfold EfxTwin.V additive_valuation
      rw [sum_pair ne,sum_union (cross i h i h)]
      exact add_le_add a b
    obtain ⟨x,eq⟩ := card_eq_one.mp (f.seat i h).2.1
    apply lateOf (x:=x) (both.trans qr)
    intro y hy ne
    exact late _ h ((mem_union.mp hy).resolve_left (by simp [eq,ne]))
  · intro i a j b ne
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨f.apart i a j b ne,cross i a j b⟩,disjoint_union_right.mpr
      ⟨(cross j b i a).symm,g.apart i a j b ne⟩⟩
  · intro x xq
    rcases f.full x xq with xl|⟨i,a,h⟩
    · by_cases xm : x ∈ M
      · rcases g.full x xm with xu|⟨i,a,h⟩
        · exact .inr (.inl xu)
        exact .inr (.inr ⟨i,a,mem_union_right _ h⟩)
      exact .inl (mem_sdiff.mpr ⟨xl,xm⟩)
    exact .inr (.inr ⟨i,a,mem_union_left _ h⟩)
  intro x hx i a h
  rcases mem_union.mp h with m|m
  · exact disjoint_left.mp (f.seat i a).2.2 m (mem_sdiff.mp hx).1
  exact (mem_sdiff.mp hx).2 ((g.seat i a).1 m)

def Done (u : Fin n → Fin m → ℝ) (C : Finset (Fin n)) (R : Bag m) :=
  ∃ (X : Fin n → Bag m) (U : Bag m),
    (∀ i ∈ C, X i ⊆ R ∧ 2 ≤ (X i).card ∧ (X i).card ≤ 3) ∧
    (∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (X i) (X j) ∧ Pass (u i) (X i) (X j)) ∧
    U ⊆ R ∧ (∀ i ∈ C, Disjoint U (X i) ∧ EfxTwin.V (u i) U ≤ EfxTwin.V (u i) (X i)) ∧
    (∀ g ∈ R, g ∈ U ∨ ∃ i ∈ C, g ∈ X i) ∧
    ((R.card ≤ 3*C.card ∧ U = ∅) ∨ (3*C.card < R.card ∧ U.card = 2 ∧ ∃ j ∈ C,
      (X j).card = 2 ∧ ∀ g ∈ U, ∀ i ∈ C, i ≠ j → Pass (u i) (X i) (insert g (X j))))

lemma basic (u : Fin n → Fin m → ℝ) (C : Finset (Fin n)) (R : Bag m)
    (hu : ∀ i g, 0 ≤ u i g)
    (pair : ∀ i ∈ C, ∀ x ∈ R, ∀ P : Bag m, P ⊆ R → P.card = 2 → u i x ≤ EfxTwin.V (u i) P)
    (lo : 2*C.card ≤ R.card) (hi : R.card ≤ 3*C.card) : Done u C R := by
  classical
  obtain ⟨D,dc,ds⟩ := exists_subset_card_eq (s:=C) (n:=3*C.card-R.card) (by omega)
  let T := C \ D
  have ts : T.card = C.card-D.card := card_sdiff_of_subset dc
  have tc : T ⊆ C := sdiff_subset
  obtain ⟨P,Q,p⟩ := pick u D R 2 (by omega)
  have qs := p.count
  obtain ⟨X,L,f⟩ := pick u T Q 1 (by omega)
  have ls := f.count
  obtain ⟨Y,U,g⟩ := pick u T L 2 (by omega)
  have emp : U = ∅ := card_eq_zero.mp (by have := g.count;omega)
  let Z (i) := X i ∪ Y i
  have z : Layer u T Q L L Q U Z :=
    triples (fun i h => pair i (tc h)) f g Subset.rfl Subset.rfl p.sub
  let W (i : Fin n) := if i ∈ D then P i else Z i
  have wp (i) (h : i ∈ D) : W i = P i := if_pos h
  have wz (i) (h : i ∈ T) : W i = Z i := if_neg (mem_sdiff.mp h).2
  have kind (i) (ic : i ∈ C) : i ∈ D ∨ i ∈ T :=
    or_iff_not_imp_left.mpr fun h => mem_sdiff.mpr ⟨ic,h⟩
  have ok (i) (ic : i ∈ C) : W i ⊆ R ∧ 2 ≤ (W i).card ∧ (W i).card ≤ 3 ∧
      Priced (u i) Q L (W i) := by
    rcases kind _ ic with h|h
    · rw [wp i h]
      refine ⟨(p.seat _ h).1,by rw [(p.seat _ h).2.1],by rw [(p.seat _ h).2.1];omega,?_⟩
      exact fun A a => p.best i h A a.1 a.2.1
    rw [wz i h]
    obtain ⟨sub,sz,_,pr,_⟩ := z.seat i h
    exact ⟨sub.trans p.sub,by omega,sz.le,pr⟩
  have cross (i) (a : i ∈ D) (j) (b : j ∈ T) : Disjoint (P i) (Z j) :=
    (p.seat _ a).2.2.mono_right (z.seat _ b).1
  refine ⟨W,∅,fun i h => ⟨(ok i h).1,(ok i h).2.1,(ok i h).2.2.1⟩,
    ?_,empty_subset _,?_,?_,.inl ⟨hi,rfl⟩⟩
  · intro i ic j jc ne
    refine ⟨?_,?_⟩
    · rcases kind _ ic with a|a <;> rcases kind _ jc with b|b
      · rw [wp i a,wp j b];exact p.apart i a j b ne
      · rw [wp i a,wz j b];exact cross i a j b
      · rw [wz i a,wp j b];exact (cross j b i a).symm
      rw [wz i a,wz j b];exact z.apart i a j b ne
    rcases kind _ jc with b|b
    · rw [wp j b]
      exact passPair (hu i) (pair _ ic) (ok i ic).1 (ok i ic).2.1
        (p.seat j b).1 (p.seat j b).2.1
    rw [wz j b]
    exact passThree (ok i ic).2.2.2 (z.seat j b).2.2.2.2 (z.seat j b).2.1
  · intro i _
    refine ⟨by simp,?_⟩
    rw [EfxTwin.V,additive_valuation,sum_empty]
    exact sum_nonneg (fun _ _ => hu _ _)
  intro x xr
  right
  rcases p.full _ xr with xq|⟨i,h,hx⟩
  · rcases z.full _ xq with h|h|⟨i,h,hx⟩
    · exact ((mem_sdiff.mp h).2 (mem_sdiff.mp h).1).elim
    · simp [emp] at h
    exact ⟨i,tc h,by rw [wz i h];exact hx⟩
  exact ⟨i,dc h,by rw [wp i h];exact hx⟩

lemma excess (u : Fin n → Fin m → ℝ) (C : Finset (Fin n)) (R : Bag m)
    (hu : ∀ i g, 0 ≤ u i g)
    (pair : ∀ i ∈ C, ∀ x ∈ R, ∀ P : Bag m, P ⊆ R → P.card = 2 → u i x ≤ EfxTwin.V (u i) P)
    (ex : R.card = 3*C.card+1) (ne : C.Nonempty) : Done u C R := by
  classical
  obtain ⟨a,ac⟩ := ne
  obtain ⟨x,xr,first⟩ := R.exists_max_image (u a) (card_pos.mp (by omega))
  let T := C.erase a
  let Q := R.erase x
  have ts : T.card = C.card-1 := card_erase_of_mem ac
  have tc : T ⊆ C := erase_subset _ _
  have qs : Q.card = R.card-1 := card_erase_of_mem xr
  have qr : Q ⊆ R := erase_subset _ _
  have nx : x ∉ Q := notMem_erase _ _
  have cp := card_pos.mpr (show C.Nonempty from ⟨a,ac⟩)
  obtain ⟨X,L,f⟩ := pick u T Q 1 (by omega)
  have ls := f.count
  obtain ⟨y,yl,second⟩ := L.exists_max_image (u a) (card_pos.mp (by omega))
  let M := L.erase y
  have ms : M.card = L.card-1 := card_erase_of_mem yl
  have ml : M ⊆ L := erase_subset _ _
  have ny : y ∉ M := notMem_erase _ _
  obtain ⟨Y,U,g⟩ := pick u T M 2 (by omega)
  have us : U.card = 2 := by have := g.count;omega
  have ul := g.sub.trans ml
  have lr := f.sub.trans qr
  let Z (i) := X i ∪ Y i
  have z : Layer u T Q L M R U Z :=
    triples (fun i h => pair i (tc h)) f g ml qr Subset.rfl
  let P : Bag m := {x,y}
  have xy : x ≠ y := fun e => nx (e.symm ▸ f.sub yl)
  have ps : P.card = 2 := by simp [P,xy]
  have pr : P ⊆ R := insert_subset xr (singleton_subset_iff.mpr (lr yl))
  have premium : Priced (u a) R L P := by
    intro S hl
    obtain ⟨p,pl,q,qr',pq,rfl⟩ := twoLate hl
    unfold P EfxTwin.V additive_valuation
    rw [sum_pair pq,sum_pair xy,add_comm (u a p)]
    exact add_le_add (first _ qr') (second _ pl)
  have far (i) (h : i ∈ T) : Disjoint P (Z i) := by
    unfold P
    rw [disjoint_insert_left,disjoint_singleton_left]
    exact ⟨fun hx => nx ((z.seat i h).1 hx),z.miss _ (mem_sdiff.mpr ⟨yl,ny⟩) i h⟩
  let W (i : Fin n) := if i = a then P else Z i
  have wa : W a = P := if_pos rfl
  have wz (i) (h : i ∈ T) : W i = Z i := if_neg (mem_erase.mp h).1
  have kind (i) (ic : i ∈ C) : i = a ∨ i ∈ T :=
    or_iff_not_imp_left.mpr fun h => mem_erase.mpr ⟨h,ic⟩
  have away : Disjoint U P := by
    unfold P
    rw [disjoint_insert_right,disjoint_singleton_right]
    exact ⟨fun h => nx (f.sub (ul h)),fun h => ny (g.sub h)⟩
  have ok (i) (ic : i ∈ C) : W i ⊆ R ∧ 2 ≤ (W i).card ∧ (W i).card ≤ 3 ∧
      Priced (u i) R L (W i) ∧ Disjoint U (W i) := by
    rcases kind _ ic with rfl|h
    · rw [wa]
      exact ⟨pr,ps.ge,by omega,premium,away⟩
    rw [wz i h]
    obtain ⟨sub,sz,du,v,_⟩ := z.seat i h
    exact ⟨sub.trans qr,by omega,sz.le,v,du⟩
  have lu : Late R L U := by
    obtain ⟨g,gu⟩ := card_pos.mp (show 0 < U.card by omega)
    exact ⟨ul.trans lr,us,g,gu,ul gu⟩
  refine ⟨W,U,fun i h => ⟨(ok i h).1,(ok i h).2.1,(ok i h).2.2.1⟩,
    ?_,lu.1,fun i h => ⟨(ok i h).2.2.2.2,(ok i h).2.2.2.1 _ lu⟩,
    ?_,.inr ⟨by omega,us,a,ac,by rw [wa,ps],?_⟩⟩
  · intro i ic j jc diff
    refine ⟨?_,?_⟩
    · rcases kind _ ic with rfl|a' <;> rcases kind _ jc with rfl|b
      · exact (diff rfl).elim
      · rw [wa,wz j b];exact far j b
      · rw [wz i a',wa];exact (far i a').symm
      rw [wz i a',wz j b];exact z.apart i a' j b diff
    rcases kind _ jc with rfl|b
    · rw [wa]
      exact passPair (hu i) (pair _ ic) (ok i ic).1 (ok i ic).2.1 pr ps
    rw [wz j b]
    exact passThree (ok i ic).2.2.2.1 (z.seat j b).2.2.2.2 (z.seat j b).2.1
  · intro p pm
    by_cases px : p = x
    · exact .inr ⟨a,ac,by rw [wa,px];exact mem_insert_self _ _⟩
    by_cases py : p = y
    · exact .inr ⟨a,ac,by rw [wa,py];exact mem_insert_of_mem (mem_singleton_self _)⟩
    rcases z.full p (mem_erase.mpr ⟨px,pm⟩) with h|h|⟨i,it,hi⟩
    · exact ((mem_sdiff.mp h).2 (mem_erase.mpr ⟨py,(mem_sdiff.mp h).1⟩)).elim
    · exact .inl h
    exact .inr ⟨i,tc it,by rw [wz i it];exact hi⟩
  intro p pu i ic _
  rw [wa]
  refine passThree (ok i ic).2.2.2.1 ?_ ?_
  · refine lateOf (x:=x) (insert_subset (lu.1 pu) pr) ?_
    intro b h bx
    rcases mem_insert.mp h with rfl|h
    · exact ul pu
    rw [mem_singleton.mp ((mem_insert.mp h).resolve_left bx)]
    exact yl
  rw [card_insert_of_notMem (disjoint_left.mp away pu),ps]

end EfxTail

theorem efx_two_three_tail {n m : ℕ} (u : Fin n → Fin m → ℝ) (C : Finset (Fin n)) (R : Bag m)
    (hu : ∀ i g, 0 ≤ u i g)
    (pair : ∀ i ∈ C, ∀ x ∈ R, ∀ P : Bag m, P ⊆ R → P.card = 2 → u i x ≤ EfxTwin.V (u i) P)
    (lo : 2*C.card ≤ R.card) (hi : R.card ≤ 3*C.card+1) (extra : 3*C.card < R.card → C.Nonempty) :
    ∃ (X : Fin n → Bag m) (U : Bag m),
      (∀ i ∈ C, X i ⊆ R ∧ 2 ≤ (X i).card ∧ (X i).card ≤ 3) ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (X i) (X j) ∧ Pass (u i) (X i) (X j)) ∧
      U ⊆ R ∧ (∀ i ∈ C, Disjoint U (X i) ∧ EfxTwin.V (u i) U ≤ EfxTwin.V (u i) (X i)) ∧
      (∀ g ∈ R, g ∈ U ∨ ∃ i ∈ C, g ∈ X i) ∧
      ((R.card ≤ 3*C.card ∧ U = ∅) ∨ (3*C.card < R.card ∧ U.card = 2 ∧ ∃ j ∈ C,
        (X j).card = 2 ∧ ∀ g ∈ U, ∀ i ∈ C, i ≠ j → Pass (u i) (X i) (insert g (X j)))) := by
  rcases le_or_gt R.card (3*C.card) with h|h
  · exact EfxTail.basic u C R hu pair lo h
  exact EfxTail.excess u C R hu pair (by omega) (extra h)
