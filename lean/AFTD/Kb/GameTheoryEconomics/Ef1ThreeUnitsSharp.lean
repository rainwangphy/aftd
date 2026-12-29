import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1MidpointTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1ThreeUnitsSplit
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1EnvelopeTransfer
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_three_units_sharp

Topic: fair_division   Node: 2f9448fbae42

Provenance: original. Related work: For ef1_four_vacancy_second_round, OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three agents. See also the common ranking result https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/.

For every n at least three, consider n natural-valued observers agreeing on empty and integer intervals enclosing their scores separately on every bundle. If the sum of interval widths is at most three, there is one reference score such that on every full partition into n slots and a designated spare there is a permutation preserving all EF1 comparisons won separately by the reference score on each occupied slot, against every slot including the spare. For total width four this can fail on 3n+3 items even when the observers have a full assignment with no raw envy against any slot including its spare. The threshold concerns comparison inheritance, leaving existence alone unrestricted.
-/

namespace EfInherit
open EfVacant Finset
variable {m n : ℕ}

def Full (A : Fin n → Bag m) (S : Bag m) :=
  (∀ j k, j ≠ k → Disjoint (A j) (A k)) ∧ (∀ j, Disjoint (A j) S) ∧
    ∀ g, g ∈ S ∨ ∃ j, g ∈ A j

/-- The spare is prescribed along with the partition. A single permutation
has to retain all the comparisons that pass under the reference score. -/
def Transfers (v : Fin n → Bag m → ℕ) (w : Bag m → ℝ) :=
  ∀ A S, Full A S → ∃ p : Equiv.Perm (Fin n), ∀ i Y,
    (Y = S ∨ ∃ j, A j = Y) → Test w (A (p i)) Y → Test (v i) (A (p i)) Y

lemma within {w : Bag m → ℝ} {v : Fin n → Bag m → ℕ} (ok : Transfers v w)
    (A : Fin n → Bag m) (sep : ∀ j k, j ≠ k → Disjoint (A j) (A k)) :
    ∃ p : Equiv.Perm (Fin n), ∀ i j, Test w (A (p i)) (A j) → Test (v i) (A (p i)) (A j) := by
  classical
  let S := univ.filter fun x => ¬ ∃ j, x ∈ A j
  have full : Full A S := by
    refine ⟨sep,fun j => disjoint_left.mpr (fun x h e => (mem_filter.mp e).2 ⟨j,h⟩),?_⟩
    intro g
    by_cases h : ∃ j, g ∈ A j
    · exact .inr h
    exact .inl (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨p,hp⟩ := ok A S full
  exact ⟨p,fun i j => hp i _ (.inr ⟨j,rfl⟩)⟩

/-- X is a pair and Y is X plus one item. -/
def score (X Y : Bag m) (i : Fin n) (T : Bag m) : ℕ :=
  if T = X then (if i.val = 0 then 4 else 2)
  else if T = Y then (if i.val = 0 then 0 else 2)
  else if T = ∅ then 1 else if T.card = 1 then 5 else if T ⊆ Y then 2 else 3

variable {X Y : Bag m}

lemma losses (hx : X.card = 2) (hy : Y.card = 3) (sub : X ⊆ Y)
    (i : Fin n) :
    (i.val = 0 → ∀ A : Bag m, 3 ≤ A.card → Disjoint A X → ¬ Test (score X Y i) A X) ∧
    (i.val ≠ 0 → ¬ Test (score X Y i) ∅ Y) ∧
    (i.val = 0 → ∀ b, b ∉ Y → ¬ Test (score X Y i) Y {b}) ∧
    (i.val ≠ 0 → ∀ Z : Bag m, Z.card = 3 → Disjoint Z Y → ¬ Test (score X Y i) Y Z) := by
  have xy : X ≠ Y := by intro e; rw [e] at hx; omega
  have ec : score X Y i ∅ = 1 := by
    have x : ∅ ≠ X := by intro e; rw [← e,card_empty] at hx; omega
    have y : ∅ ≠ Y := by intro e; rw [← e,card_empty] at hy; omega
    simp [score,x,y]
  have single (T : Bag m) (h : T.card = 1) : score X Y i T = 5 := by
    have x : T ≠ X := by intro e; rw [e] at h; omega
    have y : T ≠ Y := by intro e; rw [e] at h; omega
    have z : T ≠ ∅ := by intro e; rw [e,card_empty] at h; omega
    simp [score,x,y,z,h]
  have pair (T : Bag m) (h : T.card = 2) (s : T ⊆ Y) :
      score X Y i T = if T = X ∧ i.val = 0 then 4 else 2 := by
    have y : T ≠ Y := by intro e; rw [e] at h; omega
    have z : T ≠ ∅ := by intro e; rw [e,card_empty] at h; omega
    by_cases e : T = X
    · simp [score,e]
    simp [score,e,y,z,h,s]
  have valY : score X Y i Y = if i.val = 0 then 0 else 2 := by simp [score,xy.symm]
  have eraseY (g) (h : g ∈ Y) := pair _ (show (Y.erase g).card = 2 by
    rw [card_erase_of_mem h,hy]) (erase_subset _ _)
  have outside (T : Bag m) (sz : 2 ≤ T.card) (ds : Disjoint T Y) : score X Y i T = 3 := by
    have ne : T ≠ ∅ := by intro e; rw [e,card_empty] at sz; omega
    have t : ¬ T ⊆ Y := fun h => ne (disjoint_self.mp (ds.mono_right h))
    have x : T ≠ X := fun e => t (e ▸ sub)
    have y : T ≠ Y := fun e => t e.subset
    simp [score,x,y,ne,t,show T.card ≠ 1 by omega]
  refine ⟨?_,?_,?_,?_⟩
  · intro zi A big sep
    have low (T : Bag m) (h : Short T A) : score X Y i T < 4 := by
      have sz : 2 ≤ T.card := by
        rcases h with rfl|⟨g,hg,rfl⟩
        · omega
        rw [card_erase_of_mem hg]; omega
      -- For A outside X, its short versions cannot equal X.
      have tx : T ≠ X := by
        intro e
        have tt := sep.mono_left (EfEnvelope.subshort h)
        rw [e] at tt
        have : X = ∅ := disjoint_self.mp tt
        rw [this,card_empty] at hx
        omega
      simp only [score,if_neg tx,if_neg (show T.card ≠ 1 by omega)]
      split_ifs <;> omega
    have top (T : Bag m) (h : Short T X) : 4 ≤ score X Y i T := by
      rcases h with rfl|⟨g,hg,rfl⟩
      · simp [score,zi]
      rw [single _ (by rw [card_erase_of_mem hg,hx])]
      decide
    rintro h
    rcases h with h|⟨g,hg,h⟩
    · exact (low _ (.inl rfl)).not_ge ((top _ (.inl rfl)).trans h)
    have sh (R : Bag m) : Short (R.erase g) R := by
      by_cases gR : g ∈ R
      · exact .inr ⟨g,gR,rfl⟩
      exact .inl (erase_eq_of_notMem gR)
    exact (low _ (sh A)).not_ge ((top _ (sh X)).trans h)
  · intro nz h
    rw [test_iff (disjoint_empty_left _)] at h
    rcases h with ⟨T,t,h⟩|⟨T,t,h⟩
    · rw [ec] at h
      rcases t with rfl|⟨g,hg,rfl⟩
      · simp [valY,nz] at h
      simp [eraseY g hg,nz] at h
    · rcases t with rfl|⟨g,hg,rfl⟩
      · simp [valY,nz,ec] at h
      simp at hg
  · intro zi b hb h
    rw [test_iff (disjoint_singleton_right.mpr hb)] at h
    have bs := single {b} (card_singleton _)
    rcases h with ⟨T,t,h⟩|⟨T,t,h⟩
    · rcases t with rfl|⟨g,hg,rfl⟩
      · simp [bs,valY,zi] at h
      obtain rfl := mem_singleton.mp hg
      simp [valY,zi,ec] at h
    · rcases t with rfl|⟨g,hg,rfl⟩
      · simp [bs,valY,zi] at h
      rw [bs,eraseY g hg] at h
      split at h <;> omega
  · intro nz Z size sep h
    have z := outside Z (by omega) sep
    rw [test_iff sep.symm] at h
    rcases h with ⟨T,t,h⟩|⟨T,t,h⟩
    · rcases t with rfl|⟨g,hg,rfl⟩
      · simp [z,valY,nz] at h
      have r := outside (Z.erase g) (by rw [card_erase_of_mem hg,size])
        (sep.mono_left (erase_subset _ _))
      simp [r,valY,nz] at h
    · rcases t with rfl|⟨g,hg,rfl⟩
      · simp [z,valY,nz] at h
      simp [z,eraseY g hg,nz] at h


lemma parts (n : ℕ) :
    ∃ (X Y : Bag (3*n+3)) (g : Fin (3*n+3)) (Z : Fin n → Bag (3*n+3)),
      X.card = 2 ∧ Y.card = 3 ∧ g ∈ Y ∧ X = Y.erase g ∧
      (∀ j, (Z j).card = 3) ∧ (∀ j, Disjoint (Z j) Y) ∧ Full Z Y := by
  let e : Fin 3 ⊕ (Fin n × Fin 3) ≃ Fin (3*n+3) :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm]; omega)
  let Y := univ.image fun i : Fin 3 => e (.inl i)
  let Z (j : Fin n) := univ.image fun b : Fin 3 => e (.inr (j,b))
  let g := e (.inl 0)
  have y : Y.card = 3 := by
    unfold Y
    rw [card_image_of_injective _ (by intro a b h; simpa using e.injective h)]
    simp
  have hg : g ∈ Y := mem_image.mpr ⟨0,mem_univ _,rfl⟩
  have z (j) : (Z j).card = 3 := by
    unfold Z
    rw [card_image_of_injective _ (by intro a b h; simpa using e.injective h)]
    simp
  have sep (j) : Disjoint (Z j) Y := by
    apply disjoint_left.mpr
    intro b hb hc
    obtain ⟨s,_,rfl⟩ := mem_image.mp hb
    obtain ⟨t,_,h⟩ := mem_image.mp hc
    have := e.injective h
    contradiction
  refine ⟨Y.erase g,Y,g,Z,by rw [card_erase_of_mem hg,y],y,hg,rfl,z,sep,?_,sep,?_⟩
  · intro j k ne
    apply disjoint_left.mpr
    intro b hb hc
    obtain ⟨s,_,rfl⟩ := mem_image.mp hb
    obtain ⟨t,_,h⟩ := mem_image.mp hc
    have := e.injective h
    simp [ne.symm] at this
  intro b
  obtain ⟨t,rfl⟩ := e.surjective b
  rcases t with i|⟨j,a⟩
  · exact .inl (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  exact .inr ⟨j,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩

lemma obstruction (hn : 3 ≤ n) {g : Fin m} {Z : Fin n → Bag m}
    (hx : X.card = 2) (hy : Y.card = 3) (hg : g ∈ Y) (ex : X = Y.erase g)
    (sz : ∀ j, (Z j).card = 3) (sep : ∀ j, Disjoint (Z j) Y)
    (full : Full Z Y) (w : Bag m → ℝ) : ¬ Transfers (score X Y (n := n)) w := by
  intro ok
  let o : Fin n := ⟨0,by omega⟩
  let a : Fin n := ⟨1,by omega⟩
  let b : Fin n := ⟨2,by omega⟩
  have oa : o ≠ a := by simp [o,a]
  have ob : o ≠ b := by simp [o,b]
  have ab : a ≠ b := by simp [a,b]
  have sub : X ⊆ Y := by rw [ex]; exact erase_subset g Y
  have no := fun i : Fin n => losses hx hy sub i
  let A := fun j => if j = o then insert g (Z j) else Z j
  have ma (t j) : t ∈ A j ↔ t ∈ Z j ∨ t = g ∧ j = o := by
    by_cases e : j = o <;> simp [A,e,or_comm]
  have sx (j) : Disjoint (A j) X := by
    apply disjoint_left.mpr
    intro t ht tx
    rcases (ma _ _).mp ht with h|⟨rfl,_⟩
    · exact disjoint_left.mp (sep j) h (sub tx)
    simp [ex] at tx
  have cov : Full A X := by
    refine ⟨?_,sx,?_⟩
    · intro j k ne
      apply disjoint_left.mpr
      intro t h h'
      rcases (ma _ _).mp h with hj|⟨e,rfl⟩ <;> rcases (ma _ _).mp h' with hk|⟨f,rfl⟩
      · exact disjoint_left.mp (full.1 _ _ ne) hj hk
      · exact disjoint_left.mp (sep _) hj (f ▸ hg)
      · exact disjoint_left.mp (sep _) hk (e ▸ hg)
      · exact ne rfl
    intro t
    rcases full.2.2 t with h|⟨j,h⟩
    · by_cases e : t = g
      · exact .inr ⟨o,(ma _ _).mpr (.inr ⟨e,rfl⟩)⟩
      exact .inl (by rw [ex]; exact mem_erase.mpr ⟨e,h⟩)
    exact .inr ⟨j,(ma _ _).mpr (.inl h)⟩
  obtain ⟨p,hp⟩ := ok A X cov
  let j := p o
  have high : w (Z j) < w X := by
    have sh : Short (Z j) (A j) := by
      by_cases e : j = o
      · have gZ : g ∉ Z j := fun h => disjoint_left.mp (sep j) h hg
        rw [show A j = insert g (Z j) by simp [A,e]]
        exact .inr ⟨g,mem_insert_self _ _,(erase_insert gZ).symm⟩
      exact .inl (by simp [A,e])
    have big : 3 ≤ (A j).card := by
      rw [← sz j]
      exact card_le_card (fun t ht => (ma _ _).mpr (.inl ht))
    by_contra! h
    exact (no o).1 rfl _ big (sx j) (hp o X (.inl rfl)
      ((test_iff (sx j)).mpr (.inr ⟨_,sh,h⟩)))
  have low : w ∅ < w Y := by
    let B := fun i => if i = o then Y else ∅
    obtain ⟨q,hq⟩ := within ok B (by
      intro i k ne
      by_cases u : i = o
      · have t : k ≠ o := by rw [← u]; exact ne.symm
        simp [B,t]
      simp [B,u])
    obtain ⟨i,hi,qi⟩ : ∃ i : Fin n, i.val ≠ 0 ∧ q i ≠ o := by
      by_cases h : q a = o
      · exact ⟨b,by simp [b],fun e => ab (q.injective (h.trans e.symm))⟩
      exact ⟨a,by simp [a],h⟩
    have t := hq i o
    simp only [B,if_neg qi,if_true] at t
    by_contra! he
    exact (no i).2.1 hi (t (.inl he))
  obtain ⟨k,kj⟩ : ∃ k : Fin n, k ≠ j := by
    by_cases e : j = o
    · exact ⟨a,by rw [e]; exact oa.symm⟩
    exact ⟨o,Ne.symm e⟩
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Z k).card by rw [sz]; decide)
  have ty : t ∉ Y := fun h => disjoint_left.mp (sep k) ht h
  have tz : t ∉ Z j := fun h => disjoint_left.mp (full.1 k j kj) ht h
  have ds : Disjoint Y {t} := disjoint_singleton_right.mpr ty
  have dt : Disjoint (Z j) {t} := disjoint_singleton_right.mpr tz
  let C := fun i => if i = o then Y else if i = a then Z j else if i = b then {t} else ∅
  obtain ⟨r,hr⟩ := within ok C (by
    intro i k ne
    unfold C
    split_ifs <;> first
    | exact ds
    | exact ds.symm
    | exact dt
    | exact dt.symm
    | exact sep j
    | exact (sep j).symm
    | exact disjoint_empty_left _
    | exact disjoint_empty_right _
    | (exfalso; apply ne; solve_by_elim [Eq.trans,Eq.symm]))
  obtain ⟨i,hi⟩ := r.surjective o
  have ta := hr i a
  have tb := hr i b
  simp only [hi,C,if_true,if_neg oa.symm,if_neg ob.symm,if_neg ab.symm] at ta tb
  by_cases e : i.val = 0
  · exact (no i).2.2.1 e t ty (tb ((test_iff ds).mpr (.inl
      ⟨∅,.inr ⟨t,mem_singleton_self _,by simp⟩,low.le⟩)))
  exact (no i).2.2.2 e _ (sz _) (sep _) (ta ((test_iff (sep j).symm).mpr
    (.inr ⟨X,.inr ⟨g,hg,ex⟩,high.le⟩)))

end EfInherit

open EfInherit EfVacant Finset in
theorem ef1_three_units_sharp (n : ℕ) (hn : 3 ≤ n) :
    (∀ (m : ℕ) (v : Fin n → Bag m → ℕ) (l d : Bag m → ℕ),
      (∀ i j, v i ∅ = v j ∅) → (∀ i x, l x ≤ v i x ∧ v i x ≤ l x + d x) →
      (∑ x, d x) ≤ 3 → ∃ w, Transfers v w) ∧
    (∃ (v : Fin n → Bag (3*n+3) → ℕ) (l d : Bag (3*n+3) → ℕ),
      (∀ i j, v i ∅ = v j ∅) ∧ (∀ i x, l x ≤ v i x ∧ v i x ≤ l x + d x) ∧
      (∑ x, d x) = 4 ∧ (∀ w, ¬ Transfers v w) ∧
      ∃ A S, Full A S ∧ (∀ i, v i S ≤ v i (A i)) ∧ ∀ i j, v i (A j) ≤ v i (A i)) := by
  classical
  let : NeZero n := ⟨by omega⟩
  constructor
  · intro m v l d empty fit small
    obtain ⟨U,D,c,h⟩ := ef1_three_units_split v l d empty fit small
    obtain ⟨w,ok⟩ := ef1_midpoint_transfer v l U D c h
    refine ⟨w,fun A S full => ?_⟩
    obtain ⟨p,hp⟩ := ok A full.1
    refine ⟨p,fun i Y hy t => ?_⟩
    by_cases e : Y = A (p i)
    · subst Y; exact .inl le_rfl
    have dis : Disjoint (A (p i)) Y := by
      rcases hy with rfl|⟨j,rfl⟩
      · exact full.2.1 _
      exact full.1 _ _ (fun h => e (congrArg A h.symm))
    simpa [Test] using hp i Y dis t
  obtain ⟨X,Y,g,Z,hx,hy,hg,ex,sz,sep,full⟩ := parts n
  let l := fun T => if T = X then 2 else if T = Y then 0 else score X Y (0 : Fin n) T
  let d : Bag (3*n+3) → ℕ := fun T => (if T = X then 2 else 0) + (if T = Y then 2 else 0)
  have xy : X ≠ Y := by intro e; rw [e] at hx; omega
  refine ⟨score X Y,l,d,?_,?_,?_,obstruction hn hx hy hg ex sz sep full,Z,Y,full,?_⟩
  · have nx : ∅ ≠ X := by intro e; rw [← e,card_empty] at hx; omega
    have ny : ∅ ≠ Y := by intro e; rw [← e,card_empty] at hy; omega
    simp [score,nx,ny]
  · intro i T
    by_cases x : T = X
    · subst T
      simp [score,l,d,xy]; split <;> omega
    by_cases y : T = Y
    · subst T
      simp [score,l,d,xy.symm]; split <;> omega
    simp [score,l,d,x,y]
  · simp [d,sum_add_distrib]
  have val (i j : Fin n) : score X Y i (Z j) = 3 := by
    have nj : Z j ≠ ∅ := by intro e; have := sz j; rw [e,card_empty] at this; omega
    have u : ¬ Z j ⊆ Y := fun h => nj (disjoint_self.mp ((sep j).mono_right h))
    have x : Z j ≠ X := by intro e; have := sz j; rw [e] at this; omega
    have y : Z j ≠ Y := fun e => u e.subset
    simp [score,nj,x,y,sz,u]
  constructor
  · intro i
    rw [val]
    simp [score,xy.symm]; split <;> omega
  simp [val]
