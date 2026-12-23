import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsBoundedDegreeProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.MmsSparseProtectedChoice
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_bounded_degree_cyclic_selection

Topic: fair_division   Node: ed9f91ad0266

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms, applying the bounded-degree protected collision. Compare arXiv:2612.31277 §4 and arXiv:2506.20317 Theorem 11. Experiments 75793,75834 motivate the incidence condition and the need for growing degree.

Let n and D be natural with n ≥ 2000000, 20000000 log²(100n) ≤ n, 100000000D ≤ n and 128(D+1) log(n+1) ≤ n, using natural logarithms. There are n agents each having n pairwise disjoint classes of goods on a finite ground set, with a monotone self-dual winning rule for every class. Labels are agent and class index pairs. There is a symmetric set R of ordered pairs of labels on different agents, each label having at most D partners. For any good, list all labels whose classes contain it in cyclic order of agent index. Any two labels in this list with at least one intervening label on each of the two arcs must form a pair in R. There is a choice of one label per agent avoiding all pairs in R, together with pairwise disjoint winning sets for those chosen labels.
-/

set_option maxHeartbeats 2300000
set_option maxRecDepth 24000
namespace MmsGaps
open Finset MmsProtect
variable {n : ℕ} [NeZero n]

def permitted (R : Finset (L n × L n)) (x : T n) :=
  ∀ i j, ((i,x i),(j,x j)) ∉ R

def pos (i j : Fin n) := if j < i then j.val + n else j.val

lemma basic (i j k : Fin n) (ne : j ≠ i) (np : j ≠ finRotate n i)
    (eq : k = finRotate n i) : pos i k < pos i j := by
  subst k
  cases n with
  | zero => omega
  | succ r =>
    have a : (finRotate (r+1) i).val = if i = Fin.last r then 0 else i.val+1 := coe_finRotate i
    simp only [Fin.ext_iff,Fin.val_last] at a
    unfold pos
    split at a <;> split <;> split <;> omega

lemma many_offer (R : Finset (L n × L n)) (G : Finset (L n))
    (many : 3 < G.card)
    (per : ∀ l ∈ G, ∀ k ∈ G, l.1 = k.1 → l = k)
    (diag : ∀ l ∈ G, ∀ k ∈ G, ∀ u ∈ G, ∀ v ∈ G,
      l.1 < u.1 → u.1 < k.1 → (v.1 < l.1 ∨ k.1 < v.1) → (l,k) ∈ R) :
    ∃ give : T n → Fin n → Prop,
      (∀ x, permitted R x → ∀ i j, give x i → give x j → i = j) ∧
      ∀ (x y : T n) i, x i = y i → (∀ j, j ≠ i → j ≠ finRotate n i → x j ≠ y j) →
        (i,x i) ∈ G → give x i ∨ give y i := by
  have ext (i : Fin n) : ∃ b ∈ G, b.1 ≠ i ∧ b.1 ≠ finRotate n i := by
    have ne : Set.InjOn Prod.fst G := fun l hl k hk => per _ hl _ hk
    by_contra! bad
    have sm : G.image Prod.fst ⊆ {i,finRotate n i} := by
      intro j hj
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
      by_cases e : b.1 = i
      · simp [e]
      simp [bad b hb e]
    have a := card_le_card sm
    rw [card_image_of_injOn ne] at a
    have b : (insert i {finRotate n i} : Finset (Fin n)).card ≤ 2 := by
      exact (card_insert_le ..).trans (by simp)
    omega
  let P (i : Fin n) := G.filter fun l => l.1 ≠ i
  have pred (i : Fin n) : ∃ b ∈ P i, ∀ k ∈ P i, pos i k.1 ≤ pos i b.1 := by
    obtain ⟨b,hb,ne,_⟩ := ext i
    exact exists_max_image (P i) (fun k => pos i k.1) ⟨b,mem_filter.mpr ⟨hb,ne⟩⟩
  choose b mb high using pred
  have bg (i) : b i ∈ G := (mem_filter.mp (mb i)).1
  have be (i) : (b i).1 ≠ i := (mem_filter.mp (mb i)).2
  have protect (i) : (b i).1 ≠ finRotate n i := by
    obtain ⟨k,hk,ne,np⟩ := ext i
    exact fun e => (basic i _ _ ne np e).not_ge (high i k (mem_filter.mpr ⟨hk,ne⟩))
  let give (x : T n) (i : Fin n) := (i,x i) ∈ G ∧ (b i).2 ≠ x (b i).1
  refine ⟨give,?_,?_⟩
  · intro x hx
    have cmp (i j) (ne : j ≠ i) (a : give x i) (c : give x j) :
        pos i j < pos i (b i).1 := by
      have l : pos i j ≤ pos i (b i).1 := high i (j,x j) (mem_filter.mpr ⟨c.1,ne⟩)
      have d : (b i).1 ≠ j := by
        intro e
        have u : b i = (j,x j) := per _ (bg i) _ c.1 e
        exact a.2 (by rw [u])
      by_cases e : j < i <;> by_cases f : (b i).1 < i <;>
        simp only [pos,e,f,if_true,if_false] at l ⊢ <;> omega
    have lt (i j) (e : i < j) (a : give x i) (c : give x j) : False := by
      have r := cmp i j e.ne' a c
      have s := cmp j i e.ne c a
      have u := be i
      have v := be j
      unfold pos at r s
      apply hx i j
      apply diag _ a.1 _ c.1 _ (bg j) _ (bg i)
      · change i < (b j).1
        split at s <;> split at s <;> omega
      · change (b j).1 < j
        split at s <;> split at s <;> omega
      change (b i).1 < i ∨ j < (b i).1
      split at r <;> split at r <;> omega
    intro i j a c
    exact le_antisymm (le_of_not_gt (fun t => lt j i t c a)) (le_of_not_gt (fun t => lt i j t a c))
  intro x y i e diff h
  by_cases miss : (b i).2 = x (b i).1
  · exact Or.inr ⟨by rw [←e]; exact h,fun r => diff _ (be i) (protect i) (miss.symm.trans r)⟩
  exact Or.inl ⟨h,miss⟩

end MmsGaps

theorem mms_bounded_degree_cyclic_selection {α : Type} [Fintype α] [DecidableEq α]
    (n D : ℕ) (hn : 2000000 ≤ n)
    (scale : 20000000*(Real.log (100*(n:ℝ)))^2 ≤ n)
    (deg : 100000000*D ≤ n)
    (size : 128*((D:ℝ)+1)*Real.log ((n:ℝ)+1) ≤ n)
    (C : Fin n × Fin n → Finset α) (U : Fin n × Fin n → Finset α → Prop)
    (sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))))
    (dual : ∀ l, mms_self_dual (C l) (U l))
    (R : Finset ((Fin n × Fin n) × (Fin n × Fin n)))
    (diff : ∀ e ∈ R, e.1.1 ≠ e.2.1)
    (sym : ∀ e ∈ R, (e.2,e.1) ∈ R)
    (bound : ∀ l, (R.filter fun e => e.1 = l).card ≤ D)
    (pattern : ∀ z l k u v, z ∈ C l → z ∈ C k → z ∈ C u → z ∈ C v →
      l.1 < u.1 → u.1 < k.1 → (v.1 < l.1 ∨ k.1 < v.1) → (l,k) ∈ R) :
    ∃ x : Fin n → Fin n, (∀ i j, ((i,x i),(j,x j)) ∉ R) ∧
      ∃ X : Fin n → Finset α, Pairwise (fun i j => Disjoint (X i) (X j)) ∧
        ∀ i, U (i,x i) (X i) := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  have cyc : ∀ i, finRotate n (finRotate n i) ≠ i := by
    cases n with
    | zero => omega
    | succ q =>
      intro i e
      have r := coe_finRotate i
      have r' := coe_finRotate (finRotate q.succ i)
      rw [e] at r'
      simp only [Fin.ext_iff,Fin.val_last] at r r'
      split at r <;> split at r' <;> omega
  have pre (h : Fin n) : ∃ i, i ≠ h ∧ finRotate n i = h := by
    obtain ⟨i,e⟩ := (finRotate n).surjective h
    refine ⟨i,fun v => cyc i ?_,e⟩
    rw [show finRotate n i = i from e.trans v.symm,e,v]
  let G (z : α) := Finset.univ.filter fun l => z ∈ C l
  have per (z : α) (l) (hl : l ∈ G z) (k) (hk : k ∈ G z) (eq : l.1 = k.1) : l = k := by
    refine Prod.ext eq ?_
    by_contra ne
    have a := (Finset.mem_filter.mp hl).2
    have b := (Finset.mem_filter.mp hk).2
    exact Finset.disjoint_left.mp (sep l.1 ne) a (by rw [eq]; exact b)
  have offers (z : α) : ∃ g : (Fin n → Fin n) → Fin n → Prop,
      (∀ x, MmsGaps.permitted R x → ∀ i j, g x i → g x j → i = j) ∧
      ∀ (x y : Fin n → Fin n) i, x i = y i →
        (∀ j, j ≠ i → j ≠ finRotate n i → x j ≠ y j) →
        (i,x i) ∈ G z → g x i ∨ g y i := by
    by_cases tiny : (G z).card ≤ 3
    · obtain ⟨g,u,m⟩ := MmsProtect.offer (finRotate n) (finRotate n).injective cyc
        (G z) tiny (per z)
      exact ⟨g,fun x _ => u x,m⟩
    apply MmsGaps.many_offer R (G z) (lt_of_not_ge tiny) (per z)
    intro l hl k hk u hu v hv
    exact pattern z l k u v (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hk).2
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  choose give uniq covers using offers
  let ok := MmsGaps.permitted R
  let X (x : Fin n → Fin n) (i) := Finset.univ.filter fun z => z ∈ C (i,x i) ∧ give z x i
  have dis (x) (hx : ok x) : Pairwise fun i j => Disjoint (X x i) (X x j) := by
    intro i j ne
    apply Finset.disjoint_left.mpr
    intro z a b
    exact ne (uniq z x hx i j (Finset.mem_filter.mp a).2.2 (Finset.mem_filter.mp b).2.2)
  by_contra no
  have need (x) : ∃ i, ok x → ¬ U (i,x i) (X x i) := by
    by_cases e : ok x
    · by_contra! h
      exact no ⟨x,e,X x,dis x e,fun i => (h i).2⟩
    exact ⟨0,fun a => (e a).elim⟩
  choose f hf using need
  obtain ⟨x,y,hx,hy,i,ex,ey,e,diff⟩ :=
    mms_bounded_degree_protected_loss_collision n D hn scale deg size R diff sym bound (finRotate n) pre f
  have lost := hf x hx
  have lost' := hf y hy
  rw [ex] at lost
  rw [ey,← e] at lost'
  have h := dual (i,x i)
  have w : U (i,x i) (C (i,x i) \ X x i) := Classical.byContradiction fun a => lost ((h.2 _).mpr a)
  apply lost'
  apply h.1 _ _ _ w
  intro z hz
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hz
  have memG : (i,x i) ∈ G z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩
  have one := covers z x y i e diff memG
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [←e],one.resolve_left
    (fun hn => b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,hn⟩))⟩
