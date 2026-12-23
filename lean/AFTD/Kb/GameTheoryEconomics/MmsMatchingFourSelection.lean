import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsMatchingProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.MmsSparseProtectedChoice
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_matching_four_selection

Topic: fair_division   Node: 8b67bb89b9a3

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms. Uses the projected loss method from mms_matching_protected_loss_collision and the sparse offers from mms_sparse_protected_choice. Compare arXiv:2612.31277 §4 and arXiv:2506.20317 Theorem 11. Dense example in experiment 75793.

For n at least 2000000, n agents each have n pairwise disjoint classes of goods on a finite ground set. Each class is indexed by a label consisting of the agent and class index, with a monotone self-dual winning rule for that class. There is a matching of pairs of labels, written in both orders, with each pair joining two different agents. For each good, either it occurs in at most three classes or its classes are exactly four labels in increasing order of agent index with the first and third paired and the second and fourth paired in the matching. One can choose one label per agent, avoiding all matched pairs, and pairwise disjoint sets winning for the selected labels.
-/

set_option maxHeartbeats 2000000
namespace MmsOpposite
open Finset MmsProtect
variable {n : ℕ} [NeZero n]

lemma no_wrap (v : Fin 4 → Fin n) (hv : StrictMono v) (a : Fin 4) :
    v (a+3) ≠ finRotate n (v a) := by
  cases n with
  | zero => omega
  | succ r =>
    have f := coe_finRotate (v a)
    have a01 : v 0 < v 1 := hv (by decide)
    have a12 : v 1 < v 2 := hv (by decide)
    have a23 : v 2 < v 3 := hv (by decide)
    intro e
    rw [← e] at f
    simp only [Fin.ext_iff,Fin.val_last] at f
    fin_cases a
    · change (v 3).val = _ at f
      simp at f
      split at f <;> omega
    · change (v 0).val = _ at f
      simp at f
      split at f <;> omega
    · change (v 1).val = _ at f
      simp at f
      split at f <;> omega
    · change (v 2).val = _ at f
      simp at f
      split at f <;> omega

def permitted (R : Finset (L n × L n)) (x : T n) :=
  ∀ i j, ((i,x i),(j,x j)) ∉ R

lemma quarter_offer (R : Finset (L n × L n)) (G : Finset (L n))
    (c : Fin 4 → L n) (ord : StrictMono fun a => (c a).1)
    (mem : ∀ l, l ∈ G ↔ ∃ a, c a = l)
    (diag : ∀ a, (c a,c (a+2)) ∈ R) :
    ∃ give : T n → Fin n → Prop,
      (∀ x, permitted R x → ∀ i j, give x i → give x j → i = j) ∧
      ∀ (x y : T n) i, x i = y i → (∀ j, j ≠ i → j ≠ finRotate n i → x j ≠ y j) →
        (i,x i) ∈ G → give x i ∨ give y i := by
  let on (a : Fin 4) (x : T n) := (c a).2 = x (c a).1
  let give (x : T n) (i) := ∃ a, c a = (i,x i) ∧ ¬ on (a+3) x
  refine ⟨give,?_,?_⟩
  · rintro x hx i j ⟨a,ha,ua⟩ ⟨b,hb,ub⟩
    have ax : on a x := by simp [on,ha]
    have bx : on b x := by simp [on,hb]
    have options : ∀ u v : Fin 4, u = v ∨ u = v+3 ∨ v = u+3 ∨ v = u+2 := by decide
    rcases options a b with e|e|e|e
    · subst b
      exact congrArg Prod.fst (ha.symm.trans hb)
    · exact (ub (e ▸ ax)).elim
    · exact (ua (e ▸ bx)).elim
    have r := diag a
    rw [←e,ha,hb] at r
    exact (hx i j r).elim
  intro x y i e diff h
  obtain ⟨a,ha⟩ := (mem _).mp h
  by_cases r : on (a+3) x
  · refine Or.inr ⟨a,by rw [ha,e],?_⟩
    intro w
    have eq : (c a).1 = i := congrArg Prod.fst ha
    have ne : (c (a+3)).1 ≠ i := by
      rw [←eq]
      exact fun k => (show ∀ a : Fin 4, a+3 ≠ a by decide) a (ord.injective k)
    have np : (c (a+3)).1 ≠ finRotate n i := by
      rw [←eq]
      exact no_wrap _ ord a
    exact diff _ ne np (r.symm.trans w)
  exact Or.inl ⟨a,ha,r⟩

end MmsOpposite

theorem mms_matching_four_selection {α : Type} [Fintype α] [DecidableEq α]
    (n : ℕ) (hn : 2000000 ≤ n)
    (C : Fin n × Fin n → Finset α) (U : Fin n × Fin n → Finset α → Prop)
    (sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))))
    (dual : ∀ l, mms_self_dual (C l) (U l))
    (R : Finset ((Fin n × Fin n) × (Fin n × Fin n)))
    (diff : ∀ e ∈ R, e.1.1 ≠ e.2.1)
    (sym : ∀ e ∈ R, (e.2,e.1) ∈ R)
    (unique : ∀ l k h, (l,k) ∈ R → (l,h) ∈ R → k = h)
    (pattern : ∀ z, (Finset.univ.filter fun l => z ∈ C l).card ≤ 3 ∨
      ∃ c : Fin 4 → Fin n × Fin n, StrictMono (fun a => (c a).1) ∧
        (∀ l, z ∈ C l ↔ ∃ a, c a = l) ∧ ∀ a, (c a,c (a+2)) ∈ R) :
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
      (∀ x, MmsOpposite.permitted R x → ∀ i j, g x i → g x j → i = j) ∧
      ∀ (x y : Fin n → Fin n) i, x i = y i →
        (∀ j, j ≠ i → j ≠ finRotate n i → x j ≠ y j) →
        (i,x i) ∈ G z → g x i ∨ g y i := by
    rcases pattern z with tiny|⟨c,ord,all,diag⟩
    · obtain ⟨g,u,m⟩ := MmsProtect.offer (finRotate n) (finRotate n).injective cyc
        (G z) tiny (per z)
      exact ⟨g,fun x _ => u x,m⟩
    apply MmsOpposite.quarter_offer R (G z) c ord _ diag
    simpa [G] using all
  choose give uniq covers using offers
  let ok := MmsOpposite.permitted R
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
    mms_matching_protected_loss_collision n hn R diff sym unique (finRotate n) pre f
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
