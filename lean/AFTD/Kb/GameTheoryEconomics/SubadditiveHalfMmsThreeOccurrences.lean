import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualFull
import AFTD.Kb.GameTheoryEconomics.MmsClassWinnerExists
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subadditive_half_mms_three_occurrences

Topic: fair_division   Node: 671bd883fe73

Provenance: original. Related work: OP-4106, arXiv:2612.31277 §4. Extends the candidate-bundle setting of subadditive_half_mms_three_incidence beyond field orders. Compare arXiv:2506.20317 Theorem 11 on graphical valuations.

Let n be a positive number of agents and m a natural number of indivisible goods. Suppose every agent has a normalized, monotone, subadditive real valuation on subsets of the goods. Suppose each agent i has n candidate bundles indexed by j, each worth at least that agent's n-way maximin share. For every good the number of index pairs (i,j) whose candidates contain it is at most the minimum of n and three. The candidates need not be disjoint or cover the goods and can be empty when the benchmark permits it. Then there is a complete assignment of goods to agents giving each agent at least half their ordinary n-way maximin share.
-/

namespace MmsAxis
open Finset
noncomputable section
variable {I α : Type} [DecidableEq I] [DecidableEq α] [Fintype α] {C : I → Finset α}
    {W : I → Finset α → Prop}

def Serves (C : I → Finset α) (f : α → I) := ∀ z i, z ∈ C i → z ∈ C (f z)

def get (f : α → I) (i : I) := univ.filter (fun z => f z = i)
omit [DecidableEq α] in
@[simp] lemma mem_get {f : α → I} {i : I} {z : α} : z ∈ get f i ↔ f z = i := by simp [get]

lemma local_pair [Nonempty I] (h : ∀ i, mms_self_dual (C i) (W i))
    (single : ∀ f, Serves C f → ∃! i, ¬ W i (get f i)) :
    ∃ i j, i ≠ j ∧ W i = W j := by
  classical
  have good (z : α) : ∃ j, ∀ i, z ∈ C i → z ∈ C j := by
    by_cases p : ∃ i, z ∈ C i
    · obtain ⟨i,hi⟩ := p
      exact ⟨i,fun _ _ => hi⟩
    exact ⟨Classical.arbitrary I,fun i hi => (p ⟨i,hi⟩).elim⟩
  choose f hf using good
  obtain ⟨a,la,ua⟩ := single f hf
  let g := fun z => if z ∈ C a then a else f z
  have hg : Serves C g := by
    intro z i hi
    unfold g
    split
    · assumption
    exact hf z i hi
  obtain ⟨b,lb,ub⟩ := single g hg
  have ab : a ≠ b := by
    intro eq
    subst b
    apply lb
    exact (h a).1 _ _ (fun z hz => mem_get.mpr (if_pos hz)) (mms_self_dual_full (h a)).2.1
  let k := fun z => if z ∈ C a ∩ C b then b else g z
  have hk : Serves C k := by
    intro z i hi
    unfold k
    split
    · rename_i hz
      exact (mem_inter.mp hz).2
    exact hg z i hi
  have kb : W b (get k b) := by
    have win : W b (get f b) := Classical.byContradiction fun t => ab (ua b t).symm
    apply (h b).1 _ _ _ ((mms_self_dual_local (h b) _).mpr win)
    intro z hz
    obtain ⟨p,q⟩ := mem_inter.mp hz
    by_cases u : z ∈ C a <;> simp [k,g,u,p,mem_get.mp q]
  obtain ⟨c,lc,uc⟩ := single k hk
  have ca : c = a := by
    by_contra ne
    have cb : c ≠ b := by rintro rfl; exact lc kb
    apply cb
    apply ub c
    intro w
    apply lc
    apply (h c).1 _ _ _ w
    intro z hz
    have q := mem_get.mp hz
    have p : z ∉ C a := fun m => ne (q.symm.trans (if_pos m))
    simpa [k,p] using q
  subst c
  let r (S : Finset α) (z : α) :=
    if z ∈ C a ∧ (z ∉ C b ∨ z ∈ S) then a else if z ∈ C b then b else f z
  have hr (S) : Serves C (r S) := by
    intro z i hi
    unfold r
    split
    · rename_i p
      exact p.1
    split
    · assumption
    exact hf z i hi
  have lose : ¬ W a (get (r ∅) a) := by
    intro w
    apply lc
    apply (h a).1 _ _ _ ((mms_self_dual_local (h a) _).mpr w)
    intro z hz
    obtain ⟨u,v⟩ := mem_inter.mp hz
    by_cases e : z ∈ C b
    · simp [r,u,e,Ne.symm ab] at v
    simp [k,g,u,e]
  have pair (S) : W a (get (r S) a) ↔ ¬ W b (get (r S) b) := by
    obtain ⟨d,ld,ud⟩ := single (r S) (hr S)
    constructor
    · intro w
      have db : d = b := by
        by_contra nb
        have na : d ≠ a := by rintro rfl; exact ld w
        have eq : get (r S) d = get (r ∅) d := by
          ext z
          by_cases u : z ∈ C a <;> by_cases v : z ∈ C b <;>
            by_cases t : z ∈ S <;> simp [r,u,v,t,Ne.symm nb,Ne.symm na]
        rw [eq] at ld
        obtain ⟨e,_,ue⟩ := single (r ∅) (hr ∅)
        exact na ((ue d ld).trans (ue a lose).symm)
      rwa [db] at ld
    intro l
    exact Classical.byContradiction fun no => ab ((ud a no).trans (ud b l).symm)
  refine ⟨a,b,ab,?_⟩
  funext S
  apply propext
  constructor
  · intro w
    have u : W a (get (r S) a) := by
      apply (h a).1 _ _ _ ((mms_self_dual_local (h a) S).mpr w)
      intro z hz
      obtain ⟨s,t⟩ := mem_inter.mp hz
      simp [r,s,t]
    have v : W b (C b \ get (r S) b) :=
      Classical.byContradiction fun q => (pair S).mp u (((h b).2 _).mpr q)
    apply (h b).1 _ _ _ v
    intro z hz
    obtain ⟨s,t⟩ := mem_sdiff.mp hz
    by_contra m
    exact t (by simp [r,s,m])
  intro w
  let T := univ \ S
  have v : W b (get (r T) b) := by
    apply (h b).1 _ _ _ ((mms_self_dual_local (h b) S).mpr w)
    intro z hz
    obtain ⟨s,t⟩ := mem_inter.mp hz
    simp [r,T,s,t]
  have u : W a (C a \ get (r T) a) :=
    Classical.byContradiction fun q => (pair T).mp (((h a).2 _).mpr q) v
  apply (h a).1 _ _ _ u
  intro z hz
  obtain ⟨s,t⟩ := mem_sdiff.mp hz
  by_contra m
  exact t (by simp [r,T,s,m])

variable {n : ℕ}
abbrev Idx (n : ℕ) := Fin n × Fin n
abbrev Tuple (n : ℕ) := Fin n → Fin n
def mark (x : Tuple n) (i : Fin n) : Idx n := (i,x i)

lemma hall [NeZero n] {D : Idx n → Finset α} {U : Idx n → Finset α → Prop}
    (h : ∀ l, mms_self_dual (D l) (U l))
    (count : ∀ z, (univ.filter fun l => z ∈ D l).card ≤ n) :
    ∃ x : Tuple n, Function.Injective fun i => U (mark x i) := by
  classical
  let t : Fin n → Finset (Finset α → Prop) := fun i => univ.image (fun j => U (i,j))
  have cond (s : Finset (Fin n)) : s.card ≤ (s.biUnion t).card := by
    by_contra! bad
    have le : (s.biUnion t).card * n < (s ×ˢ (univ : Finset (Fin n))).card := by
      rw [card_product,card_univ,Fintype.card_fin]
      exact Nat.mul_lt_mul_of_pos_right bad (NeZero.pos n)
    obtain ⟨R,hr,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f:=U)
      (fun l hl => mem_biUnion.mpr ⟨l.1,(mem_product.mp hl).1,
        mem_image.mpr ⟨l.2,mem_univ _,rfl⟩⟩) le
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    let F := univ.filter (U (i,j))
    have m : F.Nonempty := ⟨D (i,j),mem_filter.mpr ⟨mem_univ _,(mms_self_dual_full (h _)).2.1⟩⟩
    obtain ⟨B,b,min⟩ := F.exists_min_image Finset.card m
    have w := (mem_filter.mp b).2
    obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show B ≠ ∅ by rintro rfl; exact (mms_self_dual_full (h _)).1 w)
    apply hb.not_ge
    refine le_trans (card_le_card ?_) (count z)
    intro l hl
    have e : U l = U (i,j) := (mem_filter.mp hl).2
    have f : U (i,j) (D l ∩ B) := by
      rw [← e] at w ⊢
      exact (mms_self_dual_local (h l) B).mpr w
    have eq : D l ∩ B = B := eq_of_subset_of_card_le inter_subset_right
      (min _ (mem_filter.mpr ⟨mem_univ _,f⟩))
    exact mem_filter.mpr ⟨mem_univ _,(mem_inter.mp (eq.symm ▸ hz : z ∈ D l ∩ B)).1⟩
  obtain ⟨a,inj,ha⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp cond
  choose x _ eq using fun i => mem_image.mp (ha i)
  refine ⟨x,fun i j e => inj ?_⟩
  rw [← eq i,← eq j]
  exact e

def apart (x y : Tuple n) (i : Fin n) :=
  x i = y i ∧ ∀ j, j ≠ i → x j ≠ y j

lemma rotate [NeZero n] (loss : Tuple n → Fin n → Prop)
    (existsLoss : ∀ x, ∃ i, loss x i)
    (cover : ∀ x y i, apart x y i → loss x i → loss y i → False) :
    ∀ x, ∃! i, loss x i := by
  classical
  choose g h using existsLoss
  let move (x : Tuple n) (i t : Fin n) : Tuple n :=
    fun j => if j = i then x j else x j + t
  have rigid {x y : Tuple n} {i t s : Fin n} (a : loss x i) (b : loss y i)
      (e : move x i t = move y i s) : t=s ∧ x=y := by
    have u : x i = y i := by simpa [move] using congrFun e i
    have v (j) (ne : j ≠ i) : x j + t = y j + s := by simpa [move,ne] using congrFun e j
    have q : t=s := by
      by_contra w
      apply cover x y i ⟨u,?_⟩ a b
      intro j hj eq
      have f := v j hj
      rw [eq] at f
      exact w (add_left_cancel f)
    subst s
    refine ⟨rfl,funext fun j => ?_⟩
    by_cases p : j=i
    · rwa [p]
    exact add_right_cancel (v j p)
  let F : Tuple n × Fin n → Tuple n × Fin n := fun (x,t) => (move x (g x) t,g x)
  have inj : Function.Injective F := by
    rintro ⟨x,t⟩ ⟨y,s⟩ e
    have eq : g x = g y := congrArg Prod.snd e
    have r : move x (g x) t = move y (g y) s := congrArg Prod.fst e
    rw [eq] at r
    have p := rigid (eq ▸ h x) (h y) r
    exact Prod.ext p.2 p.1
  refine fun x => ⟨g x,h x,fun i a => ?_⟩
  obtain ⟨⟨y,s⟩,he⟩ := Finite.surjective_of_injective inj (x,i)
  have b : g y = i := congrArg Prod.snd he
  have c : move y (g y) s = x := congrArg Prod.fst he
  rw [b] at c
  have r : move x i 0 = move y i s := by rw [c]; ext; simp [move]
  have xy := (rigid a (b ▸ h y) r).2
  rw [xy,b]

lemma offer (G : Finset (Idx n)) (small : G.card ≤ 3) (u : Tuple n) (r : Fin n)
    (own : ∀ j, mark u j ∈ G → mark u r ∈ G) :
    ∃ p : Tuple n → Fin n → Prop,
      (∀ x i j, p x i → p x j → i = j) ∧
      (∀ i, p u i → i = r) ∧
      ∀ x y i, apart x y i → mark x i ∈ G → p x i ∨ p y i := by
  classical
  have sz : Fintype.card G ≤ 3 := by simpa using small
  let c (l : Idx n) : Fin 3 := if h : l ∈ G then
    Fin.castLE sz (Fintype.equivFin G (⟨l,h⟩ : G)) else 0
  have inj (a b) (ha : a ∈ G) (hb : b ∈ G) (he : c a = c b) : a = b := by
    simp only [c,dif_pos ha,dif_pos hb] at he
    exact congrArg Subtype.val ((Fintype.equivFin G).injective (Fin.castLE_injective sz he))
  let out (x : Tuple n) (i : Fin n) := ∃ j, mark x j ∈ G ∧ c (mark x j) = c (mark x i)+1
  let step (l : Idx n) := if out u r then c l + 2 else c l + 1
  let p (x : Tuple n) (i : Fin n) := mark x i ∈ G ∧ ∀ j, mark x j ∈ G →
    c (mark x j) ≠ step (mark x i)
  have turn : ∀ a b : Fin 3, a ≠ b → (a=b+1 ∨ b=a+1) ∧ (a=b+2 ∨ b=a+2) := by decide
  have uniq (x i j) (hi : p x i) (hj : p x j) : i=j := by
    by_contra ne
    have diff : c (mark x i) ≠ c (mark x j) :=
      fun w => ne (congrArg Prod.fst (inj _ _ hi.1 hj.1 w))
    have a := hi.2 j hj.1
    have b := hj.2 i hi.1
    have d := turn _ _ diff
    unfold step at a b
    split at a <;> split at b <;> first | contradiction | tauto
  refine ⟨p,uniq,?_,?_⟩
  · intro i hi
    by_cases e : out u r
    · obtain ⟨k,hk,t⟩ := e
      have d (j) (hj : mark u j ∈ G) : c (mark u j) ≠ c (mark u i) + 2 := by
        simpa [step,show out u r from ⟨k,hk,t⟩] using hi.2 j hj
      have f : ∀ a b : Fin 3, a ≠ b + 2 → a + 1 ≠ b + 2 → b=a := by decide
      have a := d k hk
      rw [t] at a
      exact congrArg Prod.fst (inj _ _ hi.1 (own i hi.1) (f _ _ (d r (own i hi.1)) a))
    apply uniq u i r hi
    exact ⟨own i hi.1,fun j hj he => e ⟨j,hj,by simpa [step,e] using he⟩⟩
  intro x y i a hx
  have eq : mark x i = mark y i := Prod.ext rfl a.1
  have hy : mark y i ∈ G := eq ▸ hx
  by_contra bad
  have xx : ¬ ∀ j, mark x j ∈ G → c (mark x j) ≠ step (mark x i) :=
    fun t => bad (.inl ⟨hx,t⟩)
  have yy : ¬ ∀ j, mark y j ∈ G → c (mark y j) ≠ step (mark y i) :=
    fun t => bad (.inr ⟨hy,t⟩)
  push Not at xx yy
  obtain ⟨j,hj,ej⟩ := xx
  obtain ⟨k,hk,ek⟩ := yy
  have d : j ≠ i := by
    rintro rfl
    have q : ∀ z : Fin 3, z ≠ z+1 ∧ z ≠ z+2 := by decide
    unfold step at ej
    split at ej <;> exact (by first | exact (q _).2 ej | exact (q _).1 ej)
  rw [eq] at ej
  have tag := inj _ _ hj hk (ej.trans ek.symm)
  have jk : j=k := congrArg Prod.fst tag
  subst k
  exact a.2 j d (congrArg Prod.snd tag)

variable [NeZero n] {D : Idx n → Finset α} {U : Idx n → Finset α → Prop}

lemma selection (h : ∀ l, mms_self_dual (D l) (U l))
    (count : ∀ z, (univ.filter fun l => z ∈ D l).card ≤ n)
    (extend : ∀ u : Tuple n, ∀ f : α → Fin n, Serves (fun i => D (mark u i)) f →
      ∃ M : Tuple n → Fin n → Finset α,
        (∀ x, Pairwise (fun i j => Disjoint (M x i) (M x j))) ∧
        (∀ i, M u i ⊆ get f i) ∧
        ∀ x y i, apart x y i → U (mark x i) (M x i) ∨ U (mark y i) (M y i)) :
    ∃ x : Tuple n, ∃ X : Fin n → Finset α,
      Pairwise (fun i j => Disjoint (X i) (X j)) ∧ ∀ i, U (mark x i) (X i) := by
  classical
  by_contra fail
  obtain ⟨u,inj⟩ := hall h count
  have one (f) (hf : Serves (fun i => D (mark u i)) f) :
      ∃! i, ¬ U (mark u i) (get f i) := by
    obtain ⟨M,dis,sub,cov⟩ := extend u f hf
    have need (x) (X : Fin n → Finset α) (d : Pairwise fun i j => Disjoint (X i) (X j)) :
        ∃ i, ¬ U (mark x i) (X i) :=
      not_forall.mp (fun w => fail ⟨x,X,d,w⟩)
    obtain ⟨i,_,hi⟩ := rotate (fun x i => ¬ U (mark x i) (M x i))
      (fun x => need x (M x) (dis x)) (fun x y i p a b => (cov x y i p).elim a b) u
    obtain ⟨j,w⟩ := need u (get f) (by
      intro a b ne
      exact disjoint_left.mpr fun z h₁ h₂ => ne ((mem_get.mp h₁).symm.trans (mem_get.mp h₂)))
    have same (k) (l : ¬ U (mark u k) (get f k)) : k = i :=
      hi k (fun win => l ((h _).1 _ _ (sub k) win))
    exact ⟨j,w,fun k l => (same _ l).trans (same _ w).symm⟩
  obtain ⟨i,j,ne,q⟩ := local_pair (fun i => h (mark u i)) one
  exact ne (inj q)

lemma three (h : ∀ l, mms_self_dual (D l) (U l))
    (sparse : ∀ z, (univ.filter fun l => z ∈ D l).card ≤ min n 3) :
    ∃ x : Tuple n, ∃ X : Fin n → Finset α,
      Pairwise (fun i j => Disjoint (X i) (X j)) ∧ ∀ i, U (mark x i) (X i) := by
  classical
  apply selection h (fun z => (sparse z).trans (min_le_left _ _))
  intro u f hf
  let G (z : α) := univ.filter (fun l => z ∈ D l)
  have m (z) (l) : l ∈ G z ↔ z ∈ D l := by simp [G]
  choose p d bias link using fun z => offer (G z) ((sparse z).trans (min_le_right _ _)) u (f z)
    (fun j w => (m z _).mpr (hf z j ((m z _).mp w)))
  let M := fun (x : Tuple n) (i : Fin n) => univ.filter (fun z => p z x i)
  refine ⟨M,?_,?_,?_⟩
  · intro x i j ne
    apply disjoint_left.mpr
    intro z hz hy
    exact ne (d z x i j (mem_filter.mp hz).2 (mem_filter.mp hy).2)
  · intro i z hz
    exact mem_get.mpr (bias z i (mem_filter.mp hz).2).symm
  intro x y i a
  have eq : mark y i = mark x i := Prod.ext rfl a.1.symm
  rw [eq]
  by_cases w : U (mark x i) (M x i)
  · exact .inl w
  have win : U (mark x i) (D (mark x i) \ M x i) :=
    Classical.byContradiction fun q => w (((h _).2 _).mpr q)
  refine .inr ((h _).1 _ _ ?_ win)
  intro z hz
  obtain ⟨t,r⟩ := mem_sdiff.mp hz
  exact mem_filter.mpr ⟨mem_univ _,(link z x y i a ((m _ _).mpr t)).resolve_left
    (fun q => r (mem_filter.mpr ⟨mem_univ _,q⟩))⟩

abbrev Goods (n : ℕ) (α : Type) := α ⊕ Idx n

def plus (B : Idx n → Finset α) (l : Idx n) : Finset (Goods n α) :=
  insert (Sum.inr l) ((B l).image Sum.inl)
def realPart (S : Finset (Goods n α)) : Finset α :=
  univ.filter fun z => Sum.inl z ∈ S
omit [NeZero n] in
@[simp] lemma mem_real {z : α} {S : Finset (Goods n α)} :
    z ∈ realPart S ↔ Sum.inl z ∈ S := by simp [realPart]
lemma pad {m : ℕ} (B : Idx n → Finset (Fin m)) (l : Idx n)
    (v : Finset (Fin m) → ℝ)
    (hv : v ∅ = 0 ∧ is_monotone_valuation v ∧ ∀ S T, v (S ∪ T) ≤ v S + v T) :
    ∃ W, mms_self_dual (plus B l) W ∧
      ∀ S, W S → (1 / 2 : ℝ) * v (B l) ≤ v (realPart S) := by
  classical
  by_cases e : B l = ∅
  · refine ⟨fun S => Sum.inr l ∈ S, ⟨fun S T h q => h q,fun S => ?_⟩, fun S _ => ?_⟩
    · simp [plus]
    · rw [e,hv.1,mul_zero]
      exact hv.2.1.1.trans (hv.2.1.2 _ _ (empty_subset _))
  obtain ⟨R,h,w⟩ := mms_class_winner_exists hv.2.1 hv.2.2 (nonempty_iff_ne_empty.mpr e)
  refine ⟨fun S => R (realPart S),⟨?_,?_⟩,fun S => w (realPart S)⟩
  · intro S T st
    exact h.1 _ _ (fun z hz => mem_real.mpr (st (mem_real.mp hz)))
  intro S
  have q : realPart (plus B l \ S) = B l \ realPart S := by ext; simp [plus]
  change R (realPart S) ↔ ¬ R (realPart (plus B l \ S))
  simpa only [q] using h.2 (realPart S)

omit [Fintype α] in
lemma sparse_plus {B : Idx n → Finset α}
    (s : ∀ z, (univ.filter fun l => z ∈ B l).card ≤ min n 3) (z : Goods n α) :
    (univ.filter fun l => z ∈ plus B l).card ≤ min n 3 := by
  cases z with
  | inl a => simpa [plus] using s a
  | inr a =>
    have e : (univ.filter fun l => Sum.inr a ∈ plus B l) = {a} := by
      ext; simp [plus,eq_comm]
    rw [e,card_singleton]
    exact le_min (NeZero.pos n) (by decide)

end
end MmsAxis

theorem subadditive_half_mms_three_occurrences {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (C : Fin n × Fin n → Finset (Fin m))
    (hc : ∀ l, maximin_share (v l.1) n ≤ v l.1 (C l))
    (sparse : ∀ z, (Finset.univ.filter fun l => z ∈ C l).card ≤ min n 3) :
    ∃ σ : Fin m → Fin n, ∀ i,
      (1 / 2 : ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  choose W h val using fun l => MmsAxis.pad C l (v l.1) (hv l.1)
  obtain ⟨x,X,d,w⟩ := MmsAxis.three h (MmsAxis.sparse_plus sparse)
  let σ (z : Fin m) := if h : ∃ i, Sum.inl z ∈ X i then h.choose else 0
  refine ⟨σ,fun i => ?_⟩
  have sub : MmsAxis.realPart (X i) ⊆ bundle_of σ i := by
    intro z hz
    have p := MmsAxis.mem_real.mp hz
    have ex : ∃ k, Sum.inl z ∈ X k := ⟨i,p⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    unfold σ
    rw [dif_pos ex]
    by_contra ne
    exact Finset.disjoint_left.mp (d ne) ex.choose_spec p
  exact (mul_le_mul_of_nonneg_left (hc (MmsAxis.mark x i)) (by norm_num : (0 : ℝ) ≤ 1/2)).trans
    ((val _ _ (w i)).trans ((hv i).2.1.2 _ _ sub))
