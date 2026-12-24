import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsMatchedFourFailureBound
import AFTD.Kb.GameTheoryEconomics.MmsThreeDistinctFailureBound

/-!
# mms_distinct_failure_bound

Topic: fair_division   Node: d445fa880fc0

Provenance: original. Related work: OP-4106, session 5 of subadditive_half_mms. Extends mms_four_distinct_failure_bound to arbitrary row counts. See state/campaigns/subadditive_half_mms/many_rows.md, experiment 76219, arXiv:2612.31277 §4 and arXiv:2502.05141 on the allocation problem.

For any type α of goods with decidable equality and natural numbers k ≥ 3 and n, let C i j be finite sets of goods and W i j predicates on finite sets of goods, for i in Fin k and j in Fin n. For each i assume the n sets C i j are pairwise disjoint. Each W i j is a monotone self-dual winning predicate on C i j in the sense of mms_self_dual. Consider a finite family E of tuples p of one label per agent, so p maps Fin k to Fin n. In each tuple the k winning predicates on all sets of goods are pairwise distinct, yet the agents cannot receive pairwise disjoint sets winning their respective labels. Then E.card ≤ (k^3 * ((5*(k+1))^k)^2) * n^(k−2).
-/

set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

namespace MmsPruning
open Classical Finset MmsTrio
noncomputable section

variable {α : Type} [DecidableEq α] {n k : ℕ}

abbrev Word (k n : ℕ) := Fin k → Fin n

def breadth (k : ℕ) := 5 * (k + 1)
def budget (k : ℕ) := breadth k ^ k

def Agree (S : Finset (Fin k)) (p q : Word k n) : Prop :=
  ∀ i, i ∉ S → p i = q i

def Pack (F : Fin k → Row α n) (S : Finset (Fin k)) (q : Word k n) (U : Finset α) : Prop :=
  ∃ X : Fin k → Finset α,
    (∀ i ∈ S, ((F i).atL (q i)).W (X i) ∧ X i ⊆ U) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (X i) (X j)

def Served (F : Fin k → Row α n) (E : Finset (Word k n)) (S : Finset (Fin k))
    (p : Word k n) (U : Finset α) : Prop :=
  ∃ q ∈ E, Agree S p q ∧ Pack F S q U

def Strong (F : Fin k → Row α n) (E : Finset (Word k n)) (S H : Finset (Fin k))
    (R : Finset (Word k n)) : Prop :=
  ∀ (T : Type) [Fintype T], Fintype.card T ≤ breadth k ^ (k-S.card) →
    ∀ p : T → Word k n, (∀ t, p t ∈ R) →
      (∀ i ∈ H, Function.Injective (fun t => p t i)) →
      ∃ U : T → Finset α, (Pairwise fun t u => Disjoint (U t) (U u)) ∧
        (k+1-S.card) * Fintype.card T ≤ breadth k *
          ∑ t, if Served F E S (p t) (U t) then 1 else 0

lemma matched (X Y : Row α n) (ne : ∀ i, (X.atL i).W ≠ (Y.atL i).W) :
    ∃ U : Fin n → Finset α, (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      n ≤ 5 * ∑ i, if fit (X.atL i) (Y.atL i) (U i) then 1 else 0 := by
  let e (i : Fin n) : Triple n := (i,i,i)
  have inj : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  let P := univ.image e
  have sz : P.card = n := by rw [card_image_of_injective _ inj]; simp
  let ok (U : Fin n → Finset α) (i : Fin n) := fit (X.atL i) (Y.atL i) (U i)
  by_contra no
  have lim (U : Fin n → Finset α) (sep : Pairwise fun i j => Disjoint (U i) (U j)) :
      (P.filter fun t => ok U t.2.2).card ≤ (n-1)/5 := by
    have a : ¬ n ≤ 5 * ∑ i, if ok U i then 1 else 0 := fun h => no ⟨U,sep,h⟩
    have eq : (P.filter fun t => ok U t.2.2).card = ∑ i, if ok U i then 1 else 0 := by
      rw [show (P.filter fun t => ok U t.2.2).card = ∑ t ∈ P, if ok U t.2.2 then (1:ℕ) else 0 from by simp]
      unfold P
      rw [sum_image inj.injOn]
    omega
  have y := lim (fun i => (Y.atL i).C) (fun i j h => Y.sep i j h)
  have key := mark_count P (fun b => ok (area X Y b)) (ok (fun i => (Y.atL i).C))
    (fun t _ b hb => area_choice X Y _ (ne _) b hb)
    (fun b => lim _ (area_dis X Y b)) y
  have pos : n ≠ 0 := by
    intro hn
    exact no ⟨_,fun i j h => Y.sep i j h,by omega⟩
  omega

lemma matched_any {T : Type} [Fintype T] (X Y : T → Rule α)
    (sx : Pairwise fun i j => Disjoint (X i).C (X j).C)
    (sy : Pairwise fun i j => Disjoint (Y i).C (Y j).C)
    (ne : ∀ i, (X i).W ≠ (Y i).W) :
    ∃ U : T → Finset α, (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      Fintype.card T ≤ 5 * ∑ i, if fit (X i) (Y i) (U i) then 1 else 0 := by
  let e := Fintype.equivFin T
  let x : Row α (Fintype.card T) := ⟨X ∘ e.symm,fun _ _ h => sx (e.symm.injective.ne h)⟩
  let y : Row α (Fintype.card T) := ⟨Y ∘ e.symm,fun _ _ h => sy (e.symm.injective.ne h)⟩
  obtain ⟨U,d,h⟩ := matched x y (fun i => ne _)
  refine ⟨U ∘ e,fun _ _ g => d (e.injective.ne g),?_⟩
  rw [← Equiv.sum_comp e _] at h
  simpa [x,y] using h

variable {F : Fin k → Row α n} {E R : Finset (Word k n)}
variable {S H : Finset (Fin k)}

def Distinct (F : Fin k → Row α n) (E : Finset (Word k n)) : Prop :=
  ∀ p ∈ E, Pairwise fun i j => ((F i).atL (p i)).W ≠ ((F j).atL (p j)).W

lemma start {a b : Fin k} (ab : a ≠ b) (he : Distinct F E) :
    Strong F E {a,b} {a,b} E := by
  intro T inst _ p hp hinj
  let x (i : Fin k) (t : T) := (F i).atL (p t i)
  have sep (i) (hi : i ∈ ({a,b} : Finset (Fin k))) :
      Pairwise fun t u => Disjoint (x i t).C (x i u).C :=
    fun _ _ g => (F i).sep _ _ ((hinj i hi).ne g)
  obtain ⟨U,d,h⟩ := matched_any (x a) (x b) (sep a (by simp)) (sep b (by simp))
    (fun t => he _ (hp t) ab)
  refine ⟨U,d,?_⟩
  have pack (t) (ok : fit (x a t) (x b t) (U t)) : Served F E {a,b} (p t) (U t) := by
    obtain ⟨A,B,wa,wb,dd,sa,sb⟩ := ok
    refine ⟨p t,hp t,fun _ _ => rfl,fun i => if i = a then A else B,?_,?_⟩
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · simpa [x] using And.intro wa sa
      · simpa [x,Ne.symm ab] using And.intro wb sb
    · intro i hi j hj ne
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact (ne rfl).elim
      · simpa [Ne.symm ab] using dd
      · simpa [Ne.symm ab] using dd.symm
      · exact (ne rfl).elim
  have hh : Fintype.card T ≤ 5 * ∑ t, if Served F E {a,b} (p t) (U t) then 1 else 0 := by
    refine h.trans (Nat.mul_le_mul_left 5 (sum_le_sum fun t _ => ?_))
    split_ifs with ht ht'
    · exact le_rfl
    · exact (ht' (pack t ht)).elim
    all_goals exact Nat.zero_le _
  exact (Nat.mul_le_mul (Nat.sub_le _ _) hh).trans_eq (by unfold breadth; ring)

def slice (R : Finset (Word k n)) (S : Finset (Fin k)) (p : Word k n) :=
  R.filter (Agree S p)

def Rich (H : Finset (Fin k)) (A : Finset (Word k n)) : Prop :=
  ∀ f : Fin k → Finset (Fin n), (∀ i, (f i).card ≤ budget k) →
    ∃ q ∈ A, ∀ i ∈ H, q i ∉ f i

def prune (S H : Finset (Fin k)) (R : Finset (Word k n)) :=
  R.filter fun p => Rich H (slice R S p)

lemma children {T : Type} [Fintype T] (p : T → Word k n)
    (h : ∀ t, p t ∈ prune S H R) (sz : Fintype.card T ≤ budget k) :
    ∃ q : T → Word k n, (∀ t, q t ∈ R ∧ Agree S (p t) (q t)) ∧
      ∀ i ∈ H, Function.Injective (fun t => q t i) := by
  have sel (A : Finset T) : ∃ q : T → Word k n,
      (∀ t ∈ A, q t ∈ R ∧ Agree S (p t) (q t)) ∧
      ∀ i ∈ H, Set.InjOn (fun t => q t i) A := by
    induction A using Finset.induction_on with
    | empty => exact ⟨p,by simp⟩
    | @insert t A ht ih =>
      obtain ⟨q,good,inj⟩ := ih
      obtain ⟨u,hu,fresh⟩ := (mem_filter.mp (h t)).2
        (fun i => A.image fun v => q v i) (fun _ => card_image_le.trans ((card_le_univ _).trans sz))
      let r (v : T) := if v = t then u else q v
      have new : r t = u := if_pos rfl
      have old (v) (hv : v ∈ A) : r v = q v := if_neg fun e : v = t => ht (e ▸ hv)
      refine ⟨r,?_,?_⟩
      · intro v hv
        rcases mem_insert.mp hv with rfl|s
        · rw [new]
          exact mem_filter.mp hu
        rw [old _ s]
        exact good v s
      · intro i hi v hv w hw e
        change r v i = r w i at e
        rcases mem_insert.mp hv with rfl|s <;> rcases mem_insert.mp hw with rfl|d
        · rfl
        · rw [new,old _ d] at e
          exact (fresh i hi (mem_image.mpr ⟨w,d,e.symm⟩)).elim
        · rw [old _ s,new] at e
          exact (fresh i hi (mem_image.mpr ⟨v,s,e⟩)).elim
        rw [old _ s,old _ d] at e
        exact inj i hi s d e
  obtain ⟨q,g,j⟩ := sel univ
  exact ⟨q,fun t => g t (mem_univ _),fun i hi _ _ e => j i hi (mem_univ _) (mem_univ _) e⟩

lemma join {p q : Word k n} {r : Fin k} (hr : r ∉ S) {U P : Finset α}
    (ag : Agree S p q) (old : Served F E S q U) (sub : U ⊆ P)
    (free : ¬ ((F r).atL (p r)).W P) :
    Served F E (insert r S) p ((((F r).atL (p r)).C \ P) ∪ U) := by
  obtain ⟨w,hw,aq,X,ok,dd⟩ := old
  let V := ((F r).atL (p r)).C \ P
  have hit : p r = w r := (ag _ hr).trans (aq _ hr)
  have sep (i) (hi : i ∈ S) : Disjoint V (X i) :=
    (off _ _).mono_right ((ok i hi).2.trans sub)
  refine ⟨w,hw,fun i hi => ?_,fun i => if i = r then V else X i,?_,?_⟩
  · have hn : i ∉ S := fun g => hi (mem_insert_of_mem g)
    exact (ag _ hn).trans (aq _ hn)
  · intro i hi
    rcases mem_insert.mp hi with rfl|g
    · simp only [↓reduceIte,← hit]
      exact ⟨rest _ free,subset_union_left⟩
    simp only [show i ≠ r from fun e => hr (e ▸ g),↓reduceIte]
    exact ⟨(ok i g).1,(ok i g).2.trans subset_union_right⟩
  · intro i hi j hj ne
    by_cases a : i = r
    · subst i
      have g : j ∈ S := (mem_insert.mp hj).resolve_left (Ne.symm ne)
      simpa [Ne.symm ne] using sep j g
    by_cases b : j = r
    · subst j
      simpa [a] using (sep i ((mem_insert.mp hi).resolve_left a)).symm
    simpa [a,b] using dd i ((mem_insert.mp hi).resolve_left a) j
      ((mem_insert.mp hj).resolve_left b) ne

lemma best_layer {T : Type} [Fintype T] {b a : ℕ} (hb : 0 < b)
    (u : T × Fin b → ℕ) (v : Fin b → T → ℕ)
    (old : (a+1) * Fintype.card (T × Fin b) ≤ b * ∑ z, u z)
    (cost : ∀ t, ∑ j, u (t,j) ≤ (∑ j, v j t) + 1) :
    ∃ j, a * Fintype.card T ≤ b * ∑ t, v j t := by
  have : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => ∑ t, v j t) univ_nonempty
  refine ⟨j,?_⟩
  rw [Fintype.card_prod,Fintype.card_fin, Nat.mul_comm _ b, ← Nat.mul_assoc, Nat.mul_comm (a+1),
    Nat.mul_assoc] at old
  have p := Nat.le_of_mul_le_mul_left old hb
  rw [Fintype.sum_prod_type,add_mul,one_mul] at p
  have r := sum_le_sum (s:=univ) (fun t _ => cost t)
  rw [sum_add_distrib,sum_comm (f:=fun t j => v j t),sum_const,card_univ,smul_eq_mul,mul_one] at r
  have w := sum_le_sum (s:=univ) hj
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at w
  exact (Nat.le_of_add_le_add_right (p.trans r)).trans w

lemma discount {b : ℕ} (P : Fin b → Finset α) (d : Pairwise fun i j => Disjoint (P i) (P j))
    (x : Rule α) (u v : Fin b → Prop) (serve : ∀ i, u i → ¬x.W (P i) → v i) :
    (∑ i, if u i then 1 else 0) ≤ (∑ i, if v i then 1 else 0) + 1 := by
  have c : (univ.filter fun i => x.W (P i)).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    exact Classical.byContradiction fun h => clash x (mem_filter.mp hi).2 (mem_filter.mp hj).2 (d h)
  have h : (univ.filter u) ⊆ (univ.filter v) ∪ (univ.filter fun i => x.W (P i)) := by
    intro i hi
    by_cases e : x.W (P i)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,serve i (mem_filter.mp hi).2 e⟩)
  simpa using (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left c _))

lemma lift {T : Type} [Fintype T] {r : Fin k} (hr : r ∉ S)
    (p : T → Word k n) (inj : Function.Injective (fun t => p t r))
    (q : T × Fin (breadth k) → Word k n) (agr : ∀ z, Agree S (p z.1) (q z))
    (U : T × Fin (breadth k) → Finset α) (d : Pairwise fun i j => Disjoint (U i) (U j))
    (old : (k+1-S.card) * Fintype.card (T × Fin (breadth k)) ≤ breadth k *
      ∑ z, if Served F E S (q z) (U z) then 1 else 0) :
    ∃ V : T → Finset α, (Pairwise fun i j => Disjoint (V i) (V j)) ∧
      (k+1-(insert r S).card) * Fintype.card T ≤ breadth k *
        ∑ t, if Served F E (insert r S) (p t) (V t) then 1 else 0 := by
  let P (j : Fin (breadth k)) := univ.biUnion fun t => U (t,j)
  have sub (t) (j) : U (t,j) ⊆ P j := fun _ e => mem_biUnion.mpr ⟨t,mem_univ _,e⟩
  have pd : Pairwise fun i j => Disjoint (P i) (P j) := by
    intro i j ne
    apply disjoint_left.mpr
    intro z a b
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp a
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp b
    exact disjoint_left.mp (d (fun e => ne (congrArg Prod.snd e))) ht hu
  let x (t : T) := (F r).atL (p t r)
  let V (j : Fin (breadth k)) (t : T) := ((x t).C \ P j) ∪ U (t,j)
  have vd (j) : Pairwise fun t u => Disjoint (V j t) (V j u) := by
    intro t u ne
    unfold V
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨((F r).sep _ _ (inj.ne ne)).mono sdiff_subset sdiff_subset,
      (off _ _).mono_right (sub u j)⟩,⟨(off _ _).symm.mono_left (sub t j),
      d (fun e => ne (congrArg Prod.fst e))⟩⟩
  let u (z) := Served F E S (q z) (U z)
  let v (j t) := Served F E (insert r S) (p t) (V j t)
  have st : S.card ≤ k := (card_le_univ _).trans (by simp)
  rw [show k+1-S.card = k+1-(insert r S).card+1 by rw [card_insert_of_notMem hr]; omega] at old
  obtain ⟨j,hj⟩ := best_layer (show 0 < breadth k by unfold breadth; omega)
    (fun z => if u z then 1 else 0) (fun j t => if v j t then 1 else 0) old
    (fun t => discount P pd (x t) (fun j => u (t,j)) (fun j => v j t)
      (fun j a free => join hr (agr (t,j)) a (sub t j) free))
  exact ⟨V j,vd j,hj⟩

lemma push {r : Fin k} (hr : r ∉ S) (h : Strong F E S H R) :
    Strong F E (insert r S) {r} (prune S H R) := by
  intro T inst ht p hp inj
  have step : Fintype.card (T × Fin (breadth k)) ≤ breadth k ^ (k-S.card) := by
    have e : (insert r S).card ≤ k := (card_le_univ _).trans (by simp)
    have ex : k - (insert r S).card + 1 = k - S.card := by
      rw [card_insert_of_notMem hr] at e ⊢
      omega
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ ht).trans_eq (by rw [← pow_succ,ex])
  have small : Fintype.card (T × Fin (breadth k)) ≤ budget k :=
    step.trans (Nat.pow_le_pow_right (by unfold breadth; omega) (Nat.sub_le _ _))
  obtain ⟨q,g,j⟩ := children (S:=S) (H:=H) (R:=R) (fun z : T × Fin (breadth k) => p z.1)
    (fun z => hp _) small
  obtain ⟨U,d,w⟩ := h _ step q (fun z => (g z).1) j
  exact lift hr p (inj _ (by simp)) q (fun z => (g z).2) U d w

abbrev Menu (k n : ℕ) := Fin k → Word k n → Finset (Fin n)

def Small (K : Finset (Fin k)) (A : Menu k n) : Prop :=
  (∀ i p, (A i p).card ≤ budget k) ∧
    ∀ i p q, Agree (insert i K) p q → A i p = A i q

def Covers (K S H : Finset (Fin k)) (E R : Finset (Word k n)) : Prop :=
  ∃ A : Menu k n, Small K A ∧
    ∀ p ∈ E, p ∉ R → ∃ i ∈ S, i ∉ H ∧ p i ∈ A i p

lemma cut (n : ℕ) (H : Finset (Fin k)) :
    ∃ f : Finset (Word k n) → Fin k → Finset (Fin n),
      (∀ A i, (f A i).card ≤ budget k) ∧
      ∀ A, ¬ Rich H A → ∀ p ∈ A, ∃ i ∈ H, p i ∈ f A i := by
  have one (A : Finset (Word k n)) : ∃ g : Fin k → Finset (Fin n),
      (∀ i, (g i).card ≤ budget k) ∧ (¬ Rich H A → ∀ p ∈ A, ∃ i ∈ H, p i ∈ g i) := by
    by_cases y : Rich H A
    · exact ⟨fun _ => ∅,by simp,fun h => (h y).elim⟩
    unfold Rich at y
    push Not at y
    obtain ⟨g,hg,hit⟩ := y
    exact ⟨g,hg,fun _ => hit⟩
  choose f h g using one
  exact ⟨f,h,g⟩

lemma cover_push {K : Finset (Fin k)} {r : Fin k} (hr : r ∉ S) (ks : K ⊆ S)
    (hs : H ⊆ S) (old : Covers K S H E R) :
    Covers K (insert r S) {r} E (prune S H R) := by
  obtain ⟨A,ha,w⟩ := old
  obtain ⟨f,d,y⟩ := cut n H
  let B : Menu k n := fun i p => if i ∈ H then f (slice R S p) i else A i p
  refine ⟨B,⟨?_,?_⟩,?_⟩
  · intro i p
    unfold B
    split
    · exact d _ _
    exact ha.1 i p
  · intro i p q ag
    by_cases h : i ∈ H
    · have eq : slice R S p = slice R S q := by
        apply filter_congr
        intro w _
        have step (j : Fin k) (nj : j ∉ S) : p j = q j := by
          apply ag
          intro hj
          rcases mem_insert.mp hj with rfl|h'
          · exact nj (hs h)
          exact nj (ks h')
        exact ⟨fun g j hj => (step j hj).symm.trans (g j hj),
          fun g j hj => (step j hj).trans (g j hj)⟩
      simp [B,h,eq]
    simp [B,h,ha.2 i p q ag]
  · intro p hp miss
    have nr (i : Fin k) (hi : i ∈ S) : i ∉ ({r} : Finset (Fin k)) :=
      fun e => hr ((mem_singleton.mp e) ▸ hi)
    by_cases pr : p ∈ R
    · have neg : ¬Rich H (slice R S p) := fun e => miss (mem_filter.mpr ⟨pr,e⟩)
      obtain ⟨i,hi,v⟩ := y _ neg p (mem_filter.mpr ⟨pr,fun _ _ => rfl⟩)
      exact ⟨i,mem_insert_of_mem (hs hi),nr i (hs hi),by simpa [B,hi] using v⟩
    obtain ⟨i,hi,no,v⟩ := w _ hp pr
    exact ⟨i,mem_insert_of_mem hi,nr i hi,by simpa [B,no] using v⟩

def Stage (F : Fin k → Row α n) (E : Finset (Word k n)) (K S : Finset (Fin k)) : Prop :=
  ∃ H R, H ⊆ S ∧ Strong F E S H R ∧ Covers K S H E R

lemma stage {a b : Fin k} (ab : a ≠ b) (he : Distinct F E)
    (A : Finset (Fin k)) : Stage F E {a,b} ({a,b} ∪ A) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [union_empty]
    exact ⟨_,_,Subset.rfl,start ab he,fun _ _ => ∅,⟨by simp,fun _ _ _ _ => rfl⟩,
      fun _ hp miss => (miss hp).elim⟩
  | @insert r A hr ih =>
    rw [union_insert]
    by_cases g : r ∈ ({a,b} ∪ A : Finset (Fin k))
    · rwa [insert_eq_of_mem g]
    obtain ⟨H,R,hs,good,cov⟩ := ih
    refine ⟨_,_,by simp,push g good,cover_push g subset_union_left hs cov⟩

def Failed (F : Fin k → Row α n) (E : Finset (Word k n)) : Prop :=
  ∀ q ∈ E, ∀ U, ¬ Pack F univ q U

lemma empty_top (fail : Failed F E) (h : Strong F E univ H R) (p : Word k n) : p ∉ R := by
  intro hp
  obtain ⟨U,_,w⟩ := h Unit (by simp) (fun _ => p) (fun _ => hp)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)
  have q (t : Unit) : ¬ Served F E univ p (U t) := by
    rintro ⟨v,hv,_,d⟩
    exact fail v hv _ d
  simp [q] at w

lemma predict {a b r : Fin k} (ab : a ≠ b) (ra : r ≠ a) (rb : r ≠ b)
    (he : Distinct F E) (fail : Failed F E) :
    ∃ A : Menu k n, Small {a,b} A ∧ ∀ p ∈ E, ∃ i, i ≠ r ∧ p i ∈ A i p := by
  let U := univ.erase r
  have ks : ({a,b} : Finset (Fin k)) ⊆ U := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp [U,Ne.symm ra,Ne.symm rb]
  have st := stage ab he U
  rw [union_eq_right.mpr ks] at st
  obtain ⟨H,R,hs,good,cov⟩ := st
  have nr : r ∉ U := notMem_erase _ _
  have w := push nr good
  have cc := cover_push nr ks hs cov
  rw [show insert r U = univ from insert_erase (mem_univ r)] at w cc
  obtain ⟨A,ha,f⟩ := cc
  refine ⟨A,ha,fun p hp => ?_⟩
  obtain ⟨i,_,g,e⟩ := f p hp (empty_top fail w p)
  exact ⟨i,fun h => g (mem_singleton.mpr h),e⟩

lemma predict_one (hk : 3 ≤ k) (he : Distinct F E) (fail : Failed F E) (r : Fin k) :
    ∃ A : Menu k n, Small ∅ A ∧ ∀ p ∈ E, ∃ i, i ≠ r ∧ p i ∈ A i p := by
  have h : 1 < (univ.erase r).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp h
  obtain ⟨A,H,w⟩ := predict ab (mem_erase.mp ha).1.symm (mem_erase.mp hb).1.symm he fail
  refine ⟨A,⟨H.1,fun i p q ag => H.2 i p q ?_⟩,w⟩
  exact fun j hj => ag j fun e => hj (mem_insert.mpr (Or.inl (by simpa using e)))

lemma big_region {L : ℕ} (A : Menu k n) (P : Fin k → Prop)
    (cover : ∀ p ∈ E, ∃ i, P i ∧ p i ∈ A i p) (sz : k * L < E.card) :
    ∃ i, P i ∧ L < (E.filter fun p => p i ∈ A i p).card := by
  let X (i) := E.filter fun p => p i ∈ A i p
  have sub : E ⊆ (univ.filter P).biUnion X := by
    intro p hp
    obtain ⟨i,hi,m⟩ := cover p hp
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨hp,m⟩⟩
  by_contra! h
  have w := sum_le_sum (s:=univ.filter P) (fun i hi => show (X i).card ≤ L from
    h i (mem_filter.mp hi).2)
  rw [sum_const,smul_eq_mul] at w
  have y : (univ.filter P).card ≤ k := (card_le_univ _).trans (by simp)
  exact sz.not_ge ((card_le_card sub).trans (card_biUnion_le.trans
    (w.trans (Nat.mul_le_mul_right _ y))))

lemma fiber {β : Type} [DecidableEq β] {L D : ℕ} (E : Finset (Word k n))
    (f : Word k n → β) (c : (E.image f).card ≤ D)
    (bound : ∀ U ⊆ E, (∀ p ∈ U, ∀ q ∈ U, f p = f q) → U.card ≤ L) :
    E.card ≤ D * L := by
  by_contra! h
  obtain ⟨y,hy,a⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=E) (f:=f) (t:=E.image f) (fun p hp => mem_image_of_mem f hp)
    ((Nat.mul_le_mul_right L c).trans_lt h)
  exact a.not_ge (bound _ (filter_subset _ _) fun p hp q hq =>
    (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

lemma menu_image {A : Menu k n} {K : Finset (Fin k)} (a : Small K A) (i : Fin k)
    (h : ∀ p ∈ E, p i ∈ A i p)
    (g : ∀ p ∈ E, ∀ q ∈ E, Agree (insert i K) p q) :
    (E.image fun p => p i).card ≤ budget k := by
  rcases E.eq_empty_or_nonempty with rfl|⟨q,hq⟩
  · simp
  refine (card_le_card ?_).trans (a.1 i q)
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  rw [← a.2 i p q (g p hp q hq)]
  exact h p hp

def skipTwo (x y : Fin k) (p : Word k n) (i : ↥(({x,y} : Finset (Fin k))ᶜ)) := p i.val

def Projection (E : Finset (Word k n)) (L : ℕ) :=
  ∀ x y : Fin k, x ≠ y → (E.image (skipTwo x y)).card ≤ L

lemma two_labels {L : ℕ} {A C : Menu k n} {K : Finset (Fin k)}
    {x y : Fin k} (_xy : x ≠ y) (hy : y ∈ K) (hc : Small K C) (ha : Small ∅ A)
    (cap : (E.image (skipTwo x y)).card ≤ L)
    (first : ∀ p ∈ E, p x ∈ C x p) (second : ∀ p ∈ E, p y ∈ A y p) :
    E.card ≤ L * (budget k * budget k) := by
  let I := ({x,y} : Finset (Fin k))ᶜ
  refine fiber E (skipTwo x y) cap ?_
  intro U su fixed
  have ag (p) (hp : p ∈ U) (q) (hq : q ∈ U) (i) (ix : i ≠ x) (iy : i ≠ y) :
      p i = q i := congrFun (fixed p hp q hq) ⟨i,by simp [ix,iy]⟩
  have a := menu_image (E:=U) hc x (fun _ hp => first _ (su hp)) (by
    intro p hp q hq i hi
    exact ag p hp q hq i (fun h => hi (mem_insert.mpr (Or.inl h)))
      (fun h => hi (mem_insert.mpr (Or.inr (h.symm ▸ hy)))))
  refine fiber U (fun p => p x) a ?_
  intro V sv same
  have b (p) (hp : p ∈ V) (q) (hq : q ∈ V) : Agree (insert y ∅) p q := by
    intro i hi
    by_cases eq : i = x
    · subst i
      exact same p hp q hq
    exact ag p (sv hp) q (sv hq) i eq (by simpa using hi)
  have l := menu_image (E:=V) ha y (fun _ hp => second _ (su (sv hp))) b
  rw [card_image_of_injOn] at l
  · exact l
  intro p hp q hq eq
  funext i
  by_cases e : i = y
  · subst i
    exact eq
  exact b p hp q hq i (by simpa using e)

def factor (k : ℕ) := k^3 * budget k ^ 2

lemma count_proj {D : ℕ} (cap : Projection E D) (hk : 3 ≤ k) (he : Distinct F E) (fail : Failed F E) :
    E.card ≤ factor k * D := by
  let L := D * (budget k * budget k)
  by_contra! big
  rw [show factor k * D = k * (k * (k * L)) from by unfold L factor; ring] at big
  let r : Fin k := ⟨0,by omega⟩
  obtain ⟨A,ha,oa⟩ := predict_one hk he fail r
  obtain ⟨i,_,gi⟩ := big_region A (fun i => i ≠ r) oa big
  let U := E.filter fun p => p i ∈ A i p
  obtain ⟨B,hb,ob⟩ := predict_one hk he fail i
  obtain ⟨j,ji,gj⟩ := big_region (E:=U) B (fun j => j ≠ i)
    (fun p hp => ob p (mem_filter.mp hp).1) gi
  let V := U.filter fun p => p j ∈ B j p
  have w : 0 < (({i,j} : Finset (Fin k))ᶜ).card := by
    rw [card_compl,card_pair ji.symm,Fintype.card_fin]
    omega
  obtain ⟨l,hl⟩ := card_pos.mp w
  simp only [mem_compl,mem_insert,mem_singleton,not_or] at hl
  obtain ⟨C,hc,oc⟩ := predict ji.symm hl.1 hl.2 he fail
  obtain ⟨z,_,gz⟩ := big_region (E:=V) C (fun z => z ≠ l)
    (fun p hp => oc p (mem_filter.mp (mem_filter.mp hp).1).1) gj
  have proj (x y : Fin k) (ne : x ≠ y) :
      ((V.filter fun p => p z ∈ C z p).image (skipTwo x y)).card ≤ D :=
    (card_le_card (image_mono (skipTwo x y) ((filter_subset _ _).trans
      ((filter_subset _ _).trans (filter_subset _ _))))).trans (cap x y ne)
  apply gz.not_ge
  by_cases zi : z = i
  · subst z
    exact two_labels ji.symm (by simp) hc hb (proj _ _ ji.symm) (fun p hp => (mem_filter.mp hp).2)
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
  exact two_labels zi (by simp) hc ha (proj _ _ zi) (fun p hp => (mem_filter.mp hp).2)
    (fun p hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)

lemma count (hk : 3 ≤ k) (he : Distinct F E) (fail : Failed F E) :
    E.card ≤ factor k * n^(k-2) := by
  apply count_proj _ hk he fail
  intro x y xy
  exact (card_le_univ _).trans_eq (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_compl,card_pair xy,Fintype.card_fin])

end
end MmsPruning

theorem mms_distinct_failure_bound {α : Type} [DecidableEq α] (k : ℕ) (hk : 3 ≤ k)
    (n : ℕ) (C : Fin k → Fin n → Finset α)
    (W : Fin k → Fin n → Finset α → Prop)
    (sep : ∀ i, Pairwise fun j l => Disjoint (C i j) (C i l))
    (dual : ∀ i j, mms_self_dual (C i j) (W i j))
    (E : Finset (Fin k → Fin n))
    (bad : ∀ p ∈ E, (Pairwise fun i j => W i (p i) ≠ W j (p j)) ∧
      ¬∃ X : Fin k → Finset α, (∀ i, W i (p i) (X i)) ∧
        Pairwise fun i j => Disjoint (X i) (X j)) :
    E.card ≤ (k^3 * ((5*(k+1))^k)^2) * n^(k-2) := by
  classical
  let F (i : Fin k) := MmsTrio.make n (C i) (W i) (sep i) (dual i)
  apply MmsPruning.count (F:=F) hk (fun p hp => (bad p hp).1)
  rintro p hp U ⟨X,hX,dX⟩
  exact (bad p hp).2 ⟨X,fun i => (hX i (Finset.mem_univ _)).1,
    fun i j ne => dX i (Finset.mem_univ _) j (Finset.mem_univ _) ne⟩
