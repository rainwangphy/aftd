import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# efc_every_block_must_split

Topic: fair_division   Node: eb401caf235c

Provenance: original. Related work: OP-4563, IN-3510, related to arXiv:2610.14994. Limits of local repairs in simultaneous fairness and subsidy problems. Compare arXiv:2610.14994 Theorem 5.1 and arXiv:2609.15358 on reconfiguration. Experiments 93391, 93407, 93424, 93428, 93429, 93443 and 93453.

For any natural numbers n at least three and c,k at least one, put q=c+k+k−1. There are normalized monotone real valuations for n agents on nq goods, a complete partition P assigning q goods to each agent, and a distinguished agent z. The allocation P is EF up to k goods. There is an exactly envy-free complete allocation in which each agent retains exactly c+k−1 goods from its own initial bundle. For every complete allocation A that is both EF up to c goods and envy-freeable by nonnegative subsidies, no bundle of A contains all of P's bundle for z, and for every i other than z and every recipient j, the intersection of the original bundle of i and the new bundle of j has cardinality strictly less than c+k.
-/

set_option maxHeartbeats 1200000

namespace BlockCycle
open Finset
open scoped Classical
noncomputable section
variable {n m : ℕ}
abbrev Agent (n : ℕ) := Fin n
abbrev Lot (m : ℕ) := Finset (Fin m)

def z (hn : 3 ≤ n) : Agent n := ⟨0,by omega⟩
def first (hn : 3 ≤ n) : Agent n := ⟨1,by omega⟩
def prev (hn : 3 ≤ n) (i : Agent n) : Agent n :=
  ⟨if i.val ≤ 1 then n-1 else i.val-1,by split <;> omega⟩

variable (hn : 3 ≤ n)

lemma prev_pos (i : Agent n) : 0 < (prev hn i).val := by
  simp only [prev]
  split <;> omega

lemma prev_ne (i : Agent n) : prev hn i ≠ i := by
  intro h
  have e := congrArg Fin.val h
  simp only [prev] at e
  split at e <;> omega

lemma after (i : Agent n) (h : 0 < i.val) :
    ∃ j : Agent n, 0 < j.val ∧ prev hn j = i := by
  by_cases b : i.val = n-1
  · refine ⟨first hn,by simp [first],Fin.ext ?_⟩
    simp [prev,first,b]
  · refine ⟨⟨i.val+1,by omega⟩,by simp,Fin.ext ?_⟩
    simp only [prev]
    split <;> omega

lemma propagate (Q : Agent n → Prop) (step : ∀ i, 0 < i.val → Q i → Q (prev hn i))
    (i : Agent n) (hi : 0 < i.val) (hit : Q i) :
    ∀ j : Agent n, 0 < j.val → Q j := by
  have down : ∀ a : ℕ, ∀ x : Agent n, x.val = a → Q x →
      ∀ y : Agent n, 0 < y.val → y.val ≤ a → Q y := by
    intro a
    induction a with
    | zero => intro x e h y p b; omega
    | succ a ih =>
      intro x e h y p b
      by_cases f : y.val = x.val
      · rwa [Fin.ext f]
      have l : (prev hn x).val = a := by
        simp only [prev]
        split <;> omega
      exact ih _ l (step x (by omega) h) y p (by omega)
  have f : Q (first hn) := down _ i rfl hit _ (by simp [first]) (by change 1 ≤ i.val; omega)
  have r := step (first hn) (by simp [first]) f
  intro j p
  apply down _ _ rfl r j p
  change j.val ≤ n-1
  omega

variable (C : Agent n → Lot m)

def how (i : Agent n) (S : Lot m) := (C i ∩ S).card

lemma more (i : Agent n) {S T : Lot m} (x : S ⊆ T) : how C i S ≤ how C i T :=
  card_le_card (inter_subset_inter (Subset.refl _) x)

lemma cap (i : Agent n) {S T : Lot m} (d : Disjoint S T) :
    how C i S + how C i T ≤ (C i).card := by
  unfold how
  rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right d)]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

lemma survive (i : Agent n) (S R : Lot m) :
    how C i S ≤ how C i (S \ R) + R.card := by
  have h : C i ∩ S ⊆ (C i ∩ (S \ R)) ∪ R := by
    intro x hx
    by_cases r : x ∈ R
    · exact mem_union_right _ r
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_union_left _ (mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨b,r⟩⟩)
  exact (card_le_card h).trans (card_union_le _ _)

lemma apart (A : Fin m → Agent n) {i j} (h : i ≠ j) :
    Disjoint (allocation_bundle A i) (allocation_bundle A j) := by
  apply disjoint_left.mpr
  intro a x y
  exact h (((mem_filter.mp x).2).symm.trans (mem_filter.mp y).2)

variable (c k : ℕ)
def big (S : Lot m) := ∃ i : Agent n, 0 < i.val ∧ c+k ≤ how C i S
def jackpot (i : Agent n) (S : Lot m) :=
  (i = z hn ∧ 0 < how C (z hn) S ∧ big C c k S) ∨
  (i = first hn ∧ C (z hn) ⊆ S)
def bonus (i : Agent n) (S : Lot m) :=
  0 < i.val ∧ c+k ≤ how C (prev hn i) S
def enough (k : ℕ) (i : Agent n) (S : Lot m) :=
  (if i.val = 0 then 1 else k) ≤ how C i S
def val (i : Agent n) (S : Lot m) : ℝ :=
  if jackpot hn C c k i S then 100 else
  if bonus hn C c k i S then 10 else
  if enough C k i S then 1 else 0

lemma mono (i : Agent n) {S T : Lot m} (u : S ⊆ T) :
    val hn C c k i S ≤ val hn C c k i T := by
  have b : big C c k S → big C c k T := by
    rintro ⟨j,p,h⟩
    exact ⟨j,p,h.trans (more C j u)⟩
  have x : jackpot hn C c k i S → jackpot hn C c k i T := by
    rintro (⟨r,p,h⟩|⟨r,p⟩)
    · exact Or.inl ⟨r,lt_of_lt_of_le p (more C _ u),b h⟩
    · exact Or.inr ⟨r,p.trans u⟩
  have y : bonus hn C c k i S → bonus hn C c k i T :=
    fun h => ⟨h.1,h.2.trans (more C _ u)⟩
  have a : enough C k i S → enough C k i T :=
    fun h => le_trans h (more C _ u)
  unfold val
  split_ifs <;> norm_num <;> grind

lemma nonneg (i : Agent n) (S : Lot m) : 0 ≤ val hn C c k i S := by
  unfold val
  split_ifs <;> norm_num

lemma floor_one (i : Agent n) {S : Lot m} (h : enough C k i S) :
    1 ≤ val hn C c k i S := by
  unfold val
  rw [if_pos h]
  split_ifs <;> norm_num

lemma quiet (i : Agent n) {S : Lot m} (h : ¬ jackpot hn C c k i S)
    (g : ¬ bonus hn C c k i S) : val hn C c k i S ≤ 1 := by
  unfold val
  rw [if_neg h,if_neg g]
  split_ifs <;> norm_num

lemma plain {S : Lot m} (h : ¬ big C c k S) (e : ¬ C (z hn) ⊆ S) (i : Agent n) :
    val hn C c k i S ≤ 1 := by
  apply quiet
  · rintro (⟨_,_,u⟩|⟨_,u⟩)
    · exact h u
    · exact e u
  · exact fun a => h ⟨_,prev_pos hn i,a.2⟩

variable {c k}
lemma obstruction (hc : 0 < c) (hk : 0 < k)
    (size : ∀ i, (C i).card = c+k+k-1)
    (A : Fin m → Agent n)
    (fair : allocation_is_efc c (val hn C c k) A)
    (paid : allocation_is_envy_freeable (val hn C c k) A) :
    (∀ j, ¬ C (z hn) ⊆ allocation_bundle A j) ∧
    (∀ j, ¬ big C c k (allocation_bundle A j)) := by
  obtain ⟨p,_,pref⟩ := paid
  let B := allocation_bundle A
  let V := val hn C c k
  have swap (i j) : V i (B j) ≤ V i (B i) + V j (B j) := by
    dsimp [V,B]
    linarith only [pref i j,pref j i,nonneg hn C c k j (allocation_bundle A i)]
  have zf : z hn ≠ first hn := by simp [z,first,Fin.ext_iff]
  have full (j) (h : C (z hn) ⊆ B j) :
      how C (z hn) (B j) = c+k+k-1 := by
    rw [how,inter_eq_left.mpr h,size]
  have same (j) (h : C (z hn) ⊆ B j) : j = z hn := by
    by_contra ne
    have q := cap C (z hn) (apart A ne)
    rw [size] at q
    have l := full j h
    change how C (z hn) (B j) + how C (z hn) (B (z hn)) ≤ _ at q
    have e : how C (z hn) (B (z hn)) = 0 := by omega
    obtain ⟨R,_,r,t⟩ := fair (z hn) j
    have u := survive C (z hn) (B j) R
    have b : enough C k (z hn) (B j \ R) := by
      unfold enough
      rw [if_pos (show (z hn).val = 0 from rfl)]
      omega
    have g := le_trans (floor_one hn C c k _ b) t
    have a : ¬ jackpot hn C c k (z hn) (B (z hn)) :=
      fun s => s.elim (fun x => by have := x.2.1; omega) (fun x => zf x.1)
    have d : ¬ bonus hn C c k (z hn) (B (z hn)) := fun x => by simpa [z] using x.1
    have f : ¬ enough C k (z hn) (B (z hn)) := by
      unfold enough
      rw [e]
      split <;> omega
    change (1:ℝ) ≤ val hn C c k (z hn) (B (z hn)) at g
    rw [val,if_neg a,if_neg d,if_neg f] at g
    norm_num at g
  let Bad := fun i : Agent n => ∃ j, j ≠ i ∧ c+k ≤ how C i (B j)
  have force (i : Agent n) (pos : 0 < i.val) (h : Bad i) :
      c+k ≤ how C (prev hn i) (B i) := by
    obtain ⟨j,ne,u⟩ := h
    have q := cap C i (apart A ne)
    rw [size] at q
    change how C i (B j) + how C i (B i) ≤ _ at q
    obtain ⟨R,_,r,t⟩ := fair i j
    have f := survive C i (B j) R
    have b : enough C k i (B j \ R) := by
      unfold enough
      rw [if_neg (by omega)]
      omega
    have g := le_trans (floor_one hn C c k _ b) t
    have a : ¬ jackpot hn C c k i (B i) := by
      rintro (⟨e,_⟩|⟨_,e⟩)
      · rw [e] at pos
        simp [z] at pos
      · rw [same i e] at pos
        simp [z] at pos
    have d : ¬ enough C k i (B i) := by
      unfold enough
      rw [if_neg (by omega)]
      omega
    by_contra l
    have no : ¬ bonus hn C c k i (B i) := fun a => l a.2
    change (1:ℝ) ≤ val hn C c k i (B i) at g
    rw [val,if_neg a,if_neg no,if_neg d] at g
    norm_num at g
  have spread (i : Agent n) (pos : 0 < i.val) (h : Bad i) :
      ∀ j : Agent n, 0 < j.val → c+k ≤ how C (prev hn j) (B j) := by
    have s : ∀ i : Agent n, 0 < i.val → Bad i → Bad (prev hn i) :=
      fun a l b => ⟨a,(prev_ne hn a).symm,force a l b⟩
    exact fun j b => force j b (propagate hn Bad s i pos h j b)
  have noZ : ¬ big C c k (B (z hn)) := by
    rintro ⟨i,l,u⟩
    have ne : z hn ≠ i := by rintro rfl; simp [z] at l
    obtain ⟨j,pj,e⟩ := after hn i l
    have b := spread i l ⟨_,ne,u⟩ j pj
    rw [e] at b
    have nj : z hn ≠ j := by rintro rfl; simp [z] at pj
    have w := cap C i (apart A nj)
    rw [size] at w
    change how C i (B (z hn)) + how C i (B j) ≤ _ at w
    omega
  have calm (i) : ¬ jackpot hn C c k i (B i) := by
    rintro (⟨rfl,_,h⟩|⟨rfl,h⟩)
    · exact noZ h
    · exact zf (same _ h).symm
  have noPayoff (i j) : ¬ jackpot hn C c k i (B j) := by
    intro q
    have v : V i (B j) = 100 := if_pos q
    have b (a) : V a (B a) ≤ 10 := by
      dsimp [V,val]
      rw [if_neg (calm a)]
      split_ifs <;> norm_num
    linarith only [v,b i,b j,swap i j]
  have noFull (j) : ¬ C (z hn) ⊆ B j :=
    fun e => noPayoff (first hn) j (Or.inr ⟨rfl,e⟩)
  have noBad (i : Agent n) (pos : 0 < i.val) : ¬ Bad i := by
    intro q
    apply noFull (z hn)
    intro x xz
    by_cases e : A x = z hn
    · exact mem_filter.mpr ⟨mem_univ _,e⟩
    have l : 0 < (A x).val := by
      by_contra! h
      exact e (Fin.ext (by simp [z]; omega))
    have t : 0 < how C (z hn) (B (A x)) := card_pos.mpr
      ⟨x,mem_inter.mpr ⟨xz,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
    exact (noPayoff (z hn) (A x) (Or.inl ⟨rfl,t,_,prev_pos hn _,spread _ pos q _ l⟩)).elim
  have low (i) : V i (B i) ≤ 1 := by
    apply quiet hn C c k i (calm i)
    intro t
    exact noBad _ (prev_pos hn i) ⟨i,(prev_ne hn i).symm,t.2⟩
  refine ⟨noFull,?_⟩
  intro j
  rintro ⟨i,q,l⟩
  obtain ⟨a,ha,e⟩ := after hn i q
  have b : bonus hn C c k a (B j) := ⟨ha,by rwa [e]⟩
  have v : V a (B j) = 10 := by
    change val hn C c k a (B j) = _
    rw [val,if_neg (noPayoff a j),if_pos b]
  linarith only [v,low a,low j,swap a j]

def source (n q : ℕ) (x : Fin (n*q)) : Fin n :=
  (finProdFinEquiv.symm x).1

lemma count (n q : ℕ) (i : Fin n) :
    (allocation_bundle (source n q) i).card = q := by
  let f := fun a : Fin q => finProdFinEquiv (i,a)
  have inj : Function.Injective f := by
    intro a b e
    exact (Prod.mk.inj (finProdFinEquiv.injective e)).2
  have e : allocation_bundle (source n q) i = univ.image f := by
    ext x
    rw [allocation_bundle,Finset.mem_filter,Finset.mem_image]
    constructor
    · intro u
      have t : (finProdFinEquiv.symm x).1 = i := u.2
      refine ⟨(finProdFinEquiv.symm x).2,mem_univ _,?_⟩
      dsimp [f]
      rw [← t,Prod.mk.eta,Equiv.apply_symm_apply]
    · rintro ⟨a,_,rfl⟩
      refine ⟨mem_univ _,?_⟩
      change (finProdFinEquiv.symm (finProdFinEquiv (i,a))).1 = i
      rw [Equiv.symm_apply_apply]
  rw [e,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

lemma normalized (hc : 0 < c) (hk : 0 < k)
    (size : ∀ i, (C i).card = c+k+k-1) (i : Agent n) :
    val hn C c k i ∅ = 0 ∧ is_monotone_valuation (val hn C c k i) := by
  have h : ¬ C (z hn) ⊆ ∅ := by
    intro o
    have q := card_le_card o
    rw [size,card_empty] at q
    omega
  have x : ¬ jackpot hn C c k i ∅ := by
    rintro (⟨_,p,_⟩|⟨_,p⟩)
    · simp [how] at p
    · exact h p
  have y : ¬ bonus hn C c k i ∅ := by
    rintro ⟨_,p⟩
    simp [how] at p
    omega
  have a : ¬ enough C k i ∅ := by
    unfold enough
    simp only [how,inter_empty,card_empty]
    split <;> omega
  exact ⟨by rw [val,if_neg x,if_neg y,if_neg a],nonneg hn C c k i _,fun _ _ u => mono hn C c k i u⟩

lemma splitMenu (hc : 0 < c) (hk : 0 < k) (P : Fin m → Agent n)
    (eq : C = allocation_bundle P)
    (size : ∀ i, (C i).card = c+k+k-1) :
    allocation_is_efc k (val hn C c k) P ∧
    ∃ A : Fin m → Agent n, (∀ i j, val hn C c k i (allocation_bundle A j) ≤
      val hn C c k i (allocation_bundle A i)) ∧
      ∀ i, how C i (allocation_bundle A i) = c+k-1 := by
  have sets (i : Agent n) : ∃ T ⊆ C i, T.card = k :=
    exists_subset_card_eq (by rw [size]; omega)
  choose T sub num using sets
  let alt (i : Agent n) := if i = z hn then first hn else z hn
  have diff (i) : alt i ≠ i := by
    unfold alt
    split
    · subst i
      simp [first,z,Fin.ext_iff]
    · exact Ne.symm (by assumption)
  let A (x : Fin m) := if x ∈ T (P x) then alt (P x) else P x
  let B := allocation_bundle A
  have mem (i) {x} : x ∈ C i ↔ P x = i := by simp [eq,allocation_bundle]
  have memB (i) {x} : x ∈ B i ↔ A x = i := by simp [B,allocation_bundle]
  have self (i) : C i ∩ B i = C i \ T i := by
    ext x
    simp only [mem_inter,memB,mem_sdiff]
    constructor
    · rintro ⟨u,l⟩
      refine ⟨u,fun t => diff i ?_⟩
      simpa [A,(mem i).mp u,t] using l
    · rintro ⟨u,l⟩
      exact ⟨u,by simp [A,(mem i).mp u,l]⟩
  have countOwn (i) : how C i (B i) = c+k-1 := by
    rw [how,self,card_sdiff_of_subset (sub i),size,num]
    omega
  have countOther (i j) (d : i ≠ j) : how C i (B j) ≤ k := by
    have e : C i ∩ B j ⊆ T i := by
      intro x v
      obtain ⟨b,e⟩ := mem_inter.mp v
      by_contra u
      have l := (memB j).mp e
      exact d (by simpa [A,(mem i).mp b,u] using l)
    exact (card_le_card e).trans (num _).le
  have limit (i j) : how C i (B j) < c+k := by
    by_cases e : i = j
    · subst i
      rw [countOwn]
      omega
    have x := countOther i j e
    omega
  have small (i j) : val hn C c k i (B j) ≤ 1 := by
    apply plain
    · rintro ⟨a,_,o⟩
      exact (limit a j).not_ge o
    intro h
    have x := limit (z hn) j
    rw [how,inter_eq_left.mpr h,size] at x
    omega
  have sat (i) : 1 ≤ val hn C c k i (B i) := by
    apply floor_one
    rw [enough,countOwn]
    split <;> omega
  refine ⟨?_,A,fun i j => (small i j).trans (sat i),countOwn⟩
  intro i j
  refine ⟨T j,eq ▸ sub j,(num j).le,?_⟩
  have l : C j \ T j ⊆ B j := by rw [← self]; exact inter_subset_right
  have a : enough C k i (C i) := by
    rw [enough,how,inter_self,size]
    split <;> omega
  have e := ((mono hn C c k i l).trans (small i j)).trans (floor_one hn C c k i a)
  rw [show allocation_bundle P j = C j by rw [eq],show allocation_bundle P i = C i by rw [eq]]
  exact e
end
end BlockCycle

open Finset in
/-- For any natural numbers n at least three and c,k at least one, put q=c+k+k−1. There are normalized monotone real valuations for n agents on nq goods, a complete partition P assigning q goods to each agent, and a distinguished agent z. The allocation P is EF up to k goods. There is an exactly envy-free complete allocation in which each agent retains exactly c+k−1 goods from its own initial bundle. For every complete allocation A that is both EF up to c goods and envy-freeable by nonnegative subsidies, no bundle of A contains all of P's bundle for z, and for every i other than z and every recipient j, the intersection of the original bundle of i and the new bundle of j has cardinality strictly less than c+k. -/
theorem efc_every_block_must_split {n c k : ℕ} (hn : 3 ≤ n) (hc : 0 < c) (hk : 0 < k) :
    ∃ (v : Fin n → Finset (Fin (n*(c+k+k-1))) → ℝ)
      (P : Fin (n*(c+k+k-1)) → Fin n) (z : Fin n),
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) ∧
      (∀ i, (allocation_bundle P i).card = c+k+k-1) ∧
      allocation_is_efc k v P ∧
      (∃ A : Fin (n*(c+k+k-1)) → Fin n,
        (∀ i j, v i (allocation_bundle A j) ≤ v i (allocation_bundle A i)) ∧
        ∀ i, (allocation_bundle P i ∩ allocation_bundle A i).card = c+k-1) ∧
      ∀ A, allocation_is_efc c v A → allocation_is_envy_freeable v A →
        (∀ j, ¬ allocation_bundle P z ⊆ allocation_bundle A j) ∧
        ∀ i, i ≠ z → ∀ j, (allocation_bundle P i ∩ allocation_bundle A j).card < c+k := by
  let P := BlockCycle.source n (c+k+k-1)
  let C := allocation_bundle P
  have size : ∀ i, (C i).card = c+k+k-1 := BlockCycle.count _ _
  obtain ⟨orig,ex⟩ := BlockCycle.splitMenu hn C hc hk P rfl size
  refine ⟨BlockCycle.val hn C c k,P,BlockCycle.z hn,
    BlockCycle.normalized hn C hc hk size,size,orig,ex,?_⟩
  intro A a b
  obtain ⟨s,t⟩ := BlockCycle.obstruction hn C hc hk size A a b
  refine ⟨s,?_⟩
  intro i h j
  have l : 0 < i.val := by
    by_contra! u
    exact h (Fin.ext (by simp [BlockCycle.z]; omega))
  exact lt_of_not_ge (fun r => t j ⟨i,l,r⟩)
