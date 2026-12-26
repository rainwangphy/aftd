import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPrivateReserveColoring
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_small_crossing_core

Topic: fair_division   Node: 6dbc74500583

Provenance: helper lemma. OP-4106, IN-2739, private two-color advance selection. See state/campaigns/subadditive_half_mms/fragments.md and twohits.md. Motivated by arXiv:2612.31277 §4 and arXiv:2502.05141. For the spread method compare arXiv:2203.13379 and arXiv:2209.11347.

Let β be a finite coordinate type with decidable equality. Take natural numbers q,t,n,d with q positive, 4096d < q, 0<t and t(n+1)^2 ≤ 2^d. Let H be at most n coordinates and let F consist of more than a 1/t fraction of all words β → Fin q. Some set C of at most t coordinates has the following property. Any family J of words such that every x in F and y in J share a zero at some position of H outside C has at most a 1/t fraction of the words.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
namespace MmsFragments
open Finset MmsRareSlots
open scoped Classical
noncomputable section

variable {β X : Type} [DecidableEq β] [Fintype β] [DecidableEq X]
variable {q : ℕ} [NeZero q]
abbrev Word (β : Type) (q : ℕ) := β → Fin q
variable (G : Finset X) (B : X → Finset β)

def pieces (T : Finset β) := G.filter fun x => T ⊆ B x

def spread (q : ℕ) :=
  ∀ T : Finset β, (pieces G B T).card * q^T.card ≤ G.card * 2^T.card

def fits (W U : Finset β) (m : ℕ) :=
  ∃ y ∈ G, B y ⊆ W ∪ U ∧ (B y \ W).card ≤ m

def failures (W : Finset β) (m : ℕ) := G.filter fun x => ¬ fits G B W (B x) m

def bad (W : Finset β) (m : ℕ) :=
  G.card < (m+2) * (failures G B W m).card

def past (j : ℕ) (z : Word β q) :=
  univ.filter fun i => 0 < (z i).val ∧ (z i).val ≤ 4096*j

def block (q j : ℕ) [NeZero q] : Finset (Fin q) :=
  (univ : Finset (Fin 4096)).image fun a =>
    if h : 1+4096*j+a.val < q then (⟨_,h⟩ : Fin q) else 0

lemma sizeBlock (j : ℕ) (h : 4096*(j+1) < q) : (block q j).card = 4096 := by
  unfold block
  rw [card_image_of_injOn]
  · simp
  intro a _ b _ e
  simp only [dif_pos (show 1+4096*j+a.val < q by omega),
    dif_pos (show 1+4096*j+b.val < q by omega),Fin.mk.injEq] at e
  exact Fin.ext (by omega)

lemma block_mem (j : ℕ) (h : 4096*(j+1) < q) (v : Fin q) (m : v ∈ block q j) :
    4096*j < v.val ∧ v.val ≤ 4096*(j+1) := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp m
  rw [dif_pos (show 1+4096*j+a.val < q by omega)]
  dsimp
  omega

lemma more (j : ℕ) (z : Word β q) : past j z ⊆ past (j+1) z := by
  simp only [past,subset_iff,mem_filter,mem_univ,true_and]
  omega

def poor (q j m : ℕ) [NeZero q] : Finset (Word β q) :=
  univ.filter fun z => bad G B (past j z) m

lemma harder {U W : Finset β} (s : W ⊆ U) (m : ℕ) :
    failures G B U m ⊆ failures G B W m := by
  intro x k
  obtain ⟨u,b⟩ := mem_filter.mp k
  refine mem_filter.mpr ⟨u,?_⟩
  rintro ⟨y,t,g,l⟩
  exact b ⟨y,t,g.trans (union_subset_union s Subset.rfl),
    (card_le_card (sdiff_subset_sdiff Subset.rfl s)).trans l⟩

-- K records one fixed witness for each recolored word, with no reference to T.
lemma witness (W Y : Finset β) (m : ℕ) :
    ∃ K : Finset β, K.card ≤ 2*m+1 ∧
      ((∃ x ∈ G, B x ⊆ Y ∧ (B x \ W).card ≤ 2*m+1) →
        ∃ x ∈ G, B x ⊆ Y ∧ K = B x \ W) := by
  by_cases h : ∃ x ∈ G, B x ⊆ Y ∧ (B x \ W).card ≤ 2*m+1
  · obtain ⟨x,k,l,p⟩ := h
    exact ⟨_,p,fun _ => ⟨_,k,l,rfl⟩⟩
  exact ⟨∅,by simp,fun t => (h t).elim⟩

def small (W Y T : Finset β) (m : ℕ) :=
  ∃ y ∈ G, B y ⊆ Y ∪ T ∧ (B y \ W).card ≤ 2*m+1

def compact (W Y T : Finset β) (m : ℕ) :=
  Disjoint T Y ∧ m < T.card ∧ small G B W Y T m ∧
    ∀ D ⊆ T, small G B W Y D m → T.card ≤ D.card

lemma shrink {W Y : Finset β} {m : ℕ} (s : W ⊆ Y) (x : X)
    (p : x ∈ failures G B Y m \ failures G B W (2*m+1)) :
    ∃ T ⊆ B x, compact G B W Y T m := by
  obtain ⟨h,n⟩ := mem_sdiff.mp p
  obtain ⟨g,l⟩ := mem_filter.mp h
  have w : fits G B W (B x) (2*m+1) :=
    Classical.byContradiction fun v => n (mem_filter.mpr ⟨g,v⟩)
  obtain ⟨y,k,f,u⟩ := w
  let R := ((B x \ Y).powerset).filter fun T => small G B W Y T m
  have r : B x \ Y ∈ R := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,y,k,?_,u⟩
    simp only [subset_iff,mem_union,mem_sdiff] at f s ⊢
    grind
  obtain ⟨T,mT,b⟩ := exists_min_image R card ⟨_,r⟩
  obtain ⟨a,d⟩ := mem_filter.mp mT
  have z := mem_powerset.mp a
  refine ⟨T,z.trans sdiff_subset,sdiff_disjoint.mono_left z,?_,d,
    fun A e t => b A (mem_filter.mpr ⟨mem_powerset.mpr (e.trans z),t⟩)⟩
  by_contra! low
  obtain ⟨v,o,i,_⟩ := d
  have r : B v \ Y ⊆ T := by simp only [subset_iff,mem_union,mem_sdiff] at i ⊢; grind
  exact l ⟨v,o,i.trans (union_subset_union Subset.rfl (z.trans sdiff_subset)),
    (card_le_card r).trans low⟩

lemma marked {W Y T K : Finset β} {m : ℕ} (s : W ⊆ Y) (v : compact G B W Y T m)
    (k : (∃ x ∈ G, B x ⊆ Y ∪ T ∧ (B x \ W).card ≤ 2*m+1) →
      ∃ x ∈ G, B x ⊆ Y ∪ T ∧ K = B x \ W)
    (l : K.card ≤ 2*m+1) : T ⊆ K := by
  obtain ⟨a,_,p,b⟩ := v
  obtain ⟨x,h,t,rfl⟩ := k p
  have f : B x \ Y ⊆ T := by simp only [subset_iff,mem_union,mem_sdiff] at t ⊢; grind
  have w := b _ f ⟨x,h,by simp only [subset_iff,mem_union,mem_sdiff]; grind,l⟩
  rw [←eq_of_subset_of_card_le f w]
  exact sdiff_subset_sdiff Subset.rfl s

def roll (T : Finset β) (z v : Word β q) : Word β q :=
  fun i => if i ∈ T then v i else z i

lemma restore (T : Finset β) (z v : Word β q) :
    roll T (roll T z v) (roll T v z) = z := by
  funext i
  unfold roll
  split <;> rfl

lemma recolor {T : Finset β} {j : ℕ} (h : 4096*(j+1) < q) {v z : Word β q}
    (m : v ∈ box T (block q j)) (u : Disjoint T (past (j+1) z)) :
    past j (roll T z v) = past j z ∧
    past (j+1) (roll T z v) = past (j+1) z ∪ T := by
  have a (i : β) (b : i ∈ T) := block_mem j h (v i) (boxMem.mp m _ b)
  have e (i : β) (b : i ∈ T) : i ∉ past (j+1) z := disjoint_left.mp u b
  constructor
  · ext i
    by_cases n : i ∈ T
    · have g := a i n
      have r := e i n
      have w : roll T z v i = v i := if_pos n
      simp only [past,mem_filter,mem_univ,true_and,not_and,not_le] at r ⊢
      rw [w]
      constructor
      · intro y
        omega
      · intro y
        have r := r y.1
        omega
    · have w : roll T z v i = z i := if_neg n
      simp only [past,mem_filter,mem_univ,true_and,w]
  · ext i
    by_cases n : i ∈ T
    · have g := a i n
      have w : roll T z v i = v i := if_pos n
      simp only [past,mem_filter,mem_univ,mem_union,true_and,w]
      exact ⟨fun _ => Or.inr n,fun _ => by omega⟩
    · have w : roll T z v i = z i := if_neg n
      simp only [past,mem_filter,mem_univ,mem_union,true_and,w,n,or_false]

def left (q j m : ℕ) [NeZero q] (T : Finset β) :=
  (poor G B q j m).filter fun z => compact G B (past j z) (past (j+1) z) T m

def rightSet (q j m : ℕ) [NeZero q] (K : Word β q → Finset β) (T : Finset β) :=
  (poor G B q j m).filter fun z => T ⊆ K z

def valid (j m : ℕ) (K : Word β q → Finset β) :=
  ∀ z, (K z).card ≤ 2*m+1 ∧
    ((∃ x ∈ G, B x ⊆ past (j+1) z ∧ (B x \ past j z).card ≤ 2*m+1) →
      ∃ x ∈ G, B x ⊆ past (j+1) z ∧ K z = B x \ past j z)

lemma compare {j m : ℕ} (h : 4096*(j+1) < q) {K : Word β q → Finset β}
    (ok : valid G B j m K) (T : Finset β) :
    (left G B q j m T).card * 4096^T.card ≤
      (rightSet G B q j m K T).card * q^T.card := by
  let F := fun z : Word β q × Word β q => (roll T z.1 z.2,roll T z.2 z.1)
  have inj : Function.Injective F := Function.LeftInverse.injective
    (g:=F) (show Function.LeftInverse F F from fun ⟨z,v⟩ => Prod.ext (restore T z v) (restore T v z))
  have le : ((left G B q j m T) ×ˢ (box T (block q j))).card ≤
      ((rightSet G B q j m K T) ×ˢ (univ : Finset (Word β q))).card := by
    refine card_le_card_of_injOn F ?_ inj.injOn
    rintro ⟨z,v⟩ k
    obtain ⟨a,b⟩ := mem_product.mp k
    obtain ⟨l,t⟩ := mem_filter.mp a
    obtain ⟨r,s⟩ := recolor h b t.1
    have p := ok (roll T z v)
    rw [s,r] at p
    refine mem_product.mpr ⟨mem_filter.mpr ⟨?_,marked G B (more j z) t p.2 p.1⟩,mem_univ _⟩
    change roll T z v ∈ poor G B q j m
    simpa only [poor,mem_filter,mem_univ,true_and,r] using l
  rw [card_product,card_product,card_univ,Fintype.card_fun,Fintype.card_fin] at le
  have b := boxSize T (block q j)
  rw [sizeBlock j h] at b
  have z := Nat.mul_le_mul_right (q^T.card) le
  rw [mul_assoc,b] at z
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^Fintype.card β from pow_pos (NeZero.pos q) _)
  convert z using 1 <;> ring

lemma pairPrice {j m : ℕ} (h : 4096*(j+1) < q) {K : Word β q → Finset β}
    (ok : valid G B j m K) (sp : spread G B q) (T : Finset β) :
    (left G B q j m T).card * (pieces G B T).card * 2048^(m+1) ≤
      (rightSet G B q j m K T).card * G.card := by
  rcases (left G B q j m T).eq_empty_or_nonempty with e | ⟨z,p⟩
  · simp [e]
  have l : m+1 ≤ T.card := (mem_filter.mp p).2.2.1
  have a := Nat.mul_le_mul (compare G B h ok T) (Nat.le_refl (pieces G B T).card)
  have b := Nat.mul_le_mul_left (rightSet G B q j m K T).card (sp T)
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2048) l))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^T.card by positivity)
  calc
    _ = (left G B q j m T).card * 4096^T.card * (pieces G B T).card := by
      rw [mul_assoc _ (2048^T.card),←mul_pow]
      norm_num
      <;> ring
    _ ≤ (rightSet G B q j m K T).card * q^T.card * (pieces G B T).card := a
    _ = (rightSet G B q j m K T).card * ((pieces G B T).card * q^T.card) := by ring
    _ ≤ (rightSet G B q j m K T).card * (G.card * 2^T.card) := b
    _ = _ := by ring

lemma transpose {U V : Type} (A : Finset U) (D : Finset V) (P : U → V → Prop) :
    (∑ u ∈ A, (D.filter fun v => P u v).card) =
      ∑ v ∈ D, (A.filter fun u => P u v).card := by
  have e {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ x ∈ S, if p x then 1 else 0 := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  simp only [e]
  exact sum_comm

def falls (q j m : ℕ) [NeZero q] := poor G B q (j+1) m \ poor G B q j (2*m+1)

lemma gap {j m : ℕ} (z : Word β q) (p : z ∈ falls G B q j m) :
    z ∈ poor G B q j m ∧
    G.card ≤ (4*m+6)*(failures G B (past (j+1) z) m \ failures G B (past j z) (2*m+1)).card := by
  obtain ⟨a,b⟩ := mem_sdiff.mp p
  have u : G.card < (m+2)*(failures G B (past (j+1) z) m).card := (mem_filter.mp a).2
  have v : (2*m+3)*(failures G B (past j z) (2*m+1)).card ≤ G.card :=
    Nat.le_of_not_gt fun t => b (mem_filter.mpr ⟨mem_univ _,t⟩)
  refine ⟨mem_filter.mpr ⟨mem_univ _,u.trans_le (Nat.mul_le_mul_left _ (card_le_card
    (harder G B (more j z) m)))⟩,?_⟩
  let f := (failures G B (past (j+1) z) m)
  let g := (failures G B (past j z) (2*m+1))
  have c : f.card ≤ (f \ g).card + g.card := by
    rw [←card_sdiff_add_card_inter f g]
    exact Nat.add_le_add_left (card_le_card inter_subset_right) _
  have e := Nat.mul_le_mul_left ((2*m+3)*(m+2)) c
  change G.card ≤ (4*m+6)*(f \ g).card
  change G.card < (m+2)*f.card at u
  change (2*m+3)*g.card ≤ G.card at v
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m+1 by omega)
  nlinarith only [e,Nat.mul_le_mul_left (2*m+3) u.le,Nat.mul_le_mul_left (m+2) v,
    Nat.mul_le_mul_right (f \ g).card (show (2*m+3)*(m+2) ≤ (m+1)*(4*m+6) by nlinarith)]

lemma countStep {j m : ℕ} (h : 4096*(j+1) < q) {K : Word β q → Finset β}
    (ok : valid G B j m K) (sp : spread G B q) :
    (falls G B q j m).card * G.card * 2048^(m+1) ≤
      (4*m+6)*(poor G B q j m).card*2^(2*m+1)*G.card := by
  let P := poor G B q j m
  have step (z) (p : z ∈ falls G B q j m) :
      G.card ≤ (4*m+6)*∑ T : Finset β, if z ∈ left G B q j m T then (pieces G B T).card else 0 := by
    obtain ⟨a,b⟩ := gap G B z p
    apply le_trans b
    apply Nat.mul_le_mul_left
    let R := univ.filter fun T : Finset β => z ∈ left G B q j m T
    have sub : failures G B (past (j+1) z) m \ failures G B (past j z) (2*m+1) ⊆
        R.biUnion (pieces G B) := by
      intro x v
      obtain ⟨T,l,t⟩ := shrink G B (more j z) x v
      exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨a,t⟩⟩,
        mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp v).1).1,l⟩⟩
    rw [←sum_filter]
    exact (card_le_card sub).trans card_biUnion_le
  have g := sum_le_sum (s:=falls G B q j m) step
  rw [sum_const,smul_eq_mul,←mul_sum,sum_comm] at g
  have l (T : Finset β) :
      (∑ z ∈ falls G B q j m, if z ∈ left G B q j m T then (pieces G B T).card else 0) *
       2048^(m+1) ≤ (rightSet G B q j m K T).card * G.card := by
    rw [←sum_filter,sum_const,smul_eq_mul]
    refine le_trans ?_ (pairPrice G B h ok sp T)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_card fun _ k => (mem_filter.mp k).2))
  have price : (∑ T, (rightSet G B q j m K T).card) ≤ P.card*2^(2*m+1) := by
    unfold rightSet
    calc
      _ = ∑ z ∈ P, (univ.filter fun T => T ⊆ K z).card := by
        convert transpose univ P (fun T z => T ⊆ K z)
      _ ≤ ∑ _ ∈ P, 2^(2*m+1) := by
        refine sum_le_sum fun z _ => ?_
        have k : (univ.filter fun T => T ⊆ K z) = (K z).powerset := by ext; simp
        rw [k,card_powerset]
        exact Nat.pow_le_pow_right (by decide) (ok z).1
      _ = _ := by simp
  apply le_trans (Nat.mul_le_mul_right _ g)
  rw [mul_assoc,sum_mul]
  apply le_trans (Nat.mul_le_mul_left _ (sum_le_sum (s:=univ) fun T _ => l T))
  rw [←sum_mul,mul_assoc (4*m+6) (poor G B q j m).card,
    mul_assoc (4*m+6) (_ * _) G.card]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ price)

lemma arithmetic (m : ℕ) : 4*(4*m+6)*2^(2*m+1) ≤ 2048^(m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega,pow_add,pow_succ 2048]
    nlinarith [Nat.mul_le_mul_right (2^(2*m+1)) (show 4*(4*(m+1)+6)*4 ≤ 4*(4*m+6)*2048 by omega)]

lemma stepBound {j : ℕ} (h : 4096*(j+1) < q) (m : ℕ)
    (sp : spread G B q) (pos : G.Nonempty) :
    4*(poor G B q (j+1) m).card ≤
      4*(poor G B q j (2*m+1)).card + (poor G B q j m).card := by
  choose K ok using fun z : Word β q => witness G B (past j z) (past (j+1) z) m
  have b := countStep G B (K:=K) h (m:=m) ok sp
  have l : 4*(falls G B q j m).card ≤ (poor G B q j m).card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < G.card * 2048^(m+1) from
      Nat.mul_pos (card_pos.mpr pos) (by positivity))
    nlinarith only [b,Nat.mul_le_mul_left ((poor G B q j m).card * G.card) (arithmetic m)]
  have r := card_sdiff_add_card_inter (poor G B q (j+1) m) (poor G B q j (2*m+1))
  have u := card_le_card (show poor G B q (j+1) m ∩ poor G B q j (2*m+1) ⊆ poor G B q j (2*m+1) from inter_subset_right)
  unfold falls at l
  omega

lemma decayBound {n j : ℕ} (h : 4096*j < q) (m : ℕ) (cap : ∀ x ∈ G, (B x).card ≤ n)
    (sp : spread G B q) (pos : G.Nonempty) :
    2^j*(m+1)^2*(poor G B q j m).card ≤ (n+1)^2 * Fintype.card (Word β q) := by
  induction j generalizing m with
  | zero =>
    by_cases a : n ≤ m
    · have e : poor G B q 0 m = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z k
        have l : failures G B (past 0 z) m = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x v
          obtain ⟨u,b⟩ := mem_filter.mp v
          exact b ⟨x,u,subset_union_right,(card_le_card sdiff_subset).trans ((cap x u).trans a)⟩
        have r := (mem_filter.mp k).2
        simp [bad,l] at r
      simp [e]
    simp only [pow_zero,one_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (card_le_univ _)
  | succ j ih =>
    have h1 : 4096*j < q := by omega
    have a := stepBound G B h m sp pos
    rw [pow_succ 2 j]
    nlinarith only [ih h1 m,ih h1 (2*m+1),Nat.mul_le_mul_left (2^j*(m+1)^2) a]

end
end MmsFragments

set_option maxHeartbeats 1800000
set_option maxRecDepth 2000
namespace MmsFragments
open Finset MmsRareSlots
open scoped Classical
noncomputable section
variable {β : Type} [DecidableEq β] [Fintype β] {q t n d : ℕ} [NeZero q]

def zeros (H : Finset β) (z : Word β q) := H.filter fun i => z i = 0

lemma extract (H : Finset β) (F : Finset (Word β q)) (ht : 0 < t)
    (big : Fintype.card (Word β q) < t * F.card) :
    ∃ C : Finset β, C.card ≤ t ∧
      (pieces F (zeros H) C).Nonempty ∧
      spread (pieces F (zeros H) C) (fun x => zeros H x \ C) q := by
  let A := pieces F (zeros H)
  let p := fun C : Finset β => ((A C).card:ℚ)*((q:ℚ)/2)^C.card
  obtain ⟨C,_,b⟩ := exists_max_image univ p univ_nonempty
  have a : A ∅ = F := by simp [A,pieces]
  have low := b ∅ (mem_univ _)
  simp only [p,a,card_empty,pow_zero,mul_one] at low
  have pos : 0 < F.card := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt big)
  have hq : (0:ℚ) < q := by exact_mod_cast NeZero.pos q
  have stable : F.card * 2^C.card ≤ (A C).card * q^C.card := by
    rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)] at low
    exact_mod_cast low
  have ne : (A C).Nonempty := by
    apply card_pos.mp
    exact Nat.pos_of_mul_pos_right (lt_of_lt_of_le (Nat.mul_pos pos (by positivity)) stable)
  have sub : A C ⊆ box C ({0} : Finset (Fin q)) := by
    intro z h
    exact boxMem.mpr fun i m => mem_singleton.mpr (mem_filter.mp ((mem_filter.mp h).2 m)).2
  have u := Nat.mul_le_mul_right (q^C.card) (card_le_card sub)
  rw [boxSize,card_singleton,one_pow,one_mul] at u
  have c : 2^C.card < t := by
    apply Nat.lt_of_mul_lt_mul_right (a:=F.card)
    rw [mul_comm (2^C.card)]
    simpa only [Word,Fintype.card_fun,Fintype.card_fin] using lt_of_le_of_lt (stable.trans u)
      (show q^(Fintype.card β) < t*F.card by simpa [Word,Fintype.card_fun] using big)
  refine ⟨C,(Nat.lt_two_pow_self.trans c).le,ne,?_⟩
  intro T
  by_cases d : Disjoint C T
  · have r : pieces (A C) (fun x => zeros H x \ C) T ⊆ A (C ∪ T) := by
      intro x m
      obtain ⟨g,k⟩ := mem_filter.mp m
      obtain ⟨f,u⟩ := mem_filter.mp g
      exact mem_filter.mpr ⟨f,union_subset u (k.trans sdiff_subset)⟩
    apply le_trans (Nat.mul_le_mul_right (q^T.card) (card_le_card r))
    have z := b (C ∪ T) (mem_univ _)
    simp only [p,card_union_of_disjoint d,pow_add] at z
    rw [mul_left_comm,mul_comm (((q:ℚ)/2)^C.card) ((A (C ∪ T)).card * _),
      mul_le_mul_iff_left₀ (by positivity),div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)] at z
    exact_mod_cast z
  have e : pieces (A C) (fun x => zeros H x \ C) T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z h
    exact d (sdiff_disjoint.mono_left (mem_filter.mp h).2).symm
  change (pieces (A C) (fun x => zeros H x \ C) T).card * _ ≤ _
  rw [e,card_empty,zero_mul]
  exact Nat.zero_le _

lemma cores (h : 4096*d < q) (ht : 0 < t) (m : t*(n+1)^2 ≤ 2^d)
    (H : Finset β) (cap : H.card ≤ n)
    (F : Finset (Word β q)) (big : Fintype.card (Word β q) < t*F.card) :
    ∃ C : Finset β, C.card ≤ t ∧ ∀ J : Finset (Word β q),
      (∀ x ∈ F, ∀ y ∈ J, ∃ i ∈ zeros H x \ C, y i = 0) →
        t*J.card ≤ Fintype.card (Word β q) := by
  obtain ⟨C,c,p,s⟩ := extract H F ht big
  let G := pieces F (zeros H) C
  let B := fun x : Word β q => zeros H x \ C
  have length (x) (_ : x ∈ G) : (B x).card ≤ n :=
    (card_le_card (sdiff_subset.trans (filter_subset _ _))).trans cap
  have b := decayBound G B h 0 length s p
  rw [zero_add,one_pow,mul_one] at b
  refine ⟨C,c,fun J cross => ?_⟩
  have sub : J ⊆ poor G B q d 0 := by
    intro z k
    have f : failures G B (past d z) 0 = G := by
      apply filter_true_of_mem
      intro x _
      rintro ⟨y,l,_,u⟩
      obtain ⟨i,w,e⟩ := cross y (mem_filter.mp l).1 z k
      have a : B y \ past d z = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero u)
      have v : i ∈ B y \ past d z := mem_sdiff.mpr ⟨w,by simp [past,e]⟩
      simp [a] at v
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [bad,f]
    have g : 0 < G.card := card_pos.mpr p
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (n+1)^2 by positivity)
  nlinarith only [b,Nat.mul_le_mul m (card_le_card sub)]

end
end MmsFragments

theorem mms_small_crossing_core {β : Type} [Fintype β] [DecidableEq β]
    (q t n d : ℕ) [NeZero q] (H : Finset β) (F : Finset (β → Fin q)) :
    4096*d < q → 0 < t → t*(n+1)^2 ≤ 2^d → H.card ≤ n →
    Fintype.card (β → Fin q) < t*F.card →
    ∃ C : Finset β, C.card ≤ t ∧ ∀ J : Finset (β → Fin q),
      (∀ x ∈ F, ∀ y ∈ J, ∃ i ∈ H \ C, x i = 0 ∧ y i = 0) →
        t*J.card ≤ Fintype.card (β → Fin q) := by
  intro h ht m cap big
  obtain ⟨C,c,g⟩ := MmsFragments.cores h ht m H cap F big
  refine ⟨C,c,fun J a => g J (fun x f y j => ?_)⟩
  obtain ⟨i,k,u,v⟩ := a x f y j
  exact ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp k).1,u⟩,
    (Finset.mem_sdiff.mp k).2⟩,v⟩
