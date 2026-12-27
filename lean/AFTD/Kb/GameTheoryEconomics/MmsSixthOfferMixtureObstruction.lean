import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSixthUniformOfferObstruction
import AFTD.Kb.GameTheoryEconomics.MmsSeventhFirstLayer
import AFTD.Kb.GameTheoryEconomics.MmsSeventhThreePickingBoards
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_sixth_offer_mixture_obstruction

Topic: fair_division   Node: 6a7cf9ffa381

Provenance: helper lemma. OP-4106, IN-2977. Obstruction to extending the uniform-target trial test of mms_seventh_auction and mms_seventh_first_layer to subadditive_one_sixth_mms, using mms_sixth_uniform_offer_obstruction. Only a limitation of the separate charge estimate for each offer.

For every n ≥ 58 there is a finite monotone winning predicate with losing pairs and n disjoint classes. Each resists six losing sets and has first and second picking deletion tariffs 5/9 and 4/9. There are nonnegative prices of total 9n such that every finite probability mixture of targets with sample counts k and separate total charge bounds h for each offer has expected h/(k+1) strictly above one whenever the expected product of k and the target price is at most 9n/(n−1). Each bound must hold on all lists of k+1 trials whose distinct pairs cover the target, using the first-layer charge at q=4/9 and p=5/9. Targets may cross classes.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
namespace MmsSixthRows
open Finset MmsPicking MmsVII MmsSixthOffer
open scoped Classical
noncomputable section

variable {n : ℕ}
abbrev Goods (n : ℕ) := Fin n × G
def line (i : Fin n) (S : Finset G) := S.image (Prod.mk i)
def pull (i : Fin n) (T : Finset (Goods n)) := univ.filter (fun x => (i,x) ∈ T)
def Goal (T : Finset (Goods n)) := ∃ i, W (pull i T)
def cell (i : Fin n) := line i univ
def family (n : ℕ) := univ.image (@cell n)

@[simp] lemma sheet {i j : Fin n} {x : G} {S : Finset G} :
    (j,x) ∈ line i S ↔ i = j ∧ x ∈ S := by
  simp [line, and_assoc, and_comm]
@[simp] lemma own {i : Fin n} {x : G} {T : Finset (Goods n)} :
    x ∈ pull i T ↔ (i,x) ∈ T := by simp [pull]
lemma pull_sub (i : Fin n) {A B : Finset (Goods n)} (s : A ⊆ B) :
    pull i A ⊆ pull i B := fun _ h => own.mpr (s (own.mp h))
lemma inc : Monotone (@Goal n) := by
  rintro A B h ⟨i,a⟩
  exact ⟨i,MmsSixthOffer.mono (pull_sub i h) a⟩
lemma up (i : Fin n) (T : Finset (Goods n)) : line i (pull i T) = T ∩ cell i := by
  ext ⟨j,x⟩
  simp only [sheet,mem_inter,own,cell,mem_univ,and_true]
  grind
lemma back (i : Fin n) (S : Finset G) : pull i (line i S) = S := by
  ext; simp
lemma tiny (a b : Goods n) : ¬ Goal {a,b} := by
  rintro ⟨i,w⟩
  apply small a.2 b.2
  refine MmsSixthOffer.mono ?_ w
  intro x h
  rcases mem_insert.mp (own.mp h) with e|e
  · exact mem_insert.mpr (.inl (congrArg Prod.snd e))
  exact mem_insert.mpr (.inr (mem_singleton.mpr (congrArg Prod.snd (mem_singleton.mp e))))

lemma rank (i : Fin n) (f : Fin 6 → Finset (Goods n)) (bad : ∀ j, ¬ Goal (f j)) :
    ∃ x ∈ cell i, ∀ j, x ∉ f j := by
  obtain ⟨z,h⟩ := six (fun j => pull i (f j)) (fun j a => bad j ⟨i,a⟩)
  exact ⟨(i,z),by simp [cell],fun j a => h j (own.mpr a)⟩

lemma line_play (i : Fin n) (S : Finset G) (F : Finset (Goods n) → Prop) (b : Bool) :
    play (line i S) F b ↔ play S (fun T => F (line i T)) b := by
  induction S using Finset.strongInductionOn generalizing b F with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · have n2 : (line i S).Nonempty := ne.image _
      have er (x : G) : (line i S).erase (i,x) = line i (S.erase x) := by
        ext ⟨j,y⟩
        simp only [sheet,mem_erase]
        grind
      cases b with
      | false =>
        rw [second n2, second ne]
        constructor
        · exact fun h x hx => (ih _ (erase_ssubset hx) F true).mp (er x ▸ h _ (sheet.mpr ⟨rfl,hx⟩))
        rintro h ⟨j,x⟩ a
        obtain ⟨rfl,hx⟩ := sheet.mp a
        rw [er]
        exact (ih _ (erase_ssubset hx) F true).mpr (h x hx)
      | true =>
        rw [first n2, first ne]
        have ins (x : G) (hx : x ∈ S) :
            play ((line i S).erase (i,x)) (fun T => F (insert (i,x) T)) false ↔
            play (S.erase x) (fun T => F (line i (insert x T))) false := by
          rw [er,ih _ (erase_ssubset hx)]
          simp only [line,image_insert]
        constructor
        · rintro ⟨⟨j,x⟩,a,h⟩
          obtain ⟨rfl,hx⟩ := sheet.mp a
          exact ⟨x,hx,(ins x hx).mp h⟩
        rintro ⟨x,hx,h⟩
        exact ⟨_,sheet.mpr ⟨rfl,hx⟩,(ins x hx).mpr h⟩
    have n2 : ¬ (line i S).Nonempty := by simp [line,ne]
    rw [finish n2,finish ne]
    simp [line]

lemma local_play (i : Fin n) (S : Finset G) (b : Bool) :
    play (line i S) Goal b ↔ play S W b := by
  have e : (fun T => Goal (line i T)) = W := by
    funext T
    apply propext
    constructor
    · rintro ⟨j,h⟩
      exact MmsSixthOffer.mono (fun x a => (sheet.mp (own.mp a)).2) h
    exact fun h => ⟨i,by simpa [back] using h⟩
  rw [line_play,e]

lemma line_sum (i : Fin n) (S : Finset G) (w : Goods n → ℝ) :
    ∑ z ∈ line i S, w z = ∑ z ∈ S, w (i,z) := by
  unfold line
  exact sum_image (fun _ _ _ _ h => congrArg Prod.snd h)

lemma line_diff (i : Fin n) (S : Finset G) :
    cell i \ line i S = line i (univ \ S) := by
  ext ⟨j,z⟩
  simp only [cell,sheet,mem_univ,mem_sdiff]
  tauto

lemma tariff (i : Fin n) (b : Bool) (d : ℝ) (h : Tariff (fun S => play S W b) univ d) :
    Tariff (fun S => play S Goal b) (cell i) d := by
  obtain ⟨h0,h1,⟨w,nn,mass,lo⟩,hi⟩ := h
  refine ⟨h0,h1,⟨fun z => w z.2,fun z => nn _,?_,?_⟩,?_⟩
  · unfold cell; rw [line_sum]; exact mass
  · intro S s a
    have e : line i (pull i S) = S := (up i S).trans (inter_eq_left.mpr s)
    have k := lo (pull i S) (subset_univ _) (fun f => a (e ▸ (local_play i _ b).mpr f))
    rw [← e,line_diff,line_sum]
    exact k
  intro v nv
  obtain ⟨S,_,f,y⟩ := hi (fun z => v (i,z)) (fun z => nv _)
  refine ⟨line i S,?_,fun a => f ((local_play i S b).mp a),?_⟩
  · rintro ⟨j,z⟩ h
    exact sheet.mpr ⟨(sheet.mp h).1,mem_univ _⟩
  rw [line_diff,line_sum,cell,line_sum]
  exact y

lemma no_first (S : Finset (Goods n)) (f : ∀ i, ¬ play (pull i S) W true) :
    ¬ play S Goal true := by
  intro win
  let B : Option (Fin n) → Finset (Goods n)
    | none => S
    | some i => S ∩ cell i
  let R : Option (Fin n) → Finset (Goods n) → Prop
    | none => Goal
    | some i => MmsDenials.dual Goal (S ∩ cell i)
  have used (i : Fin n) : play (B (some i)) (R (some i)) false := by
    apply MmsDenials.dualplay
    change ¬ play (S ∩ cell i) Goal true
    rw [← up,local_play]
    exact f i
  have r : ready B R := by
    rintro (_|i) h
    · refine ⟨win,?_⟩
      rintro (_|j) ne
      · exact (ne rfl).elim
      exact used j
    exact (h (used i)).elim
  have sp : sparse B := by
    have unique {x : Goods n} {i j : Fin n} (a : x ∈ B (some i)) (b : x ∈ B (some j)) : i=j :=
      (sheet.mp (mem_inter.mp a).2).1.trans (sheet.mp (mem_inter.mp b).2).1.symm
    intro x a b c ha hb hc ab ac
    rcases a with _|i <;> rcases b with _|j <;> rcases c with _|l
    · rfl
    · exact (ab rfl).elim
    · exact (ac rfl).elim
    · exact congrArg some (unique hb hc)
    · rfl
    · exact (ac (congrArg some (unique ha hc))).elim
    · exact (ab (congrArg some (unique ha hb))).elim
    exact congrArg some (unique hb hc)
  have mb : ∀ i, Monotone (R i) := by
    rintro (_|i)
    · exact inc
    exact MmsDenials.dm inc _
  have sub : ∀ i, B i ⊆ S := by
    rintro (_|i)
    · exact Subset.refl _
    exact inter_subset_left
  obtain ⟨X,h,pw⟩ := allocate S B R sub mb sp r
  obtain ⟨i,w⟩ := (show Goal (X none) from (h none).2)
  apply (show ¬ Goal ((S ∩ cell i) \ X (some i)) from (h (some i)).2)
  refine ⟨i,MmsSixthOffer.mono ?_ w⟩
  intro z hz
  have a := own.mp hz
  exact own.mpr (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(h none).1 a,by simp [cell]⟩,
    disjoint_left.mp (pw (show none ≠ some i by simp)) a⟩)

def marked (n : ℕ) := (univ : Finset (Fin n)) ×ˢ tags
def pay (S : Finset (Goods n)) := charge Goal (family n) (4/9) (5/9) S
lemma large {S : Finset (Goods n)} (p : ¬ play S Goal true) : pay S = 9/4 := by
  have nq : ¬play S Goal false := fun v => p (tempo _ _ inc v).1
  have nl : ¬LocalWin Goal (family n) S := by
    rintro ⟨_,_,a⟩
    exact p (MmsDenials.enlarge inc inter_subset_left true a)
  unfold pay charge
  rw [if_neg nq,if_neg nl]
  norm_num

lemma minor {S : Finset (Goods n)} (p : ¬ play S Goal false) : 9/5 ≤ pay S := by
  unfold pay charge
  rw [if_neg p]
  split <;> norm_num

lemma no_mark {S : Finset (Goods n)} (e : ∀ z ∈ S, z ∉ marked n) : ¬ play S Goal true :=
  no_first S fun i => pure_loss fun z a b =>
    e (i,z) (own.mp a) (mem_product.mpr ⟨mem_univ _,b⟩)
lemma only_mark {S : Finset (Goods n)} (e : S ⊆ marked n) (le : S.card ≤ 4) :
    ¬ play S Goal true := by
  apply no_first
  intro i
  have incl : pull i S ⊆ tags := fun z a => (mem_product.mp (e (own.mp a))).2
  apply block _ (in_tags incl)
  have eq : (line i (pull i S)).card = (pull i S).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  rw [up] at eq
  exact (card_le_card inter_subset_left).trans (eq.ge.trans ((card_le_card inter_subset_left).trans le))

lemma row_lower [NeZero n] (D : Finset (Goods n)) (k : ℕ) (h : ℝ)
    (c : Table pay D (k+1) h) :
    1413/1400 ≤ h/((k:ℝ)+1) + (729/1400)*((k:ℝ)*(D ∩ marked n).card/9 - 1) := by
  refine envelope (fee:=pay) (fun _ => charge_ge (by norm_num) (by norm_num) _ _ _) (marked n)
    (fun _ z => large (no_mark z)) ?_ (fun _ s a => large (only_mark s a)) ?_ D k h c
  · intro S a
    apply minor
    intro f
    by_cases e : (S ∩ marked n).Nonempty
    · obtain ⟨x,hx⟩ := e
      have u := (mem_inter.mp hx).1
      apply no_mark (S:=S.erase x) _ ((second ⟨x,u⟩).mp f x u)
      intro y hy ty
      exact (mem_erase.mp hy).1 (card_le_one_iff.mp a (mem_inter.mpr ⟨(mem_erase.mp hy).2,ty⟩) hx)
    exact no_mark (fun z i j => e ⟨z,mem_inter.mpr ⟨i,j⟩⟩) (tempo _ _ inc f).1
  intro S s a
  apply minor
  intro f
  by_cases e : S.Nonempty
  · obtain ⟨x,hx⟩ := e
    exact only_mark ((erase_subset x S).trans s) (by rw [card_erase_of_mem hx]; omega)
      ((second ⟨x,hx⟩).mp f x hx)
  exact only_mark s (by simp [not_nonempty_iff_eq_empty.mp e]) (tempo _ _ inc f).1

def money (x : Goods n) : ℝ := if x ∈ marked n then 1 else 0
lemma amount (S : Finset (Goods n)) :
    ∑ z ∈ S, money z = ((S ∩ marked n).card : ℝ) := by
  have eq : (∑ z ∈ S ∩ marked n, money z) = ∑ z ∈ S, money z := by
    apply sum_subset inter_subset_left
    intro x hx h
    exact if_neg (fun i => h (mem_inter.mpr ⟨hx,i⟩))
  rw [← eq,sum_congr rfl (show ∀ z ∈ S ∩ marked n, money z = (1:ℝ) from
    fun _ a => if_pos (mem_inter.mp a).2)]
  simp

end
end MmsSixthRows

open Finset MmsSixthRows in
theorem mms_sixth_offer_mixture_obstruction (n : ℕ) (hn : 58 ≤ n) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (W : Finset α → Prop)
      (C : Finset (Finset α)) (w : α → ℝ),
      Monotone W ∧ (∀ x y : α, ¬ W {x,y}) ∧
      C.card = n ∧ Set.PairwiseDisjoint (C : Set (Finset α)) id ∧
      (∀ E ∈ C, (∀ f : Fin 6 → Finset α, (∀ i, ¬ W (f i)) → ∃ x ∈ E, ∀ i, x ∉ f i) ∧
        MmsVII.Tariff (fun S => MmsPicking.play S W true) E (5/9) ∧
        MmsVII.Tariff (fun S => MmsPicking.play S W false) E (4/9)) ∧
      (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 9 * (n:ℝ) ∧
      ∀ (r : ℕ) (a : Fin r → ℝ) (D : Fin r → Finset α) (k : Fin r → ℕ) (h : Fin r → ℝ),
        (∀ i, 0 ≤ a i) → (∑ i, a i) = 1 →
        (∀ i (U : Fin (k i+1) → Finset α), (∀ j t, j ≠ t → D i ⊆ U j ∪ U t) →
          ∑ j, MmsVII.charge W C (4/9) (5/9) (U j) ≤ h i) →
        ((n:ℝ) - 1) * (∑ i, a i * k i * ∑ x ∈ D i, w x) ≤ ∑ x, w x →
        1 < ∑ i, a i * (h i / ((k i:ℝ)+1)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have mass : (∑ x : Goods n, money x) = 9*(n:ℝ) := by
    rw [amount,univ_inter,marked,card_product,card_univ,Fintype.card_fin,MmsSixthOffer.tag_card]
    push_cast
    ring
  refine ⟨Goods n,inferInstance,inferInstance,Goal,family n,money,inc,tiny,?_,?_,?_,
    fun x => by unfold money; split <;> norm_num,mass,?_⟩
  · have inj : Function.Injective (@cell n) := by
      intro i j h
      have a : (i,Sum.inl 0) ∈ cell j := by rw [← h]; simp [cell]
      exact (sheet.mp a).1.symm
    rw [family,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro E e F f ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    obtain ⟨j,_,rfl⟩ := mem_image.mp f
    apply disjoint_left.mpr
    rintro ⟨a,x⟩ u v
    exact ne (congrArg cell ((sheet.mp u).1.trans (sheet.mp v).1.symm))
  · intro E e
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact ⟨MmsSixthRows.rank i,tariff i _ _ MmsSixthOffer.priceP,tariff i _ _ MmsSixthOffer.priceQ⟩
  intro r a D k h nn total cost budget
  rw [mass] at budget
  have p : (58:ℝ) ≤ n := by exact_mod_cast hn
  have bound : (∑ i, a i * k i * ∑ x ∈ D i, money x) * 57 ≤ 522 := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) - 1 by linarith)
    linarith only [p,budget]
  have comp (i : Fin r) :
      2142*a i ≤ 1400*(a i*(h i / ((k i:ℝ)+1))) +
        81*(a i*k i*∑ x ∈ D i, money x) := by
    rw [amount]
    have v := mul_le_mul_of_nonneg_left (row_lower (D i) (k i) (h i) (cost i)) (nn i)
    linarith only [v]
  have sumall := sum_le_sum (s:=univ) (fun i _ => comp i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,total] at sumall
  linarith only [sumall,bound]
