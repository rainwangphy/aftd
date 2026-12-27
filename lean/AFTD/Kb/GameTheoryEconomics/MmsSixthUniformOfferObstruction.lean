import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSeventhFirstLayer
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.MmsPickAgainstMatching
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MmsSeventhThreePickingBoards

/-!
# mms_sixth_uniform_offer_obstruction

Topic: fair_division   Node: 8e90ca675395

Provenance: helper lemma. OP-4106, IN-2977. Tests the first offer for subadditive_one_sixth_mms. Uses the charge and tariffs of mms_seventh_first_layer, the paired word masks of mms_seventh_second_pick_price_obstruction and the matching strategy of mms_pick_against_matching. See the campaign note on first offers. Experiments 82686, 82719 and 82775.

There is a finite monotone winning predicate with losing pairs, no cover by six losers, first and second picking deletion tariffs 5/9 and 4/9, and nonnegative prices summing to nine. For any target D and integer k ≥ 0, let h bound the total one-class charge on every list of k+1 trials with each pair covering D. Then the mean charge bound h/(k+1) plus 729/1400 times the excess of k times the target price divided by nine over one is at least 1413/1400. Targets of prices seven and two achieve total bounds 9/4 and 117/20 with two and seven trials respectively.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
namespace MmsSixthOffer
open Finset MmsPicking MmsVII
open scoped Classical
noncomputable section

abbrev Dir := Fin 9 × Bool
abbrev Word := Fin 6 → Dir
abbrev G := Fin 9 ⊕ (Bool × Word)
abbrev Slot := (Fin 9 × Fin 9) ⊕ (Word → Bool)
abbrev L := Slot × Dir
abbrev Place := Fin 9 ⊕ (Bool × Bool)
def takes : L → G → Prop
  | (.inl i,_), .inl j => i.1 = j ∨ i.2 = j
  | (.inl _,d), .inr u => ∀ l, u.2 l ≠ d
  | (.inr _,_), .inl _ => False
  | (.inr i,_), .inr u => i u.2 = u.1

def mask (l : L) : Finset G := univ.filter (takes l)
lemma mem (l : L) (z : G) : z ∈ mask l ↔ takes l z := by simp [mask]

def dir (z : G) : Fin 6 → Dir := Sum.elim (fun _ _ => (0,false)) Prod.snd z
def tag (z : G) : Fin 9 := Sum.elim id (fun _ => 0) z

lemma pairs (z y : G) : ∃ i, z ∈ mask i ∧ y ∈ mask i := by
  let u : Fin 6 × Bool → Dir := fun e => if e.2 then dir y e.1 else dir z e.1
  have no : ¬Function.Surjective u := by
    intro h
    have := Fintype.card_le_of_surjective _ h
    simp [Dir] at this
  unfold Function.Surjective at no
  push Not at no
  obtain ⟨d,hd⟩ := no
  refine ⟨(.inl (tag z,tag y),d), (mem _ _).mpr ?_, (mem _ _).mpr ?_⟩
  · cases z with
    | inl j => exact Or.inl rfl
    | inr a => exact fun k => hd (k,false)
  · cases y with
    | inl j => exact Or.inr rfl
    | inr a => exact fun k => hd (k,true)

def place (w : Word) : L → Bool → Place
  | (.inl a,_), false => .inl a.1
  | (.inl a,_), true => .inl a.2
  | (.inr i,_), b => .inr (i w,b)

lemma rank (f : Fin 6 → L) : ∃ z, ∀ j, z ∉ mask (f j) := by
  let w : Word := fun k => (f k).2
  let u : Fin 6 × Bool → Place := fun e => place w (f e.1) e.2
  have fail : ¬Function.Surjective u := by
    intro h
    have := Fintype.card_le_of_surjective _ h
    simp [Place] at this
  unfold Function.Surjective at fail
  push Not at fail
  obtain ⟨i,hi⟩ := fail
  have avoid (j b) : place w (f j) b ≠ i := hi (j,b)
  cases i with
  | inl i =>
    refine ⟨.inl i,fun j => ?_⟩
    rw [mem]
    have t := avoid j false
    have r := avoid j true
    rcases e : f j with ⟨b,d⟩
    rw [e] at t r
    cases b <;> simp [takes,place] at t r ⊢
    exact ⟨t,r⟩
  | inr a =>
    refine ⟨.inr (a.1,w),fun j => ?_⟩
    rw [mem]
    have t := avoid j a.2
    rcases e : f j with ⟨b,d⟩
    rw [e] at t
    cases b with
    | inl u => exact fun h => h j (congrArg Prod.snd e)
    | inr u => exact fun h => t (congrArg Sum.inr (Prod.ext h rfl))

def W (S : Finset G) := ∀ i, ¬ S ⊆ mask i
lemma mono : Monotone W := fun _ _ st h l k => h l (st.trans k)
lemma small (a b : G) : ¬ W {a,b} := by
  obtain ⟨i,h,k⟩ := pairs a b
  exact fun w => w i (insert_subset h (singleton_subset_iff.mpr k))

lemma six (f : Fin 6 → Finset G) (h : ∀ j, ¬ W (f j)) : ∃ z, ∀ j, z ∉ f j := by
  have bad (j : Fin 6) : ∃ i, f j ⊆ mask i := by
    by_contra! n
    exact h j n
  choose i hi using bad
  obtain ⟨z,hz⟩ := rank i
  exact ⟨z,fun j a => hz j (hi j a)⟩

def tags : Finset G := univ.image (fun i : Fin 9 => (Sum.inl i : G))
@[simp] lemma tag_mem (i : Fin 9) : (.inl i : G) ∈ tags := by simp [tags]
@[simp] lemma copy_out (v : Bool × Word) : (.inr v : G) ∉ tags := by simp [tags]
@[simp] lemma tag_card : tags.card = 9 := by
  rw [tags,card_image_of_injective]
  · simp
  exact fun _ _ => Sum.inl.inj

def price (z : G) : ℝ := if z ∈ tags then 1 else 0
lemma price_sum (S : Finset G) : ∑ z ∈ S, price z = ((S ∩ tags).card : ℝ) := by
  unfold price
  rw [← sum_filter,filter_mem_eq_inter]
  simp

lemma loss_size {S : Finset G} (h : ¬ W S) : (S ∩ tags).card ≤ 2 := by
  obtain ⟨l,hl⟩ : ∃ i, S ⊆ mask i := by by_contra! t; exact h t
  rcases l with ⟨b,d⟩
  cases b with
  | inl a =>
    have sub : S ∩ tags ⊆ {Sum.inl a.1,Sum.inl a.2} := by
      intro z hz
      obtain ⟨p,q⟩ := mem_inter.mp hz
      have v := (mem _ _).mp (hl p)
      cases z with
      | inl j =>
        simp only [mem_insert,mem_singleton,Sum.inl.injEq]
        exact (show a.1 = j ∨ a.2 = j from v).imp Eq.symm Eq.symm
      | inr c => exact (copy_out c q).elim
    exact (card_le_card sub).trans card_le_two
  | inr a =>
    have n : S ∩ tags = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨p,q⟩ := mem_inter.mp hz
      have v := (mem _ _).mp (hl p)
      cases z with
      | inl j => exact v
      | inr c => exact copy_out c q
    simp [n]

lemma first_size {S : Finset G} (h : ¬ play S W true) : (S ∩ tags).card ≤ 4 := by
  have l : ¬ ∀ U ⊆ S, W U ∨ W (S \ U) := fun k => h (start mono k)
  push Not at l
  obtain ⟨U,_,a,b⟩ := l
  have sub : S ∩ tags ⊆ (U ∩ tags) ∪ ((S \ U) ∩ tags) := by
    intro z hz
    simp only [mem_inter,mem_sdiff,mem_union] at hz ⊢
    tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (loss_size a) (loss_size b)))

lemma second_size {S : Finset G} (h : ¬ play S W false) : (S ∩ tags).card ≤ 5 := by
  by_cases ne : S.Nonempty
  · rw [second ne] at h
    push Not at h
    obtain ⟨e,_,f⟩ := h
    have sub : S ∩ tags ⊆ insert e (S.erase e ∩ tags) := by
      intro z hz
      simp only [mem_inter,mem_insert,mem_erase] at hz ⊢
      tauto
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (first_size f) 1))
  simp [not_nonempty_iff_eq_empty.mp ne]

lemma against {α : Type} [DecidableEq α] (U : Finset α)
    (R : α → α → Prop) (sym : ∀ x y, R x y → R y x)
    (matchR : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → R x y → R x z → y = z)
    (F : Finset α → Prop) (win : play U F true) :
    ∃ S ⊆ U, F S ∧ ∀ x ∈ S, ∀ y ∈ S, R x y → x = y := by
  have aux (V : Finset α) (F : Finset α → Prop) (sub : V ⊆ U)
      (h : MmsPicking.play V F true) :
      ∃ S ⊆ V, F S ∧ ∀ x ∈ S, ∀ y ∈ S, R x y → x = y := by
    induction V using Finset.strongInductionOn generalizing F with
    | _ V ih =>
      by_cases ne : V.Nonempty
      · obtain ⟨x,hx,t⟩ := (MmsPicking.first ne).mp h
        let G := fun S => F (insert x S)
        have rest : ∃ T ⊆ V.erase x, MmsPicking.play T G true ∧ ∀ y ∈ T, ¬ R x y := by
          by_cases a : (V.erase x).Nonempty
          · have choose : ∃ z ∈ V.erase x, ∀ y ∈ V.erase x, R x y → y = z := by
              by_cases k : ∃ y ∈ V.erase x, R x y
              · obtain ⟨z,hz,kz⟩ := k
                refine ⟨z,hz,fun y hy ry => matchR x (sub hx) y
                  (sub (Finset.mem_erase.mp hy).2) z (sub (Finset.mem_erase.mp hz).2)
                  (Finset.mem_erase.mp hy).1.symm (Finset.mem_erase.mp hz).1.symm ry kz⟩
              obtain ⟨z,hz⟩ := a
              exact ⟨z,hz,fun y hy ry => (k ⟨y,hy,ry⟩).elim⟩
            obtain ⟨z,hz,f⟩ := choose
            exact ⟨_, Finset.erase_subset z _, (MmsPicking.second a).mp t z hz,
              fun y hy ry => (Finset.mem_erase.mp hy).1 (f y (Finset.mem_erase.mp hy).2 ry)⟩
          refine ⟨_,Finset.Subset.refl _,(MmsPicking.finish a true).mpr
            ((MmsPicking.finish a false).mp t),fun y hy => ?_⟩
          exact (a ⟨y,hy⟩).elim
        obtain ⟨T,subT,wT,avoid⟩ := rest
        have sm := Finset.ssubset_of_subset_of_ssubset subT (Finset.erase_ssubset hx)
        obtain ⟨S,ss,ws,indS⟩ := ih T sm G (sm.1.trans sub) wT
        refine ⟨insert x S,Finset.insert_subset hx (ss.trans sm.1),ws,?_⟩
        intro y hy z hz r
        rcases Finset.mem_insert.mp hy with rfl|a <;> rcases Finset.mem_insert.mp hz with rfl|b
        · rfl
        · exact (avoid _ (ss b) r).elim
        · exact (avoid _ (ss a) (sym _ _ r)).elim
        · exact indS _ a _ b r
      exact ⟨∅,Finset.empty_subset _,(MmsPicking.finish ne true).mp h,by simp⟩
  exact aux U F (Finset.Subset.refl _) win

lemma pure_loss {S : Finset G} (sub : ∀ z ∈ S, z ∉ tags) : ¬ play S W true := by
  intro win
  have form (z : G) (hz : z ∈ S) : ∃ i : Bool, z = .inr (i,dir z) := by
    cases z with
    | inl j => exact (sub _ hz (tag_mem j)).elim
    | inr u => exact ⟨u.1,rfl⟩
  obtain ⟨T,ss,w,indS⟩ := against S (fun x y => dir x = dir y)
    (fun _ _ k => k.symm)
    (by
      intro x hx y hy z hz xy xz ry rz
      obtain ⟨i,ex⟩ := form x hx
      obtain ⟨j,ey⟩ := form y hy
      obtain ⟨k,ez⟩ := form z hz
      rw [← ry] at ey
      rw [← rz] at ez
      have a : i ≠ j := fun g => xy (ex.trans (by rw [g,← ey]))
      have c : i ≠ k := fun g => xz (ex.trans (by rw [g,← ez]))
      have eq := (show ∀ i j k : Bool, i ≠ j → i ≠ k → j = k by decide) i j k a c
      exact ey.trans (by rw [eq,← ez])) W win
  have sel (u : Word) : ∃ i : Bool, ∀ j : Bool, (.inr (j,u) : G) ∈ T → i=j := by
    by_cases k : ∃ i : Bool, (.inr (i,u) : G) ∈ T
    · obtain ⟨i,t⟩ := k
      exact ⟨i,fun j hj => congrArg Prod.fst (Sum.inr.inj (indS _ t _ hj rfl))⟩
    exact ⟨false,fun j hj => (k ⟨j,hj⟩).elim⟩
  choose f hf using sel
  apply w (.inr f,(0,false))
  intro z hz
  cases z with
  | inl j => exact (sub _ (ss hz) (tag_mem j)).elim
  | inr u => exact (mem _ _).mpr (hf u.2 u.1 hz)

def misses (d : Dir) (S : Finset G) : Prop :=
  ∀ v : Bool × Word, Sum.inr v ∈ S → ∀ l, v.2 l ≠ d

lemma lost (d : Dir) {T : Finset G} (miss : misses d T) (le : (T ∩ tags).card ≤ 2) :
    ¬ W T := by
  have two : ∃ g h : G, ∀ z ∈ T ∩ tags, z = g ∨ z = h := by
    by_cases n : (T ∩ tags).Nonempty
    · obtain ⟨g,hg⟩ := n
      have a : ((T ∩ tags).erase g).card ≤ 1 := by rw [card_erase_of_mem hg]; omega
      obtain ⟨u,hu⟩ := card_le_one_iff_subset_singleton.mp a
      exact ⟨g,u,fun z hz => or_iff_not_imp_left.mpr fun k =>
        mem_singleton.mp (hu (mem_erase.mpr ⟨k,hz⟩))⟩
    exact ⟨.inl 0,.inl 0,fun z hz => (n ⟨z,hz⟩).elim⟩
  obtain ⟨g,h,r⟩ := two
  intro w
  apply w (.inl (tag g,tag h),d)
  intro z hz
  rw [mem]
  cases z with
  | inl i =>
    rcases r _ (mem_inter.mpr ⟨hz,tag_mem i⟩) with e|e
    · exact Or.inl (congrArg tag e.symm)
    exact Or.inr (congrArg tag e.symm)
  | inr v => exact miss v hz

lemma block (d : Dir) {S : Finset G} (miss : misses d S) (le : (S ∩ tags).card ≤ 4) :
    ¬ play S W true := by
  let A := S ∩ tags
  obtain ⟨P,sub,pc⟩ := exists_subset_card_eq (min_le_right 2 A.card)
  let Q := A \ P
  have p : P.card ≤ 2 := by omega
  have q : Q.card ≤ 2 := by
    rw [show Q = A \ P from rfl,card_sdiff_of_subset sub]
    change A.card ≤ 4 at le
    omega
  have dj : Disjoint P Q := disjoint_sdiff
  let R := fun x y => (x ∈ P ∧ y ∈ P) ∨ (x ∈ Q ∧ y ∈ Q)
  have unique {B : Finset G} (b : B.card ≤ 2) (x y z : G) (h : x ∈ B) (i : y ∈ B)
      (j : z ∈ B) (ne : x ≠ y) (ne' : x ≠ z) : y = z := by
    have a : (B.erase x).card ≤ 1 := by rw [card_erase_of_mem h]; omega
    exact card_le_one_iff.mp a (mem_erase.mpr ⟨ne.symm,i⟩) (mem_erase.mpr ⟨ne'.symm,j⟩)
  intro win
  obtain ⟨T,ss,w,indT⟩ := against S R (by unfold R; tauto)
    (by
      intro x _ y _ z _ a b h k
      rcases h with h|h <;> rcases k with k|k
      · exact unique p x y z h.1 h.2 k.2 a b
      · exact (disjoint_left.mp dj h.1 k.1).elim
      · exact (disjoint_left.mp dj k.1 h.1).elim
      exact unique q x y z h.1 h.2 k.2 a b) W win
  apply lost d (fun v h => miss v (ss h)) _ w
  have t : T ∩ tags ⊆ (T ∩ P) ∪ (T ∩ Q) := by
    intro z hz
    obtain ⟨ht,ha⟩ := mem_inter.mp hz
    by_cases hp : z ∈ P
    · exact mem_union_left _ (mem_inter.mpr ⟨ht,hp⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨ht,mem_sdiff.mpr ⟨mem_inter.mpr ⟨ss ht,ha⟩,hp⟩⟩)
  refine (card_le_card t).trans ((card_union_le _ _).trans (Nat.add_le_add (b:=1) (d:=1) ?_ ?_))
  · apply card_le_one.mpr
    intro x hx y hy
    exact indT x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
      (Or.inl ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2⟩)
  apply card_le_one.mpr
  intro x hx y hy
  exact indT x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
    (Or.inr ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2⟩)

lemma remove_one {S : Finset G} (n : ℕ) (sz : (S ∩ tags).card ≤ n+1)
    (fail : ∀ T ⊆ S, (T ∩ tags).card ≤ n → ¬ play T W true) : ¬ play S W false := by
  intro w
  by_cases ne : (S ∩ tags).Nonempty
  · obtain ⟨z,hz⟩ := ne
    have t := (mem_inter.mp hz).1
    have sub : S.erase z ∩ tags ⊆ (S ∩ tags).erase z := by
      intro y hy
      simp only [mem_inter,mem_erase] at hy ⊢
      tauto
    have le := card_le_card sub
    rw [card_erase_of_mem hz] at le
    exact fail _ (erase_subset _ _) (by omega) ((second ⟨z,t⟩).mp w _ t)
  exact fail S (Subset.refl _) (by simp [not_nonempty_iff_eq_empty.mp ne]) (tempo _ _ mono w).1

lemma pure_second {S : Finset G} (sz : (S ∩ tags).card ≤ 1) : ¬ play S W false := by
  apply remove_one 0 sz
  intro T _ z
  exact pure_loss fun x h k => (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp (by omega :
    (T ∩ tags).card = 0))) ⟨x,mem_inter.mpr ⟨h,k⟩⟩

lemma block_second (d : Dir) {S : Finset G} (miss : misses d S) (le : (S ∩ tags).card ≤ 5) :
    ¬ play S W false := by
  exact remove_one 4 le fun T sub => block d (fun v h => miss v (sub h))

def keep (m : ℕ) (d : Dir) : Finset G :=
  univ.filter (fun z => match z with
    | .inl i => (i-d.1).val < m
    | .inr u => ∀ l, u.2 l ≠ d)
lemma keep_miss (m : ℕ) (d : Dir) : misses d (keep m d) :=
  fun _ h => (mem_filter.mp h).2

lemma keep_le (m : ℕ) (hm : m=4 ∨ m=5) (d : Dir) : (keep m d ∩ tags).card ≤ m := by
  let K := univ.filter (fun i : Fin 9 => i.val < m)
  have sz : K.card = m := by unfold K; rcases hm with rfl|rfl <;> decide
  have sub : keep m d ∩ tags ⊆ K.image (fun i => (Sum.inl (i + d.1) : G)) := by
    intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    cases z with
    | inr u => exact (copy_out u b).elim
    | inl i => exact mem_image.mpr ⟨i-d.1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2⟩,
        congrArg Sum.inl (sub_add_cancel _ _)⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq sz)

lemma occurs (m : ℕ) (hm : m=4 ∨ m=5) (z : G) :
    (univ.filter fun d => z ∈ univ \ keep m d).card ≤ 2*(9-m) := by
  cases z with
  | inl i =>
    let K := univ.filter (fun d : Dir => m ≤ d.1.val)
    have sz : K.card = 2*(9-m) := by unfold K; rcases hm with rfl|rfl <;> decide
    have sub : (univ.filter fun d => (.inl i : G) ∈ univ \ keep m d) ⊆
        K.image (fun d => (i - d.1, d.2)) := by
      rintro ⟨j,b⟩ h
      have no : ¬ (i - j).val < m := fun k => (mem_sdiff.mp (mem_filter.mp h).2).2
        (mem_filter.mpr ⟨mem_univ _,k⟩)
      exact mem_image.mpr ⟨(i-j,b),mem_filter.mpr ⟨mem_univ _,not_lt.mp no⟩,
        Prod.ext (sub_sub_cancel _ _) rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans_eq sz)
  | inr u =>
    refine le_trans (b:=(univ.image u.2).card) (card_le_card ?_)
      (card_image_le.trans (by simp; omega))
    intro d h
    have t : ¬∀ l, u.2 l ≠ d := fun k => (mem_sdiff.mp (mem_filter.mp h).2).2
      (mem_filter.mpr ⟨mem_univ _,k⟩)
    push Not at t
    obtain ⟨j,hj⟩ := t
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩

lemma exact_price (b : Bool) (m : ℕ) (hm : m=4 ∨ m=5)
    (fail : ∀ d, ¬ play (keep m d) W b)
    (size : ∀ S, ¬ play S W b → (S ∩ tags).card ≤ m) :
    Tariff (fun S => play S W b) univ ((9-(m:ℝ))/9) := by
  have pos : (m : ℝ) = 4 ∨ (m : ℝ) = 5 := by rcases hm with rfl|rfl <;> norm_num
  refine ⟨by rcases pos with h|h <;> linarith,by rcases pos with h|h <;> linarith,
    ⟨fun z => price z / 9,fun z => by dsimp only [price]; split <;> norm_num,?_,?_⟩,?_⟩
  · rw [← sum_div,price_sum,univ_inter,tag_card]
    norm_num
  · intro S _ f
    have sz := size S f
    have co := card_sdiff_add_card_inter tags S
    rw [inter_comm,tag_card] at co
    have le : (9:ℝ) ≤ ((tags \ S).card:ℝ) + (m:ℝ) := by
      exact_mod_cast (show 9 ≤ (tags \ S).card + m by omega)
    have eq : (univ \ S) ∩ tags = tags \ S := by ext; simp; tauto
    rw [← sum_div,price_sum,eq]
    linarith
  intro p hp
  let t (d : Dir) := ∑ z ∈ univ \ keep m d, p z
  have eq (d : Dir) : t d = ∑ z, if z ∈ univ \ keep m d then p z else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have bd : ∑ d, t d ≤ 2*(9-(m:ℝ)) * ∑ z, p z := by
    simp only [eq]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hp z)
    have kz := occurs m hm z
    have k : ((univ.filter fun d => z ∈ univ \ keep m d).card:ℝ) ≤
        ((2*(9-m):ℕ):ℝ) := by exact_mod_cast kz
    rw [Nat.cast_mul,Nat.cast_sub (by omega : m ≤ 9)] at k
    norm_num only at k
    exact k
  suffices ∃ d, t d ≤ (9-(m:ℝ))/9 * ∑ z, p z by
    obtain ⟨d,hd⟩ := this
    exact ⟨_,subset_univ _,fail d,hd⟩
  by_contra! bad
  have gt : (∑ _d : Dir, (9-(m:ℝ))/9 * ∑ z, p z) < ∑ d, t d :=
    sum_lt_sum_of_nonempty univ_nonempty (fun d _ => bad d)
  rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card Dir = 18 by simp [Dir]] at gt
  norm_num only at gt
  linarith only [gt,bd]

lemma priceP : Tariff (fun S => play S W true) univ (5/9) := by
  convert exact_price true 4 (Or.inl rfl) (fun d => block d (keep_miss 4 d)
    (keep_le 4 (Or.inl rfl) d)) (fun _ h => first_size h) using 1
  norm_num

lemma priceQ : Tariff (fun S => play S W false) univ (4/9) := by
  convert exact_price false 5 (Or.inr rfl) (fun d => block_second d (keep_miss 5 d)
    (keep_le 5 (Or.inr rfl) d)) (fun _ h => second_size h) using 1
  norm_num

end
end MmsSixthOffer

namespace MmsSixthOffer

lemma dual (d k : ℕ) (h : ℝ) (base : 9/4 ≤ h)
    (one : d ≤ 1 → ((k : ℝ)+1)*(9/5) ≤ h)
    (two : d = 2 → 2 ≤ k → 117/20 ≤ h)
    (four : 2 ≤ d → d ≤ 4 → 1 ≤ k → 9/2 ≤ h)
    (five : d = 5 → 1 ≤ k → 81/20 ≤ h)
    (six : d = 6 → 1 ≤ k → 18/5 ≤ h) :
    1413/1400 ≤ h/((k : ℝ)+1) + (729/1400) * ((k : ℝ)*d/9 - 1) := by
  have hk : 0 ≤ (k : ℝ) := by positivity
  have shift (j : ℕ) (hj : j ≤ d) :
      (k : ℝ)*j*((k : ℝ)+1) ≤ (k : ℝ)*d*((k : ℝ)+1) := by
    have le : (j : ℝ) ≤ d := by exact_mod_cast hj
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le hk) (by positivity)
  suffices key : 2142*((k : ℝ)+1) ≤ 1400*h + 81*((k : ℝ)*d*((k : ℝ)+1)) by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith only [key]
  by_cases k0 : k = 0
  · subst k
    norm_num
    linarith only [base]
  have k1 : 1 ≤ k := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  by_cases d1 : d ≤ 1
  · have prod : 0 ≤ (k : ℝ)*d*((k : ℝ)+1) := by positivity
    nlinarith only [one d1, hk, prod]
  by_cases d2 : d = 2
  · have f := four (by omega) (by omega) k1
    by_cases k2 : 2 ≤ k
    · have t := two d2 k2
      subst d
      norm_num
      by_cases k6 : k ≤ 6
      · have u : (k : ℝ) ≤ 6 := by exact_mod_cast k6
        nlinarith only [t, u, sq_nonneg ((k : ℝ)-6)]
      · have u : (7 : ℝ) ≤ k := by exact_mod_cast (show 7 ≤ k by omega)
        nlinarith only [t, u, sq_nonneg ((k : ℝ)-7)]
    · have e : k = 1 := by omega
      subst k
      subst d
      norm_num
      linarith only [f]
  by_cases d4 : d ≤ 4
  · have f := four (by omega) d4 k1
    have s := shift 3 (by omega)
    norm_num at s
    nlinarith only [f, s, hk, sq_nonneg ((k : ℝ)-4)]
  by_cases d5 : d = 5
  · have f := five d5 k1
    subst d
    norm_num
    nlinarith only [f, hk1, sq_nonneg ((k : ℝ)-3)]
  by_cases d6 : d = 6
  · have f := six d6 k1
    subst d
    norm_num
    nlinarith only [f, hk, sq_nonneg ((k : ℝ)-2)]
  have s := shift 7 (by omega)
  norm_num at s
  by_cases k2 : 2 ≤ k
  · have u : (2 : ℝ) ≤ k := by exact_mod_cast k2
    nlinarith only [base, s, u, sq_nonneg ((k : ℝ)-2)]
  · have e : k = 1 := by omega
    subst k
    norm_num at s ⊢
    linarith only [base, s]

end MmsSixthOffer

namespace MmsSixthOffer
open Finset MmsPicking MmsVII
open scoped Classical
noncomputable section

section
variable {β : Type} [DecidableEq β] [Fintype β]
def Table (fee : Finset β → ℝ) (D : Finset β) (n : ℕ) (h : ℝ) :=
  ∀ U : Fin n → Finset β, (∀ i j, i ≠ j → D ⊆ U i ∪ U j) → ∑ i, fee (U i) ≤ h
variable {fee : Finset β → ℝ} (nn0 : ∀ A, 0 ≤ fee A)

include nn0 in
lemma valid {D : Finset β} {n m : ℕ} {h : ℝ}
    (c : Table fee D n h) (mn : m ≤ n) : Table fee D m h := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact c
  | succ n ih =>
    by_cases eq : m = n+1
    · exact eq.symm ▸ c
    refine ih ?_ (by omega)
    intro U pair
    let V : Fin (n+1) → Finset β := Fin.cons univ U
    have t : ∀ i j, i ≠ j → D ⊆ V i ∪ V j := by
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [V]
      · intro _ z _
        exact mem_union_left _ (show z ∈ V 0 by simp [V])
      · intro _ z _
        exact mem_union_right _ (show z ∈ V 0 by simp [V])
      rename_i i j
      simpa [V] using pair i j
    have u := c V t
    rw [Fin.sum_univ_succ] at u
    have nn := nn0 (V 0)
    simpa [V] using (le_add_of_nonneg_left nn).trans u

include nn0 in
lemma two {D A B : Finset β} {n : ℕ} {h : ℝ}
    (c : Table fee D n h) (le : 2 ≤ n) (u : D ⊆ A ∪ B) : fee A + fee B ≤ h := by
  have hh := valid nn0 c le ![A,B] (by
    intro i j ne
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact u | simpa [union_comm] using u)
  simpa [Fin.sum_univ_two] using hh

include nn0 in
lemma three {D A B C : Finset β} {n : ℕ} {h : ℝ}
    (c : Table fee D n h) (le : 3 ≤ n) (u : D ⊆ A ∪ B)
    (v : D ⊆ A ∪ C) (w : D ⊆ B ∪ C) : fee A + fee B + fee C ≤ h := by
  have u' : D ⊆ B ∪ A := by rw [union_comm]; exact u
  have v' : D ⊆ C ∪ A := by rw [union_comm]; exact v
  have w' : D ⊆ C ∪ B := by rw [union_comm]; exact w
  have hh := valid nn0 c le ![A,B,C] (by
    intro i j ne
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact u | exact v | exact w | exact u' | exact v' | exact w')
  simpa [Fin.sum_univ_three,add_assoc] using hh

include nn0 in
lemma envelope [Nonempty β] (tags : Finset β)
    (pure0 : ∀ S : Finset β, (∀ z ∈ S, z ∉ tags) → fee S = 9/4)
    (pure1 : ∀ S : Finset β, (S ∩ tags).card ≤ 1 → 9/5 ≤ fee S)
    (tag4 : ∀ S : Finset β, S ⊆ tags → S.card ≤ 4 → fee S = 9/4)
    (tag5 : ∀ S : Finset β, S ⊆ tags → S.card ≤ 5 → 9/5 ≤ fee S)
    (D : Finset β) (k : ℕ) (h : ℝ) (c : Table fee D (k+1) h) :
    1413/1400 ≤ h/((k : ℝ)+1) + (729/1400)*((k : ℝ)*(D ∩ tags).card/9 - 1) := by
  let T := D ∩ tags
  let O := D \ tags
  have pure : ∀ z ∈ O, z ∉ tags := fun z hz => (mem_sdiff.mp hz).2
  have t : T ⊆ tags := inter_subset_right
  have dt : D ⊆ O ∪ T := by
    intro z hz
    simp only [O,T,mem_union,mem_sdiff,mem_inter]
    tauto
  have ot : fee O = 9/4 := pure0 O pure
  have fee1 (x : β) : 9/5 ≤ fee (insert x O) := by
    apply pure1
    apply card_le_one_iff_subset_singleton.mpr
    refine ⟨x,fun z hz => ?_⟩
    obtain ⟨a,b⟩ := mem_inter.mp hz
    exact mem_singleton.mpr ((mem_insert.mp a).resolve_right fun r => pure _ r b)
  apply dual
  · have a := valid nn0 c (show 1 ≤ k+1 by omega) (fun _ => ∅) (by
      intro i j ne
      exact (ne (Subsingleton.elim _ _)).elim)
    have b : fee ∅ = 9/4 := pure0 _ (by simp)
    simpa [b] using a
  · intro d
    have a := c (fun _ => D) (by simp)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at a
    exact (mul_le_mul_of_nonneg_left (pure1 D d) (by positivity)).trans a
  · intro d n
    obtain ⟨x,y,_,e⟩ := card_eq_two.mp d
    change T = {x,y} at e
    have q : D ⊆ insert x O ∪ insert y O := by
      rw [e] at dt
      intro z hz
      have l := dt hz
      simp only [mem_union,mem_insert,mem_singleton] at l ⊢
      tauto
    have p := three nn0 c (by omega) q (show D ⊆ insert x O ∪ T from
        dt.trans (union_subset_union (subset_insert _ _) (Subset.refl _)))
      (show D ⊆ insert y O ∪ T from dt.trans (union_subset_union (subset_insert _ _) (Subset.refl _)))
    have q' : fee T = 9/4 := tag4 T t (by rw [e]; exact card_le_two.trans (by decide))
    linarith only [p,q',fee1 x,fee1 y]
  · intro _ sz n
    have q' : fee T = 9/4 := tag4 T t sz
    linarith only [two nn0 c (by omega) dt,ot,q']
  · intro sz n
    have q' : 9/5 ≤ fee T := tag5 T t sz.le
    linarith only [two nn0 c (by omega) dt,ot,q']
  intro sz n
  change T.card = 6 at sz
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  have sub : T.erase x ⊆ tags := (erase_subset _ _).trans t
  have q' : 9/5 ≤ fee (T.erase x) := tag5 _ sub (by rw [card_erase_of_mem hx,sz])
  have u : D ⊆ insert x O ∪ T.erase x := by
    intro z hz
    have l := dt hz
    simp only [mem_union,mem_insert,mem_erase] at l ⊢
    tauto
  linarith only [two nn0 c (by omega) u,fee1 x,q']

end

def fee := charge W {univ} (4/9) (5/9)
def Cost (D : Finset G) (n : ℕ) (h : ℝ) :=
  ∀ U : Fin n → Finset G, (∀ i j, i ≠ j → D ⊆ U i ∪ U j) → ∑ i, fee (U i) ≤ h

lemma heavy {S : Finset G} (bad : ¬ play S W true) : fee S = 9/4 := by
  have no : ¬ play S W false := fun h => bad (tempo _ _ mono h).1
  have l : ¬ LocalWin W {univ} S := by simpa [LocalWin] using bad
  unfold fee charge
  rw [if_neg no,if_neg l]
  norm_num

lemma light {S : Finset G} (bad : ¬ play S W false) : 9/5 ≤ fee S := by
  unfold fee charge
  rw [if_neg bad]
  split <;> norm_num

lemma in_tags {S : Finset G} (s : S ⊆ tags) : misses (0,false) S :=
  fun v h => (copy_out v (s h)).elim

lemma lower (D : Finset G) (k : ℕ) (h : ℝ) (c : Cost D (k+1) h) :
    1413/1400 ≤ h/((k : ℝ)+1) + (729/1400)*((k : ℝ)*(∑ z ∈ D, price z)/9 - 1) := by
  rw [price_sum]
  exact envelope (fun _ => charge_ge (by norm_num : (0:ℝ) < 4/9)
      (by norm_num : (4:ℝ)/9 ≤ 5/9) _ _ _) tags (fun _ a => heavy (pure_loss a))
    (fun _ a => light (pure_second a))
    (fun _ s a => heavy (block _ (in_tags s) ((card_le_card inter_subset_left).trans a)))
    (fun _ s a => light (block_second _ (in_tags s) ((card_le_card inter_subset_left).trans a)))
    D k h c

end
end MmsSixthOffer

namespace MmsSixthOffer
open Finset MmsPicking MmsVII
open scoped Classical
noncomputable section

def Sparse (S : Finset G) := ∃ (a b : Dir) (x y : G),
  ∀ u : Word, Sum.inr (false,u) ∈ S → Sum.inr (false,u) ≠ x → Sum.inr (false,u) ≠ y →
    (∀ l, u l ≠ a) ∨ (∀ l, u l ≠ b)

lemma rich_pair {A B : Finset G} (cov : ∀ u : Word, (Sum.inr (false,u) : G) ∈ A ∪ B)
    (sa : Sparse A) (sb : Sparse B) : False := by
  obtain ⟨a,b,x,y,s⟩ := sa
  obtain ⟨c,d,v,w,t⟩ := sb
  let f : Fin 4 → Dir := ![dir x 4,dir y 4,dir v 4,dir w 4]
  have no : ¬Function.Surjective f := by
    intro h
    have := Fintype.card_le_of_surjective _ h
    simp [Dir] at this
  unfold Function.Surjective at no
  push Not at no
  obtain ⟨e,he⟩ := no
  let u : Word := ![a,b,c,d,e,e]
  have ne (z : G) (h : dir z 4 ≠ e) : Sum.inr (false,u) ≠ z := by
    intro eq
    rw [← eq] at h
    exact h rfl
  rcases mem_union.mp (cov u) with h|h
  · rcases s u h (ne x (he 0)) (ne y (he 1)) with k|k
    · exact k 0 rfl
    exact k 1 rfl
  rcases t u h (ne v (he 2)) (ne w (he 3)) with k|k
  · exact k 2 rfl
  exact k 3 rfl

lemma bad_dir {T : Finset G} {g : G} (tg : g ∈ tags) (bad : ¬ W (insert g T)) :
    ∃ d, misses d T := by
  obtain ⟨l,h⟩ : ∃ l, insert g T ⊆ mask l := by by_contra! k; exact bad k
  rcases l with ⟨s,d⟩
  cases s with
  | inl p => exact ⟨d,fun v hv => (mem _ _).mp (h (mem_insert_of_mem hv))⟩
  | inr f =>
    have a := (mem _ _).mp (h (mem_insert_self _ _))
    cases g with
    | inl i => exact a.elim
    | inr v => exact (copy_out v tg).elim

lemma on_tag {S : Finset G} (r : ¬ Sparse S) (x g : G)
    (hg : g ∈ S.erase x) (tg : g ∈ tags) : play (S.erase x) W true := by
  apply (first ⟨g,hg⟩).mpr
  refine ⟨g,hg,?_⟩
  let V := (S.erase x).erase g
  have ne : V.Nonempty := by
    by_contra n
    apply r
    refine ⟨(0,false),(0,false),x,x,fun u h k _ => ?_⟩
    have vg : (Sum.inr (false,u) : G) ≠ g := fun l => copy_out _ (l.symm ▸ tg)
    exact (n ⟨_,mem_erase.mpr ⟨vg,mem_erase.mpr ⟨k,h⟩⟩⟩).elim
  apply (second ne).mpr
  intro y _
  apply start (fun _ _ st => mono (insert_subset_insert _ st))
  intro T _
  by_contra! bad
  obtain ⟨a,ha⟩ := bad_dir tg bad.1
  obtain ⟨b,hb⟩ := bad_dir tg bad.2
  apply r
  refine ⟨a,b,x,y,fun u h k l => ?_⟩
  by_cases i : Sum.inr (false,u) ∈ T
  · exact Or.inl (ha _ i)
  have vg : (Sum.inr (false,u) : G) ≠ g := fun j => copy_out _ (j.symm ▸ tg)
  exact Or.inr (hb _ (mem_sdiff.mpr ⟨mem_erase.mpr
    ⟨l,mem_erase.mpr ⟨vg,mem_erase.mpr ⟨k,h⟩⟩⟩,i⟩))

lemma rich_first {S : Finset G} (r : ¬ Sparse S) (g : G) (hg : g ∈ S) (tg : g ∈ tags) :
    play S W true := by
  have hh := on_tag r (Sum.inr (false,fun _ => (0,false))) g
    (mem_erase.mpr ⟨fun h => copy_out _ (h ▸ tg),hg⟩) tg
  exact MmsDenials.enlarge mono (erase_subset _ _) true hh

lemma one_tag {S : Finset G} (r : ¬ Sparse S) (f : ¬ play S W false) :
    (S ∩ tags).card ≤ 1 := by
  obtain ⟨x,h⟩ := MmsDenials.first_loss mono (Sum.inl 0) f
  apply card_le_one_iff_subset_singleton.mpr
  refine ⟨x,fun g hg => mem_singleton.mpr ?_⟩
  obtain ⟨a,b⟩ := mem_inter.mp hg
  by_contra n
  exact h (on_tag r x g (mem_erase.mpr ⟨n,a⟩) b)

lemma top (S : Finset G) : fee S ≤ 9/4 := by
  have h := charge_le (by norm_num : (0:ℝ) < 4/9) (by norm_num : (4:ℝ)/9 ≤ 5/9) W {univ} S
  norm_num at h
  exact h

def full (T : Finset G) := (univ \ tags) ∪ T
lemma full_count {T : Finset G} (sub : T ⊆ tags) : ∑ z ∈ full T, price z = T.card := by
  rw [price_sum]
  have e : full T ∩ tags = T := by
    ext z
    simp only [full,mem_inter,mem_sdiff,mem_union,mem_univ,true_and]
    exact ⟨fun h => h.1.resolve_left (fun n => n h.2),fun h => ⟨.inr h,sub h⟩⟩
  rw [e]

lemma upper_seven (T : Finset G) (sub : T ⊆ tags) (sz : T.card = 7) : Cost (full T) 2 (9/4) := by
  intro U cov
  have u := cov 0 1 (by decide)
  rw [Fin.sum_univ_two]
  by_cases f : play (U 0) W false
  · rw [show fee (U 0) = 0 from if_pos f,zero_add]
    exact top _
  by_cases g : play (U 1) W false
  · rw [show fee (U 1) = 0 from if_pos g,add_zero]
    exact top _
  have lower : T ⊆ (U 0 ∩ tags) ∪ (U 1 ∩ tags) := by
    intro z h
    have a := mem_union.mp (u (mem_union_right _ h))
    have b := sub h
    simp only [mem_union,mem_inter]
    tauto
  have c := (card_le_card lower).trans (card_union_le _ _)
  have a := second_size f
  have b := second_size g
  have r : Sparse (U 0) := by by_contra n; have := one_tag n f; omega
  have s : Sparse (U 1) := by by_contra n; have := one_tag n g; omega
  exact (rich_pair (fun v => u (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,copy_out _⟩))) r s).elim

lemma at_most_one {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (bad : ∀ i j, p i → p j → i = j) (a : ℝ) (a0 : 0 ≤ a) :
    (∑ i, if p i then a else 0) ≤ a := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have le : (univ.filter p).card ≤ 1 := card_le_one.mpr
    (fun i hi j hj => bad i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  simpa using mul_le_mul_of_nonneg_right (show ((univ.filter p).card:ℝ) ≤ 1 by exact_mod_cast le) a0

lemma upper_two (T : Finset G) (sub : T ⊆ tags) (sz : T.card = 2) : Cost (full T) 7 (117/20) := by
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp sz
  subst T
  have tx := sub (mem_insert_self _ _)
  have ty := sub (mem_insert_of_mem (mem_singleton_self _))
  intro U cov
  have bound (i : Fin 7) : fee (U i) ≤ (if Sparse (U i) then (9:ℝ)/4 else 0) +
      (if x ∉ U i then (9:ℝ)/5 else 0) + (if y ∉ U i then (9:ℝ)/5 else 0) := by
    by_cases s : Sparse (U i)
    · rw [if_pos s]
      exact (top _).trans (by split_ifs <;> norm_num)
    rw [if_neg s]
    by_cases w : play (U i) W false
    · rw [show fee (U i) = 0 from if_pos w]
      split_ifs <;> norm_num
    have h := one_tag s w
    have l (g) (a : g ∈ U i) (t : g ∈ tags) : fee (U i) = 9/5 := by
      have b : LocalWin W {univ} (U i) := by simpa [LocalWin] using rich_first s g a t
      unfold fee charge
      rw [if_neg w,if_pos b]
      norm_num
    by_cases a : x ∈ U i
    · have c : y ∉ U i := fun b => ne (card_le_one_iff.mp h (mem_inter.mpr ⟨a,tx⟩)
        (mem_inter.mpr ⟨b,ty⟩))
      rw [l _ a tx,if_pos c]
      split <;> norm_num
    by_cases b : y ∈ U i
    · rw [l _ b ty,if_pos a]
      split <;> norm_num
    rw [if_pos a,if_pos b]
    exact (top _).trans (by norm_num)
  have r := at_most_one (n:=7) (fun i => Sparse (U i)) (by
    intro i j a b
    by_contra h
    exact rich_pair (fun v => cov i j h (mem_union_left _
      (mem_sdiff.mpr ⟨mem_univ _,copy_out _⟩))) a b) (9/4) (by norm_num)
  have single (z : G) (hz : z ∈ ({x,y} : Finset G)) :
      (∑ i, if z ∉ U i then (9:ℝ)/5 else 0) ≤ 9/5 := by
    apply at_most_one _ _ _ (by norm_num)
    intro i j a b
    by_contra h
    exact (mem_union.mp (cov i j h (mem_union_right _ hz))).elim a b
  have a := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [sum_add_distrib,sum_add_distrib] at a
  linarith only [a,r,single x (by simp),single y (by simp)]

end
end MmsSixthOffer

open Finset MmsSixthOffer in
theorem mms_sixth_uniform_offer_obstruction :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (W : Finset α → Prop) (w : α → ℝ),
      Monotone W ∧ (∀ x y : α, ¬ W {x,y}) ∧
      (∀ f : Fin 6 → Finset α, (∀ i, ¬ W (f i)) → ∃ x, ∀ i, x ∉ f i) ∧
      MmsVII.Tariff (fun S => MmsPicking.play S W true) univ (5/9) ∧
      MmsVII.Tariff (fun S => MmsPicking.play S W false) univ (4/9) ∧
      (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 9 ∧
      let bound := fun (D : Finset α) (n : ℕ) (h : ℝ) =>
        ∀ U : Fin n → Finset α, (∀ i j, i ≠ j → D ⊆ U i ∪ U j) →
          ∑ i, MmsVII.charge W {univ} (4/9) (5/9) (U i) ≤ h
      (∀ (D : Finset α) (k : ℕ) (h : ℝ), bound D (k+1) h →
        1413/1400 ≤ h/((k:ℝ)+1) + (729/1400)*((k:ℝ)*(∑ x ∈ D, w x)/9 - 1)) ∧
      (∃ D, (∑ x ∈ D, w x) = 7 ∧ bound D 2 (9/4)) ∧
      (∃ D, (∑ x ∈ D, w x) = 2 ∧ bound D 7 (117/20)) := by
  classical
  refine ⟨G,inferInstance,inferInstance,W,price,MmsSixthOffer.mono,small,six,priceP,priceQ,
    fun z => by unfold price; split <;> norm_num,?_,lower,?_,?_⟩
  · rw [price_sum,univ_inter,tag_card]
    norm_num
  · obtain ⟨T,h,c⟩ := exists_subset_card_eq (show 7 ≤ tags.card by simp)
    exact ⟨full T,by rw [full_count h,c]; norm_num,upper_seven T h c⟩
  obtain ⟨T,h,c⟩ := exists_subset_card_eq (show 2 ≤ tags.card by simp)
  exact ⟨full T,by rw [full_count h,c]; norm_num,upper_two T h c⟩
