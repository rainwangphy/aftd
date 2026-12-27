import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSixthSharedComparison
import AFTD.Kb.GameTheoryEconomics.MmsSixthUniformOfferObstruction
import AFTD.Kb.GameTheoryEconomics.MmsSeventhTwoRankSelection
import AFTD.Kb.GameTheoryEconomics.MmsSeventhFirstLayer
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.MmsSeventhThreePickingBoards
import AFTD.Kb.GameTheoryEconomics.MmsSeventhTwoFailedTrials
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# mms_sixth_shared_obstruction

Topic: fair_division   Node: 5f36bd872539

Provenance: helper lemma. OP-4106, IN-3033. Test of the first allocation for subadditive_one_sixth_mms, using the deletion profile and charge of mms_seventh_first_layer. Extends the separate target test in mms_sixth_offer_mixture_obstruction. See the campaign note on shared trials and experiment 83939.

For every positive n and real c at least 19n/20, take either r = n and s = 6 or r = 2n and s = 5. There exist a finite type of goods, a monotone winning predicate under which every pair loses, r disjoint classes each resisting coverage by s losing sets, and nonnegative prices. At least one first-layer picking tariff profile for n exists. For every such profile the shared comparison fails at price multiplier c. Thus the unit-price comparison already fails on one intact class, and for n at least 20 even the relaxed multiplier n minus one fails on either kind of row.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace MmsSixthSharedTrials
open Finset MmsPicking MmsVII
open scoped Classical
noncomputable section

-- A copy has a side, a color, an index and a word. True is blue.
abbrev Dir (m : ℕ) := Fin m × Fin 60
abbrev Word (m : ℕ) := Fin 6 → Dir m
abbrev Aux (m L : ℕ) := Bool × Fin L × Word m
abbrev G (r m L : ℕ) := Fin r × (Fin m ⊕ (Bool × Aux m L))
variable {r m L n : ℕ}

def cell (i : Fin r) : Finset (G r m L) := univ.filter (fun x => x.1 = i)
def rows (r m L : ℕ) := univ.image (cell (r:=r) (m:=m) (L:=L))
@[simp] lemma in_cell (i : Fin r) (z : G r m L) : z ∈ cell i ↔ z.1 = i := by simp [cell]
def tags (r m L : ℕ) := (univ : Finset (Fin r)) ×ˢ
    (univ.image (fun j : Fin m => (Sum.inl j : Fin m ⊕ (Bool × Aux m L))))
@[simp] lemma tag_mem (i : Fin r) (j : Fin m) : (i,Sum.inl j) ∈ tags r m L := by simp [tags]
@[simp] lemma out (i : Fin r) (v : Bool × Aux m L) : (i,Sum.inr v) ∉ tags r m L := by simp [tags]
def T (i : Fin r) : Finset (G r m L) := cell i ∩ tags r m L
@[simp] lemma tc (i : Fin r) : (T (m:=m) (L:=L) i).card = m := by
  have e : T (m:=m) (L:=L) i = univ.image (fun j : Fin m => (i,Sum.inl j)) := by
    ext ⟨a,b⟩
    cases b <;> simp [T, eq_comm]
  rw [e,card_image_of_injective _ (by intro j k h; simpa using h)]
  simp
lemma count (a : Finset (G r m L)) {S V : Finset (G r m L)} (h : S ⊆ V) :
    (S ∩ a).card ≤ (V ∩ a).card :=
  card_le_card (fun _ z => mem_inter.mpr ⟨h (mem_inter.mp z).1,(mem_inter.mp z).2⟩)
def misses (i : Fin r) (d : Dir m) (S : Finset (G r m L)) :=
  ∀ v : Bool × Aux m L, (i, Sum.inr v) ∈ S → ∀ l, v.2.2.2 l ≠ d
def thin (i : Fin r) (S : Finset (G r m L)) :=
  ∀ v : Aux m L, ∀ a b : Bool, (i,Sum.inr (a,v)) ∈ S → (i,Sum.inr (b,v)) ∈ S → a = b
def sees (i : Fin r) (S : Finset (G r m L)) (c : Bool) :=
  ∃ b j w, (i,Sum.inr (b,c,j,w)) ∈ S
def hole (i : Fin r) (S : Finset (G r m L)) :=
  ∃ j, ∀ b w, (i,Sum.inr (b,true,j,w)) ∉ S
def lose (i : Fin r) (S : Finset (G r m L)) :=
  (∃ d, misses i d S ∧ (S ∩ T i).card ≤ 2) ∨
  (thin i S ∧ (S ∩ T i).card ≤ 1 ∧
    (sees i S true → (S ∩ T i).card = 0 ∧ (sees i S false → hole i S)))
def W (S : Finset (G r m L)) := ∃ i, ¬ lose i S

lemma mono : Monotone (@W r m L) := by
  rintro S V sub ⟨i,h⟩
  refine ⟨i,fun a => h ?_⟩
  have c := count (T i) sub
  have se {b} : sees i S b → sees i V b := by
    rintro ⟨u,j,w,e⟩
    exact ⟨u,j,w,sub e⟩
  rcases a with ⟨d,z,t⟩|⟨t,z,e⟩
  · exact .inl ⟨d,fun v y => z v (sub y),c.trans t⟩
  refine .inr ⟨fun v a b x y => t v a b (sub x) (sub y),c.trans z,fun b => ?_⟩
  obtain ⟨l,p⟩ := e (se b)
  refine ⟨by omega,fun j => ?_⟩
  obtain ⟨k,hk⟩ := p (se j)
  exact ⟨k,fun x w hx => hk x w (sub hx)⟩

variable [NeZero m] [NeZero L]
def dir (x : G r m L) : Word m := Sum.elim (fun _ => 0) (fun v => v.2.2.2) x.2
omit [NeZero L] in
lemma small (x y : G r m L) : ¬ W {x,y} := by
  let u : Fin 6 × Bool → Dir m := fun e => if e.2 then dir y e.1 else dir x e.1
  have no : ¬ Function.Surjective u := by
    intro h
    have c := Fintype.card_le_of_surjective _ h
    have := NeZero.pos m
    simp [Dir] at c
    omega
  unfold Function.Surjective at no
  push Not at no
  obtain ⟨d,hd⟩ := no
  rintro ⟨i,b⟩
  apply b
  refine .inl ⟨d,?_,(card_le_card inter_subset_left).trans card_le_two⟩
  intro v hv l
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact hd (l,false)
  exact hd (l,true)

lemma deficit {s : ℕ} (e : Fin s → ℕ) (a b : Fin s) (ab : a ≠ b)
    (ea : 2 ≤ e a) (eb : 2 ≤ e b)
    (cases' : (∃ c, c ≠ a ∧ c ≠ b ∧ 2 ≤ e c) ∨
     (∃ c d, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ 1 ≤ e c ∧ 1 ≤ e d)) :
    6 ≤ ∑ j, e j := by
  rcases cases' with ⟨c,ca,cb,h⟩|⟨c,d,cd,ca,cb,da,db,h,k⟩
  · apply le_trans (b:=∑ i ∈ ({c,a,b} : Finset _), e i) _ (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => Nat.zero_le _))
    simp [ca,cb,ab]; omega
  apply le_trans (b:=∑ i ∈ ({c,d,a,b} : Finset _), e i) _ (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => Nat.zero_le _))
  simp [ca,cb,cd,da,db,ab]; omega

-- Blue needs two tagless sets. If both must serve every index, red costs two more slots.
lemma rank (i : Fin r) {s : ℕ} (hs : s ≤ 6) (hm : 2*s < m+6) (f : Fin s → Finset (G r m L))
    (bad : ∀ j, ¬ W (f j)) : ∃ x ∈ cell i, ∀ j, x ∉ f j := by
  have lose' (j) : lose i (f j) := by by_contra h; exact bad j ⟨i,h⟩
  have choose' (j) : ∃ d, (misses i d (f j) ∧ (f j ∩ T i).card ≤ 2) ∨
      (thin i (f j) ∧ (f j ∩ T i).card ≤ 1 ∧
      (sees i (f j) true → (f j ∩ T i).card = 0 ∧ (sees i (f j) false → hole i (f j)))) := by
    rcases lose' j with ⟨d,h⟩|h
    · exact ⟨d,.inl h⟩
    exact ⟨0,.inr h⟩
  choose d hd using choose'
  let w : Word m := fun j => if h : j.val < s then d ⟨j,h⟩ else 0
  let e (j) := 2 - (f j ∩ T i).card
  by_contra! cov
  have ex (c : Bool) (j : Fin L) (b : Bool) :=
    cov (i,Sum.inr (b,c,j,w)) (by simp)
  choose g hg using ex
  have aux (c j b) := (hd (g c j b)).resolve_left (by
    intro h
    apply h.1 (b,c,j,w) (hg c j b) (Fin.castLE hs (g c j b))
    simp [w])
  have ne (c j) : g c j false ≠ g c j true := by
    intro h
    have x := hg c j true
    rw [← h] at x
    exact Bool.false_ne_true ((aux c j false).1 _ _ _ (hg c j false) x)
  have blue (j b) : 2 ≤ e (g true j b) ∧
      (sees i (f (g true j b)) false → hole i (f (g true j b))) := by
    have z := (aux true j b).2.2 ⟨b,j,w,hg true j b⟩
    exact ⟨by simp [e,z.1],z.2⟩
  let a := g true 0 false
  let b := g true 0 true
  have need : 6 ≤ ∑ j, e j := by
    apply deficit e a b (ne true 0) (blue 0 false).1 (blue 0 true).1
    by_cases z : ∃ t, t ≠ a ∧ t ≠ b ∧ 2 ≤ e t
    · exact .inl z
    have only (j t) : g true j t = a ∨ g true j t = b :=
      or_iff_not_imp_left.mpr fun p => Classical.byContradiction fun q => z ⟨_,p,q,(blue j t).1⟩
    have avoid (t) (x : Fin s) (p : x = a ∨ x = b) : g false 0 t ≠ x := by
      intro q
      have red : sees i (f x) false := ⟨t,0,w,q ▸ hg false 0 t⟩
      have hole' : hole i (f x) := by
        rcases p with rfl|rfl
        · exact (blue 0 false).2 red
        exact (blue 0 true).2 red
      obtain ⟨j,hj⟩ := hole'
      have l (u) : g true j u ≠ x := fun eq => hj u w (eq ▸ hg true j u)
      exact ne true j (by have := only j false; have := only j true; have := l false; have := l true; grind)
    refine .inr ⟨_,_,ne false 0,avoid _ _ (.inl rfl),avoid _ _ (.inr rfl),
      avoid _ _ (.inl rfl),avoid _ _ (.inr rfl),?_,?_⟩
    · exact Nat.le_sub_of_add_le (by have := (aux false 0 false).2.1; omega)
    exact Nat.le_sub_of_add_le (by have := (aux false 0 true).2.1; omega)
  have sub : T (m:=m) (L:=L) i ⊆ univ.biUnion (fun j => f j ∩ T i) := by
    intro x hx
    obtain ⟨j,hj⟩ := cov x (mem_inter.mp hx).1
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_inter.mpr ⟨hj,hx⟩⟩
  have le := (card_le_card sub).trans card_biUnion_le
  rw [tc] at le
  have total : (∑ j, (f j ∩ T i).card) + (∑ j, e j) ≤ 2*s := by
    rw [← sum_add_distrib]
    have v (j : Fin s) (_ : j ∈ univ) : (f j ∩ T i).card + e j ≤ 2 := by
      unfold e
      rcases hd j with h|h
      · omega
      omega
    simpa [mul_comm] using sum_le_sum v
  omega

omit [NeZero m] [NeZero L] in
lemma tiny {S : Finset (G r m L)} (i : Fin r) (a : (S ∩ tags r m L).card ≤ 1) :
    (S ∩ T i).card ≤ 1 := by
  exact (card_le_card (show S ∩ T i ⊆ S ∩ tags r m L from fun x h =>
    mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp (mem_inter.mp h).2).2⟩)).trans a

-- Pair identical copies and, if present, the two targeted tags.
omit [NeZero m] [NeZero L] in
lemma sparseCopy {S : Finset (G r m L)} (le : (S ∩ tags r m L).card ≤ 2)
    (h : ∀ i, (¬sees i S true) ∨
      ((S ∩ tags r m L).card = 0 ∧ (¬sees i S false ∨ hole i S))) : ¬ play S W true := by
  let key (x : G r m L) : Option (Fin r × Aux m L) :=
    Sum.elim (fun _ => none) (fun v => some (x.1,v.2)) x.2
  let R (x y) := key x = key y
  have uniq (x : G r m L) (hx : x ∈ S) (y : G r m L) (hy : y ∈ S) (z : G r m L)
      (hz : z ∈ S) (ne : x ≠ y) (nz : x ≠ z) (a : R x y) (b : R x z) : y = z := by
    rcases x with ⟨i,u⟩
    rcases y with ⟨j,v⟩
    rcases z with ⟨k,w⟩
    rcases u with u|⟨u,u'⟩ <;> rcases v with v|⟨v,v'⟩ <;> rcases w with w|⟨w,w'⟩ <;>
      simp [R,key] at a b
    · have l : ((S ∩ tags r m L).erase (i,Sum.inl u)).card ≤ 1 := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨hx,tag_mem i u⟩)]
        omega
      exact card_le_one_iff.mp l (mem_erase.mpr ⟨ne.symm,mem_inter.mpr ⟨hy,tag_mem ..⟩⟩)
        (mem_erase.mpr ⟨nz.symm,mem_inter.mpr ⟨hz,tag_mem ..⟩⟩)
    cases u <;> cases v <;> cases w <;> grind
  intro yes
  obtain ⟨X,sub,⟨i,no⟩,ind⟩ := MmsSixthOffer.against S R (fun _ _ a => Eq.symm a) uniq W yes
  have lx : (X ∩ tags r m L).card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨j,a⟩ u ⟨k,b⟩ v
    rcases mem_inter.mp u with ⟨y,t⟩
    rcases mem_inter.mp v with ⟨z,t'⟩
    apply ind _ y _ z
    cases a with
    | inr u => exact (out j _ t).elim
    | inl u => cases b with
      | inr v => exact (out k _ t').elim
      | inl v => rfl
  have up (c) : sees i X c → sees i S c := by
    rintro ⟨b,j,w,t⟩
    exact ⟨b,j,w,sub t⟩
  apply no
  refine .inr ⟨?_,tiny i lx,fun v => ?_⟩
  · intro v a b x y
    simpa using ind _ x _ y rfl
  obtain ⟨z,p⟩ := (h i).resolve_left (not_not.mpr (up _ v))
  refine ⟨by
             have c := count (T i) sub
             have b : (S ∩ T i).card ≤ (S ∩ tags r m L).card :=
               card_le_card fun x e => mem_inter.mpr ⟨(mem_inter.mp e).1,(mem_inter.mp (mem_inter.mp e).2).2⟩
             omega,fun t => ?_⟩
  obtain ⟨j,hj⟩ := p.resolve_left (not_not.mpr (up _ t))
  exact ⟨j,fun a w u => hj a w (sub u)⟩

omit [NeZero m] [NeZero L] in
lemma remove {S : Finset (G r m L)} (B : Finset (G r m L)) (t : ℕ)
    (sz : (S ∩ B).card ≤ t+1)
    (fail : ∀ X ⊆ S, (X ∩ B).card ≤ t → ¬ play X W true) : ¬ play S W false := by
  intro w
  by_cases ne : (S ∩ B).Nonempty
  · obtain ⟨z,hz⟩ := ne
    have u := (mem_inter.mp hz).1
    have sub : S.erase z ∩ B ⊆ (S ∩ B).erase z := by
      intro y hy
      simp only [mem_inter,mem_erase] at hy ⊢
      tauto
    have le := card_le_card sub
    rw [card_erase_of_mem hz] at le
    exact fail _ (erase_subset _ _) (by omega) ((second ⟨z,u⟩).mp w _ u)
  exact fail S (Subset.refl _) (by simp [not_nonempty_iff_eq_empty.mp ne]) (tempo _ _ mono w).1
omit [NeZero m] [NeZero L] in
lemma block (i : Fin r) (d : Dir m) {S : Finset (G r m L)} (ms : misses i d S)
    (subset : S ⊆ cell i) (le : (S ∩ T i).card ≤ 4) :
    ¬ play S W true := by
  let A := S ∩ T i
  obtain ⟨P,sub,pc⟩ := exists_subset_card_eq (min_le_right 2 A.card)
  let Q := A \ P
  have p : P.card ≤ 2 := by omega
  have q : Q.card ≤ 2 := by
    rw [show Q = A \ P from rfl,card_sdiff_of_subset sub]
    change A.card ≤ 4 at le
    omega
  have dj : Disjoint P Q := disjoint_sdiff
  let R := fun x y => (x ∈ P ∧ y ∈ P) ∨ (x ∈ Q ∧ y ∈ Q)
  have unique {B : Finset (G r m L)} (b : B.card ≤ 2) (x y z : G r m L) (h : x ∈ B) (i : y ∈ B)
      (j : z ∈ B) (ne : x ≠ y) (ne' : x ≠ z) : y = z := by
    have a : (B.erase x).card ≤ 1 := by rw [card_erase_of_mem h]; omega
    exact card_le_one_iff.mp a (mem_erase.mpr ⟨ne.symm,i⟩) (mem_erase.mpr ⟨ne'.symm,j⟩)
  intro win
  obtain ⟨Y,ss,⟨j,w⟩,indT⟩ := MmsSixthOffer.against S R (by unfold R; tauto)
    (by
      intro x _ y _ z _ a b h k
      rcases h with h|h <;> rcases k with k|k
      · exact unique p x y z h.1 h.2 k.2 a b
      · exact (disjoint_left.mp dj h.1 k.1).elim
      · exact (disjoint_left.mp dj k.1 h.1).elim
      exact unique q x y z h.1 h.2 k.2 a b) W win
  have sub : Y ∩ T j ⊆ Y ∩ T i := by
    intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨a,mem_inter.mpr ⟨subset (ss a),(mem_inter.mp b).2⟩⟩
  apply w
  refine .inl ⟨d,?_,(card_le_card sub).trans ?_⟩
  · intro v hv
    have e : j = i := (in_cell _ _).mp (subset (ss hv))
    subst j
    exact ms v (ss hv)
  have t : Y ∩ T i ⊆ (Y ∩ P) ∪ (Y ∩ Q) := by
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

lemma makeProfile {α : Type} [DecidableEq α] [Fintype α] [Nonempty α] {n : ℕ} (hn : 0 < n) (W : Finset α → Prop) (C : Finset (Finset α))
    (m : Monotone W) (z : ¬W ∅) (s : ∀ x, ¬W {x}) (nc : n ≤ C.card)
    (rank : ∀ D ∈ C, ∀ f : Fin 3 → Finset α, (∀ j, ¬W (f j)) → ∃ x ∈ D, ∀ j, x ∉ f j) :
    Nonempty (Profile n W C) := by
  have wins (D) (hD : D ∈ C) : play D W false := by
    by_contra no
    obtain ⟨a,A,B,u,v,c⟩ := MmsSeventhOpenings.denial m (Classical.arbitrary α) D no
    obtain ⟨x,hx,b⟩ := rank D hD ![A,B,{a}] (by
      intro j; fin_cases j <;> first | exact u | exact v | exact s a)
    exact (c x hx).elim (fun e => b 2 (show x ∈ ({a} : Finset α) from mem_singleton.mpr e))
      (fun h => h.elim (b 0) (b 1))
  have firstNo (x : α) : ¬ play {x} W true := by
    intro yes
    obtain ⟨y,hy,p⟩ := (first (singleton_nonempty x)).mp yes
    have : y = x := mem_singleton.mp hy
    subst y
    rw [erase_singleton] at p
    exact s x ((finish (not_nonempty_empty) false).mp p)
  have ex (t : Bool) (D : Finset α) : ∃ d : ℝ, D ∈ C → Tariff (fun S => play S W t) D d := by
    by_cases h : D ∈ C
    · obtain ⟨d,b⟩ := optimal (fun S => play S W t) D
        (fun e => z ((finish not_nonempty_empty t).mp e))
        (fun x e => firstNo x (by cases t; exact (tempo _ _ m e).1; exact e))
        (by cases t; exact wins D h; exact (tempo _ _ m (wins D h)).1)
      exact ⟨d,fun _ => b⟩
    exact ⟨0,fun hd => (h hd).elim⟩
  choose rate ht using ex
  have ho (D) (h : D ∈ C) := rate_le m (ht false D h) (ht true D h)
  obtain ⟨q,p,hq,hp,hQ,hP⟩ := clipped C n hn nc (rate false) (rate true)
    (fun D h => (ht false D h).1) ho
  exact ⟨⟨rate,q,p,ht,ho,hq,hp,hQ,hP⟩⟩

-- Rotate the retained tags while deleting the words containing a random symbol.
def keep (L : ℕ) (i : Fin r) (t : ℕ) (d : Dir m) : Finset (G r m L) :=
  (cell i).filter fun x => match x.2 with
    | .inl j => (j-d.1).val < t
    | .inr v => ∀ l, v.2.2.2 l ≠ d
omit [NeZero L] in
lemma keep_size (i : Fin r) (t : ℕ) (d : Dir m) (hm : m=5 ∨ m=7) (ht : t=4 ∨ t=5) :
    (keep L i t d ∩ T i).card ≤ t := by
  let K := univ.filter (fun j : Fin m => j.val < t)
  have sz : K.card = t := by unfold K; rcases hm with rfl|rfl <;> rcases ht with rfl|rfl <;> decide
  have sub : keep L i t d ∩ T i ⊆ K.image (fun j => (i,Sum.inl (j + d.1))) := by
    rintro ⟨a,u⟩ h
    obtain ⟨p,q⟩ := mem_inter.mp h
    have e : a = i := (in_cell ..).mp (mem_filter.mp p).1
    subst a
    cases u with
    | inr v => exact (out i v (mem_inter.mp q).2).elim
    | inl j => exact mem_image.mpr ⟨j-d.1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp p).2⟩,
        by simp⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq sz)

omit [NeZero L] in
lemma occurs (i : Fin r) (t : ℕ) (hm : m=5 ∨ m=7) (ht : t=4 ∨ t=5) (z : G r m L) :
    (univ.filter fun d : Dir m => z ∈ cell i \ keep L i t d).card ≤ max 6 ((m-t)*60) := by
  rcases z with ⟨a,j|v⟩
  · let K := (univ.filter fun u : Fin m => t ≤ u.val) ×ˢ (univ : Finset (Fin 60))
    have sz : K.card = (m-t)*60 := by
      unfold K
      rw [card_product,card_univ,Fintype.card_fin]
      rcases hm with rfl|rfl <;> rcases ht with rfl|rfl <;> decide
    refine le_trans (b:=(K.image (fun d => (j-d.1,d.2))).card) (card_le_card ?_)
      ((card_image_le.trans_eq sz).trans (le_max_right _ _))
    rintro ⟨l,b⟩ h
    obtain ⟨p,q⟩ := mem_sdiff.mp (mem_filter.mp h).2
    have no : ¬ (j-l).val < t := fun y => q (mem_filter.mpr ⟨p,y⟩)
    exact mem_image.mpr ⟨(j-l,b),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,not_lt.mp no⟩,
      mem_univ _⟩,Prod.ext (sub_sub_cancel _ _) rfl⟩
  refine le_trans (b:=(univ.image v.2.2.2).card) (card_le_card ?_)
    (card_image_le.trans (by simp))
  intro d h
  obtain ⟨p,q⟩ := mem_sdiff.mp (mem_filter.mp h).2
  have no : ¬ ∀ l, v.2.2.2 l ≠ d := fun y => q (mem_filter.mpr ⟨p,y⟩)
  push Not at no
  obtain ⟨j,hj⟩ := no
  exact mem_image.mpr ⟨j,mem_univ _,hj⟩

omit [NeZero L] in
lemma tariff (i : Fin r) (t : ℕ) (b : Bool) (hm : m=5 ∨ m=7)
    (ht : (t=4 ∧ b=true) ∨ (t=5 ∧ b=false)) {u : ℝ}
    (h : Tariff (fun S => play S (@W r m L) b) (cell i) u) :
    (m:ℝ)*60*u ≤ (↑(max 6 ((m-t)*60)) : ℝ) := by
  obtain ⟨p,_,⟨w,nn,mass,lo⟩,_⟩ := h
  have bound (d : Dir m) : u ≤ ∑ x ∈ cell i \ keep L i t d, w x := by
    have miss : misses i d (keep L i t d) := fun v hv => (mem_filter.mp hv).2
    have sub : keep L i t d ⊆ cell i := filter_subset _ _
    have sz := keep_size (L:=L) i t d hm (ht.imp And.left And.left)
    apply lo _ sub
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact block i d miss sub sz
    exact remove (T i) 4 sz fun X s => block i d (fun v hv => miss v (s hv)) (s.trans sub)
  have eq (d : Dir m) : (∑ x ∈ cell i \ keep L i t d, w x) =
      ∑ x ∈ cell i, if x ∉ keep L i t d then w x else 0 := by
    rw [← sum_filter]
    congr 1
    ext; simp
  have all := sum_le_sum (s:=univ) fun d _ => (bound d).trans_eq (eq d)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,sum_comm] at all
  refine all.trans (le_trans ?_ (mul_le_of_le_one_right (by positivity) mass))
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  have a := occurs i t hm (ht.imp And.left And.left) z
  simp only [mem_sdiff,hz,true_and] at a
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast a) (nn z)

lemma rowcard (r m L : ℕ) [NeZero m] : (rows r m L).card = r := by
  have inj : Function.Injective (@cell r m L) := by
    intro i j h
    have a : (i,Sum.inl 0) ∈ cell (m:=m) (L:=L) j := by rw [← h]; simp
    exact (in_cell ..).mp a
  rw [rows,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

omit [NeZero L] in
lemma rates (p : Profile n (@W r m L) (rows r m L)) (hn : 0 < n)
    (kind : (r = n ∧ m = 7) ∨ (r = 2*n ∧ m = 5)) :
    p.p ≤ 1/2 ∧ 7/2 ≤ 1/p.q ∧ (m=5 → 20 ≤ 1/p.q) := by
  have hm : m=5 ∨ m=7 := by omega
  have all (t : ℕ) (b : Bool) (ht : (t=4 ∧ b=true) ∨ (t=5 ∧ b=false)) :
      m * (60:ℝ) * (∑ E ∈ rows r m L, p.rate b E) ≤
      (r:ℝ)*(↑(max 6 ((m-t)*60)) : ℝ) := by
    rw [mul_sum]
    have step (E) (e : E ∈ rows r m L) :
        m*(60:ℝ)*p.rate b E ≤ (↑(max 6 ((m-t)*60)) : ℝ) := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact tariff i t b hm ht (p.tariff b _ e)
    simpa only [sum_const,nsmul_eq_mul,rowcard] using sum_le_sum step
  have a := all 4 true (.inl ⟨rfl,rfl⟩)
  rw [p.psum] at a
  have b := all 5 false (.inr ⟨rfl,rfl⟩)
  have z : (n:ℝ)*p.q ≤ ∑ E ∈ rows r m L, p.rate false E := by
    rw [← p.qsum]
    exact sum_le_sum fun i _ => min_le_left _ _
  have t := (mul_le_mul_of_nonneg_left z (show 0 ≤ (m:ℝ)*60 by positivity)).trans b
  have n' : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ p.pos,le_div_iff₀ p.pos]
  rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num at a t ⊢
    constructor
    · apply le_of_mul_le_mul_left _ n'; linarith only [a,n']
    apply le_of_mul_le_mul_left _ n'; linarith only [t,n']
  norm_num at a t ⊢
  refine ⟨?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ n' <;> linarith only [a,t,n']
-- The two lists of omitted sets are fixed before the target is known.
def firstOmit (x : G r m L) : ℕ := match x.2 with
  | .inl _ => 0
  | .inr v => if v.2.1 then 1 else 0
def secondOmit (x : G r m L) : ℕ := match x.2 with
  | .inl _ => 0
  | .inr v => if v.2.1 then v.2.2.1.val else L
def trials (f : G r m L → ℕ) (k : ℕ) (j : Fin (k+1)) := univ.filter (fun z => f z ≠ j.val)
omit [NeZero m] [NeZero L] in
lemma valid (f : G r m L → ℕ) (k : ℕ) (j t : Fin (k+1)) (ne : j ≠ t) :
    trials f k j ∪ trials f k t = univ := by
  apply eq_univ_of_forall
  intro z
  simp only [trials,mem_union,mem_filter,mem_univ,true_and]
  exact or_iff_not_imp_left.mpr fun h e => ne (Fin.ext ((not_not.mp h).symm.trans e))

def price (x : G r m L) : ℝ :=
  (if x ∈ tags r m L then (if m = 5 then (1:ℝ)/2 else 1) else 0) +
  (if secondOmit x = 0 then (20:ℝ)/L else 0)
omit [NeZero m] [NeZero L] in
lemma nn (x : G r m L) : 0 ≤ price x := by
  unfold price
  split_ifs <;> positivity
omit [NeZero m] [NeZero L] in
lemma price_eq (D : Finset (G r m L)) :
    (∑ x ∈ D, price x) = ((D ∩ tags r m L).card : ℝ) * (if m = 5 then 1/2 else 1) +
    ((D.filter (fun x => secondOmit x = 0)).card : ℝ) * (20/L) := by
  unfold price
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, filter_mem_eq_inter]
  simp
lemma mass (kind : (r = n ∧ m = 7) ∨ (r = 2*n ∧ m = 5))
    (hl : 400*(m + 2*Fintype.card (Word m)) ≤ L) :
    (∑ x : G r m L, price x) ≤ 71/10*(n:ℝ) := by
  let A := (univ : Finset (G r m L)).filter fun x => secondOmit x = 0
  have ct : (tags r m L).card = r*m := by
    rw [tags, card_product, card_image_of_injective _ (by intro x y h; simpa using h)]
    simp
  have ca : A.card ≤ r * (m + 2*Fintype.card (Word m)) := by
    have ss : A ⊆ tags r m L ∪ ((univ : Finset (Fin r × Bool × Word m)).image
        (fun u => (u.1, Sum.inr (u.2.1,true,(0 : Fin L),u.2.2)) : Fin r × Bool × Word m → G r m L)) := by
      rintro ⟨i,j|⟨b,c,k,w⟩⟩ h
      · exact mem_union_left _ (tag_mem i j)
      cases c
      · exact (NeZero.ne L (mem_filter.mp h).2).elim
      have e : k = 0 := Fin.ext (by simpa [secondOmit] using (mem_filter.mp h).2)
      subst k
      exact mem_union_right _ (mem_image.mpr ⟨(i,b,w),mem_univ _,rfl⟩)
    have t := (card_le_card ss).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    simpa only [ct,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.mul_add] using t
  have cap : (A.card:ℝ)*400 ≤ (r:ℝ)*L := by
    exact_mod_cast (show A.card*400 ≤ r*L from (Nat.mul_le_mul_right _ ca).trans
      (by rw [Nat.mul_assoc,Nat.mul_comm _ 400]; exact Nat.mul_le_mul_left _ hl))
  have tiny : (A.card:ℝ)*(20/L) ≤ (r:ℝ)/20 := by
    rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos L) : 0 < (L:ℝ))]
    linarith
  rw [price_eq,univ_inter,ct]
  change (↑(r*m) : ℝ) * _ + (A.card:ℝ)*(20/L) ≤ _
  have hn : 0 ≤ (n:ℝ) := by positivity
  rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at tiny ⊢ <;> linarith

lemma numerical (k d : ℕ) (a b y : ℝ) (hy : 0 ≤ y) (base : 7 ≤ a+b)
    (sm : 0 < k → d ≤ 2 → 21/2 ≤ a+b)
    (extra : d = 1 → 0 < k → 21/2 + 2*(k:ℝ) ≤ a+b)
    (zero : d = 0 → 7/2 * ((k:ℝ)+1) ≤ a+b)
    (mode : ((d:ℝ) ≤ y) ∨ ((d:ℝ) ≤ 2*y ∧ 40 ≤ a+b)) :
    7/4 ≤ (a / ((k:ℝ)+1) + b / ((k:ℝ)+1))/2 + (k:ℝ)*y/10 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ (by norm_num : (0:ℝ) < 2),
    ← add_div, le_div_iff₀ (show 0 < (k:ℝ)+1 by positivity)]
  by_cases hk : k = 0
  · subst k
    norm_num
    linarith only [base]
  have kp : 0 < k := Nat.pos_of_ne_zero hk
  have nn : 0 ≤ (k:ℝ) * ((k:ℝ)+1) := by positivity
  by_cases hd : d = 0
  · nlinarith only [zero hd,mul_nonneg hy nn]
  rcases mode with h|⟨h,big⟩
  · by_cases u : d = 1
    · have t : (1:ℝ) ≤ y := by simpa only [u,Nat.cast_one] using h
      nlinarith only [extra u kp,mul_le_mul_of_nonneg_right t nn,
        sq_nonneg (4*(k:ℝ)-13)]
    by_cases v : d = 2
    · have t : (2:ℝ) ≤ y := by simpa only [v,Nat.cast_ofNat] using h
      nlinarith only [sm kp v.le,mul_le_mul_of_nonneg_right t nn,
        sq_nonneg (8*(k:ℝ)-31)]
    have t : (3:ℝ) ≤ y := le_trans (by exact_mod_cast (show 3 ≤ d by omega)) h
    have gap : 0 ≤ ((k:ℝ)-2)*((k:ℝ)-3) := by
      rcases le_or_gt k 2 with l|l
      · have c : (k:ℝ) ≤ 2 := by exact_mod_cast l
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [c]) (by linarith only [c])
      have c : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
      exact mul_nonneg (by linarith only [c]) (by linarith only [c])
    have c : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith only [base,mul_le_mul_of_nonneg_right t nn,gap,c]
  have t : (1:ℝ) ≤ 2*y := le_trans (by exact_mod_cast (show 1 ≤ d by omega)) h
  nlinarith only [big,mul_le_mul_of_nonneg_right t nn,sq_nonneg ((k:ℝ)-17)]
-- Average over targets only after fixing the two lists.
lemma exclude {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    {W : Finset α → Prop} {C : Finset (Finset α)} (p : MmsVII.Profile n W C)
    (w : α → ℝ) (c : ℝ) (hn : 0 < n) (hc : 19*(n:ℝ) ≤ 20*c)
    (mass : (∑ x, w x) ≤ (71/10)*(n:ℝ))
    (U V : (t : ℕ) → Fin (t+1) → Finset α)
    (u : ∀ t i j, i ≠ j → U t i ∪ U t j = Finset.univ)
    (v : ∀ t i j, i ≠ j → V t i ∪ V t j = Finset.univ)
    (lower : ∀ (D : Finset α) (k : ℕ), 7/4 ≤
      ((∑ j, MmsVII.charge W C p.q p.p (D ∩ U k j)) / ((k:ℝ)+1) +
       (∑ j, MmsVII.charge W C p.q p.p (D ∩ V k j)) / ((k:ℝ)+1))/2 +
      (k:ℝ)*(∑ x ∈ D, w x)/10) :
    ¬ mms_sixth_shared_comparison W C p w c := by
  rintro ⟨r,a,D,k,ha,h1,hcst,h⟩
  let f (T : (t : ℕ) → Fin (t+1) → Finset α) (i : Fin r) :=
    (∑ j, MmsVII.charge W C p.q p.p (D i ∩ T (k i) j)) / ((k i : ℝ)+1)
  have step (i : Fin r) : a i * (7/4) ≤
      (a i * f U i + a i * f V i)/2 + (a i * k i * ∑ x ∈ D i, w x)/10 := by
    have b := mul_le_mul_of_nonneg_left (lower (D i) (k i)) (ha i)
    dsimp [f]
    linarith only [b]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [← Finset.sum_mul, h1, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_div, Finset.sum_add_distrib] at total
  have bound : (15:ℝ)/2 ≤ ∑ i, a i * k i * ∑ x ∈ D i, w x := by
    dsimp [f] at total
    linarith only [total, h U u, h V v]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ c by linarith),
    hcst, mass, hc, hn']

abbrev Prof (n r m L : ℕ) := Profile n (@W r m L) (rows r m L)
def fee (p : Prof n r m L) := charge W (rows r m L) p.q p.p
omit [NeZero m] [NeZero L] in
lemma big (p : Prof n r m L) {S : Finset (G r m L)} (h : ¬ play S W true) :
    fee p S = 1/p.q := by
  have nq : ¬ play S W false := fun t => h (tempo _ _ mono t).1
  have no : ¬ LocalWin W (rows r m L) S := by
    rintro ⟨_,_,u⟩
    exact h (MmsDenials.enlarge mono inter_subset_left true u)
  simp only [fee,charge,if_neg nq,if_neg no]

omit [NeZero m] [NeZero L] in
lemma light (p : Prof n r m L) (hp : p.p ≤ 1/2) {S : Finset (G r m L)}
    (h : ¬ play S W false) : 2 ≤ fee p S := by
  have b : 2 ≤ 1/p.p := (le_div_iff₀ (p.pos.trans_le p.le)).mpr (by linarith)
  unfold fee charge
  rw [if_neg h]
  split
  · exact le_min le_rfl b
  exact b.trans (one_div_le_one_div_of_le p.pos p.le)

omit [NeZero m] [NeZero L] in
lemma ztag {S : Finset (G r m L)} (h : ∀ x ∈ S, x ∉ tags r m L) :
    (S ∩ tags r m L).card = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun x a => h x (mem_inter.mp a).1 (mem_inter.mp a).2

-- The mean over both lists plus one tenth of the price cost is at least seven quarters.
lemma lower (p : Prof n r m L) (hn : 0 < n)
    (kind : (r = n ∧ m = 7) ∨ (r = 2*n ∧ m = 5)) (D : Finset (G r m L)) (k : ℕ) :
    7/4 ≤ ((∑ j, fee p (D ∩ trials firstOmit k j)) / ((k:ℝ)+1) +
      (∑ j, fee p (D ∩ trials secondOmit k j)) / ((k:ℝ)+1))/2 +
      (k:ℝ)*(∑ x ∈ D, price x)/10 := by
  obtain ⟨hp,hq,hq'⟩ := rates p hn kind
  let a (j : Fin (k+1)) := fee p (D ∩ trials firstOmit k j)
  let B (j : Fin (k+1)) := D ∩ trials secondOmit k j
  let b (j) := fee p (B j)
  let d := (D ∩ tags r m L).card
  let y := ∑ x ∈ D, price x
  have hy : 0 ≤ y := sum_nonneg fun x _ => nn x
  have an (j) : 0 ≤ a j := charge_ge p.pos p.le _ _ _
  have bn (j) : 0 ≤ b j := charge_ge p.pos p.le _ _ _
  have a0 : a 0 = 1/p.q := by
    have z : ((D ∩ trials firstOmit k 0) ∩ tags r m L).card = 0 := by
      apply ztag
      rintro ⟨i,j|v⟩ h
      · exact ((mem_filter.mp (mem_inter.mp h).2).2 rfl).elim
      exact out _ _
    apply big
    apply sparseCopy (by omega)
    intro i
    right
    refine ⟨z,.inl ?_⟩
    rintro ⟨u,j,w,h⟩
    exact (mem_filter.mp (mem_inter.mp h).2).2 rfl
  have b0 : b 0 = 1/p.q := by
    have z : (B 0 ∩ tags r m L).card = 0 := by
      apply ztag
      rintro ⟨i,j|v⟩ h
      · exact ((mem_filter.mp (mem_inter.mp h).2).2 rfl).elim
      exact out _ _
    apply big
    exact sparseCopy (by omega)
      fun i => .inr ⟨z,.inr ⟨0,fun _ _ h => (mem_filter.mp (mem_inter.mp h).2).2 rfl⟩⟩
  have ab : 1/p.q ≤ ∑ j, a j := a0 ▸ single_le_sum (fun j _ => an j) (mem_univ 0)
  have bb : 1/p.q ≤ ∑ j, b j := b0 ▸ single_le_sum (fun j _ => bn j) (mem_univ 0)
  have dbl (hk : 0 < k) (hd : d ≤ 2) : 7 ≤ ∑ j, a j := by
    let j : Fin (k+1) := ⟨1,by omega⟩
    have aj : a j = 1/p.q := by
      apply big
      apply sparseCopy ((count _ inter_subset_left).trans hd)
      intro i
      left
      rintro ⟨u,l,w,h⟩
      exact (mem_filter.mp (mem_inter.mp h).2).2 rfl
    have ne : (0 : Fin (k+1)) ≠ j := by intro e; exact Nat.zero_ne_one (congrArg Fin.val e)
    have t := sum_le_sum_of_subset_of_nonneg (f:=a) (subset_univ ({0,j} : Finset _))
      (fun x _ _ => an x)
    rw [sum_pair ne,a0,aj] at t
    linarith
  change 7/4 ≤ ((∑ j, a j) / _ + (∑ j, b j) / _)/2 + (k:ℝ)*y/10
  by_cases paid : 20 ≤ (k:ℝ)*y
  · have pa : 0 ≤ (∑ j, a j) / ((k:ℝ)+1) := div_nonneg (sum_nonneg fun j _ => an j) (by positivity)
    have pb : 0 ≤ (∑ j, b j) / ((k:ℝ)+1) := div_nonneg (sum_nonneg fun j _ => bn j) (by positivity)
    linarith only [pa,pb,paid]
  have miss (j : Fin (k+1)) (i : Fin r) : hole i (B j) := by
    by_cases s : j.val < L
    · exact ⟨⟨j.val,s⟩,fun u w h => (mem_filter.mp (mem_inter.mp h).2).2 rfl⟩
    refine ⟨0,fun u w h => paid ?_⟩
    have t : 20/(L:ℝ) ≤ y := by
      refine le_trans ?_ (single_le_sum (fun x _ => nn x) (mem_inter.mp h).1)
      simp [price,secondOmit]
    have z : (L:ℝ) ≤ k := by exact_mod_cast (show L ≤ k by omega)
    exact (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos L) : 0 < (L:ℝ))).mp t |>.trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right z hy)
  have loseB (j) (S) (sub : S ⊆ B j) (e : (S ∩ tags r m L).card = 0) : ¬ play S W true := by
    apply sparseCopy (by omega)
    intro i
    obtain ⟨l,hl⟩ := miss j i
    exact .inr ⟨e,.inr ⟨l,fun x w h => hl x w (sub h)⟩⟩
  have sz (j) : (B j ∩ tags r m L).card ≤ d := count _ inter_subset_left
  apply numerical k d _ _ y hy (by linarith only [ab,bb,hq])
  · intro z h; linarith only [bb,hq,dbl z h]
  · intro h z
    have t (j) : 2 ≤ b j :=
      light p hp (remove (tags r m L) 0 ((sz j).trans h.le)
        (fun S s u => loseB j S s (by omega)))
    have v : (k:ℝ)*2 ≤ ∑ j ∈ (univ : Finset (Fin (k+1))).erase 0, b j := by
      simpa [card_erase_of_mem] using sum_le_sum
        (s:=(univ : Finset (Fin (k+1))).erase 0) (fun j _ => t j)
    rw [← add_sum_erase _ b (mem_univ 0),b0]
    linarith only [hq,dbl z (by omega),v]
  · intro h
    have t (j) : 7/2 ≤ b j := hq.trans_eq (big p (loseB j _ (Subset.refl _)
      (by have := sz j; omega))).symm
    have v := sum_le_sum (s:=univ) (fun j _ => t j)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at v
    linarith only [v,ab,hq]
  have money : (d:ℝ) * (if m = 5 then 1/2 else 1) ≤ y := by
    unfold y
    rw [price_eq]
    exact le_add_of_nonneg_right (by positivity)
  by_cases hm : m = 5
  · rw [if_pos hm] at money
    exact .inr ⟨by linarith only [money],by linarith only [ab,bb,hq' hm]⟩
  exact .inl (by simpa only [if_neg hm,mul_one] using money)

lemma result (hn : 0 < n) (c : ℝ) (hc : 19*(n:ℝ) ≤ 20*c)
    (s : ℕ) (hs : s ≤ 6) (hm : 2*s < m+6)
    (kind : (r = n ∧ m = 7) ∨ (r = 2*n ∧ m = 5))
    (hl : 400*(m + 2*Fintype.card (Word m)) ≤ L) :
    Monotone (@W r m L) ∧ (∀ x y : G r m L, ¬ W {x,y}) ∧
    (rows r m L).card = r ∧ Set.PairwiseDisjoint (rows r m L : Set (Finset (G r m L))) id ∧
    (∀ E ∈ rows r m L, ∀ f : Fin s → Finset (G r m L), (∀ j, ¬ W (f j)) → ∃ x ∈ E, ∀ j, x ∉ f j) ∧
    (∀ x : G r m L, 0 ≤ price x) ∧ Nonempty (Prof n r m L) ∧
    ∀ p : Prof n r m L, ¬ mms_sixth_shared_comparison W (rows r m L) p price c := by
  have : NeZero r := ⟨by omega⟩
  refine ⟨mono,small,rowcard ..,?_,?_,nn,?_,?_⟩
  · intro E h F k diff
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp k
    exact disjoint_left.mpr fun x a b => diff
      (congrArg cell (((in_cell i x).mp a).symm.trans ((in_cell j x).mp b)))
  · intro E h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact rank i hs hm
  · have one (z : G r m L) : ¬ W {z} := by simpa using small z z
    refine makeProfile hn W _ mono (fun t => one (0,Sum.inl 0) (mono (empty_subset _) t))
      one (by rw [rowcard]; omega) ?_
    intro E e
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact rank i (by decide) (by omega)
  intro p
  exact exclude p price c hn hc (mass kind hl) _ _ (valid firstOmit) (valid secondOmit)
    (lower p hn kind)

end
end MmsSixthSharedTrials

theorem mms_sixth_shared_obstruction (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : 19*(n:ℝ) ≤ 20*c)
    (r s : ℕ) (kind : (r = n ∧ s = 6) ∨ (r = 2*n ∧ s = 5)) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (W : Finset α → Prop)
      (C : Finset (Finset α)) (w : α → ℝ),
      Monotone W ∧ (∀ x y : α, ¬ W {x,y}) ∧
      C.card = r ∧ Set.PairwiseDisjoint (C : Set (Finset α)) id ∧
      (∀ E ∈ C, ∀ f : Fin s → Finset α, (∀ i, ¬ W (f i)) → ∃ x ∈ E, ∀ i, x ∉ f i) ∧
      (∀ x, 0 ≤ w x) ∧ Nonempty (MmsVII.Profile n W C) ∧
      ∀ p : MmsVII.Profile n W C, ¬ mms_sixth_shared_comparison W C p w c := by
  classical
  let m := 2*s-5
  let L := 400*(m + 2*Fintype.card (MmsSixthSharedTrials.Word m)) + 1
  have : NeZero m := ⟨by unfold m; omega⟩
  have : NeZero L := ⟨by unfold L; omega⟩
  exact ⟨MmsSixthSharedTrials.G r m L,inferInstance,inferInstance,MmsSixthSharedTrials.W,MmsSixthSharedTrials.rows r m L,
    MmsSixthSharedTrials.price,MmsSixthSharedTrials.result (r:=r) (m:=m) (L:=L) hn c hc s (by omega) (by unfold m; omega)
      (by unfold m; omega) (Nat.le_succ _)⟩
