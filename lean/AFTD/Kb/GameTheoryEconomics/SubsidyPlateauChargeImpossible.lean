import AFTD.Prelude

/-!
# subsidy_plateau_charge_impossible

Topic: fair_division   Node: 0a932ef5aadf

Provenance: helper lemma. OP-4525, IN-2974. Minimizing the sum of two assignment scores in the eight-good residual. Local incidence types tested in experiments 84114 and 84121.

On eight goods there is no nonempty family of three disjoint pairs with one charged face per active triple and marks or ties shared by its faces, satisfying the local weight bound and equality classifications in a common mode at every two-pair face.
-/

open Finset
namespace SubFace
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]
variable (G : Finset V) (E C : Finset V → Prop) (M : Finset V → Option V) (odd : Prop)

def Two (Q : Finset V) := Q ⊆ G ∧ Q.card = 2

noncomputable def wt (Q : Finset V) : ℕ :=
  if E Q then if M Q = none then 2 else 1 else 0

noncomputable def mass : ℕ := ∑ Q ∈ G.powersetCard 2, wt E M Q
noncomputable def paid : ℕ := ∑ Q ∈ G.powersetCard 2, if C Q then wt E M Q else 0

structure Rules : Prop where
  size : G.card = 4
  charge : ∀ Q, Two G Q → C Q → E Q
  mark : ∀ Q, Two G Q → E Q → ∀ x, M Q = some x → x ∈ G ∧ x ∉ Q
  parity : ∀ Q, Two G Q → E Q → odd → M Q ≠ none
  moves : ∀ Q, Two G Q → C Q → ∀ x, x ∈ G → x ∉ Q → M Q = some x ∨ M Q = none →
    ∀ R, Two G R → R ≠ Q → x ∉ R →
    E R ∧ ¬ C R ∧
    ((M Q = none ∨ odd) → ∃ z ∈ Q, M R = some z) ∧
    (M Q ≠ none → ¬ odd → M R = none)

def OddOK : Prop :=
  ∃ x ∈ G, (∃ Q, Two G Q ∧ E Q ∧ C Q ∧ ∀ R, Two G R → E R → C R → R = Q) ∧
    ∀ Q, Two G Q → (E Q ↔ x ∉ Q) ∧ (E Q → (C Q ↔ M Q = some x) ∧
      ∃ z ∈ G, z ∉ Q ∧ M Q = some z)

def EvenOK : Prop :=
  (∃ L, Two G L ∧ ∀ Q, Two G Q →
    (E Q ↔ Q ≠ L) ∧ (Disjoint Q L → C Q ∧ M Q = none) ∧
    (E Q → M Q = none → C Q)) ∨
  (∃ y ∈ G, ∀ Q, Two G Q → E Q ∧
    (y ∈ Q → ¬ C Q ∧ M Q = none) ∧ (y ∉ Q → C Q ∧ M Q ≠ none))

def Works : Prop :=
  3 * paid G E C M ≤ mass G E M ∧
  (3 * paid G E C M = mass G E M → (∃ Q, Two G Q ∧ E Q) →
    (odd → OddOK G E C M) ∧ (¬ odd → EvenOK G E C M))

end SubFace

namespace SubPack

variable {V : Type} [DecidableEq V] [Fintype V]

def Pack (T : Finset (Finset V)) : Prop :=
  (∀ B ∈ T, B.card = 2) ∧ (T : Set (Finset V)).Pairwise Disjoint

def holes (T : Finset (Finset V)) := (univ : Finset V) \ T.biUnion id

def faces (T : Finset (Finset V)) := T.image T.erase

variable {T U : Finset (Finset V)} {B B' : Finset V}

lemma holes_card (h : Pack T) : (holes T).card + 2 * T.card = Fintype.card V := by
  have hd : (T : Set (Finset V)).PairwiseDisjoint id := h.2
  have hc : (T.biUnion id).card = 2 * T.card := by
    rw [card_biUnion hd]
    calc
      _ = ∑ _B ∈ T, 2 := sum_congr rfl fun C hC => h.1 C hC
      _ = 2 * T.card := by simp [Nat.mul_comm]
  rw [holes, ← hc, card_sdiff_add_card_eq_card (subset_univ _), card_univ]

lemma holes_insert (B : Finset V) (T : Finset (Finset V)) :
    holes (insert B T) = holes T \ B := by
  ext z
  simp only [holes, biUnion_insert, id_eq, mem_sdiff, mem_union]
  tauto

lemma insert_pack (h : Pack T) (hc : B.card = 2) (hs : B ⊆ holes T) :
    Pack (insert B T) ∧ B ∉ T := by
  have hd (C : Finset V) (hC : C ∈ T) : Disjoint B C := by
    refine disjoint_left.mpr ?_
    intro z hz hzc
    exact (mem_sdiff.mp (hs hz)).2 (mem_biUnion.mpr ⟨C, hC, hzc⟩)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro C hC
    rcases mem_insert.mp hC with rfl | hC
    · exact hc
    · exact h.1 C hC
  · intro C cin D din hne
    rcases mem_insert.mp cin with rfl | hC <;> rcases mem_insert.mp din with rfl | hD
    · exact False.elim (hne rfl)
    · exact hd D hD
    · exact (hd C hC).symm
    · exact h.2 hC hD hne
  · intro hb
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < B.card by omega)
    exact disjoint_left.mp (hd B hb) hz hz

lemma erase_pack (h : Pack T) (hb : B ∈ T) :
    Pack (T.erase B) ∧ B ⊆ holes (T.erase B) := by
  refine ⟨⟨fun C hC => h.1 C (mem_of_mem_erase hC), ?_⟩, ?_⟩
  · intro C hC D hD hne
    exact h.2 (mem_of_mem_erase hC) (mem_of_mem_erase hD) hne
  · intro z hz
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hm
    obtain ⟨C,hC,hzC⟩ := mem_biUnion.mp hm
    exact disjoint_left.mp (h.2 (mem_of_mem_erase hC) hb (ne_of_mem_erase hC)) hzC hz

lemma faces_card : (faces T).card = T.card :=
  card_image_iff.mpr (erase_injOn T)

lemma face_iff : U ∈ faces T ↔ ∃ B ∈ T, T.erase B = U := mem_image

lemma face_ext (hb : B ∉ U) (_hb' : B' ∉ U) (he : insert B U = insert B' U) :
    B = B' := by
  have h : B ∈ insert B' U := he ▸ mem_insert_self B U
  exact (mem_insert.mp h).resolve_right hb

end SubPack

open SubPack

section
open Finset

theorem subsidy_plateau_incidence_equality {α β : Type}
    [Fintype α] [Fintype β] [DecidableEq β]
    (w : α → ℕ) (F : α → Finset β) (f : α → β)
    (hF : ∀ a, 0 < w a → (F a).card = 3)
    (_hf : ∀ a, 0 < w a → f a ∈ F a)
    (h : ∀ i, (∑ a with i ∈ F a, w a) ≥ 3 * (∑ a with f a = i, w a)) :
    ∀ i, (∑ a with i ∈ F a, w a) = 3 * (∑ a with f a = i, w a) := by
  have hleft : (∑ i, ∑ a with i ∈ F a, w a) = 3 * ∑ a, w a := by
    simp only [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl ?_
    intro a _
    by_cases ha : w a = 0
    · simp [ha]
    rw [Fintype.sum_ite_mem (F a) (fun _ => w a), sum_const, hF a (Nat.pos_of_ne_zero ha),
      nsmul_eq_mul]
    norm_num
  have hright : (∑ i, 3 * (∑ a with f a = i, w a)) = 3 * ∑ a, w a := by
    rw [← mul_sum]
    simp only [sum_filter]
    rw [sum_comm]
    simp
  intro i
  refine le_antisymm (le_of_not_gt ?_) (h i)
  intro hi
  have hlt : (∑ j, 3 * (∑ a with f a = j, w a)) <
      ∑ j, ∑ a with j ∈ F a, w a :=
    sum_lt_sum (fun j _ => h j) ⟨i, mem_univ i, hi⟩
  rw [hleft, hright] at hlt
  exact lt_irrefl _ hlt
end

section


namespace SubFace
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

lemma markedCounts (G : Finset V) (K I : Finset (Finset V))
    (f : Finset V → V) (hG : G.card = 4)
    (hK : K.Nonempty) (sk : K ⊆ G.powersetCard 2) (si : I ⊆ G.powersetCard 2)
    (hd : Disjoint K I) (hf : ∀ Q ∈ K, f Q ∈ G ∧ f Q ∉ Q)
    (ht : ∀ Q ∈ K, ∀ R ∈ G.powersetCard 2, R ≠ Q → f Q ∉ R → R ∈ I) :
    K.card ≤ I.card ∧
      (K.card = I.card → ∃ y ∈ G, ∀ Q ∈ G.powersetCard 2,
        (y ∈ Q → Q ∈ I) ∧ (y ∉ Q → Q ∈ K)) := by
  have size : (G.powersetCard 2).card = 6 := by rw [card_powersetCard,hG] <;> decide
  have sub := union_subset sk si
  have bound := card_le_card sub
  rw [card_union_of_disjoint hd, size] at bound
  have cross (Q : Finset V) (q : Q ∈ K) (R : Finset V) (r : R ∈ K) (ne : R ≠ Q) :
      f Q ∈ R := by
    by_contra hm
    exact disjoint_left.mp hd r (ht Q q R (sk r) ne hm)
  have inj : Set.InjOn f (K : Set (Finset V)) := by
    intro Q q R r e
    by_contra ne
    exact (hf R r).2 (e ▸ cross Q q R r (Ne.symm ne))
  let A (Q : Finset V) := ((G.erase (f Q)).powersetCard 2).erase Q
  have lower (Q : Finset V) (q : Q ∈ K) : (A Q).card = 2 ∧ A Q ⊆ I := by
    obtain ⟨sq,cq⟩ := mem_powersetCard.mp (sk q)
    have hm : Q ∈ (G.erase (f Q)).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_erase.mpr ⟨sq,(hf Q q).2⟩,cq⟩
    constructor
    · dsimp only [A]
      rw [card_erase_of_mem hm,card_powersetCard,card_erase_of_mem (hf Q q).1,hG] <;> decide
    · intro R hR
      obtain ⟨ne,r⟩ := mem_erase.mp hR
      obtain ⟨sr,cr⟩ := mem_powersetCard.mp r
      obtain ⟨rs,xr⟩ := subset_erase.mp sr
      exact ht Q q R (mem_powersetCard.mpr ⟨rs,cr⟩) ne xr
  obtain ⟨Q,q⟩ := hK
  have two : 2 ≤ I.card := (lower Q q).1 ▸ card_le_card (lower Q q).2
  by_cases hs : K.card ≤ 1
  · exact ⟨by omega,fun he => by omega⟩
  obtain ⟨P,p,R,r,pr⟩ := one_lt_card.mp (by omega : 1 < K.card)
  have distinct : f P ≠ f R := fun h => pr (inj p r h)
  have small : (A P ∩ A R).card ≤ 1 := by
    let D := (G.erase (f R)).erase (f P)
    have sd : A P ∩ A R ⊆ D.powersetCard 2 := by
      intro B hb
      obtain ⟨bp,br⟩ := mem_inter.mp hb
      obtain ⟨sp,cb⟩ := mem_powersetCard.mp (mem_of_mem_erase bp)
      have sr := (mem_powersetCard.mp (mem_of_mem_erase br)).1
      exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨sr,(subset_erase.mp sp).2⟩,cb⟩
    have hc := card_le_card sd
    have hpr := mem_erase.mpr ⟨distinct,(hf P p).1⟩
    have dc : D.card = 2 := by
      dsimp only [D]
      rw [card_erase_of_mem hpr,card_erase_of_mem (hf R r).1,hG]
    simpa [card_powersetCard, dc] using hc
  have big : 3 ≤ I.card := by
    have hu := card_le_card (union_subset (lower P p).2 (lower R r).2)
    have he := card_union_add_card_inter (A P) (A R)
    rw [(lower P p).1,(lower R r).1] at he
    omega
  refine ⟨by omega, ?_⟩
  intro eq
  have kc : K.card = 3 := by omega
  have fill := eq_of_subset_of_card_le sub (by rw [size,card_union_of_disjoint hd]; omega)
  have fc : (K.image f).card = 3 := (card_image_of_injOn inj).trans kc
  obtain ⟨y,yg,ym⟩ := exists_mem_notMem_of_card_lt_card
    (show (K.image f).card < G.card by omega)
  have avoids : K ⊆ (G.erase y).powersetCard 2 := by
    intro B hb
    obtain ⟨sb,cb⟩ := mem_powersetCard.mp (sk hb)
    have sm : (K.image f).erase (f B) ⊆ B := by
      intro z hz
      obtain ⟨ne,zz⟩ := mem_erase.mp hz
      obtain ⟨C,c,rfl⟩ := mem_image.mp zz
      exact cross C c B hb (by rintro rfl; exact ne rfl)
    have bb := eq_of_subset_of_card_le sm (by
      rw [card_erase_of_mem (mem_image_of_mem f hb),fc,cb])
    have hy : y ∉ B := by
      rw [← bb]
      exact fun h => ym (mem_of_mem_erase h)
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨sb,hy⟩,cb⟩
  have eK := eq_of_subset_of_card_le avoids (by
    rw [card_powersetCard,card_erase_of_mem yg,hG,kc] <;> decide)
  refine ⟨y,yg,?_⟩
  intro B hb
  constructor
  · intro hy
    have hu : B ∈ K ∪ I := fill.symm ▸ hb
    exact (mem_union.mp hu).resolve_left fun h =>
      (subset_erase.mp (mem_powersetCard.mp (avoids h)).1).2 hy
  · intro hy
    rw [eK]
    obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨sb,hy⟩,cb⟩

theorem evenMarked {G : Finset V} {E C : Finset V → Prop} {M : Finset V → Option V}
    {odd : Prop} (h : Rules G E C M odd) (ho : ¬ odd)
    (hm : ∀ Q, Two G Q → C Q → M Q ≠ none) : Works G E C M odd := by
  let K := (G.powersetCard 2).filter C
  let I := (G.powersetCard 2).filter fun Q => E Q ∧ ¬ C Q ∧ M Q = none
  have sk : K ⊆ G.powersetCard 2 := filter_subset _ _
  have si : I ⊆ G.powersetCard 2 := filter_subset _ _
  have tk (Q : Finset V) (q : Q ∈ K) : Two G Q := mem_powersetCard.mp (sk q)
  have ck (Q : Finset V) (q : Q ∈ K) : C Q := (mem_filter.mp q).2
  have ii (Q : Finset V) (q : Q ∈ I) : E Q ∧ ¬ C Q ∧ M Q = none := (mem_filter.mp q).2
  have hd : Disjoint K I :=
    disjoint_left.mpr fun Q q r => (ii Q r).2.1 (ck Q q)
  have kj : (∑ Q ∈ K, wt E M Q) = K.card := by
    calc
      _ = ∑ _Q ∈ K, 1 := by
        refine sum_congr rfl ?_
        intro Q q
        simp [wt,h.charge Q (tk Q q) (ck Q q),hm Q (tk Q q) (ck Q q)]
      _ = K.card := by simp
  have ij : (∑ Q ∈ I, wt E M Q) = 2 * I.card := by
    calc
      _ = ∑ _Q ∈ I, 2 := by
        refine sum_congr rfl ?_
        intro Q q
        simp [wt,(ii Q q).1,(ii Q q).2.2]
      _ = 2 * I.card := by simp [Nat.mul_comm]
  have pay : paid G E C M = K.card := by
    unfold paid
    rw [← sum_filter]
    exact kj
  have low : K.card + 2 * I.card ≤ mass G E M := by
    rw [← kj,← ij,← sum_union hd]
    exact sum_le_sum_of_subset (union_subset sk si)
  rcases K.eq_empty_or_nonempty with ke | kn
  · rw [ke,card_empty] at pay
    refine ⟨by simp [pay], ?_⟩
    rintro eq ⟨Q,q,e⟩
    have hp : 0 < wt E M Q := by
      rw [wt,if_pos e]
      split <;> decide
    have he : wt E M Q ≤ mass G E M :=
      single_le_sum (f := wt E M) (fun _ _ => Nat.zero_le _) (mem_powersetCard.mpr q)
    omega
  obtain ⟨v,_⟩ := card_pos.mp (show 0 < G.card by rw [h.size] <;> decide)
  let f := fun Q => (M Q).getD v
  have mf (Q : Finset V) (q : Q ∈ K) : M Q = some (f Q) := by
    have hn := hm Q (tk Q q) (ck Q q)
    dsimp only [f]
    cases e : M Q with
    | none => exact False.elim (hn e)
    | some x => rfl
  have hf (Q : Finset V) (q : Q ∈ K) : f Q ∈ G ∧ f Q ∉ Q :=
    h.mark Q (tk Q q) (h.charge Q (tk Q q) (ck Q q)) (f Q) (mf Q q)
  have ht : ∀ Q ∈ K, ∀ R ∈ G.powersetCard 2, R ≠ Q → f Q ∉ R → R ∈ I := by
    intro Q q R r ne xr
    have hr := h.moves Q (tk Q q) (ck Q q) (f Q) (hf Q q).1 (hf Q q).2
      (Or.inl (mf Q q)) R (mem_powersetCard.mp r) ne xr
    exact mem_filter.mpr ⟨r,hr.1,hr.2.1,hr.2.2.2 (hm Q (tk Q q) (ck Q q)) ho⟩
  obtain ⟨le,pat⟩ := markedCounts G K I f h.size kn sk si hd hf ht
  refine ⟨by omega, ?_⟩
  intro eq _
  obtain ⟨y,yg,p⟩ := pat (by omega)
  refine ⟨fun o => False.elim (ho o),fun _ => Or.inr ⟨y,yg,?_⟩⟩
  intro Q q
  have r := p Q (mem_powersetCard.mpr q)
  by_cases yq : y ∈ Q
  · have a := ii Q (r.1 yq)
    exact ⟨a.1,fun _ => a.2,fun n => False.elim (n yq)⟩
  · have c := ck Q (r.2 yq)
    exact ⟨h.charge Q q c,fun m => False.elim (yq m),fun _ => ⟨c,hm Q q c⟩⟩

end SubFace

set_option maxHeartbeats 1800000
namespace SubFace
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {G : Finset V} {E C : Finset V → Prop}
  {M : Finset V → Option V} {odd : Prop}

lemma opposite {Q : Finset V} (hs : G.card = 4) (hq : Two G Q) : Two G (G \ Q) := by
  exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hq.1,hs,hq.2]⟩

lemma focus (h : Rules G E C M odd) {Q : Finset V} (hq : Two G Q) (c : C Q) :
    ∃ x ∈ G, x ∉ Q ∧ (M Q = some x ∨ M Q = none) := by
  cases e : M Q with
  | none =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G \ Q).card by rw [(opposite h.size hq).2]; decide)
    exact ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,.inr rfl⟩
  | some x =>
    obtain ⟨hx,hx'⟩ := h.mark Q hq (h.charge _ hq c) x e
    exact ⟨x,hx,hx',.inl rfl⟩

lemma specialUnique (h : Rules G E C M odd) {Q : Finset V} (hq : Two G Q)
    (c : C Q) (special : M Q = none ∨ odd) :
    ∀ R, Two G R → C R → R = Q := by
  intro R hr cr
  by_contra ne
  obtain ⟨x,xg,xq,mx⟩ := focus h hq c
  obtain ⟨y,yg,yr,my⟩ := focus h hr cr
  have xr : x ∈ R := by
    by_contra nx
    exact (h.moves _ hq c x xg xq mx R hr ne nx).2.1 cr
  have yq : y ∈ Q := by
    by_contra ny
    exact (h.moves _ hr cr y yg yr my Q hq (Ne.symm ne) ny).2.1 c
  have xy : x ≠ y := by rintro rfl; contradiction
  let A := G \ ({x,y} : Finset V)
  have ha : Two G A := opposite h.size
    ⟨insert_subset xg (singleton_subset_iff.mpr yg),by simp [xy]⟩
  have xa : x ∉ A := by simp [A]
  have ya : y ∉ A := by simp [A]
  have m := h.moves _ hq c x xg xq mx A ha (fun e => ya (e.symm ▸ yq)) xa
  have n := h.moves _ hr cr y yg yr my A ha (fun e => xa (e.symm ▸ xr)) ya
  obtain ⟨z,zq,mz⟩ := m.2.2.1 special
  have also : M R = none ∨ odd := by
    by_contra! fail
    have := n.2.2.2 fail.1 fail.2
    simp [mz] at this
  obtain ⟨u,ur,mu⟩ := n.2.2.1 also
  have zu := Option.some.inj (mz.symm.trans mu)
  subst u
  obtain ⟨zg,za⟩ := h.mark _ ha m.1 _ mz
  exact za (mem_sdiff.mpr ⟨zg,by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun e => xq (e ▸ zq),fun e => yr (e ▸ ur)⟩⟩)

lemma wt_pos {Q : Finset V} (e : E Q) : 0 < wt E M Q := by
  unfold wt
  rw [if_pos e]
  split <;> decide

lemma memPairs {Q : Finset V} : Q ∈ G.powersetCard 2 ↔ Two G Q := mem_powersetCard

lemma payOne (h : Rules G E C M odd) {Q : Finset V}
    (hq : Two G Q) (c : C Q) (special : M Q = none ∨ odd) :
    paid G E C M = wt E M Q := by
  unfold paid
  rw [sum_eq_single_of_mem Q (memPairs.mpr hq)]
  · rw [if_pos c]
  · intro R hr ne
    exact if_neg fun cr => ne (specialUnique h hq c special R (memPairs.mp hr) cr)

lemma noPaid (h : Rules G E C M odd) (hz : ¬ ∃ Q, Two G Q ∧ C Q) :
    Works G E C M odd := by
  have z : paid G E C M = 0 :=
    sum_eq_zero fun Q hq => if_neg fun c => hz ⟨Q,memPairs.mp hq,c⟩
  refine ⟨by rw [z]; simp, fun eq ⟨Q,hq,e⟩ => ?_⟩
  have l : wt E M Q ≤ mass G E M :=
    single_le_sum (f := wt E M) (fun _ _ => Nat.zero_le _) (memPairs.mpr hq)
  have r := wt_pos (M := M) e
  omega

lemma exactSupport (D : Finset (Finset V)) (hd : D ⊆ G.powersetCard 2)
    (onD : ∀ Q ∈ D, E Q) (tight : mass G E M = ∑ Q ∈ D, wt E M Q)
    (Q : Finset V) (hq : Two G Q) : E Q ↔ Q ∈ D := by
  refine ⟨fun e => ?_,onD Q⟩
  by_contra ne
  have v : (∑ R ∈ insert Q D, wt E M R) ≤ mass G E M :=
    sum_le_sum_of_subset_of_nonneg (insert_subset (memPairs.mpr hq) hd) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert ne] at v
  have := wt_pos (M := M) e
  omega

lemma oddRule (h : Rules G E C M odd) (ho : odd) {Q : Finset V}
    (hq : Two G Q) (c : C Q) : Works G E C M odd := by
  have eq := h.charge _ hq c
  obtain ⟨x,xg,xq,hx⟩ := focus h hq c
  have mq := hx.resolve_right (h.parity _ hq eq ho)
  let D := (G.erase x).powersetCard 2
  have mem (R : Finset V) : R ∈ D ↔ Two G R ∧ x ∉ R := by
    rw [memPairs]
    unfold Two
    constructor
    · intro hr
      exact ⟨⟨hr.1.trans (erase_subset _ _),hr.2⟩,fun a => notMem_erase _ _ (hr.1 a)⟩
    · rintro ⟨hr,nx⟩
      exact ⟨fun z hz => mem_erase.mpr ⟨by rintro rfl; contradiction,hr.1 hz⟩,hr.2⟩
  have sub : D ⊆ G.powersetCard 2 := fun R hr => memPairs.mpr ((mem R).mp hr).1
  have onD (R) (hr : R ∈ D) : E R := by
    by_cases e : R = Q
    · exact e.symm ▸ eq
    obtain ⟨two,nx⟩ := (mem R).mp hr
    exact (h.moves _ hq c _ xg xq hx R two e nx).1
  have total : ∑ R ∈ D, wt E M R = 3 := by
    calc
      _ = ∑ _R ∈ D, (1:ℕ) := sum_congr rfl fun R hr => by
        have e := onD R hr
        simp [wt,e,h.parity _ ((mem R).mp hr).1 e ho]
      _ = 3 := by
        simp [D,card_powersetCard,card_erase_of_mem xg,h.size]
        <;> decide
  have pay : paid G E C M = 1 := by
    rw [payOne h hq c (.inr ho)]
    simp [wt,eq,mq]
  have low : (∑ R ∈ D, wt E M R) ≤ mass G E M :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  refine ⟨by omega,fun tight _ => ⟨fun _ => ?_,fun hn => (hn ho).elim⟩⟩
  refine ⟨x,xg,⟨Q,hq,eq,c,fun R hr _ => specialUnique h hq c (.inr ho) R hr⟩,?_⟩
  intro R hr
  have support := exactSupport (M := M) D sub onD (by omega) R hr
  rw [mem, and_iff_right hr] at support
  refine ⟨support,fun er => ?_⟩
  constructor
  · constructor
    · intro cr
      have e := specialUnique h hq c (.inr ho) R hr cr
      rwa [e]
    · intro mr
      by_cases e : R = Q
      · rwa [e]
      obtain ⟨z,zq,mz⟩ := (h.moves _ hq c _ xg xq hx R hr e (support.mp er)).2.2.1 (.inr ho)
      have := Option.some.inj (mz.symm.trans mr)
      exact (xq (this ▸ zq)).elim
  · cases u : M R with
    | none => exact (h.parity _ hr er ho u).elim
    | some z =>
      have a := h.mark _ hr er _ u
      exact ⟨z,a.1,a.2,rfl⟩

lemma tieRule (h : Rules G E C M odd) {Q : Finset V}
    (hq : Two G Q) (c : C Q) (mq : M Q = none) : Works G E C M odd := by
  have eq := h.charge _ hq c
  have ho : ¬odd := fun a => h.parity Q hq eq a mq
  let L := G \ Q
  have hl : Two G L := opposite h.size hq
  have ql : Q ≠ L := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by rw [hq.2]; decide)
    intro e
    exact (mem_sdiff.mp (show x ∈ L from e ▸ hx)).2 hx
  let D := (G.powersetCard 2).erase L
  have sub : D ⊆ G.powersetCard 2 := erase_subset _ _
  have qd : Q ∈ D := mem_erase.mpr ⟨ql,memPairs.mpr hq⟩
  have reply (R) (hr : R ∈ D) (ne : R ≠ Q) : E R ∧ M R ≠ none := by
    have tr := memPairs.mp (sub hr)
    have fail : ¬L ⊆ R :=
      fun a => (mem_erase.mp hr).1 (eq_of_subset_of_card_le a (by rw [hl.2,tr.2])).symm
    obtain ⟨x,hx,nx⟩ := not_subset.mp fail
    obtain ⟨xg,xq⟩ := mem_sdiff.mp hx
    have m := h.moves _ hq c x xg xq (.inr mq) R tr ne nx
    obtain ⟨z,_,mz⟩ := m.2.2.1 (.inl mq)
    exact ⟨m.1,by simp [mz]⟩
  have onD (R) (hr : R ∈ D) : E R := by
    by_cases u : R = Q
    · rwa [u]
    exact (reply R hr u).1
  have total : (∑ R ∈ D, wt E M R) = 6 := by
    rw [← sum_erase_add _ _ qd]
    have t : (∑ R ∈ D.erase Q, wt E M R) = ∑ _R ∈ D.erase Q, (1:ℕ) := by
      refine sum_congr rfl fun R hr => ?_
      have r := reply _ (mem_erase.mp hr).2 (mem_erase.mp hr).1
      simp [wt,r.1,r.2]
    rw [t, sum_const, card_erase_of_mem qd, show D.card = 5 by
      unfold D
      rw [card_erase_of_mem (memPairs.mpr hl), card_powersetCard, h.size]
      decide]
    simp [wt,eq,mq]
  have pay : paid G E C M = 2 := by
    rw [payOne h hq c (.inl mq)]
    simp [wt,eq,mq]
  have low : (∑ R ∈ D, wt E M R) ≤ mass G E M :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  refine ⟨by omega,fun tight _ => ⟨fun a => (ho a).elim,fun _ => Or.inl ⟨L,hl,?_⟩⟩⟩
  intro R hr
  have support := exactSupport (M := M) D sub onD (by omega) R hr
  refine ⟨support.trans (by simp [D,memPairs.mpr hr]),?_,?_⟩
  · intro hrl
    have incl : R ⊆ Q := by
      intro x hx
      by_contra n
      exact disjoint_left.mp hrl hx (mem_sdiff.mpr ⟨hr.1 hx,n⟩)
    have e := eq_of_subset_of_card_le incl (by rw [hq.2,hr.2])
    rw [e]
    exact ⟨c,mq⟩
  · intro er mr
    by_cases u : R = Q
    · rwa [u]
    exact ((reply _ (support.mp er) u).2 mr).elim

end SubFace
open Finset SubFace
open scoped Classical

theorem subsidy_plateau_local_capacity {V : Type} [DecidableEq V] {G : Finset V} {E C : Finset V → Prop}
    {M : Finset V → Option V} {odd : Prop} (h : Rules G E C M odd) : Works G E C M odd := by
  by_cases hc : ∃ Q, Two G Q ∧ C Q
  · obtain ⟨Q,hq,c⟩ := hc
    by_cases ho : odd
    · exact oddRule h ho hq c
    by_cases hm : ∀ R, Two G R → C R → M R ≠ none
    · exact evenMarked h ho hm
    push Not at hm
    obtain ⟨R,hr,cr,mr⟩ := hm
    exact tieRule h hr cr mr
  exact noPaid h hc
end
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
namespace SubsidyLink

variable {V : Type*} [DecidableEq V]
variable (S : Finset V)
variable (E C : Finset V → Finset V → Prop)
variable (M : Finset V → Finset V → Option V)

def Pair (P : Finset V) : Prop := P ⊆ S ∧ P.card = 2

def Active (P : Finset V) : Prop :=
  Pair S P ∧ ∃ Q, Pair S Q ∧ Disjoint P Q ∧ E P Q

structure Laws : Prop where
  edge : ∀ P Q, E P Q → E Q P
  mark : ∀ P Q, M P Q = M Q P
  single : ∀ P Q, Pair S P → Pair S Q → Disjoint P Q → E P Q → C P Q → ¬ C Q P

abbrev Focus (P : Finset V) (x : V) : Prop :=
  x ∈ S ∧ x ∉ P ∧
    (∃ Q, Pair S Q ∧ Disjoint P Q ∧ E P Q ∧ C P Q ∧
      ∀ R, Pair S R → Disjoint P R → E P R → C P R → R = Q) ∧
    ∀ Q, Pair S Q → Disjoint P Q →
      (E P Q ↔ x ∉ Q) ∧
      (E P Q → (C P Q ↔ M P Q = some x) ∧
        ∃ z ∈ S, z ∉ P ∧ z ∉ Q ∧ M P Q = some z)

def OddAt (P : Finset V) : Prop :=
  ∃ x, Focus S E C M P x

def EvenAt (P : Finset V) : Prop :=
  (∃ L, Pair S L ∧ Disjoint P L ∧
    ∀ Q, Pair S Q → Disjoint P Q →
      (E P Q ↔ Q ≠ L) ∧ (Disjoint Q L → C P Q ∧ M P Q = none) ∧
      (E P Q → M P Q = none → C P Q)) ∨
  (∃ y ∈ S, y ∉ P ∧ ∀ Q, Pair S Q → Disjoint P Q →
    E P Q ∧ (y ∈ Q → ¬ C P Q ∧ M P Q = none) ∧ (y ∉ Q → C P Q ∧ M P Q ≠ none))

open Finset

lemma outside (hs : S.card = 6) {P Q : Finset V} (p : Pair S P) (q : Pair S Q)
    (d : Disjoint P Q) : Pair S (S \ (P ∪ Q)) := by
  refine ⟨sdiff_subset, ?_⟩
  rw [card_sdiff_of_subset (union_subset p.1 q.1), card_union_of_disjoint d,
    hs, p.2, q.2]

lemma exhaust (hs : S.card = 6) {P Q : Finset V} (p : Pair S P) (q : Pair S Q)
    (d : Disjoint P Q) {x y : V} (xs : x ∈ S) (ys : y ∈ S)
    (xp : x ∉ P) (xq : x ∉ Q) (yp : y ∉ P) (yq : y ∉ Q) (xy : x ≠ y)
    {z : V} (zs : z ∈ S) (zp : z ∉ P) (zq : z ∉ Q) : z = x ∨ z = y := by
  have he : ({x, y} : Finset V) = S \ (P ∪ Q) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · exact insert_subset (mem_sdiff.mpr ⟨xs, by simp [xp, xq]⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ys, by simp [yp, yq]⟩))
    · rw [(outside S hs p q d).2, card_insert_of_notMem (by simp [xy]), card_singleton]
  have hz : z ∈ ({x,y} : Finset V) := he.symm ▸
    (show z ∈ S \ (P ∪ Q) from mem_sdiff.mpr ⟨zs, by simp [zp,zq]⟩)
  simpa using hz

lemma cross (hs : S.card = 6) (h : Laws S E C M) {P Q : Finset V}
    (p : Pair S P) (q : Pair S Q) (d : Disjoint P Q) (e : E P Q)
    {x y : V} (fx : Focus S E C M P x) (fy : Focus S E C M Q y) :
    (x ≠ y ↔ C P Q ∨ C Q P) := by
  have fp := fx.2.2.2 Q q d
  have fq := fy.2.2.2 P p d.symm
  have ep := fp.2 e
  have eq := fq.2 (h.edge P Q e)
  constructor
  · intro xy
    obtain ⟨z,zs,zp,zq,hz⟩ := ep.2
    rcases exhaust S hs p q d fx.1 fy.1 fx.2.1 (fp.1.mp e)
        (fq.1.mp (h.edge P Q e)) fy.2.1 xy zs zp zq with rfl | rfl
    · exact Or.inl (ep.1.mpr hz)
    · exact Or.inr (eq.1.mpr ((h.mark P Q).symm.trans hz))
  · rintro hc rfl
    have hh := h.single P Q p q d e
    rw [ep.1, eq.1, h.mark P Q] at hc hh
    exact hh (hc.elim id id) (hc.elim id id)

theorem oddImpossible (hs : S.card = 6) (h : Laws S E C M)
    (ho : ∀ P, Active S E P → OddAt S E C M P)
    (hne : ∃ P, Active S E P) : False := by
  obtain ⟨P, hp⟩ := hne
  have p := hp.1
  obtain ⟨x,fx⟩ := ho P hp
  obtain ⟨Q,q,pq,e,c,uniq⟩ := fx.2.2.1
  obtain ⟨y,fy⟩ := ho Q ⟨q,P,p,pq.symm,h.edge P Q e⟩
  have xp := fx.2.1
  have xq := (fx.2.2.2 Q q pq).1.mp e
  have yp := (fy.2.2.2 P p pq.symm).1.mp (h.edge P Q e)
  have yq := fy.2.1
  have xy := (cross S E C M hs h p q pq e fx fy).mpr (Or.inl c)
  have cover {w : V} (ws : w ∈ S) (wp : w ∉ P) (wq : w ∉ Q) :
      w = x ∨ w = y :=
    exhaust S hs p q pq fx.1 fy.1 xp xq yp yq xy ws wp wq
  -- Follow the unique charge of Q. Its recipient R contains x and focuses in P.
  obtain ⟨R,r,qr,e',c',_⟩ := fy.2.2.1
  obtain ⟨z,fz⟩ := ho R ⟨r,Q,q,qr.symm,h.edge Q R e'⟩
  have yr := (fy.2.2.2 R r qr).1.mp e'
  have zq := (fz.2.2.2 Q q qr.symm).1.mp (h.edge Q R e')
  have yz := (cross S E C M hs h q r qr e' fy fz).mpr (Or.inl c')
  have xr : x ∈ R := by
    by_contra nr
    have rp : R = P := by
      refine eq_of_subset_of_card_le ?_ (by rw [p.2,r.2])
      intro u hu
      by_contra np
      rcases cover (r.1 hu) np (disjoint_left.mp qr.symm hu) with rfl | rfl
      · exact nr hu
      · exact yr hu
    subst R
    exact h.single P Q p q pq e c c'
  have zp : z ∈ P := by
    by_contra np
    rcases cover fz.1 np zq with zx | zy
    · exact fz.2.1 (zx.symm ▸ xr)
    · exact yz zy.symm
  -- Each choice of one point of Q gives a neighbor B of both P and R.
  obtain ⟨D,_,_,_,_,uniqueR⟩ := fz.2.2.1
  have forced (a : V) (ha : a ∈ Q) : ({a,y} : Finset V) = D := by
    have ay : a ≠ y := fun eay => yq (eay ▸ ha)
    let B : Finset V := {a,y}
    have b : Pair S B :=
      ⟨insert_subset (q.1 ha) (singleton_subset_iff.mpr fy.1),
        card_eq_two.mpr ⟨a,y,ay,rfl⟩⟩
    have pb : Disjoint P B := by
      refine disjoint_left.mpr ?_
      intro u hu hb
      rcases mem_insert.mp hb with rfl | hu'
      · exact disjoint_left.mp pq hu ha
      · exact yp ((mem_singleton.mp hu') ▸ hu)
    have rb : Disjoint R B := by
      refine disjoint_left.mpr ?_
      intro u hu hb
      rcases mem_insert.mp hb with rfl | hu'
      · exact disjoint_left.mp qr ha hu
      · exact yr ((mem_singleton.mp hu') ▸ hu)
    have xb : x ∉ B := by
      simp [B, xy, show x ≠ a from fun ex => xq (ex.symm ▸ ha)]
    have epb := (fx.2.2.2 B b pb).1.mpr xb
    have erb := (fz.2.2.2 B b rb).1.mpr (disjoint_left.mp pb zp)
    obtain ⟨w,fw⟩ := ho B ⟨b,P,p,pb.symm,h.edge P B epb⟩
    have wp := (fw.2.2.2 P p pb.symm).1.mp (h.edge P B epb)
    have wr := (fw.2.2.2 R r rb.symm).1.mp (h.edge R B erb)
    have cbp : C B P := by
      apply ((cross S E C M hs h p b pb epb fx fw).mp
        (fun ex => wr (ex ▸ xr))).resolve_left
      intro cpb
      have bq := uniq B b pb epb cpb
      exact yq (bq ▸ (show y ∈ B by simp [B]))
    have crb : C R B := by
      apply ((cross S E C M hs h r b rb erb fz fw).mp
        (fun ez => wp (ez ▸ zp))).resolve_right
      intro cbr
      obtain ⟨F,_,_,_,_,uf⟩ := fw.2.2.1
      have pr := (uf P p pb.symm (h.edge P B epb) cbp).trans
        (uf R r rb.symm (h.edge R B erb) cbr).symm
      exact xp (pr.symm ▸ xr)
    exact uniqueR B b rb erb crb
  obtain ⟨a,b,ab,hq⟩ := card_eq_two.mp q.2
  have ha : a ∈ Q := by simp [hq]
  have hb : b ∈ Q := by simp [hq]
  have k := (forced a ha).trans (forced b hb).symm
  have notay : a ≠ y := fun h' => yq (h' ▸ ha)
  have : a ∈ ({b,y} : Finset V) := k ▸ (show a ∈ ({a,y} : Finset V) by simp)
  simp [ab,notay] at this

theorem evenImpossible (hs : S.card = 6) (h : Laws S E C M)
    (ho : ∀ P, Active S E P → EvenAt S E C M P)
    (hne : ∃ P, Active S E P) : False := by
  have allII (P : Finset V) (hp : Active S E P) :
      ∃ y ∈ S, y ∉ P ∧ ∀ Q, Pair S Q → Disjoint P Q →
        E P Q ∧ (y ∈ Q → ¬ C P Q ∧ M P Q = none) ∧
        (y ∉ Q → C P Q ∧ M P Q ≠ none) := by
    apply (ho P hp).resolve_left
    rintro ⟨L,l,pl,hl⟩
    have p := hp.1
    let Q := S \ (P ∪ L)
    have q : Pair S Q := outside S hs p l pl
    have pq : Disjoint P Q := disjoint_of_subset_left subset_union_left disjoint_sdiff
    have lq : Disjoint L Q := disjoint_of_subset_left subset_union_right disjoint_sdiff
    have ne : Q ≠ L := by
      intro eq
      have empty : Q = ∅ := (disjoint_self_iff_empty Q).mp (eq.symm ▸ lq)
      have := q.2
      rw [empty, card_empty] at this
      contradiction
    have e := (hl Q q pq).1.mpr ne
    obtain ⟨c,m⟩ := (hl Q q pq).2.1 lq.symm
    have mq := (h.mark Q P).trans m
    -- The unmarked charge at P forces Q to be type II with its focus in P.
    rcases ho Q ⟨q,P,p,pq.symm,h.edge P Q e⟩ with ⟨K,_,_,hk⟩ | ⟨y,_,_,hy⟩
    · exact h.single P Q p q pq e c ((hk P p pq.symm).2.2 (h.edge P Q e) mq)
    have yp : y ∈ P := by
      by_contra np
      exact ((hy P p pq.symm).2.2 np).2 mq
    obtain ⟨e',_,ch⟩ := hy L l lq.symm
    have ml := (ch (disjoint_left.mp pl yp)).2
    have absent : ¬ E L P := fun elp =>
      (hl L l pl).1.mp (h.edge L P elp) rfl
    -- L must omit P, so its edge to Q is unmarked. Q instead marks it.
    rcases ho L ⟨l,Q,q,lq,h.edge Q L e'⟩ with ⟨K,_,_,hk⟩ | ⟨_,_,_,hk⟩
    · have pk : P = K := by
        by_contra npk
        exact absent ((hk P p pl.symm).1.mpr npk)
      subst K
      exact ml ((h.mark Q L).trans ((hk Q q lq).2.1 pq.symm).2)
    · exact absent (hk P p pl.symm).1
  obtain ⟨P,hp⟩ := hne
  obtain ⟨y,ys,yp,hy⟩ := allII P hp
  have p := hp.1
  have size : 2 ≤ (S \ insert y P).card := by
    rw [card_sdiff_of_subset (insert_subset ys p.1), card_insert_of_notMem yp, p.2, hs]
    decide
  obtain ⟨Q,sq,cq⟩ := exists_subset_card_eq size
  have q : Pair S Q := ⟨fun _ t => (mem_sdiff.mp (sq t)).1,cq⟩
  have pq : Disjoint P Q := disjoint_left.mpr fun _ t u =>
    (mem_sdiff.mp (sq u)).2 (mem_insert_of_mem t)
  have yq : y ∉ Q := fun u => (mem_sdiff.mp (sq u)).2 (mem_insert_self _ _)
  have e := (hy Q q pq).1
  obtain ⟨c,m⟩ := (hy Q q pq).2.2 yq
  obtain ⟨z,_,_,hz⟩ := allII Q ⟨q,P,p,pq.symm,h.edge P Q e⟩
  by_cases zp : z ∈ P
  · exact m ((h.mark P Q).trans ((hz P p pq.symm).2.1 zp).2)
  · exact h.single P Q p q pq e c ((hz P p pq.symm).2.2 zp).1

end SubsidyLink

open Finset



namespace SubPack
open Finset SubsidyLink

variable {V : Type} [DecidableEq V]

lemma linkTwo {S P Q : Finset V} :
    SubFace.Two (S \ P) Q ↔ Pair S Q ∧ Disjoint P Q := by
  constructor
  · rintro ⟨sq,cq⟩
    obtain ⟨sq',d⟩ := subset_sdiff.mp sq
    exact ⟨⟨sq',cq⟩,d.symm⟩
  · rintro ⟨⟨sq,cq⟩,d⟩
    exact ⟨subset_sdiff.mpr ⟨sq,d.symm⟩,cq⟩

lemma linkOdd {S P : Finset V} {E C : Finset V → Finset V → Prop}
    {M : Finset V → Finset V → Option V}
    (h : SubFace.OddOK (S \ P) (E P) (C P) (M P)) : OddAt S E C M P := by
  obtain ⟨x,hx,⟨Q,hq,e,c,u⟩,a⟩ := h
  obtain ⟨sq,dq⟩ := linkTwo.mp hq
  refine ⟨x,(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,
    ⟨Q,sq,dq,e,c,fun R sr dr => u R (linkTwo.mpr ⟨sr,dr⟩)⟩,?_⟩
  intro R sr dr
  have z := a R (linkTwo.mpr ⟨sr,dr⟩)
  refine ⟨z.1,fun er => ⟨(z.2 er).1,?_⟩⟩
  obtain ⟨w,hw,nw,mw⟩ := (z.2 er).2
  exact ⟨w,(mem_sdiff.mp hw).1,(mem_sdiff.mp hw).2,nw,mw⟩

lemma linkEven {S P : Finset V} {E C : Finset V → Finset V → Prop}
    {M : Finset V → Finset V → Option V}
    (h : SubFace.EvenOK (S \ P) (E P) (C P) (M P)) : EvenAt S E C M P := by
  rcases h with ⟨L,hl,a⟩ | ⟨y,hy,a⟩
  · obtain ⟨sl,dl⟩ := linkTwo.mp hl
    exact Or.inl ⟨L,sl,dl,fun Q sq dq => a Q (linkTwo.mpr ⟨sq,dq⟩)⟩
  · exact Or.inr ⟨y,(mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2,
      fun Q sq dq => a Q (linkTwo.mpr ⟨sq,dq⟩)⟩

variable [Fintype V]

theorem impossible (hv : Fintype.card V = 8)
    (E : Finset (Finset V) → Prop)
    (f : Finset (Finset V) → Finset (Finset V))
    (M : Finset (Finset V) → Option V) (odd : Prop)
    (loc : ∀ U, Pack U → U.card = 2 →
      (∃ Q, SubFace.Two (holes U) Q ∧ E (insert Q U)) →
      (odd → SubFace.OddOK (holes U) (fun Q => E (insert Q U))
        (fun Q => f (insert Q U) = U) (fun Q => M (insert Q U))) ∧
      (¬odd → SubFace.EvenOK (holes U) (fun Q => E (insert Q U))
        (fun Q => f (insert Q U) = U) (fun Q => M (insert Q U))))
    (ex : ∃ T, Pack T ∧ T.card = 3 ∧ E T) : False := by
  obtain ⟨T,hT,ct,et⟩ := ex
  obtain ⟨Q,q⟩ := card_pos.mp (show 0 < T.card by omega)
  let U := T.erase Q
  have iu : insert Q U = T := insert_erase q
  have cu : U.card = 2 := by rw [show U = T.erase Q from rfl, card_erase_of_mem q, ct]
  obtain ⟨hu,sq⟩ := erase_pack hT q
  obtain ⟨P,p⟩ := card_pos.mp (show 0 < U.card by omega)
  let W := U.erase P
  have iw : insert P W = U := insert_erase p
  have cw : W.card = 1 := by rw [show W = U.erase P from rfl, card_erase_of_mem p, cu]
  obtain ⟨hw,sp⟩ := erase_pack hu p
  let S := holes W
  have size : S.card = 6 := by
    have count : S.card + 2 * W.card = Fintype.card V := holes_card hw
    omega
  -- Keep W fixed and use the six remaining points as the ground set.
  let e := fun A B : Finset V => E (insert B (insert A W))
  let c := fun A B : Finset V => f (insert B (insert A W)) = insert A W
  let m := fun A B : Finset V => M (insert B (insert A W))
  have law : Laws S e c m := by
    constructor
    · intro A B h
      change E (insert A (insert B W))
      rw [insert_comm A B]
      exact h
    · intro A B
      change M (insert B (insert A W)) = M (insert A (insert B W))
      rw [insert_comm B A]
    · intro A B a b d _ h1 h2
      have na := (insert_pack hw a.2 a.1).2
      have nb := (insert_pack hw b.2 b.1).2
      change f (insert B (insert A W)) = insert A W at h1
      change f (insert A (insert B W)) = insert B W at h2
      rw [insert_comm A B] at h2
      have ab := face_ext na nb (h1.symm.trans h2)
      obtain ⟨v,va⟩ := card_pos.mp (show 0 < A.card by rw [a.2]; decide)
      exact disjoint_left.mp d va (ab ▸ va)
  have nonempty : ∃ A, Active S e A := by
    have t : SubFace.Two (S \ P) Q := by
      change SubFace.Two (holes W \ P) Q
      rw [← holes_insert, iw]
      exact ⟨sq,hT.1 Q q⟩
    obtain ⟨b,d⟩ := linkTwo.mp t
    refine ⟨P,⟨sp,hu.1 P p⟩,Q,b,d,?_⟩
    change E (insert Q (insert P W))
    rwa [iw,iu]
  have localLaw (A : Finset V) (ha : Active S e A) :
      (odd → SubFace.OddOK (S \ A) (e A) (c A) (m A)) ∧
      (¬odd → SubFace.EvenOK (S \ A) (e A) (c A) (m A)) := by
    obtain ⟨a,B,b,d,heb⟩ := ha
    obtain ⟨hk,nk⟩ := insert_pack (T := W) hw a.2 a.1
    have ck : (insert A W).card = 2 := by rw [card_insert_of_notMem nk,cw]
    have t : SubFace.Two (holes (insert A W)) B := by
      rw [holes_insert]
      exact linkTwo.mpr ⟨b,d⟩
    have r := loc (insert A W) hk ck ⟨B,t,heb⟩
    rw [holes_insert] at r
    exact r
  by_cases hh : odd
  · exact oddImpossible S e c m size law (fun A ha => linkOdd ((localLaw A ha).1 hh)) nonempty
  · exact evenImpossible S e c m size law (fun A ha => linkEven ((localLaw A ha).2 hh)) nonempty

end SubPack

namespace SubPack
open Finset
open scoped Classical

lemma sumOverInsertions {V : Type} [DecidableEq V] [Fintype V]
    {U : Finset (Finset V)} (hu : Pack U)
    (w : Finset (Finset V) → ℕ) (hw : ∀ T, ¬ Pack T → w T = 0) :
    (∑ Q ∈ (holes U).powersetCard 2, w (insert Q U)) = ∑ T with U ∈ faces T, w T := by
  let D := univ.filter fun T : Finset (Finset V) => U ∈ faces T
  have inserts (Q : Finset V) (q : Q ∈ (holes U).powersetCard 2) :
      Pack (insert Q U) ∧ Q ∉ U := by
    obtain ⟨sq,cq⟩ := mem_powersetCard.mp q
    exact insert_pack hu cq sq
  calc
    _ = ∑ T ∈ D.filter Pack, w T := by
      refine sum_bij (fun Q _ => insert Q U) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro Q q
        obtain ⟨hp,nq⟩ := inserts Q q
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          face_iff.mpr ⟨Q,mem_insert_self _ _,erase_insert nq⟩⟩,hp⟩
      · intro Q q R r e
        exact face_ext (inserts Q q).2 (inserts R r).2 e
      · intro T t
        obtain ⟨td,pt⟩ := mem_filter.mp t
        obtain ⟨Q,q,eq⟩ := face_iff.mp (mem_filter.mp td).2
        refine ⟨Q,?_,?_⟩
        · rw [← eq]
          exact mem_powersetCard.mpr ⟨(erase_pack pt q).2,pt.1 Q q⟩
        · rw [← eq,insert_erase q]
    _ = ∑ T ∈ D, w T := by
      refine sum_subset (filter_subset _ _) ?_
      exact fun T t nt => hw T (fun p => nt (mem_filter.mpr ⟨t,p⟩))

end SubPack
open Finset SubPack
open scoped Classical

theorem subsidy_plateau_charge_impossible {V : Type} [DecidableEq V] [Fintype V]
    (hv : Fintype.card V = 8)
    (E : Finset (Finset V) → Prop)
    (f : Finset (Finset V) → Finset (Finset V))
    (M : Finset (Finset V) → Option V) (odd : Prop)
    (ex : ∃ T, E T)
    (good : ∀ T, E T → Pack T ∧ T.card = 3 ∧ f T ∈ faces T)
    (loc : ∀ U, Pack U → U.card = 2 →
      SubFace.Works (holes U) (fun Q => E (insert Q U))
        (fun Q => f (insert Q U) = U) (fun Q => M (insert Q U)) odd) : False := by
  let w : Finset (Finset V) → ℕ :=
    fun T => if E T then if M T = none then 2 else 1 else 0
  have active (T : Finset (Finset V)) (ht : 0 < w T) : E T := by
    by_contra ne
    simp [w,ne] at ht
  have zero (T : Finset (Finset V)) (ht : ¬ Pack T) : w T = 0 := by
    have nt : ¬ E T := fun e => ht (good T e).1
    simp [w,nt]
  have inc (U : Finset (Finset V)) (hu : Pack U) :
      SubFace.mass (holes U) (fun Q => E (insert Q U)) (fun Q => M (insert Q U)) =
        ∑ T with U ∈ faces T, w T := by
    rw [← sumOverInsertions hu w zero]
    unfold SubFace.mass
    refine sum_congr rfl ?_
    intro Q _
    simp only [SubFace.wt,w]
  have bills (U : Finset (Finset V)) (hu : Pack U) :
      SubFace.paid (holes U) (fun Q => E (insert Q U))
        (fun Q => f (insert Q U) = U) (fun Q => M (insert Q U)) =
        ∑ T with f T = U, w T := by
    let g := fun T => if f T = U then w T else 0
    have gz : ∀ T, ¬ Pack T → g T = 0 := by
      intro T nt
      simp [g,zero T nt]
    calc
      _ = ∑ Q ∈ (holes U).powersetCard 2, g (insert Q U) := by
        unfold SubFace.paid
        refine sum_congr rfl ?_
        intro Q _
        by_cases eq : f (insert Q U) = U <;> simp [g,eq,SubFace.wt,w]
      _ = ∑ T with U ∈ faces T, g T := sumOverInsertions hu g gz
      _ = ∑ T with f T = U, w T := by
        simp only [sum_filter]
        refine sum_congr rfl ?_
        intro T _
        by_cases eq : f T = U
        · by_cases et : E T
          · have iu : U ∈ faces T := eq ▸ (good T et).2.2
            simp [g,eq,iu]
          · simp [g,w,et]
        · simp [g,eq]
  have bound (U : Finset (Finset V)) :
      (∑ T with U ∈ faces T, w T) ≥ 3 * (∑ T with f T = U, w T) := by
    by_cases pack : Pack U ∧ U.card = 2
    · rw [← inc U pack.1,← bills U pack.1]
      exact (loc U pack.1 pack.2).1
    have z : (∑ T with f T = U, w T) = 0 := by
      refine sum_eq_zero ?_
      intro T t
      by_contra n
      obtain ⟨pt,ct,ft⟩ := good T (active T (Nat.pos_of_ne_zero n))
      have e : f T = U := (mem_filter.mp t).2
      obtain ⟨B,b,eq⟩ := face_iff.mp (show U ∈ faces T from e ▸ ft)
      apply pack
      rw [← eq]
      exact ⟨(erase_pack pt b).1,by rw [card_erase_of_mem b,ct]⟩
    rw [z,mul_zero]
    exact Nat.zero_le _
  have eq := subsidy_plateau_incidence_equality w faces f
    (fun T t => faces_card.trans (good T (active T t)).2.1)
    (fun T t => (good T (active T t)).2.2) bound
  apply impossible hv E f M odd
  · intro U hu cu existsQ
    refine (loc U hu cu).2 ?_ existsQ
    rw [inc U hu,bills U hu,eq U]
  · obtain ⟨T,et⟩ := ex
    exact ⟨T,(good T et).1,(good T et).2.1,et⟩
