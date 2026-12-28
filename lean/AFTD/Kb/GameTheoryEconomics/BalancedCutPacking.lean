import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.BalancedBinaryStrictHall
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_cut_packing

Topic: fair_division   Node: 3aaa7c95406b

Provenance: helper lemma. IN-3145, OP-3985. Balanced Fair Division, arXiv:2612.29275, §7. For balanced_ef_one_one_arbitrary_valuations_exists. Extends the one-free-slot exchange of balanced_binary_strict_hall to multiple thresholds per observer.

There are n positive slots, m items and r arbitrary binary predicates. Join a predicate to a slot if some deletion of at most one item there makes the predicate true. Suppose each complete balanced partition admits a family of tests whose size minus its neighborhood size exceeds r minus n. Some balanced partition minimizes the maximum of this difference over all families and admits one fixed deletion outcome per slot such that each nonempty family of tests, each true at some chosen outcome, has more neighbors than tests.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open Finset E3130
open BDel (balanced near self_near boundary rearrange start)
namespace CutPack
variable {n m r : ℕ}
variable (d : Fin r → Finset (Fin n)) (D : Finset (Fin r))
def Peak : Prop := ∀ S, gap d S ≤ gap d D

lemma free_slot (pk : Peak d D) (g : (r : ℤ) - n < gap d D) :
    ∃ f, ∀ S, gap d S = gap d D → f ∉ nb d S := by
  classical
  let C := univ.filter (fun S => gap d S = gap d D)
  obtain ⟨P,hP,mx⟩ := exists_max_image C card
    ⟨D,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have pe := (mem_filter.mp hP).2
  have less : (nb d P).card < (univ : Finset (Fin n)).card := by
    have := card_le_univ P
    simp only [card_univ,Fintype.card_fin] at *
    unfold gap at pe g
    omega
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card less
  refine ⟨f,fun S hs h => hf ?_⟩
  have u : gap d (P ∪ S) = gap d D := by
    have := supergap d P S
    have v := pk (P ∩ S)
    have w := pk (P ∪ S)
    omega
  have sub : P ∪ S ⊆ P := by
    have e := eq_of_subset_of_card_le (show P ⊆ P ∪ S from subset_union_left)
      (mx (P ∪ S) (mem_filter.mpr ⟨mem_univ _,u⟩))
    exact e.ge
  exact E3130.mono d (subset_union_right.trans sub) h

def Hit (p : Fin r → Finset (Fin m) → Prop) (D : Finset (Fin r))
    (X : Finset (Fin m)) := ∃ i ∈ D, p i X

noncomputable def edges (p : Fin r → Finset (Fin m) → Prop)
    (σ : Fin m → Fin n) (i : Fin r) : Finset (Fin n) := by
  classical
  exact univ.filter fun a => ∃ C, near (bundle_of σ a) C ∧ p i C

variable (p : Fin r → Finset (Fin m) → Prop)

lemma mem_edges {σ : Fin m → Fin n} {i a} :
    a ∈ edges p σ i ↔ ∃ C, near (bundle_of σ a) C ∧ p i C := by
  classical
  simp [edges]

lemma accept {σ : Fin m → Fin n} {D : Finset (Fin r)} {a} :
    a ∈ nb (edges p σ) D ↔ ∃ C, near (bundle_of σ a) C ∧ Hit p D C := by
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
    obtain ⟨C,hC,ci⟩ := (mem_edges p).mp h
    exact ⟨C,hC,i,hi,ci⟩
  rintro ⟨C,hC,i,hi,ci⟩
  exact mem_biUnion.mpr ⟨i,hi,(mem_edges p).mpr ⟨C,hC,ci⟩⟩

abbrev Graph (r n) := Fin r → Finset (Fin n)
def clip (d : Graph r n) (f : Fin n) : Graph r n := fun i => (d i).erase f
lemma clip_nb (d : Graph r n) (f : Fin n) (S : Finset (Fin r)) :
    nb (clip d f) S = (nb d S).erase f := by
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,ij⟩ := mem_biUnion.mp hj
    obtain ⟨ne,h⟩ := mem_erase.mp ij
    exact mem_erase.mpr ⟨ne,mem_biUnion.mpr ⟨i,hi,h⟩⟩
  intro hj
  obtain ⟨ne,h⟩ := mem_erase.mp hj
  obtain ⟨i,hi,ij⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨i,hi,mem_erase.mpr ⟨ne,ij⟩⟩

def Cap (d : Graph r n) (z : ℤ) := ∀ S, gap d S ≤ z
def key (d : Graph r n) (z : ℤ) (i : Fin r) (j : Fin n) :=
  ∀ T, gap d T = z → j ∈ nb d T → i ∈ T

variable {d e : Graph r n} {z : ℤ} {P S T : Finset (Fin r)} {a f : Fin n}

lemma unionEq (bound : Cap d z) (hp : gap d P = z) (ht : gap d T = z) :
    gap d (P ∪ T) = z ∧ gap d (P ∩ T) = z := by
  have := supergap d P T
  have := bound (P ∪ T)
  have := bound (P ∩ T)
  omega

lemma interNb (bound : Cap d z) (hp : gap d P = z) (ht : gap d T = z) :
    nb d P ∩ nb d T = nb d (P ∩ T) := by
  obtain ⟨g,h⟩ := unionEq bound hp ht
  have u := card_union_add_card_inter P T
  have t := card_union_add_card_inter (nb d P) (nb d T)
  unfold gap at hp ht g h
  rw [nb_union] at g
  exact (eq_of_subset_of_card_le
    (subset_inter (E3130.mono d inter_subset_left) (E3130.mono d inter_subset_right))
    (by omega)).symm

lemma orig (bound : Cap (clip d f) z) : Cap d z := by
  intro S
  have h := bound S
  unfold gap at *
  rw [clip_nb] at h
  have := card_le_card (erase_subset f (nb d S))
  omega

lemma avoids (bound : Cap (clip d f) z) (hp : gap d P = z) :
    f ∉ nb d P := by
  intro bad
  have h := bound P
  have := card_pos.mpr (show (nb d P).Nonempty from ⟨_,bad⟩)
  unfold gap at *
  rw [clip_nb,card_erase_of_mem bad] at h
  omega

lemma same (bound : Cap (clip d f) z) (hp : gap d P = z) (sub : S ⊆ P) :
    gap (clip d f) S = gap d S := by
  unfold gap
  rw [clip_nb,erase_eq_of_notMem (fun h => avoids bound hp (E3130.mono d sub h))]

def Block (d : Graph r n) (f : Fin n) (z : ℤ) (P : Finset (Fin r)) :=
  gap d P = z ∧ ∀ i ∈ P, ∀ j ∈ d i, key (clip d f) z i j

lemma retain (bound : Cap d z) (old : a ∈ nb d P) (new : a ∈ nb e P)
    (off : ∀ i j, j ≠ a → (j ∈ e i ↔ j ∈ d i))
    (touch : ∀ T, gap d T = z → a ∈ nb d T → P ⊆ T) :
    Cap e z ∧ ∀ T, P ⊆ T → gap d T = z → gap e T = z ∧ nb e T = nb d T := by
  have eq (T) (pt : P ⊆ T) : nb e T = nb d T := by
    ext j
    by_cases ja : j = a
    · subst j
      exact iff_of_true (E3130.mono e pt new) (E3130.mono d pt old)
    simp only [nb, mem_biUnion, off _ _ ja]
  refine ⟨?_,fun T pt ht => ⟨by unfold gap; rw [eq T pt]; exact ht,eq T pt⟩⟩
  intro T
  have sub : (nb d T).erase a ⊆ nb e T := by
    intro j hj
    obtain ⟨ne,h⟩ := mem_erase.mp hj
    obtain ⟨i,hi,hij⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i,hi,(off _ _ ne).mpr hij⟩
  have h := bound T
  by_cases ha : a ∈ nb d T
  · by_cases ht : gap d T = z
    · unfold gap
      rw [eq T (touch T ht ha)]
      exact h
    have b := card_le_card sub
    rw [card_erase_of_mem ha] at b
    unfold gap at h ht ⊢
    omega
  rw [erase_eq_of_notMem ha] at sub
  have := card_le_card sub
  unfold gap at h ⊢
  omega

lemma key_back (bound : Cap (clip d f) z) (blk : Block d f z P)
    (keep : ∀ T, P ⊆ T → gap (clip d f) T = z →
        gap (clip e f) T = z ∧ nb (clip e f) T = nb (clip d f) T)
    {i : Fin r} {j : Fin n} (hit : j ∈ d i) (use : key (clip e f) z i j) :
    key (clip d f) z i j := by
  by_cases ip : i ∈ P
  · exact blk.2 i ip j hit
  have pk := (same bound blk.1 (Subset.refl _)).trans blk.1
  intro T ht jt
  obtain ⟨eq,nbEq⟩ := keep (P ∪ T) subset_union_left (unionEq bound pk ht).1
  have mem : j ∈ nb (clip e f) (P ∪ T) := by rw [nbEq]; exact E3130.mono _ subset_union_right jt
  exact (mem_union.mp (use _ eq mem)).resolve_left ip

variable (p : Fin r → Finset (Fin m) → Prop)
def Eligible (σ : Fin m → Fin n) (f : Fin n) (z : ℤ) (j : Fin n) (C : Finset (Fin m)) :=
  ∃ i, p i C ∧ key (clip (edges p σ) f) z i j

noncomputable def cost (σ : Fin m → Fin n) (f : Fin n) (z : ℤ) : Finset (Fin n) := by
  classical
  exact univ.filter fun j => j ≠ f ∧ ∀ C, near (bundle_of σ j) C → Eligible p σ f z j C

lemma cost_iff {σ : Fin m → Fin n} {j : Fin n} :
    j ∈ cost p σ f z ↔ j ≠ f ∧ ∀ C, near (bundle_of σ j) C → Eligible p σ f z j C := by
  classical
  simp [cost]

structure BestAt (σ : Fin m → Fin n) (f : Fin n) (z : ℤ) : Prop where
  bal : balanced σ
  cap : Cap (clip (edges p σ) f) z
  least : ∀ τ, balanced τ → Cap (clip (edges p τ) f) z →
    (cost p σ f z).card ≤ (cost p τ f z).card

lemma prepare (hn : 0 < n)
    (scarce : ∀ σ : Fin m → Fin n, balanced σ → ∃ T, (r : ℤ) - n < gap (edges p σ) T) :
    ∃ (σ : Fin m → Fin n) (f : Fin n) (z : ℤ), BestAt p σ f z ∧ (∃ D, gap (edges p σ) D = z) ∧
      ∀ τ : Fin m → Fin n, balanced τ → ∃ T, z ≤ gap (edges p τ) T := by
  classical
  obtain ⟨π,hπ⟩ := start hn m
  have pk (τ : Fin m → Fin n) : ∃ T, Peak (edges p τ) T := by
    obtain ⟨T,h⟩ := has_peak (edges p τ) univ
    exact ⟨T,fun S => h.2 S (subset_univ _)⟩
  choose d hd using pk
  obtain ⟨σ,hσ,lower⟩ := exists_min_image (univ.filter balanced) (fun τ => gap (edges p τ) (d τ))
    ⟨π,mem_filter.mpr ⟨mem_univ _,hπ⟩⟩
  have bal := (mem_filter.mp hσ).2
  let D := d σ
  have bpk : Peak (edges p σ) D := hd σ
  let z := gap (edges p σ) D
  obtain ⟨U,hU⟩ := scarce σ bal
  have pos : (r : ℤ) - n < z := lt_of_lt_of_le hU (bpk U)
  obtain ⟨f,hf⟩ := free_slot _ _ bpk pos
  have init : Cap (clip (edges p σ) f) z := by
    intro S
    have h := bpk S
    change gap _ S ≤ gap _ D
    by_cases u : f ∈ nb (edges p σ) S
    · have g : gap (edges p σ) S ≠ gap (edges p σ) D := fun e => hf S e u
      unfold gap at h g ⊢
      rw [clip_nb,card_erase_of_mem u]
      omega
    unfold gap
    rw [clip_nb,erase_eq_of_notMem u]
    exact h
  let W := univ.filter fun τ => balanced τ ∧ Cap (clip (edges p τ) f) z
  obtain ⟨τ,ht,mn⟩ := exists_min_image W (fun π => (cost p π f z).card)
    ⟨σ,mem_filter.mpr ⟨mem_univ _,bal,init⟩⟩
  obtain ⟨bt,ct⟩ := (mem_filter.mp ht).2
  have ext (π : Fin m → Fin n) (bp : balanced π) : ∃ T, z ≤ gap (edges p π) T := by
    exact ⟨d π,lower π (mem_filter.mpr ⟨mem_univ _,bp⟩)⟩
  obtain ⟨T,gt⟩ := ext τ bt
  exact ⟨τ,f,z,⟨bt,ct,fun π bp cp => mn π (mem_filter.mpr ⟨mem_univ _,bp,cp⟩)⟩,
    ⟨T,le_antisymm (orig ct T) gt⟩,ext⟩

variable {σ : Fin m → Fin n}
lemma reduce (best : BestAt p σ f z) (blk : Block (edges p σ) f z P)
    (ha : a ∈ nb (edges p σ) P)
    (touch : ∀ T, gap (clip (edges p σ) f) T = z → a ∈ nb (clip (edges p σ) f) T → P ⊆ T) :
    a ∉ cost p σ f z := by
  classical
  intro bad
  obtain ⟨af,forced⟩ := (cost_iff p).mp bad
  have hp := (same best.cap blk.1 (Subset.refl _)).trans blk.1
  have old : a ∈ nb (clip (edges p σ) f) P := by rw [clip_nb]; exact mem_erase.mpr ⟨af,ha⟩
  have high (C) (hc : near (bundle_of σ a) C) : Hit p P C := by
    obtain ⟨i,hi,ok⟩ := forced _ hc
    exact ⟨i,ok P hp old,hi⟩
  obtain ⟨X,hx,sz,yes,no⟩ := boundary (bundle_of σ a) (bundle_of σ f) (Hit p P)
    (best.bal a f) (best.bal f a) high
    (fun C hC hc => avoids best.cap blk.1 ((accept p).mpr ⟨C,hC,hc⟩))
  obtain ⟨τ,tx,off,size⟩ := rearrange σ af X hx sz
  have bal : balanced τ := by
    intro i j
    rw [size i,size j]
    exact best.bal i j
  have new : a ∈ nb (clip (edges p τ) f) P := by
    rw [clip_nb]
    refine mem_erase.mpr ⟨af,?_⟩
    rw [accept,tx]
    exact yes
  have fix (i j) (ja : j ≠ a) :
      j ∈ clip (edges p τ) f i ↔ j ∈ clip (edges p σ) f i := by
    by_cases jf : j = f
    · simp [clip,jf]
    simp only [clip,mem_erase,mem_edges,off j ja jf]
  obtain ⟨cap,keep⟩ := retain best.cap old new fix touch
  obtain ⟨eq,nbEq⟩ := keep P (Subset.refl _) hp
  have lost : a ∉ cost p τ f z := by
    obtain ⟨C,hc,neg⟩ := no
    intro h
    obtain ⟨i,pos,ok⟩ := ((cost_iff p).mp h).2 C (tx.symm ▸ hc)
    exact neg ⟨i,ok P eq new,pos⟩
  apply not_lt_of_ge (best.least τ bal cap)
  apply card_lt_card
  refine ⟨?_,fun sub => lost (sub bad)⟩
  intro j hj
  have ja : j ≠ a := fun e => lost (e ▸ hj)
  obtain ⟨jf,hotNew⟩ := (cost_iff p).mp hj
  apply (cost_iff p).mpr
  refine ⟨jf,fun C hc => ?_⟩
  rw [off j ja jf] at hotNew
  obtain ⟨i,pos,ok⟩ := hotNew C hc
  exact ⟨i,pos,key_back best.cap blk keep ((mem_edges p).mpr ⟨C,hc,pos⟩) ok⟩


lemma smallest (bound : Cap (clip d f) z) (some : ∃ D, gap d D = z) :
    ∃ D, gap d D = z ∧ ∀ T, gap (clip d f) T = z → D ⊆ T := by
  classical
  let W := univ.filter fun D => gap d D = z
  obtain ⟨U,h⟩ := some
  obtain ⟨D,mem,min⟩ := exists_min_image W card ⟨U,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hd := (mem_filter.mp mem).2
  refine ⟨D,hd,fun T ht => ?_⟩
  have pk := (same bound hd (Subset.refl _)).trans hd
  have int := (unionEq bound pk ht).2
  rw [same bound hd inter_subset_left] at int
  have eq := eq_of_subset_of_card_le inter_subset_left (min (D ∩ T)
    (mem_filter.mpr ⟨mem_univ _,int⟩))
  exact (show D ⊆ D ∩ T by rw [eq]).trans inter_subset_right

variable {D : Finset (Fin r)}
lemma component (bound : Cap (clip d f) z) (hd : gap d D = z)
    (min : ∀ T, gap (clip d f) T = z → D ⊆ T)
    (ds : Disjoint D S) (weak : (nb d S).card ≤ S.card)
    (atom : ∀ U ⊆ S, U.Nonempty → (nb d U).card ≤ U.card → U = S) :
    Block d f z (D ∪ S) ∧
    ∀ j ∈ nb d S, ∀ T, gap (clip d f) T = z → j ∈ nb (clip d f) T → D ∪ S ⊆ T := by
  have cap := orig bound
  have sz := cap (D ∪ S)
  have sum := card_union_add_card_inter (nb d D) (nb d S)
  have h : gap d (D ∪ S) = z ∧ Disjoint (nb d D) (nb d S) := by
    rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
    unfold gap at hd sz ⊢
    rw [card_union_of_disjoint ds,nb_union] at sz ⊢
    omega
  have pk := (same bound h.1 (Subset.refl _)).trans h.1
  have touch (j) (hj : j ∈ nb d S) (T) (ht : gap (clip d f) T = z)
      (jt : j ∈ nb (clip d f) T) : D ∪ S ⊆ T := by
    have dt := min T ht
    have eq : (D ∪ S) ∩ T = D ∪ (S ∩ T) := by
      rw [union_inter_distrib_right,inter_eq_left.mpr dt]
    have hI := (unionEq bound pk ht).2
    rw [same bound h.1 inter_subset_left,eq] at hI
    have g : (nb d (S ∩ T)).card ≤ (S ∩ T).card := by
      unfold gap at hI hd
      rw [card_union_of_disjoint (ds.mono_right inter_subset_left),nb_union,
        card_union_of_disjoint (h.2.mono_right (E3130.mono _ inter_subset_left))] at hI
      omega
    have ne : (S ∩ T).Nonempty := by
      have jm : j ∈ nb (clip d f) (D ∪ S) := by
        rw [clip_nb,erase_eq_of_notMem (avoids bound h.1),nb_union]
        exact mem_union_right _ hj
      have ji := mem_inter.mpr ⟨jm,jt⟩
      rw [interNb bound pk ht,clip_nb,eq,nb_union] at ji
      have x := (mem_union.mp (mem_erase.mp ji).2).resolve_left
        (fun d => disjoint_left.mp h.2 d hj)
      obtain ⟨i,hi,_⟩ := mem_biUnion.mp x
      exact ⟨i,hi⟩
    have e := atom _ inter_subset_left ne g
    exact union_subset dt ((show S ⊆ S ∩ T by rw [e]).trans inter_subset_right)
  refine ⟨⟨h.1,?_⟩,touch⟩
  intro i hi j ij T ht jt
  rcases mem_union.mp hi with id | is
  · exact min T ht id
  exact touch j (mem_biUnion.mpr ⟨i,is,ij⟩) T ht jt hi

def active (B : Fin n → Finset (Fin m)) (i : Fin r) := ∃ j, p i (B j)

lemma strict (best : BestAt p σ f z) (some : ∃ D, gap (edges p σ) D = z) :
    ∃ B, (∀ j, near (bundle_of σ j) (B j)) ∧
      ∀ S : Finset (Fin r), S.Nonempty → (∀ i ∈ S, active p B i) →
        S.card < (nb (edges p σ) S).card := by
  classical
  have chooseB (j) : ∃ C, near (bundle_of σ j) C ∧
      (j ≠ f → j ∉ cost p σ f z → ¬Eligible p σ f z j C) := by
    by_cases h : j ≠ f ∧ j ∉ cost p σ f z
    · by_contra! fail
      apply h.2
      exact (cost_iff p).mpr ⟨h.1,fun C hc => (fail C hc).2.2⟩
    exact ⟨_,self_near _,fun jf nc => (h ⟨jf,nc⟩).elim⟩
  choose B bnear free using chooseB
  obtain ⟨D,hd,min⟩ := smallest best.cap some
  have deny (P : Finset (Fin r)) (blk : Block (edges p σ) f z P)
      (i) (ip : i ∈ P) (act : active p B i)
      (touch : ∀ j ∈ edges p σ i, ∀ T, gap (clip (edges p σ) f) T = z →
        j ∈ nb (clip (edges p σ) f) T → P ⊆ T) : False := by
    obtain ⟨j,pos⟩ := act
    have hit := (mem_edges p (σ := σ)).mpr ⟨_,bnear j,pos⟩
    have hj : j ∈ nb (edges p σ) P := mem_biUnion.mpr ⟨i,ip,hit⟩
    have jf : j ≠ f := fun e => avoids best.cap blk.1 (e ▸ hj)
    exact free j jf (reduce p best blk hj (touch j hit)) ⟨i,pos,blk.2 i ip j hit⟩
  have dblk : Block (edges p σ) f z D :=
    ⟨hd,fun i hi _ _ T ht _ => min T ht hi⟩
  refine ⟨B,bnear,?_⟩
  intro W ne act
  by_contra! bad
  let V := W.powerset.filter fun S => S.Nonempty ∧ (nb (edges p σ) S).card ≤ S.card
  obtain ⟨S,hs,mn⟩ := exists_min_image V card
    ⟨W,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,bad⟩⟩
  obtain ⟨hw,ns,weak⟩ := mem_filter.mp hs
  have sw := mem_powerset.mp hw
  have atom (U) (sub : U ⊆ S) (nu : U.Nonempty)
      (weakU : (nb (edges p σ) U).card ≤ U.card) : U = S :=
    eq_of_subset_of_card_le sub (mn U
      (mem_filter.mpr ⟨mem_powerset.mpr (sub.trans sw),nu,weakU⟩))
  have ds : Disjoint D S := disjoint_left.mpr fun i id is =>
    deny D dblk i id (act i (sw is)) (fun _ _ T ht _ => min T ht)
  obtain ⟨blk,touch⟩ := component best.cap hd min ds weak atom
  obtain ⟨i,is⟩ := ns
  exact deny (D ∪ S) blk i (mem_union_right _ is) (act i (sw is))
    (fun j hit => touch j (mem_biUnion.mpr ⟨i,is,hit⟩))

end CutPack
open CutPack

theorem balanced_cut_packing {n m r : ℕ} (hn : 0 < n)
    (p : Fin r → Finset (Fin m) → Prop)
    (scarce : ∀ σ : Fin m → Fin n, balanced σ →
      ∃ T, (r : ℤ) - n < gap (edges p σ) T) :
    ∃ (σ : Fin m → Fin n) (B : Fin n → Finset (Fin m)),
      balanced σ ∧ (∀ j, near (bundle_of σ j) (B j)) ∧
      (∀ S : Finset (Fin r), S.Nonempty → (∀ i ∈ S, ∃ j, p i (B j)) →
        S.card < (nb (edges p σ) S).card) ∧
      ∀ τ : Fin m → Fin n, balanced τ → ∃ T, ∀ S, gap (edges p σ) S ≤ gap (edges p τ) T := by
  obtain ⟨σ,f,z,best,ex,gl⟩ := prepare p hn scarce
  obtain ⟨B,hB,st⟩ := strict p best ex
  refine ⟨σ,B,best.bal,hB,st,fun τ bal => ?_⟩
  obtain ⟨T,g⟩ := gl τ bal
  exact ⟨T,fun S => le_trans (orig best.cap S) g⟩
