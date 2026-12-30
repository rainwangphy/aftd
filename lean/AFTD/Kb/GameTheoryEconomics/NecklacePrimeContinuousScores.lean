import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.NecklacePrimeLabelChain
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# necklace_prime_continuous_scores

Topic: fair_division   Node: 66bba1c60c56

Provenance: helper lemma. OP-3243, arXiv:2612.09956 Section 6.2. The row-score form needed from the prime case of arXiv:2608.04340 Theorem 3(1), with a discrete proof via chains and compactness.

For n ordered beads, a prime number p of recipients and k positive, let f be any family of k continuous real-valued functions on real n-vectors. There exists a nonnegative real p by n matrix y with every column summing to one, such that each function takes the same value on every row of y. Every assignment of each bead b to a recipient i with y(i,b)>0 has at most (p−1)k transitions on the open line.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace NeckGrid
noncomputable section
open Finset
variable {p n m N k : ℕ} [NeZero p]

def brk (σ : Fin n → Fin p) := univ.filter fun i : Fin n =>
  if h : i.val+1 < n then σ i ≠ σ ⟨i.val+1,h⟩ else false

lemma interval (σ : Fin n → Fin p) (a b : Fin n) (hab : a < b) (he : σ a ≠ σ b) :
    ∃ j ∈ brk σ, a ≤ j ∧ j < b := by
  by_contra! h
  apply he
  have aux (j : ℕ) (hj : j < n) (ha : a.val ≤ j) (hb : j ≤ b.val) : σ a = σ ⟨j,hj⟩ := by
    induction j,ha using Nat.le_induction with
    | base => rfl
    | succ j ha ih =>
      have hj' : j < n := by omega
      refine (ih hj' (by omega)).trans ?_
      by_contra he'
      have mem : (⟨j,hj'⟩ : Fin n) ∈ brk σ :=
        mem_filter.mpr ⟨mem_univ _,by dsimp; rw [dif_pos hj]; exact he'⟩
      have he'' := h _ mem ha
      exact (Nat.lt_of_succ_le hb).not_ge he''
  exact aux b.val b.isLt hab.le le_rfl

lemma restrict (σ : Fin n → Fin p) (u : Fin m → Fin n) (hu : StrictMono u) :
    open_necklace_cuts (fun i => σ (u i)) ≤ open_necklace_cuts σ := by
  classical
  let D := brk (fun i => σ (u i))
  have ex (i : Fin m) (hi : i ∈ D) : ∃ j ∈ brk σ, u i ≤ j ∧ ∀ b, i < b → j < u b := by
    have h := (mem_filter.mp hi).2
    split at h
    · rename_i hj
      let i' : Fin m := ⟨i.val+1,hj⟩
      obtain ⟨j,e,le,lt⟩ := interval σ (u i) (u i') (hu (show i < i' from Nat.lt_succ_self _)) h
      exact ⟨j,e,le,fun b hb => lt.trans_le (hu.monotone (show i' ≤ b from hb))⟩
    · contradiction
  choose g hg hge hlt using ex
  change D.card ≤ (brk σ).card
  refine card_le_card_of_injOn (fun i => if h : i ∈ D then g i h else u i) ?_ ?_
  · intro i hi
    change i ∈ D at hi
    simp only [dif_pos hi]
    exact hg i hi
  · intro i hi j hj h
    change i ∈ D at hi
    change j ∈ D at hj
    simp only [dif_pos hi,dif_pos hj] at h
    rcases lt_trichotomy i j with e|e|e
    · exact ((hlt i hi j e).not_ge (h.symm ▸ hge j hj)).elim
    · exact e
    · exact ((hlt j hj i e).not_ge (h ▸ hge i hi)).elim

def small (N : ℕ) (s : Fin n → Set (Fin p)) : Prop :=
  (∀ b, (s b).Nonempty) ∧
    ∀ σ : Fin n → Fin p, (∀ b, σ b ∈ s b) → open_necklace_cuts σ ≤ N

def delta (σ τ : Fin n → Fin p) := univ.filter fun b => σ b ≠ τ b

lemma delta_size {s : Fin n → Set (Fin p)} (hs : small N s)
    {σ τ : Fin n → Fin p} (hx : ∀ b, σ b ∈ s b) (hy : ∀ b, τ b ∈ s b) :
    (delta σ τ).card ≤ 3*N+1 := by
  let f := fun b : Fin n => if b.val % 2 = 0 then τ b else σ b
  let g := fun b : Fin n => if b.val % 2 = 0 then σ b else τ b
  have h1 : (brk σ).card ≤ N := hs.2 _ hx
  have h2 : (brk f).card ≤ N := hs.2 f fun b => by unfold f; split <;> [exact hy b;exact hx b]
  have h3 : (brk g).card ≤ N := hs.2 g fun b => by unfold g; split <;> [exact hx b;exact hy b]
  let D := univ.filter fun b : Fin n => b.val+1 = n
  have h4 : D.card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    exact Fin.ext (Nat.add_right_cancel ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  have sub : delta σ τ ⊆ brk σ ∪ brk f ∪ brk g ∪ D := by
    intro i hi
    have he := (mem_filter.mp hi).2
    by_cases h : i.val + 1 < n
    · simp only [brk,mem_union,mem_filter,mem_univ,true_and,dif_pos h]
      by_cases hv : σ i = σ ⟨i.val+1,h⟩
      · have hu : τ i ≠ σ ⟨i.val+1,h⟩ := fun he' => he (hv.trans he'.symm)
        by_cases hm : i.val % 2 = 0
        · left; left; right
          simpa [f,hm,show (i.val+1)%2 ≠ 0 by omega] using hu
        · left; right
          simpa [g,hm,show (i.val+1)%2 = 0 by omega] using hu
      · exact Or.inl (Or.inl (Or.inl hv))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have a := card_le_card sub
  have b := card_union_le (brk σ) (brk f)
  have c := card_union_le (brk σ ∪ brk f) (brk g)
  have d := card_union_le (brk σ ∪ brk f ∪ brk g) D
  omega

def ix (b : Fin n) (r : Fin m) : Fin (n*m) :=
  ⟨b.val*m+r.val,by
    calc
      _ < b.val*m+m := Nat.add_lt_add_left r.isLt _
      _ = (b.val+1)*m := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right m b.isLt⟩

lemma ix_mono (r : Fin n → Fin m) : StrictMono (fun b => ix b (r b)) := by
  intro i j h
  change i.val*m+(r i).val < j.val*m+(r j).val
  calc
    _ < i.val*m+m := Nat.add_lt_add_left (r i).isLt _
    _ = (i.val+1)*m := (Nat.succ_mul _ _).symm
    _ ≤ j.val*m := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

def each (σ : Fin (n*m) → Fin p) (i : Fin p) (b : Fin n) :=
  univ.filter fun r : Fin m => σ (ix b r) = i

def x (σ : Fin (n*m) → Fin p) (i : Fin p) (b : Fin n) : ℝ :=
  ((each (m := m) σ i b).card : ℝ)/m

lemma bound (σ : Fin (n*m) → Fin p) (i : Fin p) (b : Fin n) :
    0 ≤ x (m := m) σ i b ∧ x (m := m) σ i b ≤ 1 := by
  unfold x
  have le : (each (m := m) σ i b).card ≤ m := by simpa using card_le_univ (each (m := m) σ i b)
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast le) (by positivity)⟩

lemma total (hm : 0 < m) (σ : Fin (n*m) → Fin p) (b : Fin n) :
    ∑ i, x (m := m) σ i b = 1 := by
  have h : ∑ i, (each (m := m) σ i b).card = m := by
    have e := card_eq_sum_card_fiberwise (f := fun r : Fin m => σ (ix b r)) (t := univ)
      (s := univ) (fun _ _ => mem_univ _)
    simpa [each] using e.symm
  unfold x
  rw [← sum_div, ← Nat.cast_sum,h,div_self (by positivity)]

lemma cost (σ : Fin (n*m) → Fin p) (τ : Fin n → Fin p) (h : ∀ b, 0 < x (m := m) σ (τ b) b) :
    open_necklace_cuts τ ≤ open_necklace_cuts σ := by
  have ex (b) : ∃ r : Fin m, σ (ix b r) = τ b := by
    have pos : (each (m := m) σ (τ b) b).card ≠ 0 := by
      intro hz
      have := h b
      simp [x,hz] at this
    obtain ⟨r,hr⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
    exact ⟨r,(mem_filter.mp hr).2⟩
  choose r hr using ex
  simpa only [hr] using restrict σ _ (ix_mono r)


lemma near_side (hm : 0 < m) (σ τ : Fin (n*m) → Fin p)
    (i : Fin p) (b : Fin n) :
    x (m := m) σ i b - x (m := m) τ i b ≤ ((delta σ τ).card : ℝ)/m := by
  let E := univ.filter (fun r : Fin m => σ (ix b r) ≠ τ (ix b r))
  have hE : E.card ≤ (delta σ τ).card := by
    refine card_le_card_of_injOn (ix b) ?_ ?_
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro i _ j _ he
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  have h : each (m := m) σ i b ⊆ each (m := m) τ i b ∪ E := by
    intro r hr
    by_cases e : σ (ix b r) = τ (ix b r)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e.symm.trans (mem_filter.mp hr).2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  have h' := (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left hE _))
  unfold x
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sub_le_iff_le_add'.mpr
  exact_mod_cast h'

lemma near {s t : Fin (n*m) → Set (Fin p)} (hs : small N s) (ht : small N t)
    (hm : 0 < m) (h : s ≤ t ∨ t ≤ s)
    {σ τ : Fin (n*m) → Fin p} (hσ : ∀ b, σ b ∈ s b) (hτ : ∀ b, τ b ∈ t b)
    (i : Fin p) (δ : ℝ) (hd : 0 < δ) (hle : (((3*N+1:ℕ):ℝ)/m) < δ) :
    dist (x (n := n) (m := m) σ i) (x (n := n) (m := m) τ i) < δ := by
  have dd (u v : Fin (n*m) → Fin p) {z : Fin (n*m) → Set (Fin p)} (hz : small N z)
      (hu : ∀ b, u b ∈ z b) (hv : ∀ b, v b ∈ z b) (b : Fin n) :
      x (m := m) u i b - x (m := m) v i b < δ :=
    (near_side hm u v i b).trans_lt ((div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (delta_size hz hu hv)) (by positivity : (0:ℝ) ≤ m)).trans_lt hle)
  rw [dist_pi_lt_iff hd]
  intro b
  rw [Real.dist_eq,abs_sub_lt_iff]
  rcases h with h|h
  · exact ⟨dd _ _ ht (fun b => h _ (hσ b)) hτ b,dd _ _ ht hτ (fun b => h _ (hσ b)) b⟩
  · exact ⟨dd _ _ hs hσ (fun b => h _ (hτ b)) b,dd _ _ hs (fun b => h _ (hτ b)) hσ b⟩

open scoped Classical
abbrev Supp (p n : ℕ) := Fin n → Set (Fin p)
def spin (a : Fin p) (s : Supp p n) : Supp p n := fun b i => i - a ∈ s b

@[simp] lemma spin_iff (a : Fin p) (s : Supp p n) (b : Fin n) (i : Fin p) :
    i ∈ spin a s b ↔ i - a ∈ s b := Iff.rfl

lemma spin_small (a : Fin p) {s : Supp p n} (hs : small N s) : small N (spin a s) := by
  constructor
  · intro b
    obtain ⟨i,hi⟩ := hs.1 b
    exact ⟨i+a, show i+a-a ∈ s b by simpa⟩
  intro σ hσ
  simpa [open_necklace_cuts] using hs.2 (fun b => σ b - a) hσ

def pins (s : Supp p n) := univ.filter fun b => ∃ i, s b = {i}

lemma pins_ne (hn : 3*N+1 < n) {s : Supp p n} (hs : small N s) :
    (pins s).Nonempty := by
  by_contra he
  have d (b : Fin n) : ∃ i ∈ s b, ∃ j ∈ s b, i ≠ j := by
    obtain ⟨i,hi⟩ := hs.1 b
    refine ⟨i,hi,?_⟩
    by_contra! hc
    apply he
    refine ⟨b,mem_filter.mpr ⟨mem_univ _,i,?_⟩⟩
    ext j
    exact ⟨fun hj => (hc j hj).symm,fun hj => (show j = i from hj).symm ▸ hi⟩
  choose σ hσ τ hτ diff using d
  have h := delta_size hs hσ hτ
  simp [delta,diff] at h
  exact hn.not_ge h

lemma pin_rot (s : Supp p n) (a i : Fin p) (b : Fin n) :
    spin a s b = {i+a} ↔ s b = {i} := by
  constructor
  · intro h; ext j
    have hh := Set.ext_iff.mp h (j+a)
    simpa [spin] using hh
  · intro h; ext j
    simp [spin,h,sub_eq_iff_eq_add]

lemma pins_rot (a : Fin p) (s : Supp p n) : pins (spin a s) = pins s := by
  ext b
  simp only [pins,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i-a,(pin_rot _ a _ b).mp (by simpa)⟩
  · rintro ⟨i,hi⟩
    exact ⟨i+a,(pin_rot _ a _ b).mpr hi⟩

def anchor (s : Supp p n) : Fin p :=
  if h : (pins s).Nonempty then (show ∃ i, s ((pins s).min' h) = {i} from
    (mem_filter.mp (min'_mem _ h)).2).choose else 0

lemma pinned (s : Supp p n) (h : (pins s).Nonempty) :
    s ((pins s).min' h) = {anchor s} := by
  unfold anchor
  rw [dif_pos h]
  exact (show ∃ i, s ((pins s).min' h) = {i} from (mem_filter.mp (min'_mem _ h)).2).choose_spec

lemma anchor_rot (hn : 3*N+1 < n) {s : Supp p n} (hs : small N s) (a : Fin p) :
    anchor (spin a s) = anchor s + a := by
  have h := pins_ne hn hs
  have e := pinned (spin a s) (pins_ne hn (spin_small a hs))
  have eq : (pins (spin a s)).min' (pins_ne hn (spin_small a hs)) = (pins s).min' h := by
    simp only [pins_rot]
  rw [eq,(pin_rot s a _ _).mpr (pinned s h)] at e
  exact (Set.singleton_injective e).symm

lemma label {B : Supp p n → Fin k × Fin p → Prop} [NeZero k]
    (hn : 3*N+1 < n)
    (existsB : ∀ s, small N s → ∃ z, B s z)
    (equiv : ∀ a s z, B s z → B (spin a s) (z.1,z.2+a)) :
    ∃ c : Supp p n → Fin k × Fin p, ∀ s, small N s →
      B s (c s) ∧ ∀ a, c (spin a s) = ((c s).1,(c s).2+a) := by
  let pick (s : Supp p n) : Fin k × Fin p :=
    if h : small N s then (existsB s h).choose else (0,0)
  let base (s : Supp p n) := spin (-anchor s) s
  refine ⟨fun s => ((pick (base s)).1,(pick (base s)).2+anchor s),?_⟩
  intro s hs
  have hbase : small N (base s) := spin_small _ hs
  have hb : B (base s) (pick (base s)) := by
    simp only [pick,dif_pos hbase]; exact (existsB _ hbase).choose_spec
  constructor
  · have he : spin (anchor s) (base s) = s := by
      funext b; ext i; simp [base,spin]
    have h := equiv (anchor s) (base s) _ hb
    rw [he] at h
    exact h
  · intro a
    have he : base (spin a s) = base s := by
      funext b; ext i
      simp only [base,spin_iff,anchor_rot hn hs]
      rw [show i - -(anchor s + a) - a = i - -anchor s by abel]
    dsimp only
    rw [he, anchor_rot hn hs, add_assoc]

def Bad (f : Fin k → (Fin n → ℝ) → ℝ) (m : ℕ) (ε : ℝ) (s : Supp p (n*m)) (z : Fin k × Fin p) :=
  ∃ σ : Fin (n*m) → Fin p, (∀ b, σ b ∈ s b) ∧ ∃ j,
    f z.1 (x (n := n) (m := m) σ j) + ε ≤ f z.1 (x (n := n) (m := m) σ z.2)

lemma bad_rot (f : Fin k → (Fin n → ℝ) → ℝ) (m : ℕ) (ε : ℝ) (a : Fin p) (s : Supp p (n*m))
    (z : Fin k × Fin p) (h : Bad f m ε s z) :
    Bad f m ε (spin a s) (z.1,z.2+a) := by
  obtain ⟨σ,hs,j,hj⟩ := h
  refine ⟨fun b => σ b+a,fun b => show σ b+a-a ∈ s b by simpa using hs b,j+a,?_⟩
  have h (r : Fin p) : x (n := n) (m := m) (fun b => σ b+a) (r+a) = x (n := n) (m := m) σ r := by
    funext b; simp [x,each]
  simpa only [h] using hj


def space (n p N : ℕ) : Set (Fin p → Fin n → ℝ) :=
  Set.Icc 0 1 ∩ {y | ∀ b, ∑ i, y i b = 1} ∩
    {y | ∀ σ : Fin n → Fin p, (∀ b, 0 < y (σ b) b) → open_necklace_cuts σ ≤ N}

lemma compact : IsCompact (space n p N) := by
  have ha : IsClosed {y : Fin p → Fin n → ℝ | ∀ b, ∑ i, y i b = 1} := by
    rw [Set.setOf_forall]
    refine isClosed_iInter fun b => isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ (fun i _ => by fun_prop)
  have hb : IsClosed {y : Fin p → Fin n → ℝ |
      ∀ σ : Fin n → Fin p, (∀ b, 0 < y (σ b) b) → open_necklace_cuts σ ≤ N} := by
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro σ
    apply isClosed_imp
    · rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite (fun b => isOpen_lt continuous_const (by fun_prop))
    · by_cases h : open_necklace_cuts σ ≤ N <;> simp [h]
  exact (isCompact_Icc.inter_right ha).inter_right hb

lemma mem (hm : 0 < m) (σ : Fin (n*m) → Fin p) (hσ : open_necklace_cuts σ ≤ N) :
    x (n := n) (m := m) σ ∈ space n p N :=
  ⟨⟨⟨fun i b => (bound σ i b).1,fun i b => (bound σ i b).2⟩,total hm σ⟩,
    fun τ h => (cost σ τ h).trans hσ⟩

lemma nonempty : (space n p N).Nonempty := by
  let σ : Fin (n*1) → Fin p := fun _ => 0
  exact ⟨_,mem (by decide : 0 < 1) σ (by simp [σ,open_necklace_cuts])⟩

lemma gap [NeZero k] (f : Fin k → (Fin n → ℝ) → ℝ)
    (cf : ∀ a, Continuous (f a))
    (hn : ∀ y ∈ space n p N, ¬ ∀ a i j, f a (y i) = f a (y j)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ space n p N, ∃ a i j, f a (y j) + ε ≤ f a (y i) := by
  let T := Fin k × Fin p × Fin p
  let w (z : T) (y : Fin p → Fin n → ℝ) := f z.1 (y z.2.1) - f z.1 (y z.2.2)
  have hne : (univ : Finset T).Nonempty := univ_nonempty
  let g := fun y => univ.sup' hne (fun z => w z y)
  have cg : Continuous g := by
    exact Continuous.finset_sup'_apply (f := w) hne fun z _ =>
      ((cf _).comp (continuous_apply _)).sub ((cf _).comp (continuous_apply _))
  obtain ⟨v,hv,hbest⟩ := compact.exists_isMinOn nonempty cg.continuousOn
  refine ⟨g v,?_,?_⟩
  · by_contra! hx
    have le (a i j) : f a (v i) ≤ f a (v j) := by
      apply sub_nonpos.mp
      exact le_trans (show w (a,i,j) v ≤ g v from le_sup' (fun z => w z v) (mem_univ _)) hx
    exact hn v hv (fun a i j => le_antisymm (le a i j) (le a j i))
  · intro y hy
    obtain ⟨⟨a,i,j⟩,_,he⟩ := exists_mem_eq_sup' hne (fun z => w z y)
    have h : g v ≤ g y := hbest hy
    exact ⟨a,i,j,by apply le_sub_iff_add_le'.mp; exact h.trans_eq he⟩

lemma mesh (f : Fin k → (Fin n → ℝ) → ℝ) (cf : ∀ a, Continuous (f a))
    (hn : 0 < n) (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ m : ℕ, 0 < m ∧ 3*N+1 < n*m ∧
      ∀ s t : Supp p (n*m), small N s → small N t → (s ≤ t ∨ t ≤ s) →
      ∀ σ τ : Fin (n*m) → Fin p, (∀ b, σ b ∈ s b) → (∀ b, τ b ∈ t b) →
      ∀ i a, |f a (x (n := n) (m := m) σ i) - f a (x (n := n) (m := m) τ i)| < ε/2 := by
  let g (y : Fin n → ℝ) (a : Fin k) := f a y
  have cg : Continuous g := continuous_pi cf
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous
    (cg.continuousOn (s := Set.Icc 0 1))
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp uc (ε/2) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (((3*N+1:ℕ):ℝ)/δ) ((3*N+1:ℕ):ℝ))
  obtain ⟨hlo,hm'⟩ := max_lt_iff.mp hm
  have hmn : 3*N+1 < m := by exact_mod_cast hm'
  have pos : 0 < m := by omega
  have hle : ((3*N+1:ℕ):ℝ)/m < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rwa [div_lt_iff₀ hd,mul_comm (m:ℝ)] at hlo
  have memI (σ : Fin (n*m) → Fin p) (i : Fin p) :
      x (n := n) (m := m) σ i ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
    ⟨fun b => (bound σ i b).1,fun b => (bound σ i b).2⟩
  refine ⟨m,pos,hmn.trans_le (by simpa using Nat.mul_le_mul_right m hn),?_⟩
  intro s t hs ht hst σ τ hσ hτ i a
  have hdist := near hs ht pos hst hσ hτ i δ hd hle
  have h := hδ _ (memI σ i) _ (memI τ i) hdist
  rw [← Real.dist_eq]
  exact lt_of_le_of_lt (dist_le_pi_dist (g (x (n:=n) (m:=m) σ i)) (g (x (n:=n) (m:=m) τ i)) a) h

end
end NeckGrid

open NeckGrid in
theorem necklace_prime_continuous_scores {n p k : ℕ} [NeZero p] [Fact p.Prime] [NeZero k]
    (f : Fin k → (Fin n → ℝ) → ℝ) (cf : ∀ a, Continuous (f a)) :
    ∃ y : Fin p → Fin n → ℝ, (∀ i b, 0 ≤ y i b) ∧ (∀ b, ∑ i, y i b = 1) ∧
      (∀ a i j, f a (y i) = f a (y j)) ∧
      ∀ σ : Fin n → Fin p, (∀ b, 0 < y (σ b) b) →
        open_necklace_cuts σ ≤ (p-1)*k := by
  by_cases h : n = 0
  · subst n
    exact ⟨fun _ _ => 0,fun _ _ => le_rfl,fun b => Fin.elim0 b,fun _ _ _ => rfl,
      fun σ _ => by simp [open_necklace_cuts]⟩
  let N := (p-1)*k
  suffices ∃ y ∈ space n p N, ∀ a i j, f a (y i) = f a (y j) by
    obtain ⟨y,hy,e⟩ := this
    exact ⟨y,hy.1.1.1,hy.1.2,e,hy.2⟩
  by_contra! hn
  obtain ⟨ε,he,hε⟩ := gap (p := p) (N := N) f cf (by simpa using hn)
  obtain ⟨m,hm,hmn,nearby⟩ := mesh (p := p) f cf (Nat.pos_of_ne_zero h) ε he N
  have existsB (s : Supp p (n*m)) (hs : small N s) : ∃ z, Bad f m ε s z := by
    choose σ hσ using hs.1
    obtain ⟨a,i,j,hij⟩ := hε _ (mem hm σ (hs.2 _ hσ))
    exact ⟨(a,i),σ,hσ,j,hij⟩
  obtain ⟨c,hc⟩ := label hmn existsB (bad_rot f m ε)
  obtain ⟨a,s,hs,cut,chain,eq⟩ := necklace_prime_label_chain c
    (fun s h1 h2 i => (hc s ⟨h1,h2⟩).2 i)
  have valid (i) : small N (s i) := ⟨hs i,cut i⟩
  have hb (i) : Bad f m ε (s i) (a,i) := eq i ▸ (hc (s i) (valid i)).1
  unfold Bad at hb
  choose σ hσ j hj using hb
  let g (i : Fin p) := f a (x (n := n) (m := m) (σ i) i)
  obtain ⟨r,_,hr⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  have e : g r ≤ g (j r) := hr _ (Finset.mem_univ _)
  have hh := (abs_lt.mp (nearby _ _ (valid r) (valid (j r)) (chain r (j r))
    _ _ (hσ r) (hσ (j r)) (j r) a)).1
  have d := hj r
  dsimp only [g] at e d
  linarith
