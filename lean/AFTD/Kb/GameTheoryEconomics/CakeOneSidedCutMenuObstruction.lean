import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeCutsFrom
import AFTD.Kb.GameTheoryEconomics.CakeFiniteQueryGameCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile

/-!
# cake_one_sided_cut_menu_obstruction

Topic: fair_division   Node: cf5fc32bed4d

Provenance: original. Related work: OP-4191, IN-2663, session 6. Experiment 76228. Compare cake_four_fixed_quantiles_obstruction for a restriction on final endpoints. Related query bounds https://hexagonmath.org/pdf/2612.00180v2. This restriction fixes possible cuts for two recipients before the valuations are known.

For every finite set M of pairs of real numbers and every protocol p of type RwCakeProtocol 4 satisfying cake_cuts_from M p, there exists a profile μ of four atomless probability measures supported on the unit interval, with the measures of agents 0 and 1 equal and those of agents 2 and 3 equal, such that for every natural interval cap c, rw_cake_envy_free_intervals c μ p is false.
-/

set_option maxHeartbeats 1600000
namespace CakeCutList
open Finset MeasureTheory CakeGrid
open scoped Classical
noncomputable section

abbrev Vec := ℝ → ℝ
abbrev Row := Fin 4
def unitW : Finset ℝ := {-1,0,1}
def alph := image₂ (· - ·) unitW unitW ∪
  image₂ (fun s t => 2*s-t) (image₂ (· + ·) unitW unitW) unitW

def small (S : Finset ℝ) (w : Vec) := ∀ x ∈ S, w x ∈ alph
def score (S : Finset ℝ) (w f : Vec) := ∑ x ∈ S, w x * f x
def sig (S : Finset ℝ) (f : Vec) : Finset ℝ :=
  (univ : Finset (↥S → ↥alph)).image fun w => ∑ x : ↥S, (w x).val * f x.val

lemma scored {S : Finset ℝ} {w : Vec} (sm : small S w) (f : Vec) :
    score S w f ∈ sig S f := by
  classical
  refine mem_image.mpr ⟨fun x => ⟨w x,sm _ x.property⟩,mem_univ _,?_⟩
  exact sum_attach S (fun x => w x * f x)

def roots (S : Finset ℝ) (f : Vec) := image₂ (fun x y => -x / y) (sig S f) alph

def spike (a : ℝ) : Vec := fun x => if a=x then 1 else 0
lemma sp_mem (a x : ℝ) : spike a x ∈ unitW := by
  unfold spike
  split <;> simp [unitW]

lemma spot {S : Finset ℝ} {a : ℝ} (ha : a ∈ S) (f : Vec) :
    score S (spike a) f = f a := by
  simp [score,spike,ite_mul,ha]

lemma diff (S : Finset ℝ) (w v f : Vec) :
    score S (fun x => w x - v x) f = score S w f - score S v f := by
  simp [score,sub_mul,sum_sub_distrib]

lemma diff_mem {S : Finset ℝ} {w v : Vec} (hw : ∀ x ∈ S, w x ∈ unitW)
    (hv : ∀ x ∈ S, v x ∈ unitW) : small S (fun x => w x - v x) :=
  fun x hx => mem_union_left _ (mem_image₂_of_mem (hw x hx) (hv x hx))

variable {R S : Finset ℝ} {g f : Vec}
lemma perturb (R J : Finset ℝ) (hj : J ⊆ R) :
    ∃ g : Vec, (∀ x, x ∉ J → g x = x) ∧ ∀ w, small R w →
      (0 < score R w id → 0 < score R w g) ∧
      (score R w g = 0 → ∀ x ∈ J, w x = 0) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨id,fun _ _ => rfl,fun _ _ => ⟨id,by simp⟩⟩
  | @insert a J ha ih =>
    obtain ⟨g,hg,h⟩ := ih (fun _ e => hj (mem_insert_of_mem e))
    have ar := hj (mem_insert_self a J)
    let U := (roots R g).filter (0 < ·)
    obtain ⟨t,ht,lt⟩ : ∃ t : ℝ, 0 < t ∧ ∀ r ∈ U, t < r := by
      by_cases b : U.Nonempty
      · obtain ⟨t,e,v⟩ := exists_between (mem_filter.mp (U.min'_mem b)).2
        exact ⟨t,e,fun r hr => v.trans_le (U.min'_le r hr)⟩
      exact ⟨1,one_pos,fun r hr => (b ⟨r,hr⟩).elim⟩
    refine ⟨fun x => g x + if x=a then t else 0,?_,?_⟩
    · intro x hx
      simp only [mem_insert,not_or] at hx
      simp only [hg _ hx.2,if_neg hx.1,add_zero]
    intro w hw
    have eq : score R w (fun x => g x + if x=a then t else 0) =
        score R w g + w a * t := by
      simp [score,mul_add,sum_add_distrib,mul_ite,ar]
    rw [eq]
    have key : -score R w g / w a ∈ roots R g :=
      mem_image₂_of_mem (scored hw g) (hw a ar)
    constructor
    · intro y
      have p := (h w hw).1 y
      by_cases b : 0 ≤ w a
      · exact add_pos_of_pos_of_nonneg p (mul_nonneg b ht.le)
      have neg := lt_of_not_ge b
      have e := (lt_div_iff_of_neg neg).mp
        (lt _ (mem_filter.mpr ⟨key,div_pos_of_neg_of_neg (neg_neg_of_pos p) neg⟩))
      linarith
    intro zero
    have wa : w a = 0 := by
      by_contra ne
      have e : -score R w g / w a = t := (div_eq_iff ne).mpr (by linarith)
      exact (lt _ (mem_filter.mpr ⟨key,by rw [e]; exact ht⟩)).ne e.symm
    rw [wa,zero_mul,add_zero] at zero
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact wa
    exact (h w hw).2 zero x hx

structure Marks (R : Finset ℝ) (g : Vec) : Prop where
  rz : 0 ∈ R
  ro : 1 ∈ R
  bd : ∀ r ∈ R, 0 ≤ r ∧ r ≤ 1
  gz : g 0 = 0
  go : g 1 = 1
  inc : StrictMonoOn g R
  pos : ∀ w, small R w → 0 < score R w id → 0 < score R w g
  free : ∀ w, small R w → score R w g = 0 → ∀ r ∈ R, r ≠ 0 → w r = 0

lemma marks (z : 0 ∈ R) (o : 1 ∈ R) (b : ∀ r ∈ R, 0 ≤ r ∧ r ≤ 1) :
    ∃ g, Marks R g := by
  let J := (R.erase 0).erase 1
  obtain ⟨g,h,k⟩ := perturb R J ((erase_subset _ _).trans (erase_subset _ _))
  have gz := h 0 (by simp [J])
  have go := h 1 (by simp [J])
  refine ⟨g,z,o,b,gz,go,?_,fun w hw => (k w hw).1,?_⟩
  · intro x hx y hy e
    have m := (k _ (diff_mem (S:=R) (fun u _ => sp_mem y u) (fun u _ => sp_mem x u))).1
    rw [diff,diff,spot hy,spot hx,spot hy,spot hx] at m
    exact sub_pos.mp (m (sub_pos.mpr e))
  intro w hw h0 r hr rn
  have d := (k w hw).2 h0
  by_cases u : r=1
  · subst r
    unfold score at h0
    rw [sum_eq_single_of_mem 1 o,go,mul_one] at h0
    · exact h0
    intro a ha an
    by_cases az : a=0
    · rw [az,gz,mul_zero]
    rw [d a (by simp [J,az,an,ha]),zero_mul]
  exact d r (by simp [J,hr,rn,u])

structure Live (R : Finset ℝ) (g : Vec) (S : Finset ℝ) (f : Vec) : Prop where
  mkrs : Marks R g
  mark : ∀ r ∈ R, g r ∈ S
  back : ∀ r ∈ R, f (g r) = r
  bd : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1
  inc : StrictMonoOn f S
  free : ∀ w, small S w → score S w f = 0 → ∀ x ∈ S, x ∉ R.image g → w x = 0

lemma start (m : Marks R g) : ∃ f, Live R g (R.image g) f := by
  classical
  let f := Function.invFunOn g (↑R : Set ℝ)
  have eq (x) (hx : x ∈ R) : f (g x) = x := m.inc.injOn.leftInvOn_invFunOn hx
  refine ⟨f,m,fun r hr => mem_image_of_mem g hr,eq,?_,?_,fun _ _ _ _ e h => (h e).elim⟩
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    simpa only [m.gz,m.go] using
      And.intro (m.inc.monotoneOn m.rz hr (m.bd r hr).1) (m.inc.monotoneOn hr m.ro (m.bd r hr).2)
  intro x hx y hy h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [eq _ ha,eq _ hb]
  exact lt_of_not_ge (fun e => h.not_ge (m.inc.monotoneOn hb ha e))


lemma Live.z (l : Live R g S f) : 0 ∈ S := l.mkrs.gz ▸ l.mark _ l.mkrs.rz
lemma Live.o (l : Live R g S f) : 1 ∈ S := l.mkrs.go ▸ l.mark _ l.mkrs.ro
lemma Live.fz (l : Live R g S f) : f 0 = 0 := by simpa [l.mkrs.gz] using l.back _ l.mkrs.rz
lemma Live.fo (l : Live R g S f) : f 1 = 1 := by simpa [l.mkrs.go] using l.back _ l.mkrs.ro

lemma enlarge (l : Live R g S f) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    ∃ f', Live R g (insert x S) f' ∧ ∀ y ∈ S, f' y = f y := by
  classical
  by_cases e : x ∈ S
  · rw [insert_eq_of_mem e]
    exact ⟨f,l,fun _ _ => rfl⟩
  let L := S.filter (· < x)
  let H := S.filter (x < ·)
  have nl : L.Nonempty := ⟨0,mem_filter.mpr ⟨l.z,hx.1.lt_of_ne (by rintro rfl; exact e l.z)⟩⟩
  have nh : H.Nonempty := ⟨1,mem_filter.mpr ⟨l.o,hx.2.lt_of_ne (by rintro rfl; exact e l.o)⟩⟩
  obtain ⟨a,ha,la⟩ := L.exists_max_image f nl
  obtain ⟨b,hb,hb'⟩ := H.exists_min_image f nh
  obtain ⟨as',ax⟩ := mem_filter.mp ha
  obtain ⟨bs,xb⟩ := mem_filter.mp hb
  obtain ⟨t,ht,out⟩ := (Set.Ioo_infinite (l.inc as' bs (ax.trans xb))).exists_notMem_finset
    (roots S f)
  let F := Function.update f x t
  have eq (u) (hu : u ∈ S) : F u = f u := by
    exact Function.update_of_ne (show u ≠ x from fun h => e (h ▸ hu)) _ _
  have ex : F x = t := by simp [F]
  refine ⟨F,⟨l.mkrs,fun r hr => mem_insert_of_mem (l.mark r hr),
    fun r hr => (eq _ (l.mark _ hr)).trans (l.back r hr),?_,?_,?_⟩,eq⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl|u
    · exact hx
    exact l.bd y u
  · intro u hu v hv uv
    rcases mem_insert.mp hu with rfl|uu <;> rcases mem_insert.mp hv with rfl|vv
    · exact (lt_irrefl _ uv).elim
    · rw [ex,eq _ vv]
      exact ht.2.trans_le (hb' _ (mem_filter.mpr ⟨vv,uv⟩))
    · rw [ex,eq _ uu]
      exact (la _ (mem_filter.mpr ⟨uu,uv⟩)).trans_lt ht.1
    rw [eq _ uu,eq _ vv]
    exact l.inc uu vv uv
  intro w hw h0
  have sm : small S w := fun y hy => hw _ (mem_insert_of_mem hy)
  have e' : score (insert x S) w F = w x * t + score S w f := by
    unfold score
    rw [sum_insert e,ex]
    exact congrArg _ (sum_congr rfl fun y hy => by rw [eq _ hy])
  rw [e'] at h0
  have wx : w x = 0 := by
    by_contra ne
    apply out
    exact mem_image₂.mpr ⟨_,scored sm f,_,hw x (mem_insert_self _ _),(div_eq_iff ne).mpr (by linarith)⟩
  rw [wx,zero_mul,zero_add] at h0
  intro y hy h
  rcases mem_insert.mp hy with rfl|hy
  · exact wx
  exact l.free w sm h0 y hy h

lemma extend (l : Live R g S f) (T : Finset ℝ) (h : ∀ x ∈ T, 0 ≤ x ∧ x ≤ 1) :
    ∃ S' f', Live R g S' f' ∧ S ⊆ S' ∧ T ⊆ S' ∧ ∀ x ∈ S, f' x = f x := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨S,f,l,Subset.rfl,empty_subset _,fun _ _ => rfl⟩
  | @insert x T _ ih =>
    obtain ⟨U,u,q,s,t,b⟩ := ih fun y hy => h _ (mem_insert_of_mem hy)
    obtain ⟨F,e,k⟩ := enlarge q x (h x (mem_insert_self _ _))
    exact ⟨_,F,e,s.trans (subset_insert _ _),insert_subset_insert x t,
      fun y hy => (k _ (s hy)).trans (b y hy)⟩

def Fixed (R : Finset ℝ) (g : Vec) (S : Finset ℝ) (w : Vec) :=
  ∀ x ∈ S, x ∉ R.image g → w x = 0

lemma restrict (l : Live R g S f) {w : Vec} (h : Fixed R g S w) (u : Vec) :
    score S w u = score R (w ∘ g) (u ∘ g) := by
  unfold score
  rw [← sum_subset (s₁:=R.image g) (s₂:=S)
    (by intro x hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; exact l.mark _ ha)
    (f:=fun x => w x * u x) (fun x hx hn => by rw [h x hx hn,zero_mul]),
    sum_image l.mkrs.inc.injOn]
  rfl

lemma transfer_pos (l : Live R g S f) {w : Vec} (h : Fixed R g S w) (sm : small S w)
    (p : 0 < score S w f) : 0 < score S w id := by
  rw [restrict l h] at p ⊢
  apply l.mkrs.pos _ (fun r hr => sm _ (l.mark _ hr))
  have e : score R (w ∘ g) (f ∘ g) = score R (w ∘ g) id :=
    sum_congr rfl (fun x hx => by simp only [Function.comp_apply,l.back _ hx,id_eq])
  exact p.trans_eq e

lemma vanish (l : Live R g S f) {w : Vec} (h : Fixed R g S w) (sm : small S w)
    (p : score S w id = 0) : ∀ x ∈ S, x ≠ 0 → w x = 0 := by
  rw [restrict l h] at p
  intro x hx ne
  by_cases b : x ∈ R.image g
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp b
    exact l.mkrs.free (w ∘ g) (fun a ha => sm _ (l.mark _ ha)) p r hr
      (fun u => ne (by rw [u,l.mkrs.gz]))
  exact h x hx b

lemma impossible (l : Live R g S f) (w : Row → Vec)
    (ws : ∀ i, ∀ x ∈ S, w i x ∈ unitW)
    (sep : ∀ i j, i ≠ j → ∀ x ∈ S, w i x = w j x → w i x = 0 ∧ w j x = 0)
    (total : ∀ v ∈ ({id, f} : Finset Vec),
      score S (w 0) v + score S (w 1) v + score S (w 2) v + score S (w 3) v = 1)
    (ea : ∀ i : Row, i.val < 2 → ∀ j, score S (w j) id ≤ score S (w i) id)
    (eb : ∀ i : Row, 2 ≤ i.val → ∀ j, score S (w j) f ≤ score S (w i) f) : False := by
  classical
  have A := total id (by simp)
  have B := total f (by simp)
  have force (i j : Row) (ne : i ≠ j) (eq : score S (w i) f = score S (w j) f) :
      Fixed R g S (w i) ∧ Fixed R g S (w j) := by
    have e := l.free _ (diff_mem (ws i) (ws j)) ((diff S _ _ f).trans (sub_eq_zero.mpr eq))
    have a (x) (hx : x ∈ S) (hn : x ∉ R.image g) :=
      sep i j ne x hx (sub_eq_zero.mp (e x hx hn))
    exact ⟨fun x hx hn => (a x hx hn).1,fun x hx hn => (a x hx hn).2⟩
  have b := eb 2 (by decide)
  have c := eb 3 (by decide)
  have a := ea 0 (by decide)
  have d := ea 1 (by decide)
  have bc := le_antisymm (c 2) (b 3)
  obtain ⟨b2,b3⟩ := force 2 3 (by decide) bc
  let u : Vec := fun x => 2*(w 2 x + w 3 x) - spike 1 x
  have fixed : Fixed R g S u := by
    intro x hx hn
    have ne : 1 ≠ x := fun e => hn (e ▸ (show (1:ℝ) ∈ R.image g from
      l.mkrs.go ▸ mem_image_of_mem g l.mkrs.ro))
    simp [u,spike,ne,b2 x hx hn,b3 x hx hn]
  have sm : small S u := fun x hx => mem_union_right _
    (mem_image₂_of_mem (mem_image₂_of_mem (ws 2 _ hx) (ws 3 _ hx)) (sp_mem 1 x))
  have eu (v : Vec) : score S u v = 2*(score S (w 2) v + score S (w 3) v) - v 1 := by
    unfold u
    rw [diff,spot l.o]
    simp only [score,mul_assoc,add_mul,← mul_sum,sum_add_distrib]
  have h : 2*(score S (w 2) f + score S (w 3) f) ≤ 1 := by
    by_contra! e
    have y := transfer_pos l fixed sm (by rw [eu,l.fo]; linarith)
    rw [eu,id_eq] at y
    linarith [a 2,a 3,d 2,d 3]
  have b0 := (force 0 2 (by decide) (by linarith [b 0,b 1])).1
  have b1 := (force 1 2 (by decide) (by linarith [b 0,b 1])).1
  have rev : Fixed R g S (fun x => w 0 x - w 1 x) := by
    intro x hx hn
    simp only [b0 x hx hn,b1 x hx hn,sub_zero]
  have v := vanish l rev (diff_mem (ws 0) (ws 1))
    ((diff S _ _ id).trans (sub_eq_zero.mpr (le_antisymm (d 0) (a 1))))
  have q : score S (w 0) id = 0 := by
    apply sum_eq_zero
    intro x hx
    by_cases ne : x=0
    · simp [ne]
    rw [(sep 0 1 (by decide) x hx (sub_eq_zero.mp (v x hx ne))).1,zero_mul]
  linarith [a 1,a 2,a 3]


variable {k : ℕ}
def edge (z : ℕ → ℝ) (o : Fin k → Row) (p : Fin k → ℝ) (i : Row) (x : ℝ) : ℝ :=
  ∑ j : Fin k, if z j < z (j.val+1) ∧ o j = i then spike (p j) x else 0

def weight (z : ℕ → ℝ) (o : Fin k → Row) (i : Row) (x : ℝ) :=
  edge z o (fun j => z (j.val+1)) i x - edge z o (fun j => z j) i x

lemma ends {z : ℕ → ℝ} (o : Fin k → Row) (p : Fin k → ℝ)
    (un : ∀ j l : Fin k, j < l → z j < z (j.val+1) → z l < z (l.val+1) → p j < p l)
    (x : ℝ) :
    (∀ i, edge z o p i x = 0 ∨ edge z o p i x = 1) ∧
    ∀ i l, i ≠ l → edge z o p i x = 1 → edge z o p l x = 1 → False := by
  classical
  by_cases a : ∃ j : Fin k, z j < z (j.val+1) ∧ p j = x
  · obtain ⟨j,hj,rfl⟩ := a
    have e (i) : edge z o p i (p j) = if o j = i then 1 else 0 := by
      unfold edge
      rw [sum_eq_single_of_mem j (mem_univ _)]
      · simp [hj,spike]
      intro l _ ne
      split
      · next h =>
        have d : p l ≠ p j := by
          rcases lt_or_gt_of_ne ne with h'|h'
          · exact (un _ _ h' h.1 hj).ne
          exact (un _ _ h' hj h.1).ne'
        simp [spike,d]
      rfl
    simp_rw [e]
    constructor
    · intro i
      split <;> simp
    intro i l ne
    split_ifs <;> simp_all
  have e (i) : edge z o p i x = 0 := by
    apply sum_eq_zero
    intro j _
    split
    · next h =>
      have d : p j ≠ x := fun e => a ⟨j,h.1,e⟩
      simp [spike,d]
    rfl
  simp [e]

lemma signs (z : ℕ → ℝ) (o : Fin k → Row)
    (mon : ∀ i j, i ≤ j → j ≤ k → z i ≤ z j) (x : ℝ) :
    (∀ i, weight z o i x ∈ unitW) ∧
    ∀ i j, i ≠ j → weight z o i x = weight z o j x →
      weight z o i x = 0 ∧ weight z o j x = 0 := by
  have a := ends o (fun j => z (j.val+1)) (z:=z)
    (fun j l h _ hl => (mon (j.val+1) l h l.isLt.le).trans_lt hl) x
  have b := ends o (fun j => z j) (z:=z)
    (fun j l h hj _ => hj.trans_le (mon (j.val+1) l h l.isLt.le)) x
  constructor
  · intro i
    unfold weight
    rcases a.1 i with h|h <;> rcases b.1 i with d|d <;> rw [h,d] <;> simp [unitW]
  intro i j ne
  have u := a.2 i j ne
  have v := b.2 i j ne
  unfold weight
  rcases a.1 i with e|e <;> rcases a.1 j with h|h <;>
    rcases b.1 i with m|m <;> rcases b.1 j with n|n <;>
    simp [e,h,m,n] at u v ⊢ <;> norm_num

def paid (z : ℕ → ℝ) (o : Fin k → Row) (v : Vec) (i : Row) :=
  ∑ j, if o j=i then v (z (j.val+1)) - v (z j) else 0

lemma money (z : ℕ → ℝ) (o : Fin k → Row)
    (mon : ∀ i j, i ≤ j → j ≤ k → z i ≤ z j) (all : ∀ j ≤ k, z j ∈ S)
    (v : Vec) (i : Row) : score S (weight z o i) v = paid z o v i := by
  have key (p : Fin k → ℝ) (e : ∀ j, p j ∈ S) :
      score S (edge z o p i) v =
      ∑ j : Fin k, if z j < z (j.val+1) ∧ o j = i then v (p j) else 0 := by
    simp only [score,edge,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases q : z j < z (j.val+1) ∧ o j = i
    · simp only [if_pos q]
      exact spot (e j) v
    simp [q]
  unfold weight paid
  rw [diff,key _ (fun j => all _ j.isLt),key _ (fun j => all _ j.isLt.le),← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rcases (mon j (j.val+1) (Nat.le_succ _) j.isLt).eq_or_lt with e|e <;> by_cases q : o j = i <;> simp [e,q]

lemma complete (z : ℕ → ℝ) (o : Fin k → Row)
    (v : Vec) (a : v (z 0)=0) (b : v (z k)=1) :
    paid z o v 0 + paid z o v 1 + paid z o v 2 + paid z o v 3 = 1 := by
  unfold paid
  rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  calc
    _ = ∑ j : Fin k, (v (z (j.val+1)) - v (z j)) := by
      apply sum_congr rfl
      intro j _
      generalize o j = i
      fin_cases i <;> norm_num [Fin.ext_iff]
    _ = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun l => v (z (l+1)) - v (z l)) k,
        sum_range_sub (fun l => v (z l)),a,b,sub_zero]


def pair (u f : Vec) (i : Row) (x : ℝ) := if i.val < 2 then u x else f (u x)
def Agree (T : Finset ℝ) (u f : Vec) (μ : TwoIntervals.Profile 4) :=
  ∀ i, ∀ x ∈ T, data μ i x = pair u f i x

structure Axis (M : Finset (ℝ × ℝ)) (u : Vec) : Prop where
  cont : Continuous u
  mono : Monotone u
  bd : ∀ x, 0 ≤ u x ∧ u x ≤ 1
  left : ∀ x, x ≤ 0 → u x = 0
  right : u 1 = 1
  front : ∀ x a, (x,a) ∈ M → u x = 0 ∨ u x = 1

variable {M : Finset (ℝ × ℝ)} {T : Finset ℝ} {u : Vec}
lemma squeeze (M : Finset (ℝ × ℝ)) : ∃ u, Axis M u := by
  classical
  let U := insert (1:ℝ) ((M.image Prod.fst).filter (0 < ·))
  let d := U.min' (insert_nonempty _ _)
  have e : d ∈ U := U.min'_mem _
  have h : 0 < d := by
    rcases mem_insert.mp e with m|m
    · rw [m]; exact one_pos
    exact (mem_filter.mp m).2
  let u : Vec := fun x => max 0 (min 1 (x/d))
  have right (x : ℝ) (hx : d ≤ x) : u x = 1 := by
    have p : 1 ≤ x/d := (one_le_div h).mpr hx
    simp [u,min_eq_left p]
  have left (x : ℝ) (hx : x ≤ 0) : u x = 0 :=
    max_eq_left (le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg hx h.le))
  refine ⟨u,by unfold u; fun_prop,?_,?_,left,right 1 (U.min'_le _ (mem_insert_self _ _)),?_⟩
  · exact fun _ _ b => max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right b h.le))
  · intro x
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  intro x a m
  rcases le_or_gt x 0 with j|j
  · exact Or.inl (left x j)
  exact Or.inr (right x (U.min'_le _ (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_image.mpr ⟨(x,a),m,rfl⟩,j⟩))))

lemma realize (l : Live R g S f) (a : Axis M u) (z : 0 ∈ T) (o : 1 ∈ T)
    (sub : ∀ x ∈ T, u x ∈ S) :
    ∃ μ : TwoIntervals.Profile 4, is_cake_profile μ ∧ μ 0 = μ 1 ∧ μ 2 = μ 3 ∧ Agree T u f μ := by
  have uz := a.left 0 le_rfl
  have uo := a.right
  obtain ⟨A,pA,nA,tA,kA⟩ := CakeBack.interpolate T id u
    (fun _ _ _ _ h => a.mono h) ⟨0,z,rfl,uz⟩ ⟨1,o,rfl,uo⟩ (fun x _ => a.bd x)
  have bd (x) (h : x ∈ T) : 0 ≤ f (u x) ∧ f (u x) ≤ 1 :=
    ⟨l.fz.symm.trans_le (l.inc.monotoneOn l.z (sub x h) (a.bd x).1),
     (l.inc.monotoneOn (sub x h) l.o (a.bd x).2).trans_eq l.fo⟩
  obtain ⟨B,pB,nB,tB,kB⟩ := CakeBack.interpolate T id (fun x => f (u x))
    (fun x hx y hy h => l.inc.monotoneOn (sub _ hx) (sub _ hy) (a.mono h))
    ⟨0,z,rfl,by rw [uz,l.fz]⟩ ⟨1,o,rfl,by rw [uo,l.fo]⟩ bd
  let μ : TwoIntervals.Profile 4 := fun i => if i.val < 2 then A else B
  refine ⟨μ,?_,by simp [μ],by simp [μ],?_⟩
  · intro i
    unfold μ
    split
    · exact ⟨pA,nA,tA⟩
    exact ⟨pB,nB,tB⟩
  intro i x hx
  unfold data μ pair
  split
  · simpa only [id_eq,uz,sub_zero,max_eq_right (a.bd x).1] using kA 0 z x hx
  simpa only [id_eq,uz,l.fz,sub_zero,max_eq_right (bd x hx).1] using kB 0 z x hx

lemma restrict_agree {T' : Finset ℝ} {F : Vec} {μ : TwoIntervals.Profile 4}
    (s : T ⊆ T') (sub : ∀ x ∈ T, u x ∈ S) (h : ∀ y ∈ S, F y = f y)
    (m : Agree T' u F μ) : Agree T u f μ := by
  intro i x hx
  rw [m _ _ (s hx)]
  simp [pair,h _ (sub _ hx)]

lemma leaf (l : Live R g S f) (a : Axis M u) (sub : ∀ x ∈ T, u x ∈ S)
    {μ : TwoIntervals.Profile 4} (hm : is_cake_profile μ) (m : Agree T u f μ)
    (t : ℕ → ℝ) (o : Fin k → Row) (all : ∀ j ≤ k, t j ∈ T)
    (c : ℕ) (w : rw_cake_envy_free_intervals c μ (.leaf k t o)) : False := by
  rw [rw_cake_envy_free_intervals] at w
  obtain ⟨b,e,r,_,ef⟩ := w
  let v : ℕ → ℝ := fun j => u (t j)
  have mem (j) (hj : j ≤ k) := sub _ (all j hj)
  have mon (i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) : v i ≤ v j := by
    apply a.mono
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (r j hj)
  have eq (i j : Row) (d : Vec) (ed : (if i.val < 2 then id else f) = d) :
      cake_piece_value μ k t o i j = score S (weight v o j) d := by
    rw [money _ _ mon mem]
    unfold cake_piece_value paid
    apply sum_congr rfl
    intro r _
    by_cases h : o r = j
    case neg => simp [h]
    simp only [if_pos h]
    change TwoIntervals.val μ i (t r,t (r.val+1)) = _
    rw [real_val hm,see,m _ _ (all _ r.isLt),m _ _ (all _ r.isLt.le)]
    subst d
    by_cases b : i.val < 2
    · simp only [pair,if_pos b,id_eq]
      exact max_eq_right (sub_nonneg.mpr (mon r (r.val+1) (Nat.le_succ _) r.isLt))
    simp only [pair,if_neg b]
    exact max_eq_right (sub_nonneg.mpr (l.inc.monotoneOn (mem _ r.isLt.le)
      (mem _ r.isLt) (mon r (r.val+1) (Nat.le_succ _) r.isLt)))
  refine impossible l (weight v o) (fun i x _ => (signs v o mon x).1 i)
    (fun i j ne x _ => (signs v o mon x).2 i j ne) ?_ ?_ ?_
  · intro d hd
    simp only [money v o mon mem]
    apply complete
    · simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl <;> simp [v,b,a.left 0 le_rfl,l.fz]
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl <;> simp [v,e,a.right,l.fo]
  · intro i h j
    simpa only [eq i j id (if_pos h),eq i i id (if_pos h)] using ef i j
  intro i h j
  simpa only [eq i j f (if_neg (not_lt.mpr h)),eq i i f (if_neg (not_lt.mpr h))] using ef i j


lemma observe (l : Live R g S f) (a : Axis M u) (sub : ∀ x ∈ T, u x ∈ S) (U : Finset ℝ) :
    ∃ S' F, Live R g S' F ∧ (∀ x ∈ T ∪ U, u x ∈ S') ∧
      (∀ μ, Agree (T ∪ U) u F μ → Agree T u f μ) ∧ (∀ y ∈ S, F y = f y) := by
  obtain ⟨S',F,d,e,b,q⟩ := extend l (U.image u) (by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact a.bd y)
  refine ⟨S',F,d,?_,fun _ => restrict_agree subset_union_left sub q,q⟩
  intro x hx
  rcases mem_union.mp hx with t|t
  · exact e (sub _ t)
  exact b (mem_image_of_mem _ t)

def admissible (M : Finset (ℝ × ℝ)) (R : Finset ℝ) :=
  ∀ x r : ℝ, (x,r) ∈ M → 0 ≤ r → r ≤ 1 → r ∈ R

lemma reply (l : Live R g S f) (a : Axis M u) (ad : admissible M R)
    (i : Row) (x r : ℝ) (allowed : i.val < 2 ∨ (x,r) ∈ M)
    (ok : x ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1-pair u f i x) :
    ∃ y, x ≤ y ∧ y ≤ 1 ∧ ∀ F : Vec, (∀ t ∈ S, F t = f t) →
      max 0 (pair u F i y - pair u F i x) = r := by
  obtain ⟨hx,hr,le⟩ := ok
  by_cases hi : i.val < 2
  · simp only [pair,if_pos hi] at le
    obtain ⟨y,⟨xy,yo⟩,val⟩ := intermediate_value_Icc hx a.cont.continuousOn
      (show u x+r ∈ Set.Icc (u x) (u 1) from ⟨le_add_of_nonneg_right hr,by rw [a.right]; linarith⟩)
    refine ⟨y,xy,yo,fun F _ => ?_⟩
    simp [pair,hi,val,max_eq_right hr]
  have mem := allowed.resolve_left hi
  simp only [pair,if_neg hi] at le
  rcases a.front _ _ mem with z|o
  · rw [z,l.fz,sub_zero] at le
    have e := ad x r mem hr le
    have b := l.bd _ (l.mark _ e)
    obtain ⟨y,⟨xy,yo⟩,val⟩ := intermediate_value_Icc hx a.cont.continuousOn
      (show g r ∈ Set.Icc (u x) (u 1) from by rw [z,a.right]; exact b)
    refine ⟨y,xy,yo,fun F q => ?_⟩
    simp only [pair,if_neg hi,val,z,q _ (l.mark _ e),q _ l.z,l.back _ e,l.fz,sub_zero,max_eq_right hr]
  rw [o,l.fo] at le
  exact ⟨x,le_rfl,hx,fun F _ => by rw [sub_self,max_self]; linarith⟩

lemma adversary (p : RwCakeProtocol 4) (allow : cake_cuts_from M p) (a : Axis M u)
    (ad : admissible M R) (l : Live R g S f) (z : 0 ∈ T) (o : 1 ∈ T)
    (sub : ∀ x ∈ T, u x ∈ S) :
    ∃ μ : TwoIntervals.Profile 4, is_cake_profile μ ∧ μ 0 = μ 1 ∧ μ 2 = μ 3 ∧ Agree T u f μ ∧
      ∀ c, ¬rw_cake_envy_free_intervals c μ p := by
  classical
  induction p generalizing T S f with
  | leaf k t owner =>
    obtain ⟨U,F,d,b,e,_⟩ := observe l a sub ((range (k+1)).image t)
    obtain ⟨μ,hm,p,q,m⟩ := realize d a (mem_union_left _ z) (mem_union_left _ o) b
    exact ⟨μ,hm,p,q,e _ m,leaf d a b hm m t owner
      (fun j hj => mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))))⟩
  | eval i x y next ih =>
    rw [cake_cuts_from] at allow
    obtain ⟨U,F,d,b,e,_⟩ := observe l a sub {x,y}
    let r := max 0 (pair u F i y - pair u F i x)
    obtain ⟨μ,hm,p,q,m,w⟩ := ih r (allow r) d (mem_union_left _ z) (mem_union_left _ o) b
    refine ⟨μ,hm,p,q,e _ m,fun c h => w c ?_⟩
    have eq : (μ i).real (Set.Icc x y) = r := by
      change TwoIntervals.val μ i (x,y) = _
      rw [real_val hm,see,m _ _ (by simp),m _ _ (by simp)]
    rwa [rw_cake_envy_free_intervals,eq] at h
  | cut i x r next ih =>
    rw [cake_cuts_from] at allow
    obtain ⟨U,F,d,b,e,_⟩ := observe l a sub {x}
    by_cases h : x ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1-pair u F i x
    · obtain ⟨y,xy,yo,eq⟩ := reply d a ad i x r allow.1 h
      obtain ⟨V,H,k,s,t,hf⟩ := observe d a b {y}
      obtain ⟨μ,hm,p,q,m,w⟩ := ih (some y) (allow.2 _) k
        (mem_union_left _ (mem_union_left _ z)) (mem_union_left _ (mem_union_left _ o)) s
      refine ⟨μ,hm,p,q,e _ (t _ m),fun c j => w c ?_⟩
      rw [rw_cake_envy_free_intervals] at j
      refine j.1 y xy yo ?_
      change TwoIntervals.val μ i (x,y) = _
      rw [real_val hm,see,m _ _ (by simp),m _ _ (by simp)]
      exact eq H hf
    obtain ⟨μ,hm,p,q,m,w⟩ := ih none (allow.2 _) d (mem_union_left _ z) (mem_union_left _ o) b
    refine ⟨μ,hm,p,q,e _ m,fun c j => w c ?_⟩
    rw [rw_cake_envy_free_intervals] at j
    apply j.2
    apply (no_answer hm i x r).mpr
    rwa [m _ _ (by simp)]

end
end CakeCutList

theorem cake_one_sided_cut_menu_obstruction (M : Finset (ℝ × ℝ)) (p : RwCakeProtocol 4)
    (h : cake_cuts_from M p) :
    ∃ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ ∧ μ 0 = μ 1 ∧ μ 2 = μ 3 ∧
      ∀ c : ℕ, ¬ rw_cake_envy_free_intervals c μ p := by
  classical
  let R := insert (0:ℝ) (insert 1 ((M.image Prod.snd).filter (fun r => 0 ≤ r ∧ r ≤ 1)))
  have ad : CakeCutList.admissible M R := by
    intro x r b hr ro
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(x,r),b,rfl⟩,hr,ro⟩))
  obtain ⟨g,m⟩ := CakeCutList.marks (R:=R) (by simp [R]) (by simp [R]) (by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_filter] at hr
    rcases hr with rfl|rfl|q
    · simp
    · simp
    exact q.2)
  obtain ⟨f,l⟩ := CakeCutList.start m
  obtain ⟨u,a⟩ := CakeCutList.squeeze M
  obtain ⟨μ,hm,b,c,_,w⟩ := CakeCutList.adversary p h a ad l (T:={0,1})
    (by simp) (by simp) (by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · rw [a.left 0 le_rfl]
        exact l.z
      rw [a.right]
      exact l.o)
  exact ⟨μ,hm,b,c,w⟩
