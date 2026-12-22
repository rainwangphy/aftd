import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitSecondPartition
import AFTD.Kb.GameTheoryEconomics.EpmmsFailureIffDoubleSplit
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitTrappedExists
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.EpmmsNoReverseHard
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M

/-!
# epmms_repeated_trap

Topic: fair_division   Node: bfba7dbb9a66

Provenance: helper lemma. Bottleneck of OP-3130 by insertion. Compare arXiv:2612.06515 Section 6, arXiv:2612.28336 Section 3 and the three-way maximin example of arXiv:2104.04977.

Some four-voter instance with nonnegative additive valuations has a voter trapped on split pieces X,Y with the additional condition of epmms_split_second_partition. Either there is a pair of mutually crossing hard partitions holding out Y or a hard partition holding out X and failure of the filling conditions for every division of the two original bundles.
-/

set_option maxHeartbeats 1500000
open E3130 E3130.Spare E3130.Obstacle E3130.Turn Finset
namespace E3130.Grid
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a : Fin 4}
abbrev Cell := Fin 3 × Fin 3
def index (m : ℕ) : Fin m ⊕ Cell ≃ Fin (m+9) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
def cut (P : Goods (m+9)) : Goods m :=
  univ.filter fun g => (index m) (.inl g) ∈ P
noncomputable def fill (A : Goods m) (s : Cell → Prop) : Goods (m+9) := by
  classical
  exact univ.filter fun g => Sum.elim (fun i => i ∈ A) s ((index m).symm g)
noncomputable def extend (u : Fin 4 → Fin m → ℝ) (a : Fin 4) (i : Fin (m+9)) : ℝ :=
  Sum.elim (u a) (fun _ => 0) ((index m).symm i)
variable {A B X Y : Goods m} {P Q R S : Goods (m+9)} {s t : Cell → Prop}

@[simp] lemma memCut {g : Fin m} : g ∈ cut P ↔ (index m) (.inl g) ∈ P := by
  simp [cut]
@[simp] lemma orig {g : Fin m} : (index m) (.inl g) ∈ fill A s ↔ g ∈ A := by
  simp [fill]
@[simp] lemma extra {g : Cell} : (index m) (.inr g) ∈ fill A s ↔ s g := by
  simp [fill]
@[simp] lemma retract (A : Goods m) (s : Cell → Prop) : cut (fill A s) = A := by
  ext g
  simp
lemma nonneg (hu : ∀ k g, 0 ≤ u k g) : ∀ k g, 0 ≤ extend u k g := by
  intro k g
  obtain ⟨i,rfl⟩ := (index m).surjective g
  cases i <;> simp [extend,hu]
lemma cutDj (h : Disjoint P Q) : Disjoint (cut P) (cut Q) :=
  disjoint_left.mpr fun _ p q => disjoint_left.mp h (memCut.mp p) (memCut.mp q)
lemma cutFour (h : four P Q R S) : four (cut P) (cut Q) (cut R) (cut S) := by
  intro g
  simpa only [memCut] using h ((index m) (.inl g))
lemma fillFour (h : four A B X Y) (s t w : Cell → Prop)
    [DecidablePred s] [DecidablePred t] [DecidablePred w]
    (e : ∀ i, (if s i then 1 else 0 : ℕ) + (if t i then 1 else 0) +
        (if w i then 1 else 0) = 1) :
    four (fill A s) (fill B t) (fill X w) (fill Y (fun _ => False)) := by
  intro g
  obtain ⟨i,rfl⟩ := (index m).surjective g
  cases i with
  | inl i => simpa using h i
  | inr i => simpa using e i

lemma price (u : Fin 4 → Fin m → ℝ) (a : Fin 4) (P : Goods (m+9)) :
    worth (extend u a) P = worth (u a) (cut P) := by
  symm
  unfold worth additive_valuation
  apply sum_bij_ne_zero fun i _ _ => (index m) (.inl i)
  · exact fun _ h _ => memCut.mp h
  · intro i _ _ j _ _ e
    exact Sum.inl.inj ((index m).injective e)
  · intro j h ne
    obtain ⟨i,rfl⟩ := (index m).surjective j
    cases i with
    | inl i => exact ⟨i,memCut.mpr h,by simpa [extend] using ne,rfl⟩
    | inr i => simp [extend] at ne
  · intros
    simp [extend]

lemma behind (h : A ⊆ cut P) : fill A (fun _ => False) ⊆ P := by
  intro j hj
  obtain ⟨i,rfl⟩ := (index m).surjective j
  cases i with
  | inl i => exact memCut.mp (h (orig.mp hj))
  | inr i => simp at hj

@[simp] lemma cutDiff : cut (P \ Q) = cut P \ cut Q := by ext i; simp
@[simp] lemma cutAdd : cut (P ∪ Q) = cut P ∪ cut Q := by ext i; simp

lemma compare (d : Disjoint P Q) (h : ok (extend u a) P Q) : ok (u a) (cut P) (cut Q) := by
  by_contra bad
  obtain ⟨V,v,W,w,p,q⟩ := (epmms_failure_iff_double_split _ _ _ (cutDj d)).mp bad
  apply (epmms_failure_iff_double_split _ _ _ d).mpr _ h
  exact ⟨_,behind v,_,behind w,by simpa only [price,retract] using p,
    by simpa only [price,cutDiff,retract] using q⟩

lemma accepts (hu : ∀ k g, 0 ≤ u k g) (h : takes (extend u) a P) : takes u a (cut P) := by
  obtain ⟨x,⟨dj,cv⟩,b,rfl,test⟩ := h
  refine ⟨fun j => cut (x j),⟨fun _ _ n => cutDj (dj _ _ n),?_⟩,b,rfl,?_⟩
  · ext i
    have h : (index m) (.inl i) ∈ univ.biUnion x := cv.symm ▸ mem_univ _
    simpa using h
  intro j
  by_cases e : b = j
  · subst j
    unfold ok
    rw [union_idempotent]
    haveI : Nonempty {T : Goods m // T ⊆ cut (x b)} := ⟨⟨∅,empty_subset _⟩⟩
    apply ciSup_le
    intro T
    have t : worth (u a) (cut (x b) \ T) + worth (u a) T = worth (u a) (cut (x b)) :=
      sum_sdiff T.property
    change min (worth (u a) T) (worth (u a) (cut (x b) \ T)) ≤ worth (u a) (cut (x b))
    have z : 0 ≤ worth (u a) (cut (x b) \ T) := sum_nonneg fun i _ => hu a i
    exact min_le_of_left_le (by linarith)
  exact compare (dj b j e) (test j)

lemma projectDouble (hu : ∀ k g, 0 ≤ u k g) (d : double (extend u) a P) :
    double u a (cut P) := by
  obtain ⟨V,W,dj,rfl,l,r⟩ := d
  exact ⟨_,_,cutDj dj,cutAdd.symm,accepts hu l,accepts hu r⟩
lemma impossible (hu : ∀ k g, 0 ≤ u k g) (s t : Cell → Prop) (d : ¬double u a (A ∪ B)) :
    ¬double (extend u) a (fill A s ∪ fill B t) := by
  intro w
  apply d
  simpa using projectDouble hu w
lemma negative (hu : ∀ k g, 0 ≤ u k g) (s : Cell → Prop) (d : ¬takes u a A) :
    ¬takes (extend u) a (fill A s) := by
  intro w
  apply d
  simpa using accepts hu w

def stripe (f : Cell → Fin 3) (k : Fin 3) (i : Cell) := f i = k
noncomputable abbrev clean (A : Goods m) := fill A (fun _ => False)
lemma stripes (d : four A B X Y) (f : Cell → Fin 3) :
    four (fill A (stripe f 0)) (fill B (stripe f 1)) (fill X (stripe f 2)) (clean Y) := by
  unfold clean stripe
  apply fillFour d
  intro i
  generalize f i = j
  fin_cases j <;> decide

lemma stayHard (hu : ∀ k g, 0 ≤ u k g) (d : hardAt u a A B X Y)
    (f : Cell → Fin 3) :
    hardAt (extend u) a (fill A (stripe f 0)) (fill B (stripe f 1))
      (fill X (stripe f 2)) (clean Y) := by
  obtain ⟨h,p,q,y,r,v⟩ := d
  exact ⟨stripes h f,negative hu _ p,negative hu _ q,negative hu _ y,
    impossible hu _ _ r,impossible hu _ _ v⟩

lemma rowCol (i j : Fin 3) (A B : Goods m) :
    ¬Disjoint (fill A (stripe Prod.fst i)) (fill B (stripe Prod.snd j)) :=
  fun d => disjoint_left.mp d ((extra (g := (i,j))).mpr rfl) (extra.mpr rfl)

lemma repeatHard (hu : ∀ k g, 0 ≤ u k g) (d : hardAt u a A B X Y) :
    crossHard (extend u) a (clean Y) := by
  refine ⟨_,_,_,_,_,_,stayHard hu d Prod.fst,stayHard hu d Prod.snd,
    ⟨rowCol _ _ _ _,rowCol _ _ _ _,rowCol _ _ _ _⟩,
    ⟨rowCol _ _ _ _,rowCol _ _ _ _,rowCol _ _ _ _⟩,
    ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals exact fun h => rowCol _ _ _ _ h.symm

lemma liftAcross (d : across (cut P) (cut Q) (cut R) (cut S)) : across P Q R S :=
  ⟨fun h => d.1 (cutDj h),fun h => d.2.1 (cutDj h),fun h => d.2.2 (cutDj h)⟩
lemma projectDraw (hu : ∀ k g, 0 ≤ u k g) (d : drawn (extend u) a S (clean Y) P Q) :
    drawn u a (cut S) Y (cut P) (cut Q) := by
  exact ⟨by simpa only [clean,retract] using cutFour d.1,accepts hu d.2.1,accepts hu d.2.2⟩
lemma liftHits (hu : ∀ k g, 0 ≤ u k g) (d : E3130.Obstacle.hits u a (cut S) Y (cut P)) :
    E3130.Obstacle.hits (extend u) a S (clean Y) P := fun _ _ r => liftAcross (d _ _ (projectDraw hu r))

lemma more (hu : ∀ k g, 0 ≤ u k g) (d : trapped u a X Y) : repeated (extend u) := by
  obtain ⟨⟨A,B,h,x,y,yx,xa,xb,⟨C,D,E,hard⟩,ax,bx,cross⟩,_,test,must⟩ := d
  let L := fill A (stripe Prod.fst 0)
  let M := fill B (stripe Prod.fst 1)
  let S := fill X (stripe Prod.fst 2)
  have ls : cut L = A := retract _ _
  have ms : cut M = B := retract _ _
  have ss : cut S = X := retract _ _
  have ys : cut (clean Y) = Y := retract _ _
  have z : four L M S (clean Y) := stripes h _
  have yp : worth (extend u a) (clean Y) ≤ worth (extend u a) S := by
    rwa [price,price,ss,ys]
  have lp : worth (extend u a) S ≤ worth (extend u a) L := by rwa [price,price,ss,ls]
  have mp : worth (extend u a) S ≤ worth (extend u a) M := by rwa [price,price,ss,ms]
  refine ⟨a,S,clean Y,⟨⟨L,M,z,negative hu _ x,negative hu _ y,yp,lp,mp,
    ⟨_,_,_,stayHard hu hard Prod.fst⟩,impossible hu _ _ ax,impossible hu _ _ bx,?_⟩,?_,?_,?_⟩,
    .inl (repeatHard hu hard)⟩
  · intro P Q R p l m r
    have g := cutFour p
    rw [ys] at g
    have t := cross _ _ _ g (accepts hu l) (accepts hu m) (accepts hu r)
    rw [← ls,← ms,← ss] at t
    exact t.imp liftAcross liftAcross
  · have e : indexed (0 : Fin 4) 1 2 3 := by unfold indexed; decide
    obtain ⟨P,Q,dj,eq,l,r⟩ := upperPair (nonneg hu) e a z lp mp (yp.trans lp) (yp.trans mp)
    exact ⟨_,_,z.replace dj eq,l,r⟩
  · intro P Q p
    have g := projectDraw hu p
    rw [ss] at g
    obtain ⟨l,v,w⟩ := test _ _ g
    refine ⟨by rwa [price,price,ss],fun f => v ?_,fun f => w ?_⟩
    · simpa only [cutAdd,ss] using projectDouble hu f
    simpa only [cutAdd,ys] using projectDouble hu f
  intro P Q R p l m r
  have g := cutFour p
  rw [ys] at g
  have t := must _ _ _ g (accepts hu l) (accepts hu m) (accepts hu r)
  rw [← ss] at t
  exact t.imp (liftHits hu) (liftHits hu)
end E3130.Grid

theorem epmms_repeated_trap : (∃ (m : ℕ) (u : Fin 4 → Fin m → ℝ), (∀ k g, 0 ≤ u k g) ∧ E3130.Turn.repeated u) := by
  obtain ⟨m,u,hu,a,X,Y,d⟩ := epmms_split_trapped_exists
  exact ⟨m+9,E3130.Grid.extend u,E3130.Grid.nonneg hu,E3130.Grid.more hu d⟩
