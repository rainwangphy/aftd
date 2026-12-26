import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NotEpmmsOneSpareManyRejected

/-!
# epmms_private_joint_reinsertion_losses

Topic: fair_division   Node: f881f0de3a94

Provenance: helper lemma. OP-3130, IN-2836. Helper for the abandoned private-bundle deletion argument. Four-type count model as in not_epmms_one_spare_many_rejected, with variable prices. Experiments 72205, 72206, 79973 and 79977. Compare the failure of no-regret in arXiv:2612.06515, Appendix A.

In the four-good-type count model, take multiplicities (5,4,4,4) and five price rows (26,25,22,10), (25,20,13,11), (15,11,10,7), and two copies of (23,18,3,1). Only the first voter accepts X = (0,2,1,0), and only the second accepts Y = (0,2,0,2). Upon allocating either bundle or both to their owners, each copy of the last row has a residual accepted bundle that fails acceptance in the full instance. Nevertheless there is a full allocation using X and Y in which each voter accepts her bundle. Acceptance requires dividing the remaining counts into as many satisfactory parts as there are other voters.
-/

set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
open E3130.CountSpare
namespace E3130.PrivateLoss
def pool : Batch := ⟨5,4,4,4⟩
def first : Batch := ⟨26,25,22,10⟩
def second : Batch := ⟨25,20,13,11⟩
def third : Batch := ⟨15,11,10,7⟩
def twice : Batch := ⟨23,18,3,1⟩
def X : Batch := ⟨0,2,1,0⟩
def Y : Batch := ⟨0,2,0,2⟩
def dot (v a : Batch) := v.t*a.t + v.n*a.n + v.s*a.s + v.r*a.r
def box (a : Batch) : List Batch :=
  (List.range (a.t+1)).flatMap fun i => (List.range (a.n+1)).flatMap fun j =>
    (List.range (a.s+1)).flatMap fun k => (List.range (a.r+1)).map fun l => ⟨i,j,k,l⟩

lemma box_spec (a b : Batch) : b ∈ box a ↔ fits b a := by
  cases b
  simp [box,fits]

-- A better split exists precisely when a subbatch has value strictly
-- between the two given values.
abbrev good (v a b : Batch) :=
  ∀ z ∈ box (add a b), dot v z ≤ dot v a ∨ dot v b ≤ dot v z

def accepts (v a inventory : Batch) (k : ℕ) :=
  ∃ l : List Batch, l.length = k ∧ add a (total l) = inventory ∧ ∀ b ∈ l, good v a b

def loss (v d : Batch) (k : ℕ) :=
  ∃ rest a, add d rest = pool ∧ accepts v a rest k ∧ ¬ accepts v a pool 4

def remainder (a : Batch) : Batch :=
  ⟨pool.t-a.t,pool.n-a.n,pool.s-a.s,pool.r-a.r⟩

abbrev checkPrices (v a w : Batch) (limit : ℕ) (cuts : List Batch) :=
  dot w a + 4 * limit < dot w pool ∧
  ∀ b ∈ box (remainder a), dot w b ≤ limit ∨ ∃ z ∈ cuts,
    z.t ≤ a.t+b.t ∧ z.n ≤ a.n+b.n ∧ z.s ≤ a.s+b.s ∧ z.r ≤ a.r+b.r ∧
    dot v a < dot v z ∧ dot v z < dot v b

lemma dot_add (v a b : Batch) : dot v (add a b) = dot v a + dot v b := by
  unfold add dot
  dsimp
  ring

lemma contained {l : List Batch} {b : Batch} (h : b ∈ l) : fits b (total l) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.mem_cons] at h
    rcases h with rfl|t
    · simp [fits,total,add]
    have := ih t
    simp only [total,add,fits] at this ⊢
    omega

lemma cost_bound {l : List Batch} {w : Batch} {limit : ℕ}
    (h : ∀ b ∈ l, dot w b ≤ limit) : dot w (total l) ≤ l.length * limit := by
  induction l with
  | nil => simp [total,dot]
  | cons a l ih =>
    have r := ih fun b m => h b (List.mem_cons_of_mem _ m)
    have s := h a List.mem_cons_self
    rw [total,dot_add,List.length_cons,Nat.succ_mul]
    omega

lemma negative (v a w : Batch) (limit : ℕ) (cuts : List Batch)
    (h : checkPrices v a w limit cuts) : ¬ accepts v a pool 4 := by
  rintro ⟨l,hl,eq,hg⟩
  have p : ∀ b ∈ l, dot w b ≤ limit := by
    intro b m
    have sub : b ∈ box (remainder a) := by
      have rem : remainder a = total l := by
        unfold remainder
        rw [← eq]
        cases t : total l
        simp [add]
      rw [box_spec,rem]
      exact contained m
    rcases h.2 b sub with e|⟨z,_,k1,k2,k3,k4,lt,gt⟩
    · exact e
    have k : z ∈ box (add a b) := (box_spec _ _).mpr ⟨k1,k2,k3,k4⟩
    exact ((hg b m z k).elim lt.not_ge gt.not_ge).elim
  have d := cost_bound p
  rw [hl] at d
  have t := h.1
  rw [← eq,dot_add] at t
  omega

lemma firstY : ¬ accepts first Y pool 4 := by
  apply negative _ _ ⟨3,2,2,1⟩ 7 [⟨1,1,0,2⟩,⟨0,2,1,0⟩]
  decide +kernel
lemma secondX : ¬ accepts second X pool 4 := by
  apply negative _ _ ⟨2,1,1,1⟩ 4 [⟨1,1,1,0⟩,⟨0,1,1,2⟩,⟨0,1,3,0⟩]
  decide +kernel
lemma thirdX : ¬ accepts third X pool 4 := by
  apply negative _ _ ⟨2,1,1,1⟩ 4 [⟨1,1,1,0⟩,⟨0,1,1,2⟩,⟨0,1,3,0⟩]
  decide +kernel
lemma thirdY : ¬ accepts third Y pool 4 := by
  apply negative _ _ ⟨3,2,2,1⟩ 7 [⟨1,2,0,0⟩,⟨0,2,1,1⟩]
  decide +kernel
lemma twiceX : ¬ accepts twice X pool 4 := by
  apply negative _ _ ⟨1,0,0,0⟩ 1 [⟨1,1,0,0⟩]
  decide +kernel
lemma twiceY : ¬ accepts twice Y pool 4 := by
  apply negative _ _ ⟨1,0,0,0⟩ 1 [⟨1,1,0,0⟩]
  decide +kernel

lemma afterX : loss twice X 3 := by
  refine ⟨⟨5,2,3,4⟩,⟨1,0,3,4⟩,rfl,⟨[⟨2,0,0,0⟩,⟨2,0,0,0⟩,⟨0,2,0,0⟩],?_⟩,?_⟩
  · decide +kernel
  apply negative _ _ ⟨1,1,1,0⟩ 2 [⟨1,1,0,0⟩,⟨2,0,0,0⟩,⟨0,2,0,1⟩]
  decide +kernel

lemma afterY : loss twice Y 3 := by
  refine ⟨⟨5,2,4,2⟩,⟨1,0,4,1⟩,rfl,⟨[⟨2,0,0,0⟩,⟨2,0,0,0⟩,⟨0,2,0,1⟩],?_⟩,?_⟩
  · decide +kernel
  apply negative _ _ ⟨6,5,0,2⟩ 12 [⟨1,1,0,0⟩,⟨1,0,4,2⟩,⟨2,0,0,0⟩]
  decide +kernel

lemma afterBoth : loss twice (add X Y) 2 := by
  refine ⟨⟨5,0,3,2⟩,⟨1,0,3,2⟩,rfl,⟨[⟨2,0,0,0⟩,⟨2,0,0,0⟩],?_⟩,?_⟩
  · decide +kernel
  apply negative _ _ ⟨1,1,1,0⟩ 2 [⟨1,1,0,0⟩,⟨2,0,0,0⟩,⟨0,2,0,0⟩]
  decide +kernel
end E3130.PrivateLoss
open E3130.PrivateLoss

theorem epmms_private_joint_reinsertion_losses :
    accepts first X pool 4 ∧ ¬ accepts second X pool 4 ∧ ¬ accepts third X pool 4 ∧
    ¬ accepts twice X pool 4 ∧ accepts second Y pool 4 ∧ ¬ accepts first Y pool 4 ∧
    ¬ accepts third Y pool 4 ∧ ¬ accepts twice Y pool 4 ∧
    loss twice X 3 ∧ loss twice Y 3 ∧ loss twice (add X Y) 2 ∧
    ∃ a b c, total [X,Y,a,b,c] = pool ∧ accepts third a pool 4 ∧
      accepts twice b pool 4 ∧ accepts twice c pool 4 := by
  refine ⟨?_,secondX,thirdX,twiceX,?_,firstY,thirdY,twiceY,afterX,afterY,afterBoth,
    ⟨0,0,3,1⟩,⟨2,0,0,0⟩,⟨3,0,0,1⟩,rfl,?_,?_,?_⟩
  · exact ⟨[⟨2,0,0,2⟩,⟨2,0,0,2⟩,⟨1,1,1,0⟩,⟨0,1,2,0⟩],by decide +kernel⟩
  · exact ⟨[⟨2,0,1,0⟩,⟨2,0,1,0⟩,⟨1,2,0,0⟩,⟨0,0,2,2⟩],by decide +kernel⟩
  · exact ⟨[⟨2,0,1,0⟩,⟨2,0,0,1⟩,⟨1,2,0,0⟩,⟨0,2,0,2⟩],by decide +kernel⟩
  · exact ⟨[⟨3,0,0,0⟩,⟨0,3,0,0⟩,⟨0,1,4,4⟩,⟨0,0,0,0⟩],by decide +kernel⟩
  exact ⟨[⟨2,2,0,0⟩,⟨0,2,4,3⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩],by decide +kernel⟩
