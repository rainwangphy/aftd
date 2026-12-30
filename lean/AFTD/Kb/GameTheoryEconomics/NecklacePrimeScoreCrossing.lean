import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklacePrimeTransitionChain
import AFTD.Kb.GameTheoryEconomics.NecklacePrimeContinuousScores
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.NecklacePrimeLabelChain

/-!
# necklace_prime_score_crossing

Topic: fair_division   Node: 50f2f50c7d50

Provenance: helper lemma. OP-3243, arXiv:2612.09956 Section 6.2. Parameter version of prime-recipient score equalization for the separation argument.

Let p be prime, k positive and n the number of ordered beads. Let k continuous real scores depend jointly on a real parameter and a real n-vector. Suppose score zero is at most −1 at parameter zero and at least 1 at parameter one, for every input vector. There is a parameter r between zero and one inclusive and a nonnegative p by n matrix with unit column sums on whose rows all k scores at r are constant across the rows, with score zero vanishing there. Every assignment taking each bead b to a row i with positive matrix entry in position (i,b) uses at most (p−1)k transitions on the open line.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
namespace NeckCross
open Finset NeckGrid
noncomputable section
variable {p n k N m : ℕ} [NeZero p] [NeZero k]
abbrev Fn (n k : ℕ) := Fin k → ℝ × (Fin n → ℝ) → ℝ
abbrev Mark (p k : ℕ) := Option (Fin k × Fin p) × Bool

def works (f : Fn n k) (r ε : ℝ) (y : Fin p → Fin n → ℝ) (q : Mark p k) : Prop :=
  match q.1 with
  | some z => ∃ j, f z.1 (r,y j) + ε ≤ f z.1 (r,y z.2)
  | none => if q.2 then ∀ i, ε ≤ f 0 (r,y i) else ∀ i, f 0 (r,y i) ≤ -ε

lemma gap (f : Fn n k) (cf : ∀ a, Continuous (f a))
    (hn : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ space n p N, ¬
      ((∀ a i j, f a (r,y i) = f a (r,y j)) ∧ ∀ i, f 0 (r,y i) = 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ space n p N, ∃ q, works f r ε y q := by
  let T := Fin k × Fin p × Fin p
  let w (z : T) (x : ℝ × (Fin p → Fin n → ℝ)) :=
    f z.1 (x.1,x.2 z.2.1) - f z.1 (x.1,x.2 z.2.2)
  have hne : (univ : Finset T).Nonempty := univ_nonempty
  let u := fun x => univ.sup' hne (fun z => w z x)
  have cu : Continuous u := by
    exact Continuous.finset_sup'_apply (f := w) hne fun z _ =>
      ((cf _).comp (by fun_prop)).sub ((cf _).comp (by fun_prop))
  let g := fun x => max (u x) |f 0 (x.1,x.2 0)|
  have cg : Continuous g := cu.max ((cf 0).comp (by fun_prop)).abs
  let S := Set.Icc (0:ℝ) 1 ×ˢ space n p N
  have ne : S.Nonempty := Set.Nonempty.prod ⟨0,le_rfl,zero_le_one⟩ NeckGrid.nonempty
  have kc : IsCompact S := isCompact_Icc.prod NeckGrid.compact
  obtain ⟨v,hv,hm⟩ := kc.exists_isMinOn ne cg.continuousOn
  have pos : 0 < g v := by
    by_contra! he
    obtain ⟨hu,hh⟩ := max_le_iff.mp he
    have le (a i j) : f a (v.1,v.2 i) ≤ f a (v.1,v.2 j) := by
      apply sub_nonpos.mp
      exact le_trans (show w (a,i,j) v ≤ u v from le_sup' (fun z => w z v) (mem_univ _)) hu
    have eq := fun a i j => le_antisymm (le a i j) (le a j i)
    exact hn _ hv.1 _ hv.2 ⟨eq,fun i => (eq _ _ 0).trans (abs_nonpos_iff.mp hh)⟩
  let ε := min 1 (g v/2)
  refine ⟨ε,by dsimp [ε]; positivity,min_le_left _ _,?_⟩
  intro r hr y hy
  have h : 2*ε ≤ max (u (r,y)) |f 0 (r,y 0)| :=
    le_trans (by have := min_le_right (1:ℝ) (g v/2); dsimp [ε]; linarith : 2*ε ≤ g v)
      (hm (show (r,y) ∈ S from ⟨hr,hy⟩))
  by_cases he : ε ≤ u (r,y)
  · obtain ⟨⟨a,i,j⟩,_,eq⟩ := exists_mem_eq_sup' hne (fun z => w z (r,y))
    exact ⟨(some (a,i),false),j,le_sub_iff_add_le'.mp (he.trans_eq eq)⟩
  have lt (i j) : f 0 (r,y i) - f 0 (r,y j) < ε := by
    exact lt_of_le_of_lt (show w (0,i,j) (r,y) ≤ u (r,y) from
      le_sup' (fun z => w z (r,y)) (mem_univ _)) (lt_of_not_ge he)
  have ep : 0 < ε := by dsimp [ε]; positivity
  have l := (le_max_iff.mp h).resolve_left (by linarith)
  rcases le_abs.mp l with z|z
  · refine ⟨(none,true),?_⟩
    change ∀ i, ε ≤ f 0 (r,y i)
    intro i
    linarith [lt 0 i]
  · refine ⟨(none,false),?_⟩
    change ∀ i, f 0 (r,y i) ≤ -ε
    intro i
    linarith [lt i 0]

def time (m j : ℕ) : ℝ := (j : ℝ)/m
lemma time0 (m : ℕ) : time m 0 = 0 := by simp [time]
lemma time1 (hm : 0 < m) : time m m = 1 := div_self (by positivity)
lemma time_mem (j : ℕ) (hj : j ≤ m) : time m j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by dsimp [time]; positivity, div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)⟩

def score (f : Fn n k) (m : ℕ) (σ : Fin (n*m) → Fin p)
    (j : ℕ) (i : Fin p) (a : Fin k) : ℝ := f a (time m j,x (n := n) (m := m) σ i)

def Close (p m N : ℕ) [NeZero p] (f : Fn n k) (ε : ℝ) :=
  ∀ (s t : Supp p (n*m)) (j l : ℕ), small N s → small N t → (s ≤ t ∨ t ≤ s) →
    j ≤ m → l ≤ m → j ≤ l+1 → l ≤ j+1 →
    ∀ σ τ : Fin (n*m) → Fin p, (∀ b, σ b ∈ s b) → (∀ b, τ b ∈ t b) →
    ∀ i a, |score f m σ j i a - score f m τ l i a| < ε/2

lemma mesh (p : ℕ) [NeZero p] (f : Fn n k) (cf : ∀ a, Continuous (f a))
    (hn : 0 < n) (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ m : ℕ, 0 < m ∧ 3*N+1 < n*m ∧ Close p m N f ε := by
  let g (y : ℝ × (Fin n → ℝ)) (a : Fin k) := f a y
  have cg : Continuous g := continuous_pi cf
  let A := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0 : Fin n → ℝ) 1
  have hc : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have uc := hc.uniformContinuousOn_of_continuous cg.continuousOn
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp uc (ε/2) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (((3*N+1:ℕ):ℝ)/δ) ((3*N+1:ℕ):ℝ))
  obtain ⟨hlo,hm'⟩ := max_lt_iff.mp hm
  have hmn : 3*N+1 < m := by exact_mod_cast hm'
  have pos : 0 < m := by omega
  have hle : ((3*N+1:ℕ):ℝ)/m < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rwa [div_lt_iff₀ hd,mul_comm (m:ℝ)] at hlo
  have memI (σ : Fin (n*m) → Fin p) (i : Fin p) (j) (hj : j ≤ m) :
      (time m j,x (n := n) (m := m) σ i) ∈ A :=
    ⟨time_mem j hj,fun b => (bound σ i b).1,fun b => (bound σ i b).2⟩
  refine ⟨m,pos,hmn.trans_le (by simpa using Nat.mul_le_mul_right m hn),?_⟩
  intro s t j l hs ht hst hj hl hjl hlj σ τ hσ hτ i a
  have hdist := near hs ht pos hst hσ hτ i δ hd hle
  have dt : dist (time m j) (time m l) < δ := by
    rw [Real.dist_eq]
    unfold time
    rw [← sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ m)]
    apply lt_of_le_of_lt _ hle
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le]
    push_cast
    have e : (j:ℝ) ≤ l+1 := by exact_mod_cast hjl
    have e' : (l:ℝ) ≤ j+1 := by exact_mod_cast hlj
    constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) N)]
  have h := hδ _ (memI σ i j hj) _ (memI τ i l hl)
    (by rw [Prod.dist_eq]; exact max_lt dt hdist)
  unfold score
  rw [← Real.dist_eq]
  exact lt_of_le_of_lt (dist_le_pi_dist (g (time m j,x (n:=n) (m:=m) σ i))
    (g (time m l,x (n:=n) (m:=m) τ i)) a) h


def rotate (a : Fin p) (q : Mark p k) : Mark p k :=
  (q.1.map (fun z => (z.1,z.2+a)),q.2)

lemma label {B : Supp p n → Mark p k → Prop}
    (hn : 3*N+1 < n)
    (existsB : ∀ s, small N s → ∃ z, B s z)
    (equiv : ∀ a s z, B s z → B (spin a s) (rotate a z)) :
    ∃ c : Supp p n → Mark p k, ∀ s, small N s →
      B s (c s) ∧ ∀ a, c (spin a s) = rotate a (c s) := by
  classical
  let pick (s : Supp p n) : Mark p k :=
    if h : small N s then (existsB s h).choose else (none,false)
  let base (s : Supp p n) := spin (-anchor s) s
  refine ⟨fun s => rotate (anchor s) (pick (base s)),?_⟩
  intro s hs
  have hbase : small N (base s) := spin_small _ hs
  have hb : B (base s) (pick (base s)) := by
    simp only [pick,dif_pos hbase]; exact (existsB _ hbase).choose_spec
  constructor
  · have he : spin (anchor s) (base s) = s := by
      funext b; ext i; simp [base]
    have h := equiv (anchor s) (base s) _ hb
    rw [he] at h
    exact h
  · intro a
    have he : base (spin a s) = base s := by
      funext b; ext i
      simp only [base,spin_iff,anchor_rot hn hs]
      rw [show i - -(anchor s + a) - a = i - -anchor s by abel]
    dsimp only
    rw [he,anchor_rot hn hs]
    rcases pick (base s) with ⟨_|⟨a,b⟩,b'⟩ <;> simp [rotate, add_assoc]

def test (f : Fn n k) (m : ℕ) (ε : ℝ) (j : ℕ) (s : Supp p (n*m)) (q : Mark p k) :=
  ∃ σ : Fin (n*m) → Fin p, (∀ b, σ b ∈ s b) ∧
    works f (time m j) ε (x (n := n) (m := m) σ) q ∧
    (j = 0 → q = (none,false)) ∧ (j = m → q = (none,true))

lemma test_rot (f : Fn n k) (m : ℕ) (ε : ℝ) (j : ℕ)
    (a : Fin p) (s : Supp p (n*m)) (z : Mark p k) (h : test f m ε j s z) :
    test f m ε j (spin a s) (rotate a z) := by
  obtain ⟨σ,hs,hw,h0,h1⟩ := h
  refine ⟨fun b => σ b+a,fun b => show σ b+a-a ∈ s b by simpa using hs b,?_,
    fun hj => by rw [h0 hj]; rfl,fun hj => by rw [h1 hj]; rfl⟩
  have h (r : Fin p) : x (n := n) (m := m) (fun b => σ b+a) (r+a) = x (n := n) (m := m) σ r := by
    funext b; simp [x,each]
  match z with
  | (some (u,i),b) =>
    obtain ⟨d,hd⟩ := hw
    refine ⟨d+a,?_⟩
    simpa only [h] using hd
  | (none,b) =>
    have he (i : Fin p) : x (n := n) (m := m) (fun b => σ b+a) i = x (n := n) (m := m) σ (i-a) :=
      by simpa using h (i-a)
    cases b <;> simp [works,rotate] at hw ⊢ <;> intro i <;> rw [he] <;> exact hw _

lemma color (f : Fn n k) (hm : 0 < m) (hn : 3*N+1 < n*m) (ε : ℝ) (he : ε ≤ 1)
    (h0 : ∀ y, f 0 (0,y) ≤ -1) (h1 : ∀ y, 1 ≤ f 0 (1,y))
    (gap : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ space n p N, ∃ q, works f r ε y q) :
    ∃ c : (Supp p (n*m) × ℕ) → Mark p k, ∀ s, small N s → ∀ j ≤ m,
      test f m ε j s (c (s,j)) ∧ ∀ a, c (spin a s,j) = rotate a (c (s,j)) := by
  classical
  have aux (j : ℕ) (hj : j ≤ m) (s : Supp p (n*m)) (hs : small N s) :
      ∃ q, test f m ε j s q := by
    choose σ hσ using hs.1
    by_cases hz : j = 0
    · refine ⟨(none,false),σ,hσ,?_,fun _ => rfl,fun hh => (by omega : False).elim⟩
      change ∀ i, f 0 (time m j,x (n := n) (m := m) σ i) ≤ -ε
      rw [hz,time0]
      exact fun i => (h0 _).trans (neg_le_neg he)
    by_cases hl : j = m
    · refine ⟨(none,true),σ,hσ,?_,fun hh => (hz hh).elim,fun _ => rfl⟩
      change ∀ i, ε ≤ f 0 (time m j,x (n := n) (m := m) σ i)
      rw [hl,time1 hm]
      exact fun i => he.trans (h1 _)
    obtain ⟨q,hq⟩ := gap _ (time_mem j hj) _ (NeckGrid.mem hm σ (hs.2 _ hσ))
    exact ⟨q,σ,hσ,hq,fun h => (hz h).elim,fun h => (hl h).elim⟩
  have all (j : ℕ) : ∃ c : Supp p (n*m) → Mark p k, ∀ s, small N s →
      j ≤ m → test f m ε j s (c s) ∧ ∀ a, c (spin a s) = rotate a (c s) := by
    by_cases hj : j ≤ m
    · obtain ⟨c,hc⟩ := label hn (aux j hj) (test_rot _ _ _ _)
      exact ⟨c,fun s hs _ => hc s hs⟩
    · exact ⟨fun _ => (none,false),fun _ _ h => (hj h).elim⟩
  choose c hc using all
  exact ⟨fun w => c w.2 w.1,fun s hs j hj => hc j s hs hj⟩


lemma nodual (f : Fn n k) {ε : ℝ} (he : 0 < ε) (close : Close p m N f ε)
    (c : (Supp p (n*m) × ℕ) → Mark p k)
    (hc : ∀ s, small N s → ∀ j ≤ m, test f m ε j s (c (s,j)))
    (a b : Supp p (n*m) × ℕ) (ha : small N a.1) (hb : small N b.1)
    (hab : a ≤ b) (hbm : b.2 ≤ m) (hstep : b.2 ≤ a.2+1)
    (ea : (c a).1 = none) (eb : (c b).1 = none) : (c a).2 = (c b).2 := by
  have le : a.2 ≤ b.2 := hab.2
  obtain ⟨σ,hσ,hw,_⟩ := hc a.1 ha a.2 (le.trans hbm)
  obtain ⟨τ,hτ,hu,_⟩ := hc b.1 hb b.2 hbm
  have hnear := close _ _ _ _ ha hb (Or.inl hab.1) (le.trans hbm) hbm (by omega)
    hstep _ _ hσ hτ 0 0
  unfold score at hnear
  have hu' := abs_lt.mp hnear
  have hi : works f (time m a.2) ε (x (n := n) (m := m) σ) (c a) := hw
  have hj : works f (time m b.2) ε (x (n := n) (m := m) τ) (c b) := hu
  cases ca : (c a).2 <;> cases cb : (c b).2 <;> try rfl
  all_goals
    simp [works,ca,cb,ea,eb] at hi hj
    linarith [hi 0,hj 0]

end
end NeckCross

open NeckGrid NeckCross in
theorem necklace_prime_score_crossing {n p k : ℕ} [NeZero p] [Fact p.Prime] [NeZero k]
    (f : Fin k → ℝ × (Fin n → ℝ) → ℝ) (cf : ∀ a, Continuous (f a))
    (h0 : ∀ y, f 0 (0,y) ≤ -1) (h1 : ∀ y, 1 ≤ f 0 (1,y)) :
    ∃ (r : ℝ) (y : Fin p → Fin n → ℝ), r ∈ Set.Icc (0:ℝ) 1 ∧
      (∀ i b, 0 ≤ y i b) ∧ (∀ b, ∑ i, y i b = 1) ∧
      (∀ a i j, f a (r,y i) = f a (r,y j)) ∧ (∀ i, f 0 (r,y i) = 0) ∧
      ∀ σ : Fin n → Fin p, (∀ b, 0 < y (σ b) b) →
        open_necklace_cuts σ ≤ (p-1)*k := by
  classical
  by_cases hz : n = 0
  · subst n
    let v := fun _ : Fin 0 => (0:ℝ)
    have cg : Continuous (fun r => f 0 (r,v)) := (cf 0).comp (by fun_prop)
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc zero_le_one cg.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f 0 (0,v)) (f 0 (1,v)) from
        ⟨(h0 _).trans (by norm_num),(zero_le_one.trans (h1 _))⟩)
    refine ⟨r,fun _ => v,hr,fun _ _ => le_rfl,fun b => Fin.elim0 b,fun _ _ _ => rfl,
      fun _ => he,fun _ _ => by simp [open_necklace_cuts]⟩
  let N := (p-1)*k
  suffices ∃ r ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ space n p N,
      (∀ a i j, f a (r,y i) = f a (r,y j)) ∧ ∀ i, f 0 (r,y i) = 0 by
    obtain ⟨r,hr,y,hy,hf,hz⟩ := this
    exact ⟨r,y,hr,hy.1.1.1,hy.1.2,hf,hz,hy.2⟩
  by_contra hn
  have hn' : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ space n p N,
      ¬ ((∀ a i j, f a (r,y i) = f a (r,y j)) ∧ ∀ i, f 0 (r,y i) = 0) :=
    fun r hr y hy h => hn ⟨r,hr,y,hy,h⟩
  obtain ⟨ε,he,le,hε⟩ := NeckCross.gap f cf hn'
  obtain ⟨m,hm,hmn,hclose⟩ := NeckCross.mesh p f cf (Nat.pos_of_ne_zero hz) ε he N
  obtain ⟨c,hc⟩ := NeckCross.color f hm hmn ε le h0 h1 hε
  have ends (s : Supp p (n*m)) (hs : small N s) :
      (c (s,0)).1 = none ∧ (c (s,0)).2 = false ∧
      (c (s,m)).1 = none ∧ (c (s,m)).2 = true := by
    obtain ⟨_,_,_,e,_⟩ := (hc s hs 0 (Nat.zero_le _)).1
    obtain ⟨_,_,_,_,h⟩ := (hc s hs m le_rfl).1
    simp [e rfl,h rfl]
  obtain ⟨a,j,s,hj,valid,chain,eq⟩ := necklace_prime_transition_chain hm
    (fun x => (c x).1) (fun x => (c x).2) (fun x hx ht i => by
      obtain ⟨y,r⟩ := x
      have hr := (hc y hx r ht).2 i
      change _ ∧ _
      have hrl := congrArg Prod.fst hr
      have hrr := congrArg Prod.snd hr
      exact ⟨hrl,hrr⟩)
    ends (nodual f he hclose c (fun s hs j hj => (hc _ hs _ hj).1))
  have lo (i) : j ≤ (s i).2 := (valid i).2.1
  have hi (i) : (s i).2 ≤ j+1 := (valid i).2.2
  have up (i) : (s i).2 ≤ m := (hi i).trans hj
  have witness (i) : ∃ σ : Fin (n*m) → Fin p, (∀ b, σ b ∈ (s i).1 b) ∧
      ∃ d, score f m σ (s i).2 d a + ε ≤ score f m σ (s i).2 i a := by
    obtain ⟨σ,hσ,hw,_⟩ := (hc _ (valid i).1 _ (up i)).1
    refine ⟨σ,hσ,?_⟩
    have hh : works f (time m (s i).2) ε (x (n := n) (m := m) σ) (c (s i)) := hw
    unfold works at hh
    rw [show (c (s i)).1 = some (a,i) from eq i] at hh
    exact hh
  choose σ hσ d hd using witness
  let g (i : Fin p) := score f m (σ i) (s i).2 i a
  obtain ⟨u,_,hu⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  have e : g u ≤ g (d u) := hu _ (Finset.mem_univ _)
  have le' (i r) : (s i).2 ≤ (s r).2+1 := (hi i).trans (Nat.succ_le_succ (lo r))
  have cmp : (s u).1 ≤ (s (d u)).1 ∨ (s (d u)).1 ≤ (s u).1 :=
    (chain u (d u)).imp (fun h => h.1) (fun h => h.1)
  have hh := (abs_lt.mp (hclose _ _ _ _ (valid u).1 (valid (d u)).1 cmp (up u) (up (d u))
    (le' _ _) (le' _ _) _ _ (hσ u) (hσ (d u)) (d u) a)).1
  unfold g at e
  linarith [hd u]
