import AFTD.Prelude

/-!
# mms_half_price_tree

Topic: fair_division   Node: c1e8be653a64

Provenance: helper lemma. IN-3127, OP-4106. Limitation of using unit damage prices to insert an omitted agent in subadditive_half_mms_two_fold. Related to mms_double_exchange_obstruction and the different potential of arXiv:2612.31277 §3.2. See state/campaigns/subadditive_half_mms_two_fold/tree.md.

For each depth k there is a monotone self-dual winning rule on 3^k goods that loses on the empty set. From any set S with any nonnegative prices p one can delete a subset costing at most the size of S times the price of S divided by 4^k and make S lose. The following guarantee for a real total cost bound c holds exactly when c is strictly below (3/4)^k. For every nonnegative competing price vector with total at most c, there is a winning set S and a nonnegative price vector p with total at most one on S such that every deletion from S that causes a loss has p-cost strictly above the competing cost of S.
-/

set_option maxHeartbeats 1800000

namespace MmsTree
open Finset
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def branch (S : Finset (Fin 3 × α)) (i : Fin 3) : Finset α :=
  univ.filter (fun e => (i,e) ∈ S)

def assemble (F : Fin 3 → Finset α) : Finset (Fin 3 × α) :=
  univ.filter (fun e => e.2 ∈ F e.1)

@[simp] lemma mem (S : Finset (Fin 3 × α)) (i : Fin 3) (e : α) :
    e ∈ branch S i ↔ (i,e) ∈ S := by simp [branch]

@[simp] lemma join (F : Fin 3 → Finset α) (i : Fin 3) :
    branch (assemble F) i = F i := by ext; simp [assemble]

@[simp] lemma comp (S : Finset (Fin 3 × α)) (i : Fin 3) :
    branch Sᶜ i = (branch S i)ᶜ := by ext; simp

@[simp] lemma diff (S T : Finset (Fin 3 × α)) (i : Fin 3) :
    branch (S \ T) i = branch S i \ branch T i := by ext; simp

lemma split (S : Finset (Fin 3 × α)) (p : Fin 3 × α → ℝ) :
    ∑ e ∈ S, p e = ∑ i, ∑ e ∈ branch S i, p (i,e) := by
  rw [show S = univ.filter (· ∈ S) by ext; simp, sum_filter, Fintype.sum_prod_type]
  simp [branch,sum_filter]

lemma size_sum (S : Finset (Fin 3 × α)) :
    (S.card : ℝ) = ∑ i, ((branch S i).card : ℝ) := by
  simpa using split S (fun _ => 1)

def root (W : Finset α → Prop) (S : Finset (Fin 3 × α)) :=
  (W (branch S 0) ∧ W (branch S 1)) ∨
  (W (branch S 0) ∧ W (branch S 2)) ∨
  (W (branch S 1) ∧ W (branch S 2))

lemma root_ok (W : Finset α → Prop) (empty : ¬W ∅)
    (mono : ∀ S T, S ⊆ T → W S → W T)
    (dual : ∀ S, W S ↔ ¬ W Sᶜ) :
    ¬root W ∅ ∧ (∀ S T, S ⊆ T → root W S → root W T) ∧
      (∀ S, root W S ↔ ¬root W Sᶜ) := by
  refine ⟨by simp [root,branch,empty],?_,?_⟩
  · intro S T sub
    have go (i) : W (branch S i) → W (branch T i) :=
      mono _ _ (fun e he => (mem _ _ _).mpr (sub ((mem _ _ _).mp he)))
    exact Or.imp (And.imp (go 0) (go 1)) (Or.imp (And.imp (go 0) (go 2)) (And.imp (go 1) (go 2)))
  intro S
  have neg (i) : W ((branch S i)ᶜ) ↔ ¬ W (branch S i) := by
    rw [dual ((branch S i)ᶜ),compl_compl]
  simp only [root,comp,neg]
  tauto

lemma low_pair {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (xy : a*d ≤ b*e) (yz : b*e ≤ c*f) :
    4*(a*d+b*e) ≤ (a+b+c)*(d+e+f) := by
  have cross {u v x y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (h : u*x ≤ v*y) : 2*(u*x) ≤ u*y + v*x := by
    have h' : u*x*(u*x) ≤ u*x*(v*y) := mul_le_mul_of_nonneg_left h (mul_nonneg hu hx)
    by_contra! bad
    nlinarith only [h',sq_nonneg (u*y-v*x),
      mul_lt_mul_of_pos_right bad (show 0 < 2*(u*x) + (u*y+v*x) by
        linarith only [bad,mul_nonneg hu hy,mul_nonneg hv hx])]
  linarith only [mul_nonneg ha hd,yz,cross ha hb hd he xy,cross ha hc hd hf (xy.trans yz),
    cross hb hc he hf yz]

lemma bad_pair (a b : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∃ j, 4 * (∑ i, if i = j then 0 else a i * b i) ≤ (∑ i, a i) * ∑ i, b i := by
  have aux (x y z : Fin 3) (h1 : a x*b x ≤ a y*b y) (h2 : a y*b y ≤ a z*b z) :=
    low_pair (ha x) (ha y) (ha z) (hb x) (hb y) (hb z) h1 h2
  have last (x y z : Fin 3) (h : a x*b x ≤ a z*b z) (h' : a y*b y ≤ a z*b z) :
      4*(a x*b x + a y*b y) ≤ (a x+a y+a z)*(b x+b y+b z) := by
    rcases le_total (a x*b x) (a y*b y) with xy|yx
    · exact aux x y z xy h'
    linarith only [aux y x z yx h]
  obtain ⟨j,_,h⟩ := exists_max_image univ (fun i => a i*b i) univ_nonempty
  refine ⟨j,?_⟩
  simp only [mem_univ, forall_const] at h
  fin_cases j
  · simpa [Fin.sum_univ_three,add_comm,add_left_comm,add_assoc] using last 1 2 0 (h 1) (h 2)
  · simpa [Fin.sum_univ_three,add_comm,add_left_comm,add_assoc] using last 0 2 1 (h 0) (h 2)
  · simpa [Fin.sum_univ_three,add_comm,add_left_comm,add_assoc] using last 0 1 2 (h 0) (h 1)

lemma cut_step (k : ℕ) (W : Finset α → Prop)
    (ih : ∀ (S : Finset α) (p : α → ℝ), (∀ g, 0 ≤ p g) →
      ∃ D ⊆ S, ¬ W (S \ D) ∧ 4^k * (∑ g ∈ D, p g) ≤ (S.card : ℝ) * ∑ g ∈ S, p g)
    (S : Finset (Fin 3 × α)) (p : Fin 3 × α → ℝ) (hp : ∀ g, 0 ≤ p g) :
    ∃ D ⊆ S, ¬root W (S \ D) ∧ 4^(k+1) * (∑ g ∈ D, p g) ≤
      (S.card : ℝ) * ∑ g ∈ S, p g := by
  let a (i) := ((branch S i).card : ℝ)
  let b (i) := ∑ g ∈ branch S i, p (i,g)
  obtain ⟨j,hj⟩ := bad_pair a b (by intro; unfold a; positivity)
    (fun i => sum_nonneg fun _ _ => hp _)
  choose D sub lose cut using fun i => ih (branch S i) (fun g => p (i,g)) (fun _ => hp _)
  let F (i : Fin 3) := if i = j then ∅ else D i
  refine ⟨assemble F,?_,?_,?_⟩
  · rintro ⟨i,g⟩ h
    have h' : g ∈ F i := by simpa [assemble] using h
    unfold F at h'
    split at h'
    · simp at h'
    exact (mem _ _ _).mp (sub i h')
  · simp only [root,diff,join]
    fin_cases j <;> simp [F,lose]
  have bd : 4^k * (∑ g ∈ assemble F, p g) ≤ ∑ i, if i = j then 0 else a i*b i := by
    rw [split,mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases e : i = j
    · simp [F,e]
    simpa only [join,F,if_neg e] using cut i
  rw [size_sum,split S,pow_succ',mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left bd (by norm_num : (0:ℝ) ≤ 4)) hj

lemma cheap_pair (a : Fin 3 → ℝ) :
    ∃ j, 3 * (∑ i, if i = j then 0 else a i) ≤ 2 * ∑ i, a i := by
  obtain ⟨j,_,h⟩ := exists_max_image univ a univ_nonempty
  refine ⟨j,?_⟩
  have e : ∑ i, a i = (∑ i, if i = j then 0 else a i) + a j := by
    fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
  have u := sum_le_sum (s:=univ) (f:=a) (g:=fun _ => a j) h
  simp at u
  linarith

lemma win_step (k : ℕ) (W : Finset α → Prop)
    (ih : ∀ y : α → ℝ, (∀ g, 0 ≤ y g) →
        ∃ S, W S ∧ S.card = 2^k ∧ 3^k * (∑ g ∈ S, y g) ≤ 2^k * ∑ g, y g)
    (y : Fin 3 × α → ℝ) (hy : ∀ g, 0 ≤ y g) :
    ∃ S, root W S ∧ S.card = 2^(k+1) ∧
      3^(k+1) * (∑ g ∈ S, y g) ≤ 2^(k+1) * ∑ g, y g := by
  let a (i : Fin 3) := ∑ g : α, y (i,g)
  obtain ⟨j,hj⟩ := cheap_pair a
  choose S win sz bd using fun (i : Fin 3) => ih (fun g => y (i,g)) (fun _ => hy _)
  let F (i : Fin 3) := if i = j then ∅ else S i
  refine ⟨assemble F,?_,?_,?_⟩
  · simp only [root,join]
    fin_cases j <;> simp [F,win]
  · have h : ((assemble F).card : ℝ) = (2:ℝ)^(k+1) := by
      rw [size_sum,Fin.sum_univ_three]
      fin_cases j <;> simp [F,sz,pow_succ] <;> ring
    exact_mod_cast h
  have u : 3^k * (∑ g ∈ assemble F, y g) ≤ 2^k * ∑ i, if i = j then 0 else a i := by
    rw [split,mul_sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases e : i = j
    · simp [F,e]
    simpa only [join,F,if_neg e] using bd i
  rw [Fintype.sum_prod_type,pow_succ',pow_succ' (2:ℝ)]
  change 3 * 3^k * _ ≤ 2 * 2^k * ∑ i, a i
  linarith only [u,mul_le_mul_of_nonneg_left hj (show (0:ℝ) ≤ 2^k by positivity)]

end
end MmsTree

lemma MmsTree.game (k : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (W : Finset α → Prop),
      Fintype.card α = 3^k ∧ ¬ W ∅ ∧
      (∀ S T, S ⊆ T → W S → W T) ∧
      (∀ S, W S ↔ ¬ W Sᶜ) ∧
      (∀ (S : Finset α) (p : α → ℝ), (∀ g, 0 ≤ p g) →
        ∃ D ⊆ S, ¬ W (S \ D) ∧
          4^k * (∑ g ∈ D, p g) ≤ (S.card : ℝ) * ∑ g ∈ S, p g) ∧
      (∀ y : α → ℝ, (∀ g, 0 ≤ y g) →
        ∃ S, W S ∧ S.card = 2^k ∧ 3^k * (∑ g ∈ S, y g) ≤ 2^k * ∑ g, y g) := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,fun S => () ∈ S,by simp,
      by simp,fun _ _ h a => h a,by simp,?_,?_⟩
    · intro S p hp
      refine ⟨S,Finset.Subset.refl _,by simp,?_⟩
      by_cases h : S = ∅
      · simp [h]
      rw [pow_zero,one_mul]
      exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => hp _)
        (by exact_mod_cast (Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h)))
    · intro y hy
      exact ⟨Finset.univ, by simp⟩
  | succ k ih =>
    obtain ⟨α,fa,da,W,card,empty,mono,dual,up,down⟩ := ih
    obtain ⟨e,m,d⟩ := MmsTree.root_ok W empty mono dual
    exact ⟨Fin 3 × α,inferInstance,inferInstance,MmsTree.root W,
      by rw [Fintype.card_prod,Fintype.card_fin,card,pow_succ'],
      e,m,d,MmsTree.cut_step k W up,MmsTree.win_step k W down⟩

theorem mms_half_price_tree (k : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (W : Finset α → Prop),
      Fintype.card α = 3^k ∧ ¬ W ∅ ∧
      (∀ S T, S ⊆ T → W S → W T) ∧
      (∀ S, W S ↔ ¬ W Sᶜ) ∧
      (∀ (S : Finset α) (p : α → ℝ), (∀ g, 0 ≤ p g) →
        ∃ D ⊆ S, ¬ W (S \ D) ∧
          4^k * (∑ g ∈ D, p g) ≤ (S.card : ℝ) * ∑ g ∈ S, p g) ∧
      ∀ c : ℝ, (∀ y : α → ℝ, (∀ g, 0 ≤ y g) → (∑ g, y g) ≤ c →
        ∃ (S : Finset α) (p : α → ℝ), W S ∧ (∀ g, 0 ≤ p g) ∧
          (∑ g ∈ S, p g) ≤ 1 ∧ ∀ D ⊆ S, ¬ W (S \ D) →
            (∑ g ∈ S, y g) < ∑ g ∈ D, p g) ↔ c < (3/4)^k := by
  obtain ⟨α,fa,da,W,card,emp,mono,dual,up,down⟩ := MmsTree.game k
  refine ⟨α,fa,da,W,card,emp,mono,dual,up,fun c => ⟨?_,?_⟩⟩
  · intro good
    by_contra! high
    let y : α → ℝ := fun _ => 1/4^k
    have mass : ∑ g, y g = (3/4)^k := by
      rw [div_pow]
      simp [y,card,div_eq_mul_inv]
    obtain ⟨S,p,_,hp,hc,h⟩ := good y (fun _ => by unfold y; positivity) (mass.le.trans high)
    obtain ⟨D,sub,lose,cost⟩ := up S p hp
    apply (h D sub lose).not_ge
    have b := cost.trans (mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) S.card) hc)
    rw [mul_comm] at b
    simpa [y,div_eq_mul_inv] using (le_div_iff₀ (by positivity : (0:ℝ) < 4^k)).mpr b
  intro low y hy price
  obtain ⟨S,win,sz,bd⟩ := down y hy
  let p : α → ℝ := fun _ => 1/2^k
  have pp : ∀ g, 0 ≤ p g := fun _ => by unfold p; positivity
  refine ⟨S,p,win,pp,?_,?_⟩
  · simp [p,sz]
  intro D sub lose
  have ne : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sdiff_empty] at lose
    exact lose win
  obtain ⟨g,hg⟩ := ne
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=p) (fun e _ => pp e) hg)
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 3^k)
  have he : (2:ℝ)^k * (3/4)^k = 3^k * p g := by
    unfold p
    rw [← mul_pow,mul_one_div,← div_pow]
    norm_num
  rw [← he]
  exact lt_of_le_of_lt bd (mul_lt_mul_of_pos_left (price.trans_lt low) (by positivity))
