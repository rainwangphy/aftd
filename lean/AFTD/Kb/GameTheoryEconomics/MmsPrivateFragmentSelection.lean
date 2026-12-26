import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSmallCrossingCore
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingWordGap
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_private_fragment_selection

Topic: fair_division   Node: 615c9a22fef9

Provenance: helper lemma. OP-4106, IN-2739, private two-color advance selection. See state/campaigns/subadditive_half_mms/fragments.md and twohits.md. Motivated by arXiv:2612.31277 §4 and arXiv:2502.05141. For the spread method compare arXiv:2203.13379 and arXiv:2209.11347.

Fix natural numbers t,d,q with 2 ≤ t, 1 ≤ k ≤ t^2, 4096*d < q, t*(65*q*t*k+1)^2 ≤ 2^d and 65*q*t*k ≤ card β. For every S and L the following selection is possible, with the output q independent of the input q. Given a finite player type and a finite label type with decidable equality and Boolean player colors c, let k be the number of players. Each player x has a set S x of labels. Let L assign to every player y, player set M and label set R a subset of R, increasing under enlarging M and R. Seek a set M of true-color players, a set R of labels, a label a in R, a natural number q at least two and a player set V. Every true-color player with a in S x must be in M. Each x in M must have at least q labels of S x in R other than a. V must contain every false-color player y for whom a belongs to L y M R and L y M applied to the complement of R has at most k elements. Require |V|+2 ≤ q.
-/

set_option maxHeartbeats 2200000
set_option maxRecDepth 2700
namespace MmsPalette
open MmsLarge Finset
open scoped Classical
noncomputable section
variable {ι β : Type} [DecidableEq ι] [DecidableEq β] [Fintype ι] [Fintype β]
variable {t q : ℕ} [NeZero q]
variable {M N Y : Finset ι} {H T : Finset β} {y : ι}
variable {c : ι → Bool} {S : ι → Finset β} {L : ι → Finset ι → Finset β → Finset β}

def sample (H : Finset β) (u : β → Fin q) := H.filter fun i => u i = 0

def rare (L : ι → Finset ι → Finset β → Finset β) (y : ι) (M : Finset ι)
    (H : Finset β) (u : β → Fin q) :=
  Fintype.card ι < (L y M (sample H u)).card ∧
  (L y M (univ \ sample H u)).card ≤ Fintype.card ι

def freq (q : ℕ) [NeZero q] (L : ι → Finset ι → Finset β → Finset β)
    (y : ι) (M : Finset ι) (H : Finset β) :=
  av fun u : β → Fin q => flag (rare L y M H u)

def growth (L : ι → Finset ι → Finset β → Finset β) :=
  ∀ y M N R T, M ⊆ N → R ⊆ T → L y M R ⊆ L y N T


lemma freq_eq (L : ι → Finset ι → Finset β → Finset β) (y : ι) (M : Finset ι)
    (H : Finset β) (q : ℕ) [NeZero q] :
    freq q L y M H =
      ((univ.filter fun u : β → Fin q => rare L y M H u).card : ℝ) / Fintype.card (β → Fin q) := by
  simp only [freq,av,flag_eq,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma remove {d n : ℕ} (mono : growth L) (ht : 2 ≤ t) (sq : 4096*d < q)
    (power : t*(n+1)^2 ≤ 2^d) (cap : H.card ≤ n)
    (big : 1/(t:ℝ) < freq q L y M H) :
    ∃ C : Finset β, C.card ≤ t ∧ ∀ N ⊆ M, ∀ T ⊆ H \ C, freq q L y N T ≤ 1/(t:ℝ) := by
  let F := univ.filter fun u : β → Fin q => rare L y M H u
  have h : 0 < t := by omega
  have b : Fintype.card (β → Fin q) < t*F.card := by
    rw [freq_eq,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at big
    exact_mod_cast big
  obtain ⟨C,c,g⟩ := MmsFragments.cores sq h power H cap F b
  refine ⟨C,c,fun N l T w => ?_⟩
  rw [freq_eq,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  norm_cast
  apply g
  intro x a z j
  have k : sample T z ⊆ univ \ sample H x → False := by
    intro r
    exact (mem_filter.mp j).2.1.not_ge
      ((card_le_card (mono y _ _ _ _ l r)).trans (mem_filter.mp a).2.2)
  obtain ⟨i,v,u⟩ := not_subset.mp k
  have p : i ∈ sample H x :=
    Classical.byContradiction fun m => u (mem_sdiff.mpr ⟨mem_univ _,m⟩)
  exact ⟨i,mem_sdiff.mpr ⟨p,(mem_sdiff.mp (w (mem_filter.mp v).1)).2⟩,(mem_filter.mp v).2⟩

structure Safe (q : ℕ) [NeZero q] (t : ℕ) (c : ι → Bool) (S : ι → Finset β)
    (L : ι → Finset ι → Finset β → Finset β)
    (M Y : Finset ι) (H : Finset β) : Prop where
  paint : ∀ x ∈ M, c x = true
  core : ∀ x, c x = true → ∀ a ∈ H, a ∈ S x → x ∈ M
  low : ∀ y ∉ Y, ∀ N ⊆ M, ∀ T ⊆ H, freq q L y N T ≤ 1/(t:ℝ)
  large : 32*q*t * Fintype.card ι + 32*q*t * M.card + t*Y.card ≤ H.card

lemma terminal {M Y : Finset ι} {H : Finset β} {d n : ℕ} (mono : growth L) (ht : 2 ≤ t) (sq : 4096*d < q)
    (power : t*(n+1)^2 ≤ 2^d) (cap : H.card ≤ n)
    (p : Safe q t c S L M Y H) :
    ∃ M Y H, Safe q t c S L M Y H ∧
      (∀ x ∈ M, 32*q*t ≤ (H ∩ S x).card) ∧
      ∀ y, freq q L y M H ≤ 1/(t:ℝ) := by
  by_cases d : ∀ x ∈ M, 32*q*t ≤ (H ∩ S x).card
  · by_cases e : ∀ y, freq q L y M H ≤ 1/(t:ℝ)
    · exact ⟨M,Y,H,p,d,e⟩
    push_neg at e
    obtain ⟨y,r⟩ := e
    have m : y ∈ Y := Classical.byContradiction fun n => r.not_ge (p.low y n _ Subset.rfl _ Subset.rfl)
    obtain ⟨C,u,v⟩ := remove mono ht sq power cap r
    have l : Safe q t c S L M (Y.erase y) (H \ C) := by
      refine ⟨p.paint,fun x k a n => p.core x k a (mem_sdiff.mp n).1,?_,?_⟩
      · intro z n N nm T th
        by_cases e : z = y
        · subst z
          exact v N nm T th
        exact p.low z (fun g => n (mem_erase.mpr ⟨e,g⟩)) N nm T (th.trans sdiff_subset)
      have h := p.large
      have a : Y.card = (Y.erase y).card + 1 := (card_erase_add_one m).symm
      rw [a,mul_add,mul_one] at h
      have w := card_sdiff_add_card_inter H C
      have z := (card_le_card (show H ∩ C ⊆ C from inter_subset_right)).trans u
      omega
    exact terminal mono ht sq power ((card_le_card sdiff_subset).trans cap) l
  push_neg at d
  obtain ⟨x,m,k⟩ := d
  have l : Safe q t c S L (M.erase x) Y (H \ S x) := by
    refine ⟨fun y n => p.paint y (mem_erase.mp n).2,?_,?_,?_⟩
    · intro y b a z w
      refine mem_erase.mpr ⟨?_,p.core y b a (mem_sdiff.mp z).1 w⟩
      rintro rfl
      exact (mem_sdiff.mp z).2 w
    · exact fun y n N v T u => p.low y n N (v.trans (erase_subset _ _)) T (u.trans sdiff_subset)
    have a := p.large
    have b : M.card = (M.erase x).card + 1 := (card_erase_add_one m).symm
    rw [b,mul_add,mul_one] at a
    have u := card_sdiff_add_card_inter H (S x)
    omega
  exact terminal mono ht sq power ((card_le_card sdiff_subset).trans cap) l
termination_by M.card + Y.card
decreasing_by
  all_goals first
    | rw [card_erase_of_mem m]; have z := card_pos.mpr ⟨_,m⟩; omega
    | omega

lemma start {d : ℕ} (c : ι → Bool) (S : ι → Finset β) (mono : growth L)
    (ht : 2 ≤ t) (sq : 4096*d < q)
    (power : t*(65*q*t*Fintype.card ι+1)^2 ≤ 2^d)
    (labels : 65*q*t*Fintype.card ι ≤ Fintype.card β) :
    ∃ M Y H, Safe q t c S L M Y H ∧
      (∀ x ∈ M, 32*q*t ≤ (H ∩ S x).card) ∧
      ∀ y, freq q L y M H ≤ 1/(t:ℝ) := by
  let M := univ.filter fun x => c x = true
  obtain ⟨H,_,e⟩ := exists_subset_card_eq (s:=(univ : Finset β))
    (by rw [card_univ]; exact labels : 65*q*t*Fintype.card ι ≤ (univ : Finset β).card)
  apply terminal (M:=M) (Y:=univ) (H:=H) mono ht sq power e.le
  refine ⟨fun _ m => (mem_filter.mp m).2,fun _ k _ _ _ => mem_filter.mpr ⟨mem_univ _,k⟩,
    fun y n => (n (mem_univ _)).elim,?_⟩
  rw [card_univ,e]
  have v := Nat.mul_le_mul_left (32*q*t) (card_le_univ M)
  have g : 1 ≤ q := NeZero.one_le
  nlinarith only [v,Nat.mul_le_mul_right (t*Fintype.card ι) g]

def weight (d : ℕ) (H : Finset β) (u : β → Fin q) :=
  (2:ℝ)^d * ∏ i ∈ H, (1 - (1/2:ℝ) * flag ((0:Fin q) = u i))

lemma weightVal (d : ℕ) (H : Finset β) (u : β → Fin q) :
    weight d H u = (2:ℝ)^d * (1/2:ℝ)^(sample H u).card := by
  unfold weight sample
  rw [←prod_const,prod_filter]
  congr 1
  apply prod_congr rfl
  intro i _
  rcases eq_or_ne (u i) 0 with h | h
  · norm_num [flag,h]
  · norm_num [flag,h,Ne.symm h]

lemma weightLow {d : ℕ} (u : β → Fin q) (h : weight d H u < 1) :
    d < (sample H u).card := by
  rw [weightVal,one_div,inv_pow,←div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul] at h
  exact Nat.lt_of_not_ge fun m => h.not_ge (pow_le_pow_right₀ (by norm_num) m)

lemma decay (q : ℕ) [NeZero q] :
    (1-(1/2:ℝ)*(1/q))^(2*q) ≤ 1/2 := by
  let z : ℝ := 1/2*(1/q)
  have h : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have p : 0 ≤ z := by unfold z; positivity
  have l : z ≤ 1 := by
    have w : 1/(q:ℝ) ≤ 1 := by rw [div_le_iff₀ (by linarith : (0:ℝ)<q)]; linarith
    unfold z
    linarith
  have w : 2 ≤ (1+z)^(2*q) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ z) (2*q))
    push_cast
    unfold z
    field_simp
    <;> linarith
  have u : 2*(1-z)^(2*q) ≤ 1 := calc
    _ ≤ (1+z)^(2*q)*(1-z)^(2*q) :=
      mul_le_mul_of_nonneg_right w (pow_nonneg (by linarith) _)
    _ = ((1+z)*(1-z))^(2*q) := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  change (1-z)^(2*q) ≤ 1/2
  linarith

lemma weightMean (q : ℕ) [NeZero q] (H : Finset β) (d : ℕ) (l : 2*q*(2*d) ≤ H.card) :
    av (fun u : β → Fin q => weight d H u) ≤ 1/(2:ℝ)^d := by
  have c := independent H (fun (_:β) (a : Fin q) => 1 - (1/2:ℝ)*flag (0=a))
  simp only [minus,MmsLarge.const,scale,atom,Fintype.card_fin,prod_const] at c
  unfold weight
  rw [scale,c]
  let z : ℝ := 1-1/2*(1/q)
  have h : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have k : 0 ≤ z := by
    have w : 1/(q:ℝ) ≤ 1 := by rw [div_le_iff₀ (by linarith : (0:ℝ)<q)]; linarith
    unfold z
    linarith
  have v : z ≤ 1 := sub_le_self _ (by positivity)
  have w := pow_le_pow_of_le_one k v l
  rw [pow_mul] at w
  have s : z^H.card ≤ (1/2:ℝ)^(2*d) := w.trans (pow_le_pow_left₀ (pow_nonneg k _) (decay q) _)
  apply (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ (2:ℝ)^d)).trans
  refine le_of_eq ?_
  rw [two_mul,pow_add,one_div_pow]
  field_simp

lemma tail (ht : 2 ≤ t) {d : ℕ} (l : 8*t ≤ d) :
    1/(2:ℝ)^d ≤ 1/(8*(t:ℝ)^2) := by
  have h : (2:ℝ) ≤ t := by exact_mod_cast ht
  have tp : (0:ℝ) < t := by linarith
  apply one_div_le_one_div_of_le (by positivity)
  have b : (t:ℝ) ≤ (2:ℝ)^(t) := by
    have v := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) (t)
    norm_num at v
    linarith
  have r : 1 ≤ t := by omega
  calc
    _ = (2:ℝ)^3 * ((t:ℝ))^2 := by ring
    _ ≤ (2:ℝ)^3 * ((2:ℝ)^(t))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b _) (by norm_num)
    _ = (2:ℝ)^(3+t*2) := by rw [pow_add,pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

lemma draw (ht : 2 ≤ t)
    (k0 : 0 < Fintype.card ι) (k1 : Fintype.card ι ≤ t^2)
    (p : Safe q t c S L M Y H)
    (deg : ∀ x ∈ M, 32*q*t ≤ (H ∩ S x).card)
    (low : ∀ y, freq q L y M H ≤ 1/(t:ℝ)) :
    ∃ u : β → Fin q,
      8*t * Fintype.card ι < (sample H u).card ∧
      (∀ x ∈ M, 8*t < (sample H u ∩ S x).card) ∧
      (univ.filter fun y => rare L y M H u).card ≤ 2*t := by
  let k := Fintype.card ι
  let d := 8*t
  let w := fun u : β → Fin q => weight (d*k) H u
  let v := fun (x : ι) (u : β → Fin q) => weight d (H ∩ S x) u
  let j := fun (y : ι) (u : β → Fin q) => flag (rare L y M H u)
  let z : ℝ := 1/(2*(t:ℝ))
  let l : ℝ := 1/(8*(t:ℝ)^2)
  have h : (2:ℝ) ≤ t := by exact_mod_cast ht
  have tp : (0:ℝ) < t := by linarith
  have z0 : 0 < z := by unfold z; positivity
  have l0 : 0 ≤ l := by unfold l; positivity
  have kt : (k:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast k1
  have big : av w ≤ l := by
    refine le_trans (weightMean q H (d*k) ?_) (tail ht (by unfold d; exact Nat.le_mul_of_pos_right _ k0))
    have u := p.large
    change 2*q*(2*(8*t*Fintype.card ι)) ≤ H.card
    exact le_trans (le_of_eq (by ring)) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans u))
  have vs : av (fun u => ∑ x ∈ M, v x u) ≤ (k:ℝ)*l := by
    rw [distribute]
    calc
      _ ≤ ∑ _ ∈ M, l := by
        refine sum_le_sum fun x m => le_trans (weightMean q _ d ?_) (tail ht le_rfl)
        unfold d
        convert deg x m using 1
        ring
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ M) l0
  have js : av (fun u => ∑ y, j y u) ≤ (k:ℝ)*(1/(t:ℝ)) := by
    rw [distribute]
    have g := sum_le_sum (s:=(univ : Finset ι)) (fun y _ => low y)
    rw [sum_const,card_univ,nsmul_eq_mul] at g
    exact g
  have bound : l+(k:ℝ)*l+z*((k:ℝ)*(1/(t:ℝ))) < 1 := by
    have r : (1:ℝ) ≤ (t:ℝ)^2 := one_le_pow₀ (by linarith)
    have b : (t:ℝ)^2*l = 1/8 := by unfold l; field_simp
    have b1 : z*((t:ℝ)^2*(1/(t:ℝ))) = 1/2 := by unfold z; field_simp
    linarith only [mul_le_mul_of_nonneg_right r l0,mul_le_mul_of_nonneg_right kt l0,b,b1,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right kt
        (show 0 ≤ 1/(t:ℝ) by positivity)) z0.le]
  have ex : ∃ u, w u + (∑ x ∈ M, v x u) + z*(∑ y, j y u) < 1 := by
    by_contra! n
    have r := mono n
    rw [MmsLarge.const,plus,plus,scale] at r
    linarith only [r,big,vs,mul_le_mul_of_nonneg_left js z0.le,bound]
  obtain ⟨u,r⟩ := ex
  have v0 (x) (_ : x ∈ M) : 0 ≤ v x u := by unfold v; rw [weightVal]; positivity
  have w0 : 0 ≤ w u := by unfold w; rw [weightVal]; positivity
  have a0 : 0 ≤ ∑ x ∈ M, v x u := sum_nonneg v0
  have j0 : 0 ≤ z*(∑ y, j y u) := mul_nonneg z0.le (sum_nonneg fun _ _ => flag_nonneg _)
  refine ⟨u, weightLow u (show w u < 1 by linarith),?_,?_⟩
  · intro x m
    rw [show sample H u ∩ S x = sample (H ∩ S x) u by ext; simp [sample]; tauto]
    exact weightLow u (show v x u < 1 by linarith only [r,w0,j0,single_le_sum v0 m])
  have c : (∑ y, j y u) = ((univ.filter fun y => rare L y M H u).card:ℝ) := by
    simp only [j,flag_eq,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have b : z*(∑ y, j y u) < 1 := by linarith only [r,w0,a0]
  unfold z at b
  rw [c,one_div,inv_mul_lt_iff₀ (by positivity),mul_one] at b
  exact_mod_cast b.le

lemma chooseAnchor (R : Finset β) (T : ι → Finset β) (k : ℕ)
    (k0 : 0 < Fintype.card ι) (k1 : Fintype.card ι ≤ k^2)
    (r : 8*k * Fintype.card ι < R.card) :
    ∃ a ∈ R, (univ.filter fun y => a ∈ T y ∧ (T y).card ≤ Fintype.card ι).card ≤ k := by
  let f (a : β) (y : ι) := if a ∈ T y ∧ (T y).card ≤ Fintype.card ι then 1 else (0:ℕ)
  have h (y : ι) : (∑ a ∈ R, f a y) ≤ Fintype.card ι := by
    unfold f
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    by_cases n : (T y).card ≤ Fintype.card ι
    · exact (card_le_card (t:=T y) (fun _ m => (mem_filter.mp m).2.1)).trans n
    simp [n]
  have u := sum_le_sum (s:=univ) (fun y _ => h y)
  rw [sum_comm,sum_const,card_univ,smul_eq_mul] at u
  by_contra! no
  have b : (∑ _ ∈ R, k) ≤ ∑ a ∈ R, ∑ y, f a y := by
    refine sum_le_sum fun a m => ?_
    simp only [f,←sum_filter,sum_const,smul_eq_mul,mul_one]
    exact (no a m).le
  rw [sum_const,smul_eq_mul] at b
  have kp : 0 < k := Nat.pos_of_ne_zero fun e => by
    rw [e] at k1
    exact absurd (k0.trans_le k1) (by decide)
  have z := Nat.mul_lt_mul_of_pos_right r kp
  have w := Nat.mul_le_mul_left (Fintype.card ι) k1
  nlinarith

end
end MmsPalette

open scoped Classical in
theorem mms_private_fragment_selection {ι β : Type}
    [DecidableEq ι] [DecidableEq β] [Fintype ι] [Fintype β] (c : ι → Bool) (t d q : ℕ) :
    2 ≤ t → 0 < Fintype.card ι → Fintype.card ι ≤ t^2 →
    4096*d < q → t*(65*q*t*Fintype.card ι+1)^2 ≤ 2^d →
    65*q*t*Fintype.card ι ≤ Fintype.card β →
    ∀ (S : ι → Finset β) (L : ι → Finset ι → Finset β → Finset β),
      (∀ y M R, L y M R ⊆ R) →
      (∀ y M N R T, M ⊆ N → R ⊆ T → L y M R ⊆ L y N T) →
      ∃ (M : Finset ι) (R : Finset β) (a : β) (q : ℕ) (V : Finset ι),
        a ∈ R ∧ 2 ≤ q ∧
        (∀ x ∈ M, c x = true) ∧ (∀ x, c x = true → a ∈ S x → x ∈ M) ∧
        (∀ x ∈ M, q ≤ ((R ∩ S x).erase a).card) ∧
        (∀ y, c y = false → a ∈ L y M R →
          (L y M (Finset.univ \ R)).card ≤ Fintype.card ι → y ∈ V) ∧
        V.card + 2 ≤ q := by
  classical
  intro ht k0 k1 gap power labels S L sub mono
  letI : NeZero q := ⟨by omega⟩
  obtain ⟨M,Y,H,p,deg,low⟩ := MmsPalette.start c S (L:=L) mono ht gap power labels
  obtain ⟨u,z,r,s⟩ := MmsPalette.draw ht k0 k1 p deg low
  let R := MmsPalette.sample H u
  have kt : Fintype.card ι ≤ (t)^2 := k1
  obtain ⟨a,m,h⟩ := MmsPalette.chooseAnchor R (fun y => L y M R) (t) k0 kt z
  let X := Finset.univ.filter fun y => MmsPalette.rare L y M H u
  let W := Finset.univ.filter fun y => a ∈ L y M R ∧ (L y M R).card ≤ Fintype.card ι
  have sz : (X ∪ W).card ≤ 3*t := by
    apply (Finset.card_union_le _ _).trans
    change X.card ≤ 2*t at s
    change W.card ≤ t at h
    omega
  have v : 1 ≤ t := by omega
  refine ⟨M,R,a,8*t,X ∪ W,m,by omega,p.paint,?_,?_,?_,by omega⟩
  · exact fun x b => p.core x b a (Finset.mem_filter.mp m).1
  · intro x n
    apply le_trans _ (Finset.pred_card_le_card_erase (s:=R ∩ S x) (a:=a))
    have lt : 8*t < (R ∩ S x).card := r x n
    omega
  intro y _ v l
  rcases lt_or_ge (Fintype.card ι) (L y M R).card with k|k
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,l⟩)
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,k⟩)
