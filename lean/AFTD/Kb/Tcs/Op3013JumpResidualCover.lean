import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.Op3013JumpPairCount
import AFTD.Kb.Tcs.Op3013DyadicWidthArithmetic

/-!
# op_3013_jump_residual_cover

Topic: automata   Node: c7c568bd165c

Provenance: helper lemma. Helper for OP-3013, arXiv:2612.05989 Appendix D.1.2. Refines the single wait by backward jumps and dyadic threshold selection.

Let a counter on natural states advance by at least one, with every letter missing at least one unit step before n. Fix d<n and a positive integer u with n+2 at most u squared. There is a finite family S of regular languages of index at most n+1 containing every word ending at or below n away from d. They jointly reject every word longer than n whose letters take unit steps at all possible positions in length-n subsequences. The size of S plus n+1 is bounded by 32 times the cube of u times the cube of the number of binary digits of n+2.
-/

namespace GateWidth

def jumpGate {α : Type} (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d R j z δ b : ℕ)
    (c : Bool) (q : ℕ) (a : α) : ℕ :=
  if q < d then min (d+1) (f q a)
  else if q = j ∧ ¬ (R ≤ t a ∧ t a ≤ j+1) then q
  else if q = z ∧ (t a).testBit b = c then q+1-δ
  else if q < n then q+1 else ret a

def jumpLanguage {α : Type} (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d R j z δ b : ℕ)
    (c : Bool) : Language α :=
  {w : List α | w.foldl (jumpGate f t ret n d R j z δ b c) 0 ≠ d}

def admissible {α : Type} (f : ℕ → α → ℕ) (n d : ℕ) (K : Language α) : Prop :=
  K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧
    ∀ w : List α, w.foldl f 0 ≤ n → w.foldl f 0 ≠ d → w ∈ K

lemma jump_safe {α : Type} (f : ℕ → α → ℕ) (t ret : α → ℕ)
    (n d R j z δ b : ℕ) (c : Bool) (hz : d+δ < z)
    (hd : d < n) (hj : d < j) (hf : ∀ q a, q+1 ≤ f q a)
    (w : List α) (hw : w.foldl f 0 ≤ n) (hw' : w.foldl f 0 ≠ d) :
    w.foldl (jumpGate f t ret n d R j z δ b c) 0 ≠ d := by
  have hgrow : ∀ (u : List α) (r : ℕ), r ≤ u.foldl f r := by
    intro u
    induction u with
    | nil => intro r; exact le_rfl
    | cons a u ih =>
      intro r
      rw [List.foldl_cons]
      exact le_trans (le_trans (Nat.le_succ r) (hf r a)) (ih (f r a))
  have hsafe : ∀ (u : List α) (q r : ℕ),
      ((q = r ∧ q ≤ d) ∨ (d < q ∧ q ≤ r)) →
      u.foldl f r ≤ n → u.foldl f r ≠ d →
      u.foldl (jumpGate f t ret n d R j z δ b c) q ≠ d := by
    intro u
    induction u with
    | nil =>
      intro q r hqr _ hr
      simp only [List.foldl_nil] at hr ⊢
      omega
    | cons a u ih =>
      intro q r hqr hn hr
      rw [List.foldl_cons] at hn hr ⊢
      refine ih _ _ ?_ hn hr
      have hstep := hf r a
      have hbound := (hgrow u (f r a)).trans hn
      have hqn : q < n := by omega
      by_cases hqd : q < d
      · have he : q = r := by omega
        rw [jumpGate, if_pos hqd, he]
        omega
      · rw [jumpGate, if_neg hqd]
        split_ifs <;> omega
  exact hsafe w 0 0 (Or.inl ⟨rfl, Nat.zero_le _⟩) hw hw'

end GateWidth
namespace GateWidth
variable {α : Type}

lemma jump_admissible (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d R j z δ b : ℕ)
    (c : Bool) (hd : d < n) (hj : d < j) (hz : d+δ < z)
    (hδ : 0 < δ ∨ n < z) (hr : ∀ a, ret a ≤ d) (hf : ∀ q a, q+1 ≤ f q a) :
    admissible f n d (jumpLanguage f t ret n d R j z δ b c) := by
  have hs := small (jumpGate f t ret n d R j z δ b c) {q | q ≠ d} n (by
    intro q a h
    have := hr a
    unfold jumpGate
    split_ifs <;> omega)
  exact ⟨hs.1,hs.2,jump_safe f t ret n d R j z δ b c hz hd hj hf⟩

lemma after_reset (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d R j z δ b : ℕ)
    (c : Bool) (w : List α) (P y : ℕ) (hd : d < n)
    (ht : ∀ a, ∀ i, t a ≤ i → i < n → f i a = i+1)
    (hlen : P+1+d = w.length+y) (hy : y ≤ d)
    (tail : ∀ (i : ℕ) (hi : i < w.length), P < i → t w[i]+w.length ≤ d+i)
    (reset : (w.take (P+1)).foldl (jumpGate f t ret n d R j z δ b c) 0 = y) :
    w ∉ jumpLanguage f t ret n d R j z δ b c := by
  let g := jumpGate f t ret n d R j z δ b c
  change (w.take (P+1)).foldl g 0 = y at reset
  have post : (w.take w.length).foldl g 0 = d+w.length-w.length := by
    apply segment w g (fun i => d+i-w.length) (P+1) w.length (by omega) (by omega) le_rfl
    intro i hi hi' _
    have h := tail i hi' (by omega)
    have a := ht w[i] (d+i-w.length) (by omega) (by omega)
    dsimp only [g, jumpGate]
    rw [if_pos (by omega), a]
    omega
  exact fun h => h (by simpa [g] using post)

lemma ordinary_run (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d R j p D : ℕ)
    (w : List α) (hd : d < n) (hj : d < j) (hjn : j ≤ n+1)
    (hp : p = min j n + D) (hw : n+D < w.length)
    (pre : ∀ (i : ℕ) (hi : i < w.length), i < d → f i w[i] = i+1)
    (wait : ∀ (i : ℕ) (hi : i < w.length), min j n ≤ i → i < p →
      min j n = j ∧ ¬ (R ≤ t w[i] ∧ t w[i] ≤ j+1))
    (fire : ∀ (hi : p < w.length), min j n = j → R ≤ t w[p] ∧ t w[p] ≤ j+1) :
    (w.take (n+D+1)).foldl (jumpGate f t ret n d R j (n+1) 0 0 false) 0 =
      ret w[n+D] := by
  let g := jumpGate f t ret n d R j (n+1) 0 0 false
  have start : (w.take (min j n)).foldl g 0 = min j n := by
    apply segment w g (fun i => i) 0 _ rfl (by omega) (by omega)
    intro i _ hi hi'
    dsimp only [g, jumpGate]
    by_cases h : i < d
    · rw [if_pos h, pre i hi' h]
      omega
    · split_ifs <;> omega
  have hold : (w.take p).foldl g 0 = min j n := by
    apply segment w g (fun _ => min j n) (min j n) _ start (by omega) (by omega)
    intro i hi hip hi'
    dsimp only [g, jumpGate]
    rw [if_neg (by omega), if_pos (wait i hi' hi hip)]
  have count : (w.take (n+D)).foldl g 0 = n := by
    have h := segment w g (fun i => i-D) p (n+D) (by omega) (by omega) (by omega)
    refine (h ?_).trans (by omega)
    intro i hi hil hi'
    dsimp only [g, jumpGate]
    rw [if_neg (by omega), if_neg ?_, if_neg (by rintro ⟨e,_⟩; omega), if_pos (by omega)]
    · omega
    · rintro ⟨h₁,h₂⟩
      have hip : i=p := by omega
      subst i
      exact h₂ (fire hi' (by omega))
  rw [List.take_succ_eq_append_getElem hw, List.foldl_append, count]
  simp only [List.foldl_cons,List.foldl_nil,jumpGate]
  rw [if_neg (by omega), if_neg ?_, if_neg (by rintro ⟨e,_⟩; omega), if_neg (by omega)]
  rintro ⟨h₁,h₂⟩
  have hip : n+D=p := by omega
  rw [← hip] at fire
  exact h₂ (fire (by omega) (by omega))

end GateWidth

namespace GateWidth

lemma jump_run {α : Type} (f : ℕ → α → ℕ) (t ret : α → ℕ) (n d R z δ b p : ℕ)
    (c : Bool) (w : List α) (hd : d < n) (hp : d+1 ≤ p)
    (hz : d+1+δ ≤ z) (hzn : z ≤ n) (hδ : 0 < δ)
    (hw : p + (n-(d+1)) + δ < w.length) (hpw : p < w.length)
    (pre : ∀ (i : ℕ) (hi : i < w.length), i < d → f i w[i] = i+1)
    (wait : ∀ (i : ℕ) (hi : i < w.length), d+1 ≤ i → i < p →
      ¬ (R ≤ t w[i] ∧ t w[i] ≤ d+2))
    (fire : R ≤ t w[p] ∧ t w[p] ≤ d+2)
    (h1 : ∀ hi : p + (z-(d+1)) < w.length, (t w[p + (z-(d+1))]).testBit b = c)
    (h2 : ∀ hi : p + (z-(d+1)) + δ < w.length,
      (t w[p + (z-(d+1)) + δ]).testBit b ≠ c) :
    (w.take (p + (n-(d+1)) + δ + 1)).foldl
        (jumpGate f t ret n d R (d+1) z δ b c) 0 = ret w[p + (n-(d+1)) + δ] := by
  let g := jumpGate f t ret n d R (d+1) z δ b c
  let u := p + (z-(d+1))
  let v := p + (n-(d+1)) + δ
  have hu : u + (d+1) = p + z := by dsimp [u]; omega
  have hv : v + (d+1) = p + n + δ := by dsimp [v]; omega
  have hvw : v < w.length := hw
  have huw : u < w.length := by omega
  have start : (w.take (d+1)).foldl g 0 = d+1 := by
    apply segment w g (fun i => i) 0 (d+1) rfl (by omega) (by omega)
    intro i _ hi hi'
    dsimp only [g, jumpGate]
    by_cases h : i < d
    · rw [if_pos h, pre i hi' h]
      omega
    · rw [if_neg h, if_neg (by rintro ⟨heq, _⟩; omega),
        if_neg (by rintro ⟨heq, _⟩; omega), if_pos (by omega)]
  have hold : (w.take p).foldl g 0 = d+1 := by
    apply segment w g (fun _ => d+1) (d+1) p start hp hpw.le
    intro i hi hip hi'
    dsimp only [g, jumpGate]
    rw [if_neg (by omega), if_pos ⟨rfl, wait i hi' hi hip⟩]
  have first : (w.take u).foldl g 0 = z := by
    have h := segment w g (fun i => d+1+(i-p)) p u (by omega) (by omega) huw.le
    refine (h ?_).trans (by omega)
    intro i hi hiu hi'
    dsimp only [g, jumpGate]
    rw [if_neg (by omega), if_neg ?_, if_neg (by rintro ⟨heq, _⟩; omega),
      if_pos (by omega)]
    · omega
    · rintro ⟨he, hn⟩
      have eq : i = p := by omega
      subst i
      exact hn fire
  have turn : (w.take (u+1)).foldl g 0 = z+1-δ := by
    rw [List.take_succ_eq_append_getElem huw, List.foldl_append, first]
    simp only [List.foldl_cons, List.foldl_nil, g, jumpGate]
    rw [if_neg (by omega), if_neg (by rintro ⟨heq, _⟩; omega),
      if_pos ⟨True.intro, h1 huw⟩]
  have miss (i : ℕ) (hi : i < w.length) (q : ℕ) (he : q+p+δ = i+(d+1)) :
      ¬ (q = z ∧ (t w[i]).testBit b = c) := by
    rintro ⟨hq, hc⟩
    have eq : i = p + (z-(d+1)) + δ := by omega
    subst i
    exact h2 hi hc
  have count : (w.take v).foldl g 0 = n := by
    have h := segment w g (fun i => d+1+(i-p-δ)) (u+1) v (by omega)
      (by omega) hvw.le
    refine (h ?_).trans (by omega)
    intro i hi hiv hi'
    dsimp only [g, jumpGate]
    rw [if_neg (by omega), if_neg (by rintro ⟨heq, _⟩; omega),
      if_neg (miss i hi' (d+1+(i-p-δ)) (by omega)), if_pos (by omega)]
    omega
  change (w.take (v+1)).foldl g 0 = ret w[v]
  rw [List.take_succ_eq_append_getElem hvw, List.foldl_append, count]
  simp only [List.foldl_cons, List.foldl_nil, g, jumpGate]
  rw [if_neg (by omega), if_neg (by rintro ⟨heq, _⟩; omega),
    if_neg (miss v hvw n (by omega)), if_neg (by omega)]

end GateWidth

namespace GateWidth

lemma jump_or_early {α : Type} (w : List α) (t : α → ℕ) (n d p δ : ℕ)
    (hd : d < n) (hδ : 0 < δ) (hw : p + (n-(d+1)) + δ < w.length)
    (ht : ∀ (i : ℕ) (hi : i < w.length), t w[i] ≤ n) :
    (∃ k b : ℕ, (k+1)*δ ≤ n-(d+1) ∧ b ≤ Nat.log 2 n ∧
      ∃ hi : p + (n-(d+1)-k*δ) + δ < w.length,
      ∃ hj : p + (n-(d+1)-k*δ) < w.length,
        (t w[p + (n-(d+1)-k*δ)]).testBit b ≠ (t w[p + (n-(d+1)-k*δ) + δ]).testBit b) ∨
    (∃ u < δ, u ≤ n-(d+1) ∧ ∃ hu : p+δ+u < w.length, t w[p+δ+u] = t w[p + (n-(d+1)) + δ]) := by
  classical
  refine or_iff_not_imp_left.mpr fun miss => ?_
  let m := n-(d+1)
  have bound : p+m+δ < w.length := hw
  have step (k : ℕ) (hk : (k+1)*δ ≤ m)
      (hi : p+(m-k*δ)+δ < w.length) (hj : p+(m-k*δ) < w.length) :
      t w[p+(m-k*δ)] = t w[p+(m-k*δ)+δ] := by
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b ≤ Nat.log 2 n
    · by_contra ne
      exact miss ⟨k,b,hk,hb,hi,hj,ne⟩
    · have hp : n < 2^b := (Nat.log_lt_iff_lt_pow (x := b) (by decide : 1 < 2)
        (by omega : n ≠ 0)).mp (by omega)
      exact (Nat.testBit_eq_false_of_lt ((ht _ hj).trans_lt hp)).trans
        (Nat.testBit_eq_false_of_lt ((ht _ hi).trans_lt hp)).symm
  -- In the absence of a bit change, follow the last symbol back along the progression.
  have go (k r : ℕ) (he : r+k*δ = m) (hr : p+r+δ < w.length) :
      t w[p+r+δ] = t w[p+m+δ] := by
    induction k generalizing r with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero] at he
      exact congrArg t (getElem_congr (rfl : w = w)
        (show p+r+δ = p+m+δ by omega) hr)
    | succ k ih =>
      have hk : (k+1)*δ ≤ m := by
        rw [← he]
        exact Nat.le_add_left _ _
      rw [Nat.succ_mul] at he
      have hi : p+(m-k*δ)+δ < w.length := by omega
      have hj : p+(m-k*δ) < w.length := by omega
      calc
        t w[p+r+δ] = t w[p+(m-k*δ)] := congrArg t (getElem_congr (rfl : w = w)
          (show p+r+δ = p+(m-k*δ) by omega) hr)
        _ = t w[p+(m-k*δ)+δ] := step k hk hi hj
        _ = t w[p+m+δ] := ih (m-k*δ) (by omega) hi
  have hm := Nat.mod_add_div' m δ
  have hu : p+δ+m%δ < w.length := by omega
  refine ⟨m%δ,Nat.mod_lt m hδ,Nat.mod_le _ _,hu,?_⟩
  exact (congrArg t (getElem_congr (rfl : w = w)
    (show p+δ+m%δ = p+m%δ+δ by omega) hu)).trans (go (m/δ) (m%δ) hm (by omega))

end GateWidth

namespace GateWidth
variable {α : Type}

def fixedFactor (f : ℕ → α → ℕ) (t : α → ℕ) (n d y j : ℕ) :=
  jumpLanguage f t (fun _ => y) n d y j (n+1) 0 0 false

def adjustedFactor (f : ℕ → α → ℕ) (t : α → ℕ) (n d R l j : ℕ) :=
  jumpLanguage f t (fun a => min d (t a-l)) n d R j (n+1) 0 0 false

def delayFactor (f : ℕ → α → ℕ) (t : α → ℕ) (n d R l δ k b : ℕ) (c : Bool) :=
  jumpLanguage f t (fun a => min d (t a-l)) n d R (d+1) (d+1+(n-(d+1)-k*δ)) δ b c

def hasBlock (f : ℕ → α → ℕ) (t : α → ℕ) (n d m H : ℕ)
    (S : Finset (Language α)) : Prop :=
  (∀ i j : ℕ, i ≤ d/m+1 → d < j → j ≤ d+H →
    fixedFactor f t n d (min d (i*m)) j ∈ S) ∧
  (∀ i l j : ℕ, i ≤ d/H → l < 2*m → d < j → j ≤ n →
    adjustedFactor f t n d (i*H) l j ∈ S) ∧
  (∀ i l δ k b : ℕ, ∀ c : Bool, i ≤ d/H → l < 2*m → 0 < δ → δ < H →
    (k+1)*δ ≤ n-(d+1) → b ≤ Nat.log 2 n →
    delayFactor f t n d (i*H) l δ k b c ∈ S)

lemma block_exists (f : ℕ → α → ℕ) (t : α → ℕ) (n d m H : ℕ) :
    ∃ S : Finset (Language α),
      S.card ≤ (d/m+2)*H + (d/H+1)*(2*m)*(n+2*n*(Nat.log 2 n+1)*(Nat.log 2 n+1)*2) ∧
      hasBlock f t n d m H S := by
  classical
  obtain ⟨P,hP,inP⟩ := op_3013_jump_pair_count n H
  let W := Finset.range (d/m+2) ×ˢ Finset.Ioc d (d+H)
  let I := Finset.range (d/H+1) ×ˢ Finset.range (2*m)
  let J := (P ×ˢ Finset.range (Nat.log 2 n+1)) ×ˢ (Finset.univ : Finset Bool)
  let A := W.image fun u => fixedFactor f t n d (min d (u.1*m)) u.2
  let B := (I ×ˢ Finset.Ioc d n).image fun u =>
    adjustedFactor f t n d (u.1.1*H) u.1.2 u.2
  let C := (I ×ˢ J).image fun u =>
    delayFactor f t n d (u.1.1*H) u.1.2 u.2.1.1.1 u.2.1.1.2 u.2.1.2 u.2.2
  refine ⟨A ∪ (B ∪ C),?_,?_,?_,?_⟩
  · have aw : A.card ≤ (d/m+2)*H := Finset.card_image_le.trans (by simp [W])
    have bj : B.card ≤ I.card*n := Finset.card_image_le.trans (by
      rw [Finset.card_product, Nat.card_Ioc]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have cj : C.card ≤ I.card*(2*n*(Nat.log 2 n+1)*(Nat.log 2 n+1)*2) :=
      Finset.card_image_le.trans (by
        simp only [J, Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_range]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hP)))
    have hI : (d/H+1)*(2*m) = I.card := by simp [I]
    rw [hI, Nat.mul_add I.card]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add aw ((Finset.card_union_le _ _).trans (Nat.add_le_add bj cj)))
  · intro i j hi hj hj'
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by dsimp; omega),Finset.mem_Ioc.mpr ⟨hj,hj'⟩⟩,rfl⟩)
  · intro i l j hi hl hj hj'
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨((i,l),j),Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),Finset.mem_range.mpr hl⟩,
        Finset.mem_Ioc.mpr ⟨hj,hj'⟩⟩,rfl⟩))
  · intro i l δ k b c hi hl hδ hδ' hk hb
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨((i,l),(((δ,k),b),c)),Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),Finset.mem_range.mpr hl⟩,
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨inP δ k hδ hδ' (by omega),Finset.mem_range.mpr (Nat.lt_succ_of_le hb)⟩,
            Finset.mem_univ _⟩⟩,rfl⟩))

def hasFamily (f : ℕ → α → ℕ) (t : α → ℕ) (n d u : ℕ)
    (S : Finset (Language α)) : Prop :=
  (∀ r, r ≤ d → fixedFactor f t n d r (n+1) ∈ S) ∧
  (∀ i j : ℕ, i ≤ d/u+1 → d < j → j ≤ n →
    fixedFactor f t n d (min d (i*u)) j ∈ S) ∧
  (∀ b : ℕ, b ≤ Nat.log 2 (n+2) → 2^b ≤ u → hasBlock f t n d (2^b) (2^b*u) S)

lemma family_exists (f : ℕ → α → ℕ) (t : α → ℕ) (n d u : ℕ) (hd : d ≤ n)
    (hu : 1 ≤ u) (hn : n+2 ≤ u^2) :
    ∃ S : Finset (Language α), n+1+S.card ≤ 32*u^3*(Nat.log 2 (n+2)+1)^3 ∧
      hasFamily f t n d u S := by
  classical
  obtain ⟨C,hC,cost⟩ := op_3013_dyadic_width_arithmetic n d u hd hu hn
  let A := (Finset.range (d+1)).image fun r => fixedFactor f t n d r (n+1)
  let B := (Finset.range (d/u+2) ×ˢ Finset.Ioc d n).image fun u' =>
    fixedFactor f t n d (min d (u'.1*u)) u'.2
  let I := (Finset.range (Nat.log 2 (n+2)+1)).filter fun b => 2^b ≤ u
  choose G hG gG using fun b : ℕ => block_exists f t n d (2^b) (2^b*u)
  refine ⟨A ∪ B ∪ I.biUnion G,?_,?_,?_,?_⟩
  · have ha : A.card ≤ d+1 := Finset.card_image_le.trans (by simp)
    have hb : B.card ≤ (d/u+2)*n := Finset.card_image_le.trans (by
      rw [Finset.card_product, Finset.card_range, Nat.card_Ioc]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have gi : ∀ b ∈ I, (G b).card ≤ C :=
      fun b h => (hG b).trans (cost _ (by exact Nat.two_pow_pos _) (Finset.mem_filter.mp h).2)
    have ic : I.card ≤ Nat.log 2 (n+2)+1 := (Finset.card_filter_le _ _).trans (by simp)
    exact le_trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb))
        ((Finset.card_biUnion_le_card_mul I G C gi).trans (Nat.mul_le_mul_right C ic)))) _) hC
  · intro r hr
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨r,Finset.mem_range.mpr (by omega),rfl⟩))
  · intro i j hi hj hj'
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,j),Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by dsimp; omega),Finset.mem_Ioc.mpr ⟨hj,hj'⟩⟩,rfl⟩))
  · intro b hb hm
    have hbi : b ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hm⟩
    have inc : G b ⊆ A ∪ B ∪ I.biUnion G :=
      fun _ h => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,hbi,h⟩)
    obtain ⟨hs,ha,hj⟩ := gG b
    exact ⟨fun i j hi h1 h2 => inc (hs i j hi h1 h2),
      fun i l j hi hl h1 h2 => inc (ha i l j hi hl h1 h2),
      fun i l δ k v c hi hl h1 h2 hk hv => inc (hj i l δ k v c hi hl h1 h2 hk hv)⟩

end GateWidth

namespace GateWidth
variable {α : Type}

structure Ready (f : ℕ → α → ℕ) (t : α → ℕ) (w : List α) (n d e r D : ℕ) : Prop where
  hd : d < n
  hf : ∀ q a, q+1 ≤ f q a
  ht : ∀ a, ∀ i, t a ≤ i → i < n → f i a = i+1
  len : w.length = n+e+1
  hr : r ≤ d
  eqn : e+r = d+D
  pre : ∀ (i : ℕ) (hi : i < w.length), i < d → f i w[i] = i+1
  letters : ∀ (p : ℕ) (hp : p < w.length),
    t w[p] ≤ n ∧ (p+1 < t w[p] ∨ t w[p]+e+1 ≤ p)
  tail : ∀ (i : ℕ) (hi : i < w.length), n+D < i → t w[i]+w.length ≤ d+i

def caught (f : ℕ → α → ℕ) (n d : ℕ) (w : List α) (S : Finset (Language α)) : Prop :=
  ∃ K ∈ S, admissible f n d K ∧ w ∉ K

lemma prepare (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (hd : d < n)
    (hf : ∀ q a, q+1 ≤ f q a)
    (ht : ∀ a, 1 ≤ t a ∧ t a ≤ n ∧ f (t a-1) a ≠ t a ∧
      ∀ i, t a ≤ i → i < n → f i a = i+1)
    (w : List α) (hl : n < w.length)
    (ok : ∀ (i p : ℕ) (hp : p < w.length), i < n → i ≤ p →
      p+n ≤ w.length+i → f i w[p] = i+1) :
    ∃ e r D, Ready f t w n d e r D ∧
      (D = 0 ∨ ∃ hw : n+D < w.length, r ≤ t w[n+D]) := by
  classical
  obtain ⟨e, hL⟩ : ∃ e, w.length = n+e+1 := ⟨w.length-n-1,by omega⟩
  let B (z : ℕ) := z = e ∨ ∃ hz : n+e-z < w.length, d ≤ t w[n+e-z] + z
  have ex : ∃ z, B z := ⟨e, Or.inl rfl⟩
  let x := Nat.find ex
  have xe : x ≤ e := Nat.find_min' ex (Or.inl rfl)
  have xd : x ≤ d := Nat.find_min' ex (Or.inr ⟨by omega, by omega⟩)
  refine ⟨e,d-x,e-x,⟨hd,hf,fun a => (ht a).2.2.2,hL,by omega,by omega,?_,?_,?_⟩,?_⟩
  · exact fun i hi hir => ok i i hi (by omega) le_rfl (by omega)
  · intro p hp
    obtain ⟨hm,hM,hb,_⟩ := ht w[p]
    refine ⟨hM,?_⟩
    by_contra! h
    have := ok (t w[p]-1) p hp (by omega) (by omega) (by omega)
    omega
  · intro i hi h
    by_contra! fail
    have hix : n+e-(n+e-i) = i := by omega
    have hx : x ≤ n+e-i := Nat.find_min' ex (Or.inr ⟨by omega,by
      simp only [hix]
      omega⟩)
    omega
  · obtain (hx|⟨hi,h⟩) : B x := Nat.find_spec ex
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega,?_⟩
      simp only [show n+(e-x) = n+e-x by omega]
      omega

lemma first_low (w : List α) (t : α → ℕ) (n d e R Q : ℕ)
    (letters : ∀ (p : ℕ) (hp : p < w.length),
      t w[p] ≤ n ∧ (p+1 < t w[p] ∨ t w[p]+e+1 ≤ p))
    (hQ : Q < w.length) (hdQ : d < Q) (hT : R ≤ t w[Q] ∧ t w[Q] ≤ Q+1) :
    ∃ p, ∃ hp : p < w.length, d < p ∧ p ≤ Q ∧ R ≤ t w[p] ∧ t w[p]+e+1 ≤ p ∧
      ∀ (i : ℕ) (hi : i < w.length), d < i → i < p → ¬ (R ≤ t w[i] ∧ t w[i] ≤ i+1) := by
  classical
  let A (i : ℕ) := d < i ∧ ∃ hi : i < w.length, R ≤ t w[i] ∧ t w[i] ≤ i+1
  have wit : A Q := ⟨hdQ,hQ,hT⟩
  have ep : ∃ i, A i := ⟨_,wit⟩
  let p := Nat.find ep
  have hpQ : p ≤ Q := Nat.find_min' ep wit
  obtain ⟨dp,hi,hx,ht⟩ : A p := Nat.find_spec ep
  have lo := (letters _ hi).2
  refine ⟨p,hi,dp,hpQ,hx,by omega,?_⟩
  intro i hi di hip hm
  exact Nat.find_min ep hip ⟨di,hi,hm⟩

lemma rounding (r d m : ℕ) (hr : r ≤ d) (hm : 1 ≤ m) :
    ∃ i ≤ d/m+1, r ≤ min d (i*m) ∧ min d (i*m) < r+m := by
  have a := Nat.mod_add_div' r m
  have b := Nat.mod_lt r hm
  have c := Nat.div_le_div_right hr (c := m)
  by_cases h : r%m = 0
  · exact ⟨r/m,by omega,by omega,by omega⟩
  · refine ⟨r/m+1,by omega,?_⟩
    rw [Nat.succ_mul]
    omega

lemma fixed_hit {f : ℕ → α → ℕ} {t : α → ℕ} {w : List α} {n d e r D : ℕ}
    (h : Ready f t w n d e r D) (S : Finset (Language α)) (y Q M : ℕ)
    (hy : r ≤ y) (hyd : y ≤ d) (hw : Q < w.length) (hdQ : d < Q)
    (hq : Q ≤ n+D) (hM : Q ≤ M+D) (hT : y ≤ t w[Q] ∧ t w[Q] ≤ Q+1)
    (inn : ∀ j, d < j → j ≤ M → fixedFactor f t n d y j ∈ S) :
    caught f n d w S := by
  have hd := h.hd
  have hl := h.len
  have he := h.eqn
  obtain ⟨p,hpw,hpd,hpq,ht,lo,hmin⟩ := first_low w t n d e y Q h.letters hw hdQ hT
  let D' := e+y-d
  let j := p-D'
  have hD : d+D'=e+y := by unfold D'; omega
  have hj : d < j := by unfold j; omega
  have hp : p=j+D' := by unfold j; omega
  refine ⟨_,inn j hj (by omega),
    jump_admissible f t (fun _ => y) n d y j (n+1) 0 0 false hd hj
      (by omega) (by omega) (fun _ => hyd) h.hf,?_⟩
  apply after_reset f t (fun _ => y) n d y j (n+1) 0 0 false w (n+D') y
    hd h.ht (by omega) hyd (fun i hi h' => h.tail i hi (by omega))
  apply ordinary_run f t (fun _ => y) n d y j p D' w hd hj (by omega)
    (by omega) (by omega) h.pre
  · intro i hi hji hip
    refine ⟨by omega,?_⟩
    rintro ⟨h1,h2⟩
    exact hmin i hi (by omega) hip ⟨h1,by omega⟩
  · intro _ _
    exact ⟨ht,by omega⟩

end GateWidth

namespace GateWidth
variable {α : Type}

lemma block_hit {f : ℕ → α → ℕ} {t : α → ℕ} {w : List α} {n d e r D : ℕ}
    (h : Ready f t w n d e r D) (S : Finset (Language α)) (m H : ℕ)
    (hm : 1 ≤ m) (hH : 1 ≤ H) (G : hasBlock f t n d m H S)
    (hw : n+D < w.length) (hTd : t w[n+D] < d)
    (hT : r ≤ t w[n+D]) (hg : m ≤ t w[n+D] - r + 1) (hg' : t w[n+D] - r + 1 < 2*m) :
    caught f n d w S := by
  have hd := h.hd
  have hl := h.len
  have he := h.eqn
  have hr := h.hr
  let R := r/H*H
  let l := t w[n+D] - r
  have hi : r/H ≤ d/H := Nat.div_le_div_right hr
  have Rr : R ≤ r := Nat.div_mul_le_self _ _
  have rR : r < R+H := by
    have := Nat.mod_add_div' r H
    have := Nat.mod_lt r hH
    unfold R
    omega
  have lt : l < 2*m := by unfold l; omega
  let ret := fun a => min d (t a-l)
  have ret0 : ret w[n+D] = r := by unfold ret l; omega
  obtain ⟨p,hpw,hpd,hpq,ht,lo,hmin⟩ :=
    first_low w t n d e R (n+D) h.letters hw (by omega) ⟨by omega,by omega⟩
  by_cases late : d+1+D ≤ p
  · let j := p-D
    have hj : d < j := by unfold j; omega
    have hp : p = j+D := by unfold j; omega
    refine ⟨_,G.2.1 (r/H) l j hi lt hj (by omega),
      jump_admissible f t ret n d R j (n+1) 0 0 false hd hj
        (by omega) (by omega) (fun _ => min_le_left _ _) h.hf,?_⟩
    apply after_reset f t ret n d R j (n+1) 0 0 false w (n+D) r
      hd h.ht (by omega) hr h.tail
    refine Eq.trans (ordinary_run f t ret n d R j p D w hd hj
      (by omega) (by omega) hw h.pre ?_ ?_) ret0
    · intro i hi hji hip
      refine ⟨by omega,?_⟩
      rintro ⟨h1,h2⟩
      exact hmin i hi (by omega) hip ⟨h1,by omega⟩
    · intro _ _
      exact ⟨ht,by omega⟩
  let δ := d+1+D-p
  have hδ : 0 < δ := by unfold δ; omega
  have hδH : δ < H := by unfold δ; omega
  have hpos : p + (n-(d+1)) + δ = n+D := by unfold δ; omega
  have hw' : p + (n-(d+1)) + δ < w.length := by omega
  rcases jump_or_early w t n d p δ hd hδ hw' (fun i h' => (h.letters i h').1) with
    ⟨k,b,hk,hb,h2,h1,neq⟩|⟨v,hv,hvm,hv',same⟩
  · let z := d+1+(n-(d+1)-k*δ)
    let c := (t w[p+(n-(d+1)-k*δ)]).testBit b
    have hz : d+1+δ ≤ z := by
      rw [Nat.succ_mul] at hk
      unfold z
      omega
    have hzn : z ≤ n := by unfold z; omega
    refine ⟨_,G.2.2 (r/H) l δ k b c hi lt hδ hδH hk hb,
      jump_admissible f t ret n d R (d+1) z δ b c hd (by omega) (by omega)
        (by omega) (fun _ => min_le_left _ _) h.hf,?_⟩
    apply after_reset f t ret n d R (d+1) z δ b c w (n+D) r hd h.ht (by omega) hr h.tail
    have ez : z-(d+1)=n-(d+1)-k*δ := by unfold z; omega
    have run := jump_run f t ret n d R z δ b p c w hd hpd hz hzn hδ hw' hpw
      h.pre (by
        intro i hi di ip ha
        exact hmin i hi di ip ⟨ha.1,by have := ha.2; omega⟩)
      ⟨ht,by omega⟩ (by intro hi; simp only [ez]; rfl) (by intro hi; simp only [ez]; exact Ne.symm neq)
    simp only [hpos] at run
    exact run.trans ret0
  · simp only [hpos] at same
    obtain ⟨i,hi',hyr,hy⟩ := rounding r d m hr hm
    apply fixed_hit h S (min d (i*m)) (p+δ+v) (d+H)
      hyr (min_le_left _ _) hv' (by omega) (by omega) (by omega) ⟨by omega,by omega⟩
    exact fun j hj hj' => G.1 i j hi' hj hj'

lemma family_hit {f : ℕ → α → ℕ} {t : α → ℕ} {w : List α} {n d e r D : ℕ}
    (h : Ready f t w n d e r D) (S : Finset (Language α)) (u : ℕ) (hu : 1 ≤ u)
    (G : hasFamily f t n d u S)
    (cut : D = 0 ∨ ∃ hw : n+D < w.length, r ≤ t w[n+D]) :
    caught f n d w S := by
  have hd := h.hd
  have hl := h.len
  have he := h.eqn
  have hr := h.hr
  rcases cut with h0 | ⟨hw,hT⟩
  · subst D
    refine ⟨_,G.1 r hr,
      jump_admissible f t (fun _ => r) n d r (n+1) (n+1) 0 0 false hd
        (by omega) (by omega) (by omega) (fun _ => hr) h.hf,?_⟩
    apply after_reset f t (fun _ => r) n d r (n+1) (n+1) 0 0 false w (n+0) r
      hd h.ht (by omega) hr h.tail
    exact ordinary_run f t (fun _ => r) n d r (n+1) n 0 w hd (by omega) le_rfl
      (by omega) (by omega) h.pre (by intros; omega) (by intros; omega)
  have ht := (h.letters _ hw).1
  by_cases big : d ≤ t w[n+D] ∨ u ≤ t w[n+D] - r + 1
  · obtain ⟨i,hi,hyr,hyT⟩ : ∃ i ≤ d/u+1, r ≤ min d (i*u) ∧ min d (i*u) ≤ t w[n+D] := by
      rcases big with a|a
      · have := Nat.mod_lt d hu
        have := Nat.mod_add_div' d u
        refine ⟨d/u+1,le_rfl,?_⟩
        rw [Nat.succ_mul]
        omega
      · obtain ⟨i,hi,hyr,hy⟩ := rounding r d u hr hu
        exact ⟨i,hi,hyr,by omega⟩
    apply fixed_hit h S (min d (i*u)) (n+D) n hyr (min_le_left _ _) hw
      (by omega) le_rfl le_rfl ⟨hyT,by omega⟩
    exact fun j hj hj' => G.2.1 i j hi hj hj'
  let b := Nat.log 2 (t w[n+D] - r + 1)
  have hb : b ≤ Nat.log 2 (n+2) := Nat.log_mono_right (by omega)
  have hm : 1 ≤ 2^b := Nat.two_pow_pos _
  have hg : 2^b ≤ t w[n+D] - r + 1 := Nat.pow_log_le_self _ (by omega)
  have hg' : t w[n+D] - r + 1 < 2*2^b := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  exact block_hit h S _ _ hm (Nat.mul_pos hm hu) (G.2.2 b hb (by omega)) hw
    (by omega) hT hg hg'

end GateWidth

theorem op_3013_jump_residual_cover {α : Type}
    (f : ℕ → α → ℕ) (n d u : ℕ) (hd : d < n) (hu : 1 ≤ u) (hn : n+2 ≤ u^2)
    (hf : ∀ q a, q+1 ≤ f q a) (hskip : ∀ a, ∃ i < n, f i a ≠ i+1) :
    ∃ S : Finset (Language α), n+1+S.card ≤ 32*u^3*(Nat.log 2 (n+2)+1)^3 ∧
      (∀ K ∈ S, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧
        ∀ w : List α, w.foldl f 0 ≤ n → w.foldl f 0 ≠ d → w ∈ K) ∧
      ∀ w : List α, n < w.length →
        (∀ (i p : ℕ) (hp : p < w.length), i < n → i ≤ p →
          p+n ≤ w.length+i → f i w[p] = i+1) → ∃ K ∈ S, w ∉ K := by
  classical
  have ex (a : α) : ∃ t, 1 ≤ t ∧ t ≤ n ∧ f (t-1) a ≠ t ∧
      ∀ i, t ≤ i → i < n → f i a = i+1 := by
    let U := (Finset.range n).filter fun i => f i a ≠ i+1
    obtain ⟨i,hi,hs⟩ := hskip a
    have hU : U.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hs⟩⟩
    let m := U.max' hU
    have hm : m ∈ U := Finset.max'_mem U hU
    obtain ⟨ht,hn⟩ := Finset.mem_filter.mp hm
    have := Finset.mem_range.mp ht
    refine ⟨m+1,by omega,by omega,by simpa using hn,?_⟩
    intro k hk hkn
    by_contra ne
    have : k ≤ m := Finset.le_max' U k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn,ne⟩)
    omega
  choose t ht using ex
  obtain ⟨S,hS,G⟩ := GateWidth.family_exists f t n d u hd.le hu hn
  refine ⟨S.filter (GateWidth.admissible f n d),?_,?_,?_⟩
  · exact (Nat.add_le_add_left (Finset.card_filter_le _ _) _).trans hS
  · exact fun K hk => (Finset.mem_filter.mp hk).2
  · intro w hl ok
    obtain ⟨e,r,D,h,cut⟩ := GateWidth.prepare f t n d hd hf ht w hl ok
    obtain ⟨K,hk,ha,ne⟩ := GateWidth.family_hit h S u hu G cut
    exact ⟨K,Finset.mem_filter.mpr ⟨hk,ha⟩,ne⟩
