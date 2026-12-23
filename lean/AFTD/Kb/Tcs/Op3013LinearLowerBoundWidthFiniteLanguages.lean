import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.BinaryProgressLanguageComposite

/-!
# op_3013_linear_lower_bound_width_finite_languages

Topic: automata   Node: f9f5002d0ce9

Provenance: formalization of a published result. Source: arXiv:2612.05989 Theorem 21

For every natural number m, there exists a finite language L over the two-element alphabet Fin 2 such that L is composite, the Myhill-Nerode index of L equals 4 * m + 7, and the width of L is at least m + 1.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

namespace WidthBinary

private abbrev Letters := List (Fin 2)
private abbrev BinLang := Language (Fin 2)

-- Use natural counters. All positions past 4m+5 represent the same rejecting state.
private def advance (q : ℕ) (a : Fin 2) : ℕ :=
  if a=0 then (if q=0 then 2 else q+1)
  else if q=1 then 3 else if q%4=2 then q+4 else q+1

private lemma advance_bounds (q : ℕ) (a : Fin 2) : q+1 ≤ advance q a ∧ advance q a ≤ q+4 := by
  unfold advance
  split_ifs <;> omega

private def family (m : ℕ) : BinLang := {w | w.foldl advance 0 < 4*m+6}
private def zeros (s : ℕ) : Letters := List.replicate s 0
private def lead (p : ℕ) : Letters := if p=0 then [] else 1 :: zeros (p-1)
private def trail (i r : ℕ) : Letters := lead (4*i+2) ++ 1 :: zeros r
private def probe (m i : ℕ) : Letters := trail i (4*(m-i))

private lemma zeros_add (r s : ℕ) : zeros r ++ zeros s = zeros (r+s) :=
  (List.replicate_add r s 0).symm

private lemma run_zeros (s q : ℕ) (hq : 0 < q) :
    (zeros s).foldl advance q = q+s := by
  induction s generalizing q with
  | zero => rfl
  | succ s ih =>
    have e : advance q 0 = q+1 := by simp [advance,hq.ne']
    rw [show zeros (s+1) = 0 :: zeros s from List.replicate_succ,List.foldl_cons,e,
      ih _ (by omega)]
    omega

private lemma zeros_le (s q : ℕ) :
    (zeros s).foldl advance q ≤ max 1 q+s := by
  by_cases h : 0<q
  · rw [run_zeros _ _ h]; omega
  have e : q=0 := by omega
  subst q
  cases s with
  | zero => exact Nat.zero_le _
  | succ s =>
    rw [show zeros (s+1) = 0 :: zeros s from List.replicate_succ,List.foldl_cons,
      show advance 0 0 = 2 by decide,run_zeros _ _ (by decide)]
    omega

private lemma lead_run (p : ℕ) : (lead p).foldl advance 0 = p := by
  cases p with
  | zero => rfl
  | succ p =>
    rw [show lead (p+1) = 1 :: zeros p by simp [lead],List.foldl_cons,
        show advance 0 1 = 1 by decide,run_zeros _ _ (by decide)]
    omega

private lemma lead_more (q s : ℕ) (hq : 0<q) : lead q ++ zeros s = lead (q+s) := by
  simp only [lead,if_neg hq.ne',if_neg (by omega : q+s≠0),List.cons_append,zeros_add]
  rw [show q-1+s=q+s-1 by omega]

private lemma trail_run (i r : ℕ) : (trail i r).foldl advance 0 = 4*i+6+r := by
  have e : advance (4*i+2) 1 = 4*i+6 := by
    unfold advance
    simp only [one_ne_zero,if_false]
    split_ifs <;> omega
  rw [trail,List.foldl_append,lead_run,List.foldl_cons,e,run_zeros _ _ (by omega)]

private lemma outside (m i : ℕ) (hi : i ≤ m) : probe m i ∉ family m := by
  change ¬ (trail i (4*(m-i))).foldl advance 0 < 4*m+6
  rw [trail_run]
  omega

private lemma extra (m j : ℕ) (hj : j ≤ m) : 1 :: probe m j ∈ family m := by
  have pre : (1 :: lead (4*j+2)).foldl advance 0 = 4*j+4 := by
    rw [show lead (4*j+2) = 1 :: zeros (4*j+1) by simp [lead],
      List.foldl_cons,List.foldl_cons,show advance (advance 0 1) 1 = 3 by decide,
      run_zeros _ _ (by decide)]
    omega
  have e : advance (4*j+4) 1 = 4*j+5 := by
    unfold advance
    simp only [one_ne_zero,if_false]
    split_ifs <;> omega
  change ((1 :: lead (4*j+2))++1 :: zeros (4*(m-j))).foldl advance 0 < 4*m+6
  rw [List.foldl_append,pre,List.foldl_cons,e,run_zeros _ _ (by omega)]
  omega

private lemma count (M : BinLang) (reg : M.IsRegular) (n : ℕ) (g : ℕ → Letters)
    (sep : ∀ p q, p < q → q < n → M.leftQuotient (g p) ≠ M.leftQuotient (g q)) :
    n ≤ myhill_nerode_index M := by
  let _ : Finite (Set.range M.leftQuotient) := reg.finite_range_leftQuotient
  let f := fun i : Fin n => Set.rangeFactorization M.leftQuotient (g i.val)
  have inj : Function.Injective f := by
    intro i j h
    have e : M.leftQuotient (g i.val) = M.leftQuotient (g j.val) := congrArg Subtype.val h
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (sep _ _ l j.isLt e).elim
    · exact Fin.ext l
    · exact (sep _ _ l i.isLt e.symm).elim
  simpa only [Nat.card_fin,myhill_nerode_index] using Nat.card_le_card_of_injective f inj

private lemma apart {M : BinLang} {x y : Letters} (z : Letters)
    (a : x++z ∈ M) (b : y++z ∉ M) : M.leftQuotient x ≠ M.leftQuotient y := by
  intro e
  have hx : z ∈ M.leftQuotient x := a
  rw [e] at hx
  exact b hx

private lemma index_eq (m : ℕ) (reg : (family m).IsRegular)
    (ub : myhill_nerode_index (family m) ≤ 4*m+7) :
    myhill_nerode_index (family m) = 4*m+7 := by
  refine le_antisymm ub (count _ reg _ lead ?_)
  intro p q hp hq
  by_cases h : q=1
  · have a : p=0 := by omega
    subst p q
    refine apart (1 :: zeros (4*m+4)) ?_ ?_
    · change (1 :: zeros (4*m+4)).foldl advance 0 < 4*m+6
      rw [List.foldl_cons,show advance 0 1=1 by decide,run_zeros _ _ (by decide)]
      omega
    · change ¬ (1 :: 1 :: zeros (4*m+4)).foldl advance 0 < 4*m+6
      rw [List.foldl_cons,List.foldl_cons,show advance (advance 0 1) 1=3 by decide,
        run_zeros _ _ (by decide)]
      omega
  refine apart (zeros (4*m+6-q)) ?_ ?_
  · change (lead p ++ zeros _).foldl advance 0 < 4*m+6
    rw [List.foldl_append,lead_run]
    have := zeros_le (4*m+6-q) p
    omega
  · change ¬ (lead q ++ zeros _).foldl advance 0 < 4*m+6
    rw [List.foldl_append,lead_run,run_zeros _ _ (by omega)]
    omega

-- A rejection at j distinguishes all early positions through 4j+2.
private lemma early {m j : ℕ} (hj : j ≤ m) (M : BinLang) (sub : ∀ x ∈ family m, x ∈ M)
    (no : probe m j ∉ M) (p q : ℕ) (hp : p < q) (hq : q ≤ 4*j+2) :
    M.leftQuotient (lead p) ≠ M.leftQuotient (lead q) := by
  by_cases h : q=1
  · have a : p=0 := by omega
    subst p q
    exact Ne.symm (apart (probe m j) (sub _ (extra m j hj)) no :
      M.leftQuotient (lead 1) ≠ M.leftQuotient (lead 0))
  let r := 4*j+2-q
  let s := 4*(m-j)
  refine apart (zeros r ++ 1 :: zeros s) (sub _ ?_) ?_
  · change (lead p ++ (zeros r ++ 1 :: zeros s)).foldl advance 0 < 4*m+6
    rw [List.foldl_append,lead_run,List.foldl_append,List.foldl_cons]
    let t := (zeros r).foldl advance p
    have lu : t ≤ max 1 p+r := zeros_le _ _
    have ub := (advance_bounds t 1).2
    have lb := (advance_bounds t 1).1
    change (zeros s).foldl advance (advance t 1) < 4*m+6
    rw [run_zeros _ _ (by omega)]
    dsimp [r] at lu
    dsimp [s]
    omega
  · rw [←List.append_assoc,lead_more _ _ (by omega),show q+r=4*j+2 by dsimp [r]; omega]
    exact no

-- Take the first 4i+6 states along the run with only one initial 1.
-- Then switch to the prefixes with the second 1 in position 4i+3.
private def path (i p : ℕ) : Letters :=
  if p ≤ 4*i+5 then lead p else trail i (p-(4*i+6))

private lemma path_run (i p : ℕ) : (path i p).foldl advance 0 = p := by
  unfold path
  split
  · exact lead_run _
  rw [trail_run]
  omega

private lemma two_rejections {m i j : ℕ} (hij : i < j) (hj : j ≤ m)
    (M : BinLang) (reg : M.IsRegular) (sub : ∀ x ∈ family m, x ∈ M)
    (ni : probe m i ∉ M) (nj : probe m j ∉ M) :
    4*m+7 ≤ myhill_nerode_index M := by
  refine count _ reg _ (path i) ?_
  intro p q hp hq
  by_cases h : q ≤ 4*i+5
  · rw [path,if_pos (by omega : p ≤ 4*i+5),path,if_pos h]
    exact early hj M sub nj p q hp (by omega)
  -- The all-zero continuation completes probe i at q, and is short enough at p.
  refine apart (zeros (4*m+6-q)) (sub _ ?_) ?_
  · change (path i p ++ zeros (4*m+6-q)).foldl advance 0 < 4*m+6
    rw [List.foldl_append,path_run]
    have := zeros_le (4*m+6-q) p
    omega
  · rw [path,if_neg h,trail,List.append_assoc,List.cons_append,zeros_add,
        show q-(4*i+6)+(4*m+6-q)=4*(m-i) by omega]
    exact ni

private lemma width (m : ℕ) (comp : is_composite_language (family m))
    (idx : myhill_nerode_index (family m)=4*m+7) :
    m+1 ≤ language_width (family m) := by
  classical
  obtain ⟨S₀,h₀⟩ := comp.2
  have ne : Set.Nonempty {k | ∃ S, S.card = k ∧ is_language_decomposition (family m) S} :=
    ⟨S₀.card,S₀,rfl,h₀⟩
  obtain ⟨S,card,_,good,same⟩ := Nat.sInf_mem ne
  change S.card = language_width (family m) at card
  have rejected (i : Fin (m+1)) : ∃ M : S, probe m i.val ∉ (M.val : BinLang) := by
    by_contra! h
    exact outside m i.val (by omega) ((same _).mpr (fun M hm => h ⟨M,hm⟩))
  choose f hf using rejected
  have diff (i j : Fin (m+1)) (lt : i.val < j.val) : f i ≠ f j := by
    intro e
    have ni := hf i
    rw [e] at ni
    obtain ⟨reg,small⟩ := good (f j).val (f j).property
    rw [idx] at small
    exact (not_le.mpr small) (two_rejections lt (by omega : j.val ≤ m) _ reg
      (fun x hx => (same x).mp hx _ (f j).property) ni (hf j))
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (diff i j h e).elim
    · exact Fin.ext h
    · exact (diff j i h e.symm).elim
  rw [←card]
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f inj

end WidthBinary
open WidthBinary

/-- Linear lower bound on the width of composite finite languages (Theorem 21 of arXiv:2612.05989). -/
theorem op_3013_linear_lower_bound_width_finite_languages : ∀ m : ℕ, ∃ L : Language (Fin 2), (L : Set (List (Fin 2))).Finite ∧ is_composite_language L ∧ myhill_nerode_index L = 4 * m + 7 ∧ m + 1 ≤ language_width L := by
  intro m
  have h := binary_progress_language_composite (4*m+5) WidthBinary.advance (by omega)
    (fun q a => (WidthBinary.advance_bounds q a).1) (by decide) (by decide)
  obtain ⟨finite,reg,ub,composite⟩ := h
  have e := WidthBinary.index_eq m reg ub
  have c := composite e
  exact ⟨WidthBinary.family m,finite,c,e,WidthBinary.width m c e⟩
