import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013FactorSpine
import AFTD.Kb.Tcs.Op3013InternalRejectionWidthBound
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.IsLanguageDecomposition
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.LanguageWidth

/-!
# op_3013_binary_near_index_width

Topic: automata   Node: 1833c9cc47b2

Provenance: original. Related work: OP-3013, arXiv:2612.05989, Theorem 4.2 and Appendix D.2 (Theorem 21 in the source extract), and §5. The published family has width at least (N−3)/4 at indices N=4m+7. Experiment 85443 checks the prepared prefix construction and small arbitrary factors. The last probe here uses the extension conclusion only for its shorter partners.

For every natural number n at least 3 there exists a finite composite language over Fin 2 of Myhill-Nerode index n+2 whose width is at least n−1 and at most 2(n+1).
-/

namespace WidthAtZero
open GateWidth

abbrev Word := List (Fin 2)
abbrev Lang := Language (Fin 2)

def move (n q : ℕ) (a : Fin 2) :=
  if (a=0 ∧ q=0) ∨ (a=1 ∧ q+1=n) then q+2 else q+1

lemma bounds (n q : ℕ) (a : Fin 2) : q+1 ≤ move n q a ∧ move n q a ≤ q+2 := by
  unfold move; split <;> omega

def family (n : ℕ) : Lang := {w | w.foldl (move n) 0 ∈ Set.Icc 1 n}

def zeros (k : ℕ) : Word := List.replicate k 0
def probe (n i : ℕ) : Word := List.replicate (n-1) 1 ++ zeros (i+2)

lemma progress (n : ℕ) (w : Word) : w.length ≤ w.foldl (move n) 0 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [List.length_append,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_singleton]
    exact (Nat.succ_le_succ ih).trans (bounds _ _ _).1

lemma zeros_run (n k q : ℕ) (hq : 0 < q) : (zeros k).foldl (move n) q = q+k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    have u : move n q 0 = q+1 := by simp [move,hq.ne']
    rw [show zeros (k+1) = 0 :: zeros k from List.replicate_succ,List.foldl_cons,u,ih _ (by omega)]
    omega

def lead (i : ℕ) : Word := if i=0 then [] else 1 :: zeros (i-1)

lemma lead_run {n : ℕ} (hn : 3 ≤ n) (i : ℕ) : (lead i).foldl (move n) 0 = i := by
  cases i with
  | zero => rfl
  | succ i =>
    have e : move n 0 1 = 1 := by simp [move,show 1 ≠ n by omega]
    rw [show lead (i+1) = 1 :: zeros i by simp [lead],List.foldl_cons,e,zeros_run _ _ _ (by decide)]
    omega

lemma model (n : ℕ) (hn : 3 ≤ n) :
    (family n : Set Word).Finite ∧ (family n).IsRegular ∧ myhill_nerode_index (family n)=n+2 := by
  classical
  let g := fun q a => min (n+1) (move n q a)
  have clip (w : Word) : w.foldl g 0 = min (n+1) (w.foldl (move n) 0) := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w a ih =>
      rw [List.foldl_append,List.foldl_append,ih]
      change min (n+1) (move n (min (n+1) _) a) = min (n+1) (move n _ a)
      by_cases live : w.foldl (move n) 0 ≤ n+1
      · rw [min_eq_right live]
      rw [min_eq_left (by omega : n+1 ≤ w.foldl (move n) 0)]
      have := (bounds n (n+1) a).1
      have := (bounds n (w.foldl (move n) 0) a).1
      omega
  have eq : ({w : Word | w.foldl g 0 ∈ Set.Icc 1 n} : Lang) = family n := by
    apply Language.ext
    intro w
    change w.foldl g 0 ∈ Set.Icc 1 n ↔ w.foldl (move n) 0 ∈ Set.Icc 1 n
    rw [clip,Set.mem_Icc,Set.mem_Icc]
    omega
  have b := small g (Set.Icc 1 n) (n+1) (fun _ _ _ => min_le_left _ _)
  rw [eq] at b
  refine ⟨(List.finite_length_le (Fin 2) n).subset ?_,b.1,le_antisymm b.2 ?_⟩
  · intro w h
    exact (progress n w).trans (Set.mem_Icc.mp h).2
  let _ : Finite (Set.range (family n).leftQuotient) := b.1.finite_range_leftQuotient
  let q := fun i : Fin (n+2) => Set.rangeFactorization (family n).leftQuotient (lead i.val)
  have sep (i j : Fin (n+2)) (lt : i.val < j.val) : q i ≠ q j := by
    intro h
    have same : (family n).leftQuotient (lead i)=(family n).leftQuotient (lead j) :=
      congrArg Subtype.val h
    by_cases iz : i.val=0
    · have l : lead n ∈ (family n).leftQuotient (lead i) := by
        rw [Language.mem_leftQuotient]
        change (lead i ++ lead n).foldl (move n) 0 ∈ Set.Icc 1 n
        rw [List.foldl_append,lead_run hn,iz,lead_run hn,Set.mem_Icc]
        omega
      rw [same,Language.mem_leftQuotient] at l
      have l' := (progress n (lead j ++ lead n)).trans (Set.mem_Icc.mp l).2
      simp [lead,zeros,show j.val ≠ 0 by omega,show n ≠ 0 by omega] at l'
      omega
    have l : zeros (n-i.val) ∈ (family n).leftQuotient (lead i) := by
      rw [Language.mem_leftQuotient]
      change (lead i ++ zeros (n-i.val)).foldl (move n) 0 ∈ Set.Icc 1 n
      rw [List.foldl_append,lead_run hn,zeros_run _ _ _ (by omega),Set.mem_Icc]
      omega
    rw [same,Language.mem_leftQuotient] at l
    change (lead j ++ zeros (n-i.val)).foldl (move n) 0 ∈ Set.Icc 1 n at l
    rw [List.foldl_append,lead_run hn,zeros_run _ _ _ (by omega),Set.mem_Icc] at l
    omega
  have inj : Function.Injective q := by
    intro i j h
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact (sep i j a h).elim
    · exact Fin.ext a
    · exact (sep j i a h.symm).elim
  simpa only [Nat.card_fin,myhill_nerode_index] using Nat.card_le_card_of_injective q inj

lemma size (n i : ℕ) (hn : 3 ≤ n) : (probe n i).length = n+i+1 := by
  simp only [probe,List.length_append,zeros,List.length_replicate]; omega

lemma prepared (n i : ℕ) (hn : 3 ≤ n) (hi : i+3 ≤ n) :
    Cycle.Prepared (move n) n (probe n i) := by
  intro q p hp qn qp pe
  rw [size n i hn] at pe
  by_cases early : p < n-1
  · have o : (probe n i)[p]=1 := by
      unfold probe zeros at hp ⊢
      have lt : p < (List.replicate (n-1) (1 : Fin 2)).length := by simpa using early
      rw [List.getElem_append_left lt,List.getElem_replicate]
    rw [o]
    simp [move,show q+1 ≠ n by omega]
  have o : (probe n i)[p]=0 := by
    unfold probe zeros at hp ⊢
    have le : (List.replicate (n-1) (1 : Fin 2)).length ≤ p := by simpa using Nat.le_of_not_gt early
    rw [List.getElem_append_right le,List.getElem_replicate]
  rw [o]
  simp [move,show q ≠ 0 by omega]

lemma exclusive {n i j : ℕ} (hn : 3 ≤ n) (lt : i < j) (hj : j+2 ≤ n)
    (K : Lang) (ok : admissible (move n) n 0 K) (no : probe n i ∉ K) :
    probe n j ∈ K := by
  have hole (z : ℕ) : ((probe n i).drop (n+i-0)).foldl (move n) z ≠ 0 := by
    have adv (l : Word) (y : ℕ) : y+l.length ≤ l.foldl (move n) y := by
      induction l generalizing y with
      | nil => simp
      | cons a l ih =>
        rw [List.length_cons,List.foldl_cons]
        have := ih (move n y a)
        have := (bounds n y a).1
        omega
    have h := adv ((probe n i).drop (n+i-0)) z
    rw [List.length_drop,size n i hn] at h
    omega
  have yes := (op_3013_factor_spine (prepared n i hn (by omega)) (size n i hn)
    (fun q a => (bounds n q a).1) (fun q a => (bounds n q a).2) ok no (x := 0) hole).2.2.2.2
  have le : (zeros (j-i)).foldl (move n) 0 ≤ n := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show j-i ≠ 0 by omega)
    rw [hk,show zeros (k+1)=0 :: zeros k from List.replicate_succ,List.foldl_cons,
      show move n 0 0=2 by simp [move],zeros_run _ _ _ (by decide)]
    omega
  have h := yes _ (by simp [zeros,show j-i≠0 by omega]) le
  rw [probe,zeros,zeros,List.append_assoc,←List.replicate_add,
    show i+2+(j-i)=j+2 by omega] at h
  exact h

lemma width (n : ℕ) (hn : 3 ≤ n) (comp : is_composite_language (family n))
    (idx : myhill_nerode_index (family n)=n+2) : n-1 ≤ language_width (family n) := by
  classical
  obtain ⟨S₀,h₀⟩ := comp.2
  have ne : Set.Nonempty {k | ∃ S, S.card = k ∧ is_language_decomposition (family n) S} :=
    ⟨S₀.card,S₀,rfl,h₀⟩
  obtain ⟨S,card,_,good,same⟩ := Nat.sInf_mem ne
  change S.card = language_width (family n) at card
  have rejected (i : Fin (n-1)) : ∃ K : S, probe n i.val ∉ (K.val : Lang) := by
    by_contra! h
    have yes := (same (probe n i.val)).mpr (fun K hk => h ⟨K,hk⟩)
    have bad := (progress n (probe n i.val)).trans (Set.mem_Icc.mp yes).2
    rw [size n i.val hn] at bad
    omega
  choose F hF using rejected
  have diff (i j : Fin (n-1)) (lt : i.val < j.val) : F i ≠ F j := by
    intro eq
    have ni := hF i
    rw [eq] at ni
    obtain ⟨reg,small⟩ := good (F j).val (F j).property
    rw [idx] at small
    apply hF j
    apply exclusive hn lt (by omega) _ _ ni
    refine ⟨reg,by omega,?_⟩
    intro w live nz
    exact (same w).mp (show w.foldl (move n) 0 ∈ Set.Icc 1 n from
      Set.mem_Icc.mpr ⟨by omega,live⟩) _ (F j).property
  have inj : Function.Injective F := by
    intro i j h
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact (diff i j a h).elim
    · exact Fin.ext a
    · exact (diff j i a h.symm).elim
  rw [←card]
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective F inj

end WidthAtZero

open WidthAtZero in
theorem op_3013_binary_near_index_width :
    ∀ n : ℕ, 3 ≤ n → ∃ L : Language (Fin 2), (L : Set (List (Fin 2))).Finite ∧
      is_composite_language L ∧ myhill_nerode_index L = n+2 ∧
      n-1 ≤ language_width L ∧ language_width L ≤ 2*(n+1) := by
  intro n hn
  obtain ⟨fin,reg,idx⟩ := model n hn
  have miss (a : Fin 2) : ∃ i < n, move n i a ≠ i+1 := by
    fin_cases a
    · exact ⟨0,by omega,by simp [move]⟩
    exact ⟨n-1,by omega,by simp [move,show n-1+1=n by omega]; omega⟩
  obtain ⟨⟨S,dec,_⟩,ub⟩ := op_3013_internal_rejection_width_bound
    (family n) (move n) (Set.Icc 1 n) n 0 (fun _ => Iff.rfl)
    (fun q a => (bounds n q a).1) (Set.mem_Icc.mpr ⟨by omega,le_rfl⟩)
    (fun _ h => (Set.mem_Icc.mp h).2) (by omega) (by simp) miss idx
  have comp : is_composite_language (family n) := ⟨reg,S,dec⟩
  exact ⟨family n,fin,comp,idx,width n hn comp idx,by omega⟩
