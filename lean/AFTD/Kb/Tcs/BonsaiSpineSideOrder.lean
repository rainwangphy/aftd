import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiSpineGroupExpansion
import AFTD.Kb.Tcs.BonsaiFirstRowLeafBound
import AFTD.Kb.Tcs.BonsaiSingleStretchWindow
import AFTD.Kb.Tcs.BonsaiSparseHookDifference
import AFTD.Kb.Tcs.BonsaiSpineJetTransfer

/-!
# bonsai_spine_side_order

Topic: combinatorics   Node: edbe167f3841

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-3381. Local order test needed to apply the endpoint argument for bonsai_spine_defect_recognition.

Take any two lists p,q of the same length of induced side forests in two rooted ancestor orders A,B on Fin n. For natural k, compare the corresponding forms after normalizing the individual forest sizes by cross multiplication. For every pair U,V in the lists require that (X−1)^k divide X^|V| form_A(U)−X^|U| form_B(V), where X is the inner variable. This simultaneous requirement is equivalent to divisibility by (X−1)^k of left_A(p) mulL_B(q)−left_B(q) mulL_A(p), and also equivalent to divisibility by (X−1)^(k+1) of born_A(p) mulL_B(q)−born_B(q) mulL_A(p), using the group expansion polynomials.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiRotation
open Finset Polynomial BonsaiVariation BonsaiLeaf BonsaiLong BonsaiGaps BonsaiMatching
noncomputable section
set_option maxHeartbeats 1800000

abbrev Entry := ℕ × Series
def t : Series := C X * (1+X)
def tot (l : List Entry) : Series := (l.map Prod.snd).prod
def num (w : Series) : List Entry → Series
  | [] => 1
  | a::l => (1-w)*a.2*tot l + w*t^a.1*num w l
def mass (l : List Entry) : ℕ := (l.map Prod.fst).sum
def atE (l : List Entry) (i : ℕ) : Entry := l[i]?.getD (0,1)
def sizes (l : List Entry) (i : ℕ) := (atE l i).1
def val (l : List Entry) (i : ℕ) := (atE l i).2
def spanS (l : List Entry) (i : ℕ) := ∑ j ∈ range i, sizes l j
def scan (w : Series) (l : List Entry) : Series :=
  ∑ i ∈ range (l.length+1), BonsaiVariation.weight l.length (spanS l) w i *
      ∏ j ∈ Ico i l.length, val l j
def good (a : Entry) : Prop := atZero a.2 = 1 ∧ (a.1=0 → a.2=1) ∧
    (∀ j, (a.2.coeff j).natDegree ≤ a.1) ∧
    (∀ j, (a.2.coeff j).eval 1 = ((1+X : Polynomial ℤ)^a.1).coeff j)
def agrees (k : ℕ) (a b : Entry) := a.1=b.1 ∧ (X:Series)^k ∣ a.2-b.2
def turn (s : ℕ) (P : Plane) : Series :=
  (Bivariate.swap (reflect s P)).comp (1+X)
def atom {n : ℕ} (A : Fin n → Fin n → Prop) (G : Finset (Fin n)) : Entry :=
  (G.card,turn G.card (form A G))

end
end BonsaiRotation

namespace BonsaiRotation
open Finset Polynomial BonsaiVariation BonsaiLeaf BonsaiLong BonsaiGaps BonsaiMatching
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

def move : Plane ≃+* Series :=
  Bivariate.swap.toRingEquiv.trans (taylorEquiv (1:Row)).toRingEquiv

lemma turn_eq (s : ℕ) (P : Plane) : turn s P = move (reflect s P) := by
  change _ = taylor (1:Row) (Bivariate.swap (reflect s P))
  rw [turn,taylor_apply,C_1,add_comm]

lemma turn_add (a : ℕ) (p q : Plane) : turn a (p+q) = turn a p + turn a q := by
  simp only [turn_eq,reflect_add,map_add]

lemma turn_sub (a : ℕ) (p q : Plane) : turn a (p-q) = turn a p - turn a q := by
  simp only [turn_eq,reflect_sub,map_sub]

lemma turn_mul {a b : ℕ} {p q : Plane} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    turn (a+b) (p*q) = turn a p * turn b q := by
  simp only [turn_eq,reflect_mul p q hp hq,map_mul]

lemma turn_X : turn 1 X = 1 := by rw [turn_eq,reflect_one_X,map_one]

lemma move_Y : move X = C X := by
  change taylor (1:Row) (Bivariate.swap X) = _
  rw [Bivariate.swap_Y,taylor_C]

lemma move_X : move (C X) = 1+X := by
  change taylor (1:Row) (Bivariate.swap (C X)) = _
  rw [Bivariate.swap_X,taylor_X,C_1,add_comm]

lemma turn_blank (a b : ℕ) : turn a (blank b) = (1+X)^b * (C X)^a := by
  rw [turn_eq,blank,reflect_C]
  simp only [_root_.map_mul,_root_.map_pow,move_X,move_Y]

lemma turned_dvd {k a : ℕ} {p q : Plane} (d : e^k ∣ p-q) :
    (X:Series)^k ∣ turn a p - turn a q := by
  rw [←turn_sub,turn_eq]
  have ex : move e = X := by rw [BonsaiMatching.e,map_sub,move_X,map_one]; ring
  obtain ⟨u,hu⟩ := d
  refine ⟨turn a u,?_⟩
  have eq : e^k = C ((X-1)^k) := by simp [BonsaiMatching.e]
  rw [hu,eq,reflect_C_mul,map_mul,←eq,map_pow,ex,turn_eq]

lemma unturn_dvd {k a : ℕ} {p q : Plane} (d : (X:Series)^k ∣ turn a p - turn a q) :
    e^k ∣ p-q := by
  rw [←turn_sub,turn_eq] at d
  have ex : move e = X := by rw [BonsaiMatching.e,map_sub,move_X,map_one]; ring
  obtain ⟨u,hu⟩ := d
  obtain ⟨v,rfl⟩ := move.surjective u
  have m : reflect a (p-q) = e^k*v := move.injective (by rw [hu,map_mul,map_pow,ex])
  have eq : e^k = C ((X-1)^k) := by simp [BonsaiMatching.e]
  refine ⟨reflect a v,?_⟩
  have res := congrArg (reflect a) m
  rw [reflect_reflect,eq,reflect_C_mul,←eq] at res
  exact res

lemma transpose (p : Plane) :
    (Bivariate.swap p).map (evalRingHom (1:ℤ)) = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q ih ij => rw [_root_.map_add,Polynomial.map_add,ih,ij,eval_add]
  | monomial i r =>
    rw [Bivariate.swap_monomial,Polynomial.map_mul,map_C,Polynomial.map_map]
    have eq : (evalRingHom (1:ℤ)).comp (C : ℤ →+* Base) = RingHom.id ℤ := by ext; simp
    rw [eq,Polynomial.map_id,eval_monomial]
    simp

lemma reflect_eval (p : Plane) (s : ℕ) : (reflect s p).eval 1 = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [reflect_add,eval_add,hp,hq,eval_add]
  | monomial i r => simp [← C_mul_X_pow_eq_monomial]

lemma turn_zero (P : Plane) (s : ℕ) :
    atZero (turn s P) = reflect s (P.map (evalRingHom (1:ℤ))) := by
  rw [turn_eq]
  change (taylor (1:Row) (Bivariate.swap (reflect s P))).eval 0 = _
  rw [taylor_eval,zero_add,←transpose,Bivariate.swap_swap_apply,reflect_map]

lemma turn_degree {p : Plane} {s : ℕ} (hp : p.natDegree ≤ s) (j : ℕ) :
    ((turn s p).coeff j).natDegree ≤ s := by
  rw [turn_eq]
  have h : (reflect s p).natDegree ≤ s :=
    natDegree_reflect_le.trans (max_le le_rfl hp)
  refine induction_with_natDegree_le (fun f : Plane => ((move f).coeff j).natDegree ≤ s)
    s ?_ ?_ ?_ _ h
  · simp
  · intro i r _ hi
    have c : move (C r) = (taylor 1 r).map C := by
      change taylor (1:Row) (Bivariate.swap (C r)) = _
      rw [Bivariate.swap_C,map_taylor,C_1]
    rw [map_mul,map_pow,move_Y,c,←C_pow,coeff_mul_C,coeff_map]
    exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow]; omega)
  · intro f g _ _ hf hg
    rw [map_add,coeff_add]
    exact (natDegree_add_le _ _).trans (max_le hf hg)

variable {n k : ℕ} {A B : Fin n → Fin n → Prop}

lemma form_all (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :
    (form A U).map (evalRingHom (1:ℤ)) = X^U.card := by
  have prod := Finset.prod_add (fun _ => (X-1 : Base)) (fun _ => (1:Base)) U
  simp only [sub_add_cancel,prod_const,one_pow,mul_one] at prod
  refine Eq.trans ?_ prod.symm
  rw [form,Polynomial.map_sum]
  refine sum_congr rfl fun S _ => ?_
  simp [term]

lemma form_empty (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) :
    (form A U).eval 1 = X^U.card := by
  rw [form,eval_finsetSum,sum_eq_single_of_mem (∅ : Finset (Fin n))
    (mem_powerset.mpr (empty_subset _))]
  · simp [term,miss]
  intro S _ ne
  simp [term,Finset.card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ne)]

lemma atom_good (ha : is_bonsai_ancestor_order A) (U : Finset (Fin n)) :
    good (atom A U) := by
  change atZero (turn U.card (form A U)) = 1 ∧ _
  refine ⟨?_,?_,turn_degree (fd ha U).2.le,?_⟩
  · rw [turn_zero,form_all,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero]
  · change U.card = 0 → turn U.card (form A U) = 1
    intro h
    obtain rfl := Finset.card_eq_zero.mp h
    simp [turn_eq, form, term, miss]
  intro j
  change ((turn U.card (form A U)).coeff j).eval 1 = ((1+X:Base)^U.card).coeff j
  have hm : (turn U.card (form A U)).map (evalRingHom (1:ℤ)) = (1+X:Base)^U.card := by
    rw [turn_eq]
    change (taylor (1:Row) (Bivariate.swap (reflect U.card (form A U)))).map _ = _
    rw [map_taylor,transpose,reflect_eval,form_empty,map_one,taylor_X_pow,C_1,add_comm]
  have hh := congrArg (fun p : Base => p.coeff j) hm
  rw [coeff_map] at hh
  exact hh

lemma good_map (ha : is_bonsai_ancestor_order A) (p : List (Finset (Fin n))) :
    ∀ a ∈ p.map (atom A), good a := by
  intro a h
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp h
  exact atom_good ha U

lemma restore {p q : List (Finset (Fin n))}
    (h : List.Forall₂ (agrees k) (p.map (atom A)) (q.map (atom B))) :
    List.Forall₂ (fun U V : Finset (Fin n) =>
      e^k ∣ blank V.card * form A U - blank U.card * form B V) p q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact .nil
    | cons => cases h
  | cons U p ih =>
    cases q with
    | nil => cases h
    | cons V q =>
      cases h with
      | cons a b =>
        refine .cons ?_ (ih b)
        have same : U.card = V.card := a.1
        have z : (X:Series)^k ∣ turn U.card (form A U) - turn V.card (form B V) := a.2
        rw [same] at z
        rw [same,←mul_sub]
        exact dvd_mul_of_dvd_right (unturn_dvd z) _

end
end BonsaiRotation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiRotation
open Finset Polynomial BonsaiVariation
noncomputable section
set_option maxHeartbeats 2100000

lemma num_append (w : Series) (l : List Entry) (a : Entry) :
    num w (l ++ [a]) = a.2 * num w l +
      w^(l.length+1) * t^(mass l) * (t^a.1 - a.2) := by
  induction l with
  | nil =>
    simp only [List.nil_append,num,tot,mass,List.map_nil,List.prod_nil,List.sum_nil,
      List.length_nil,pow_zero]
    ring
  | cons b l ih =>
    have e : tot (l ++ [a]) = tot l * a.2 := by simp [tot]
    have m : mass (b::l) = b.1 + mass l := by simp [mass]
    rw [List.cons_append,num,num,ih,e,m,List.length_cons,pow_add t b.1 (mass l),
      pow_succ w (l.length+1)]
    ring

lemma tot_pref (l : List Entry) : tot l = pref (val l) l.length := by
  induction l with
  | nil => simp [tot,pref]
  | cons a l ih =>
    have e : tot (a::l) = a.2 * tot l := by simp [tot]
    rw [e,ih,List.length_cons]
    unfold pref
    rw [prod_range_succ']
    simp [val,atE,mul_comm]

lemma scan_weight (w : Series) (a : Entry) (l : List Entry) (i : ℕ) :
    BonsaiVariation.weight (l.length+1) (spanS (a::l)) w (i+1) =
      w * t^a.1 * BonsaiVariation.weight l.length (spanS l) w i := by
  have span : spanS (a::l) (i+1) = spanS l i + a.1 := by
    unfold spanS
    rw [sum_range_succ']
    simp [sizes,atE]
  have eq : i+1 = l.length+1 ↔ i = l.length := by omega
  simp only [BonsaiVariation.weight,t,span,eq,pow_add]
  ring

lemma num_scan (w : Series) (l : List Entry) : num w l = scan w l := by
  induction l with
  | nil => simp [num,scan,BonsaiVariation.weight,spanS]
  | cons a l ih =>
    have full : (∏ j ∈ Ico 0 (l.length+1), val (a::l) j) = a.2 * tot l := by
      rw [Nat.Ico_zero_eq_range]
      calc
        _ = tot (a::l) := (tot_pref (a::l)).symm
        _ = _ := by simp [tot]
    have zero : BonsaiVariation.weight (l.length+1) (spanS (a::l)) w 0 *
        (∏ j ∈ Ico 0 (l.length+1), val (a::l) j) = (1-w)*a.2*tot l := by
      rw [full]
      simp [BonsaiVariation.weight,spanS,mul_assoc]
    rw [num,ih]
    unfold scan
    rw [List.length_cons,sum_range_succ' _ (l.length+1),zero,add_comm,mul_sum]
    refine congrArg (fun v : Series => v + (1-w)*a.2*tot l) ?_
    refine sum_congr rfl ?_
    intro i _
    have val_eq (j : ℕ) : val (a::l) (j+1) = val l j := by simp [val,atE]
    rw [← prod_Ico_add' (val (a::l)) i l.length 1]
    simp only [val_eq,scan_weight,mul_assoc]

lemma scan_cross {w : Series} {l m : List Entry}
    (len : l.length = m.length) (same : ∀ j < l.length, sizes l j = sizes m j) :
    num w m * tot l - num w l * tot m =
      sideDiff l.length (spanS l) w (val l) (val m) := by
  let E (i : ℕ) := BonsaiVariation.weight l.length (spanS l) w i *
    (pref (val l) i - pref (val m) i) *
    ∏ j ∈ Ico i l.length, val l j * val m j
  have idx : Ico 1 (l.length+1) = Icc 1 l.length := by
    ext i
    simp only [mem_Ico,mem_Icc]
    omega
  have e : (∑ i ∈ range (l.length+1), E i) =
      sideDiff l.length (spanS l) w (val l) (val m) := by
    rw [sum_range_eq_add_Ico _ (Nat.succ_pos l.length),idx,
      show E 0 = 0 by simp [E,pref],zero_add]
    rfl
  rw [←e,num_scan,num_scan,tot_pref,tot_pref]
  unfold scan
  rw [←len,sum_mul,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i hi
  have hi' : i ≤ l.length := Nat.le_of_lt_succ (mem_range.mp hi)
  have cut (f : ℕ → Series) :
      pref f l.length = pref f i * ∏ j ∈ Ico i l.length, f j :=
    (prod_range_mul_prod_Ico f hi').symm
  have s : spanS m i = spanS l i := by
    exact sum_congr rfl fun j hj => (same j ((mem_range.mp hj).trans_le hi')).symm
  have wt : BonsaiVariation.weight l.length (spanS m) w i = BonsaiVariation.weight l.length (spanS l) w i := by
    simp only [BonsaiVariation.weight,s]
  unfold E
  rw [wt,cut (val l),cut (val m),prod_mul_distrib]
  ring

end
end BonsaiRotation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiRotation
open Finset Polynomial BonsaiVariation BonsaiLeaf BonsaiLong BonsaiGaps BonsaiMatching
noncomputable section
set_option maxHeartbeats 1800000

variable {n : ℕ} {A : Fin n → Fin n → Prop}

lemma turnDeg (ha : is_bonsai_ancestor_order A) (p : List (Finset (Fin n))) :
    (mulL A p).natDegree ≤ width p ∧
    (BonsaiGaps.left A p).natDegree ≤ width p ∧
    (closing A p).natDegree ≤ width p := by
  induction p with
  | nil => simp [mulL,BonsaiGaps.left,closing,width,sizeL]
  | cons G p ih =>
    obtain ⟨dm,dl,dr⟩ := ih
    have dx : (X : Plane).natDegree ≤ 1 := natDegree_X_le
    have df := (fd ha G).2.le
    have db : (blank G.card - form A G).natDegree ≤ G.card :=
      subDeg (by simp [blank]) df
    have dt : (blank (width p)).natDegree ≤ width p := by simp [blank]
    have eq : mulL A (G::p) = X * form A G * mulL A p := rfl
    rw [eq,BonsaiGaps.left,closing,more]
    refine ⟨natDegree_mul_le_of_le (natDegree_mul_le_of_le dx df) dm,
      plusDeg (natDegree_mul_le_of_le (natDegree_mul_le_of_le dx db) dm)
        ((blankMul G.card dl).trans (by omega)),?_⟩
    rw [add_assoc]
    exact natDegree_mul_le_of_le dx (plusDeg
      (natDegree_mul_le_of_le df dr) (natDegree_mul_le_of_le db dt))

lemma diagonalTurn (s : ℕ) : turn s (blank s) = t^s := by
  rw [turn_blank,t,mul_pow,mul_comm]

lemma shiftedTurn (s : ℕ) : turn (1+s) (blank s) = C X * t^s := by
  rw [turn_blank,t,mul_pow,pow_add,pow_one]
  ring

/-- Rotation changes the two end corrections into a forward and a
backward recurrence with the same side factors. -/
lemma rotateStep (ha : is_bonsai_ancestor_order A) (G : Finset (Fin n))
    (p : List (Finset (Fin n))) :
    turn (width (G::p)) (mulL A (G::p)) =
      (atom A G).2 * turn (width p) (mulL A p) ∧
    turn (width (G::p)) (BonsaiGaps.left A (G::p)) =
      (t^G.card - (atom A G).2) * turn (width p) (mulL A p) +
        C X * t^G.card * turn (width p) (BonsaiGaps.left A p) ∧
    turn (width (G::p)) (closing A (G::p)) =
      (atom A G).2 * turn (width p) (closing A p) +
        (t^G.card - (atom A G).2) * t^(width p) := by
  obtain ⟨dm,dl,dr⟩ := turnDeg ha p
  have dx : (X : Plane).natDegree ≤ 1 := natDegree_X_le
  have df := (fd ha G).2.le
  have db : (blank G.card - form A G).natDegree ≤ G.card :=
    subDeg (by simp [blank]) df
  have ds : (blank G.card).natDegree ≤ 1 + G.card := by simp [blank]
  have dt : (blank (width p)).natDegree ≤ width p := by simp [blank]
  have eq : mulL A (G::p) = X * form A G * mulL A p := rfl
  have atG : (atom A G).2 = turn G.card (form A G) := rfl
  rw [atG,more]
  refine ⟨?_,?_,?_⟩
  · rw [eq,turn_mul (natDegree_mul_le_of_le dx df) dm,turn_mul dx df,turn_X,one_mul]
  · rw [BonsaiGaps.left,turn_add,turn_mul (natDegree_mul_le_of_le dx db) dm,
      turn_mul dx db,turn_X,one_mul,turn_sub,diagonalTurn,turn_mul ds dl,shiftedTurn]
  · have inner := plusDeg (natDegree_mul_le_of_le df dr) (natDegree_mul_le_of_le db dt)
    rw [closing,add_assoc,turn_mul dx inner,turn_X,one_mul,turn_add,
      turn_mul df dr,turn_mul db dt,turn_sub,diagonalTurn,diagonalTurn]

lemma openTurn (ha : is_bonsai_ancestor_order A) (p : List (Finset (Fin n))) :
    turn (width p) (mulL A p) = tot (p.map (atom A)) ∧
    turn (width p) (mulL A p) + C X * turn (width p) (BonsaiGaps.left A p) =
      num (C X) (p.map (atom A)) ∧
    turn (width p) (mulL A p) + t * turn (width p) (closing A p) =
      num t (p.map (atom A)).reverse := by
  induction p with
  | nil =>
    have h1 : turn 0 1 = 1 := by simpa [blank] using turn_blank 0 0
    have h0 : turn 0 0 = 0 := by simpa using turn_sub 0 1 1
    simp [width,sizeL,mulL,BonsaiGaps.left,closing,h1,h0,tot,num]
  | cons G p ih =>
    obtain ⟨m,l,r⟩ := ih
    obtain ⟨fm,fl,fr⟩ := rotateStep ha G p
    have card : (atom A G).1 = G.card := rfl
    rw [fm,fl,fr,List.map_cons,List.reverse_cons]
    refine ⟨?_,?_,?_⟩
    · rw [m]
      simp only [tot,List.map_cons,List.prod_cons]
    · rw [num,card,← m,← l]
      ring
    · have ms : mass (p.map (atom A)).reverse = sizeL p := by
        simp [mass,sizeL,List.map_reverse,List.sum_reverse,List.map_map,Function.comp_def,atom]
      have pw : t^(p.length+1) * t^(sizeL p) = t * t^(width p) := by
        rw [width,pow_succ',pow_add,mul_assoc]
      rw [num_append,card,← r,ms,List.length_reverse,List.length_map,pw]
      ring

end
end BonsaiRotation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BonsaiRotation
open Finset Polynomial BonsaiVariation
noncomputable section
set_option maxHeartbeats 1800000

variable {w : Series} {l m : List Entry} {k : ℕ}

lemma decode_at (hl : ∀ a ∈ l, good a) (j : ℕ) (hj : j < l.length) :
    good (atE l j) := by
  unfold atE
  rw [List.getElem?_eq_getElem hj]
  exact hl _ (List.getElem_mem hj)

lemma decode_one (hl : ∀ a ∈ l, good a) (j : ℕ) (hj : j < l.length) :
    atZero (val l j) = 1 :=
  (decode_at hl j hj).1

lemma decode_span (l : List Entry) (j : ℕ) :
    spanS l (j+1) = spanS l j + sizes l j :=
  sum_range_succ (sizes l) j

lemma decode_mono (l : List Entry) : Monotone (spanS l) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [decode_span]
  omega

lemma decode_zero_num (hw : atZero w = X) (hl : ∀ a ∈ l, good a) :
    atZero (num w l) = (if 0=l.length then 1 else 1-X) +
      ∑ i ∈ Icc 1 l.length, (X : Row)^(i+spanS l i) *
        (if i=l.length then 1 else 1-X) := by
  have term (i : ℕ) :
      atZero (BonsaiVariation.weight l.length (spanS l) w i * ∏ j ∈ Ico i l.length, val l j) =
        (X : Row)^(i+spanS l i) * (if i=l.length then 1 else 1-X) := by
    have p : (∏ j ∈ Ico i l.length, atZero (val l j)) = 1 :=
      prod_eq_one fun j hj => decode_one hl j (mem_Ico.mp hj).2
    rw [map_mul,map_prod,p,mul_one,zeroWeight hw]
  have cut : range (l.length+1) = insert 0 (Icc 1 l.length) := by
    ext i
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [num_scan,scan,map_sum,cut,sum_insert (by simp : (0:ℕ) ∉ Icc 1 l.length),
    term 0,show spanS l 0=0 by simp [spanS],Nat.zero_add,pow_zero,one_mul]
  exact congrArg (fun z => (if 0=l.length then 1 else 1-X : Row) + z)
    (sum_congr rfl fun i _ => term i)

lemma decode_sizes (hw : atZero w = X) (hl : ∀ a ∈ l, good a)
    (hm : ∀ a ∈ m, good a) (len : l.length=m.length)
    (dvd : (X:Series)^(k+1) ∣ num w m * tot l - num w l * tot m) :
    ∀ j < l.length, sizes l j = sizes m j := by
  have zl : atZero (tot l) = 1 := by
    rw [tot_pref]
    exact zeroPref (decode_one hl) _ le_rfl
  have zm : atZero (tot m) = 1 := by
    rw [tot_pref]
    exact zeroPref (decode_one hm) _ le_rfl
  obtain ⟨p,hp⟩ := dvd
  have e := congrArg atZero hp
  rw [map_sub,map_mul,map_mul,zl,zm,mul_one,mul_one,map_mul,map_pow,
    show atZero X=0 by simp [atZero],pow_succ,mul_zero,zero_mul,
    sub_eq_zero,decode_zero_num hw hm,decode_zero_num hw hl,← len] at e
  have all := bonsai_spine_initial_sizes l.length (spanS l) (spanS m)
    (decode_mono l) (decode_mono m) (add_left_cancel e.symm)
  have same (i : ℕ) (hi : i ≤ l.length) : spanS l i = spanS m i := by
    by_cases z : i=0
    · simp [z,spanS]
    exact all i (mem_Icc.mpr ⟨by omega,hi⟩)
  intro j hj
  have heq := same (j+1) hj
  rw [decode_span,decode_span,same j hj.le] at heq
  exact add_left_cancel heq

lemma decode_jets (hw : atZero w = X) (hl : ∀ a ∈ l, good a)
    (hm : ∀ a ∈ m, good a) (len : l.length=m.length)
    (same : ∀ j < l.length, sizes l j = sizes m j)
    (last : spanS l (l.length-1) < spanS l l.length)
    (dvd : (X:Series)^k ∣ sideDiff l.length (spanS l) w (val l) (val m)) :
    ∀ j < l.length, (X:Series)^k ∣ val l j - val m j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) dvd)
    have quot (j : ℕ) : ∃ p : Series, j < l.length → val l j - val m j = X^k * p := by
      by_cases h : j < l.length
      · obtain ⟨p,hp⟩ := prev j h
        exact ⟨p,fun _ => hp⟩
      exact ⟨0,fun hj => (h hj).elim⟩
    choose E diff using quot
    have leading (j : ℕ) (hj : j < l.length) :
        atZero (E j) = (val l j).coeff k - (val m j).coeff k := by
      change (E j).eval 0 = _
      rw [← coeff_sub,diff j hj,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
        coeff_zero_eq_eval_zero]
    have bound (j : ℕ) (hj : j < l.length) :
        (atZero (E j)).natDegree ≤ spanS l (j+1) - spanS l j := by
      rw [leading j hj,decode_span,Nat.add_sub_cancel_left]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · exact (decode_at hl j hj).2.2.1 k
      rw [same j hj]
      exact (decode_at hm j (by omega)).2.2.1 k
    have vanish (j : ℕ) (hj : j < l.length) : (atZero (E j)).eval 1 = 0 := by
      have size : (atE l j).1 = (atE m j).1 := same j hj
      rw [leading j hj,eval_sub,val,val,(decode_at hl j hj).2.2.2 k,
        (decode_at hm j (by omega)).2.2.2 k,size,sub_self]
    have zero (j : ℕ) (hj : j < l.length) : atZero (E j) = 0 := by
      by_contra ne
      obtain ⟨q,hq,nq⟩ := bonsai_spine_jet_transfer (decode_mono l) last hw
        (decode_one hl) (fun i hi => decode_one hm i (by omega)) diff bound vanish ⟨j,hj,ne⟩
      obtain ⟨p,hp⟩ := dvd
      have eq : q = X*p := by
        apply mul_left_cancel₀ (pow_ne_zero k (X_ne_zero : (X:Series) ≠ 0))
        rw [← hq,hp,pow_succ,mul_assoc]
      apply nq
      rw [eq,map_mul,show atZero X=0 by simp [atZero],zero_mul]
    intro j hj
    have div : (X:Series) ∣ E j := by
      apply X_dvd_iff.mpr
      rw [coeff_zero_eq_eval_zero]
      exact zero j hj
    obtain ⟨p,hp⟩ := div
    exact ⟨p,by rw [diff j hj,hp,pow_succ,mul_assoc]⟩

lemma decode_list (len : l.length=m.length)
    (h : ∀ j < l.length, agrees k (atE l j) (atE m j)) :
    List.Forall₂ (agrees k) l m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact .nil
    | cons => simp at len
  | cons a l ih =>
    cases m with
    | nil => simp at len
    | cons b m =>
      refine .cons ?_ (ih (m:=m) (by simpa using len) ?_)
      · simpa [atE] using h 0 (by simp)
      intro j hj
      simpa [atE] using h (j+1) (by simpa using hj)

lemma decode_last (l : List Entry) (a : Entry) : atE (l ++ [a]) l.length = a := by
  induction l with
  | nil => simp [atE]
  | cons x l ih => simpa [atE] using ih

lemma decode_empty (w : Series) (l : List Entry) {a : Entry} (ha : good a) (h : a.1=0) :
    num w (l ++ [a]) = num w l ∧ tot (l ++ [a]) = tot l := by
  rw [num_append]
  simp [h,ha.2.1 h,tot]

lemma decode_extend {a b : Entry} (h : List.Forall₂ (agrees k) l m) (e : agrees k a b) :
    List.Forall₂ (agrees k) (l ++ [a]) (m ++ [b]) := by
  induction h with
  | nil => exact .cons e .nil
  | cons head _ ih => exact .cons head ih

lemma decode {w : Series} {l m : List Entry} {k : ℕ} (hw : atZero w = X)
    (hl : ∀ a ∈ l, good a) (hm : ∀ a ∈ m, good a) (len : l.length=m.length)
    (dvd : (X:Series)^(k+1) ∣ num w m * tot l - num w l * tot m) :
    List.Forall₂ (agrees (k+1)) l m := by
  induction l using List.reverseRecOn generalizing m with
  | nil =>
    cases m with
    | nil => exact .nil
    | cons => simp at len
  | append_singleton l a ih =>
    induction m using List.reverseRecOn with
    | nil => simp at len
    | append_singleton m b _ =>
      have lm : l.length=m.length := by simpa using len
      have same := decode_sizes hw hl hm len dvd
      have ab : a.1 = b.1 := by
        have en := same l.length (by simp)
        rw [sizes,sizes,decode_last,show atE (m ++ [b]) l.length = b by
          rw [lm,decode_last]] at en
        exact en
      by_cases h : a.1=0
      · have g : b.1=0 := ab.symm.trans h
        have ha := hl a (by simp)
        have hb := hm b (by simp)
        obtain ⟨na,ta⟩ := decode_empty w l ha h
        obtain ⟨nb,tb⟩ := decode_empty w m hb g
        rw [na,nb,ta,tb] at dvd
        refine decode_extend (ih (m:=m) ?_ ?_ lm dvd) ⟨ab,?_⟩
        · exact fun x hx => hl x (by simp [hx])
        · exact fun x hx => hm x (by simp [hx])
        rw [ha.2.1 h,hb.2.1 g,sub_self]
        exact dvd_zero _
      have last : spanS (l ++ [a]) ((l ++ [a]).length-1) <
          spanS (l ++ [a]) (l ++ [a]).length := by
        rw [List.length_append,List.length_singleton,Nat.add_sub_cancel,decode_span,
          sizes,decode_last]
        omega
      rw [scan_cross len same] at dvd
      have jets := decode_jets hw hl hm len same last dvd
      exact decode_list len (fun j hj => ⟨same j hj,jets j hj⟩)

end
end BonsaiRotation

namespace BonsaiRotation
open Finset Polynomial BonsaiVariation BonsaiLeaf BonsaiLong BonsaiGaps BonsaiMatching
noncomputable section
set_option maxHeartbeats 1800000

variable {n k : ℕ} {A B : Fin n → Fin n → Prop} {p q : List (Finset (Fin n))}

lemma rawCross {l m : List Entry} {a b w : Series}
    (one : tot l + w*a = num w l) (two : tot m + w*b = num w m)
    (dv : (X:Series)^k ∣ a * tot m - tot l * b) :
    (X:Series)^k ∣ num w m * tot l - num w l * tot m := by
  rw [←two,←one]
  have r : (tot m + w*b) * tot l - (tot l + w*a) * tot m =
      -w * (a * tot m - tot l * b) := by ring
  rw [r]
  exact dvd_mul_of_dvd_right dv _

lemma crossL (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (len : p.length=q.length)
    (h : e^(k+1) ∣ BonsaiGaps.left A p * mulL B q - BonsaiGaps.left B q * mulL A p) :
    List.Forall₂ (agrees (k+1)) (p.map (atom A)) (q.map (atom B)) := by
  obtain ⟨ma,la,_⟩ := openTurn ha p
  obtain ⟨mb,lb,_⟩ := openTurn hb q
  obtain ⟨da,ea,_⟩ := turnDeg ha p
  obtain ⟨db,eb,_⟩ := turnDeg hb q
  rw [ma] at la
  rw [mb] at lb
  rw [mul_comm (BonsaiGaps.left B q)] at h
  have d := turned_dvd (a:=width p + width q) h
  rw [turn_mul ea db,turn_mul da eb,ma,mb] at d
  exact decode (w:=C X) (by simp [atZero]) (good_map ha p) (good_map hb q)
    (by simp [len]) (rawCross la lb d)

lemma total_reverse (l : List Entry) : tot l.reverse = tot l := by
  simp [tot,List.map_reverse,List.prod_reverse]

lemma crossR (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (len : p.length=q.length)
    (h : e^((k+1)+1) ∣ born A p * mulL B q - born B q * mulL A p) :
    List.Forall₂ (agrees (k+1)) (p.map (atom A)) (q.map (atom B)) := by
  have ne : e ≠ 0 := by
    intro he
    have ex : move e = X := by rw [BonsaiMatching.e,map_sub,move_X,map_one]; ring
    rw [he,map_zero] at ex
    exact X_ne_zero ex.symm
  rw [bornInner,bornInner,pow_succ' e (k+1),mul_assoc,mul_assoc,←mul_sub,
      mul_dvd_mul_iff_left ne,mul_comm (closing B q)] at h
  obtain ⟨ma,_,ra⟩ := openTurn ha p
  obtain ⟨mb,_,rb⟩ := openTurn hb q
  obtain ⟨da,_,ea⟩ := turnDeg ha p
  obtain ⟨db,_,eb⟩ := turnDeg hb q
  rw [ma,← total_reverse (p.map (atom A))] at ra
  rw [mb,← total_reverse (q.map (atom B))] at rb
  have d := turned_dvd (a:=width p + width q) h
  rw [turn_mul ea db,turn_mul da eb,ma,mb,← total_reverse (p.map (atom A)),
    ← total_reverse (q.map (atom B))] at d
  apply List.forall₂_reverse_iff.mp
  exact decode (w:=t) (by simp [t,atZero])
    (fun a ha' => good_map ha p a (List.mem_reverse.mp ha'))
    (fun a hb' => good_map hb q a (List.mem_reverse.mp hb'))
    (by simp [len]) (rawCross ra rb d)

lemma zeroAgree (A B : Fin n → Fin n → Prop) (p q : List (Finset (Fin n)))
    (len : p.length=q.length) : List.Forall₂ (fun U V : Finset (Fin n) =>
      e^0 ∣ blank V.card * form A U - blank U.card * form B V) p q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact .nil
    | cons => simp at len
  | cons U p ih =>
    cases q with
    | nil => simp at len
    | cons V q => exact .cons (by simp) (ih q (by simpa using len))

end
end BonsaiRotation

open Finset Polynomial BonsaiLeaf BonsaiLong BonsaiGaps in
theorem bonsai_spine_side_order {n k : ℕ} {A B : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (p q : List (Finset (Fin n))) (len : p.length = q.length) :
    let agree := List.Forall₂ (fun U V : Finset (Fin n) =>
      (Polynomial.C Polynomial.X - 1 : Plane)^k ∣ blank V.card * form A U - blank U.card * form B V) p q
    ((Polynomial.C Polynomial.X - 1 : Plane)^k ∣
        BonsaiGaps.left A p * mulL B q - BonsaiGaps.left B q * mulL A p ↔ agree) ∧
    ((Polynomial.C Polynomial.X - 1 : Plane)^(k+1) ∣
        born A p * mulL B q - born B q * mulL A p ↔ agree) := by
  dsimp only
  cases k with
  | zero =>
    have h := BonsaiRotation.zeroAgree A B p q len
    have d := bonsai_spine_side_congruence (k:=0) (A:=A) (B:=B) p q h
    exact ⟨⟨fun _ => h,fun _ => d.1⟩,⟨fun _ => h,fun _ => d.2⟩⟩
  | succ k =>
    exact ⟨⟨fun h => BonsaiRotation.restore (BonsaiRotation.crossL ha hb len h),
      fun h => (bonsai_spine_side_congruence (k:=k+1) (A:=A) (B:=B) p q h).1⟩,
      ⟨fun h => BonsaiRotation.restore (BonsaiRotation.crossR ha hb len h),
      fun h => (bonsai_spine_side_congruence (k:=k+1) (A:=A) (B:=B) p q h).2⟩⟩
