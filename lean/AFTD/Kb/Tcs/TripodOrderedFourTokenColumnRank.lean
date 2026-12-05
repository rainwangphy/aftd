import AFTD.Prelude
import AFTD.Kb.Tcs.TripodOrderedSpanColumn
import AFTD.Kb.Tcs.TripodRegularLayerInversion
import AFTD.Kb.Tcs.TripodResidualDistanceSeparation

/-!
# tripod_ordered_four_token_column_rank

Topic: graphs   Node: bf267dc074ae

Provenance: helper lemma. Four-token rank analysis for OP-2803; compare the full-law spider reconstruction in arXiv:2612.02091v1, Appendix L.1.

Fix any three positive integer arm lengths A at least B at least C. Index the hub by (0,0) and each other orbit by its true arm length and distance from its terminal. On every finite set of valid cells the explicit four-token order columns, tested against arbitrary functions of the first-pair distance and the three-point span, are rationally linearly independent. Coincident arm lengths represent a single orbit at each depth.
-/

def tripodRegularDual (A B C e : ℕ) (he : 0<e) (T : ℕ → ℚ) : ℕ → ℕ → ℚ :=
  let U := tripodAntidifference e he T
  tripodRegularTest (A+B+C) e (fun d => (U A+U B+U C)/3-U d)

def tripodTerminalDual (A B C : ℕ) (T : ℕ → ℚ) : ℕ → ℕ → ℚ :=
  tripodDuplicateTest (fun d => (T A+T B+T C)/2 - T (A+B+C-d))

theorem tripod_regular_dual_arm (a b c r e : ℕ) (hr : r ≤ a) (he : 0<e)
    (ha : e≠a) (hb : e≠b) (hc : e≠c) (T : ℕ → ℚ) :
    tripodArmColumn a b c r (tripodRegularDual a b c e he T) =
      if r=e then T a else 0 := by
  unfold tripodRegularDual
  rw [tripod_regular_column_formula a b c r e hr he ha hb hc]
  split
  · rename_i hh
    subst r
    have step : tripodAntidifference e he T a=T a+tripodAntidifference e he T (a-e) := by
      rw [tripodAntidifference,dif_pos hr]
    linarith
  · rfl

theorem tripod_terminal_dual_arm (a b c r : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (T : ℕ → ℚ) :
    tripodArmColumn a b c r (tripodTerminalDual a b c T) =
      if r=0 then T a else 0 := by
  unfold tripodTerminalDual
  rw [tripod_duplicate_column_formula a b c r ha hb hc]
  split
  · rw [show a+b+c-(a+b)=c by omega,show a+b+c-(a+c)=b by omega]
    ring
  · rfl

def tripodCellColumn (A B C : ℕ) (x : ℕ × ℕ) : (ℕ → ℕ → ℚ) → ℚ :=
  if x.1=0 then tripodArmColumn A B C A
  else if x.1=A then tripodArmColumn A B C x.2
  else if x.1=B then tripodArmColumn B A C x.2
  else tripodArmColumn C A B x.2

def tripodValid (A B C : ℕ) (x : ℕ × ℕ) : Prop :=
  x=(0,0) ∨ ((x.1=A ∨ x.1=B ∨ x.1=C) ∧ x.2<x.1)

theorem tripod_regular_cell_test (A B C e : ℕ) (he : 0<e) (hA : e≠A) (hB : e≠B) (hC : e≠C)
    (x : ℕ × ℕ) (hx : tripodValid A B C x) (T : ℕ → ℚ) :
    tripodCellColumn A B C x (tripodRegularDual A B C e he T) = if x.2=e then T x.1 else 0 := by
  have swap (a b c : ℕ) : tripodRegularDual a b c e he T=tripodRegularDual b a c e he T := by
    simp only [tripodRegularDual,add_comm a b,add_comm (tripodAntidifference e he T a) (tripodAntidifference e he T b)]
  have rot (a b c : ℕ) : tripodRegularDual a b c e he T=tripodRegularDual c a b e he T := by
    unfold tripodRegularDual
    rw [show a+b+c=c+a+b by omega]; congr 1; funext n; ring
  rcases hx with rfl | ⟨hlen,hr⟩
  · simp [tripodCellColumn,tripod_regular_dual_arm A B C A e (le_refl _) he hA hB hC,
      if_neg (Ne.symm hA),if_neg (show 0≠e by omega)]
  · have hn : x.1≠0 := by omega
    simp only [tripodCellColumn,if_neg hn]
    split
    · rename_i h; rw [tripod_regular_dual_arm _ _ _ _ _ (by omega) he hA hB hC,h]
    · split
      · rename_i h; rw [swap,tripod_regular_dual_arm _ _ _ _ _ (by omega) he hB hA hC,h]
      · have h : x.1=C := by rcases hlen with h|h|h <;> subst_vars <;> simp_all
        rw [rot,tripod_regular_dual_arm _ _ _ _ _ (by omega) he hC hA hB,h]

theorem tripod_terminal_cell_test (A B C : ℕ) (ha : 0<A) (hb : 0<B) (hc : 0<C)
    (x : ℕ × ℕ) (hx : tripodValid A B C x) (T : ℕ → ℚ) :
    tripodCellColumn A B C x (tripodTerminalDual A B C T) =
      if x.2=0 ∧ 0<x.1 then T x.1 else 0 := by
  have swap (a b c : ℕ) : tripodTerminalDual a b c T=tripodTerminalDual b a c T := by
    simp only [tripodTerminalDual,add_comm a b,add_comm (T a) (T b)]
  have rot (a b c : ℕ) : tripodTerminalDual a b c T=tripodTerminalDual c a b T := by
    unfold tripodTerminalDual
    rw [show a+b+c=c+a+b by omega]; congr 1; funext n; ring
  rcases hx with rfl | ⟨hlen,hr⟩
  · simp [tripodCellColumn,tripod_terminal_dual_arm _ _ _ _ ha hb hc,ha.ne']
  · have hn : x.1≠0 := by omega
    have hp : 0<x.1 := by omega
    simp only [tripodCellColumn,if_neg hn,hp,and_true]
    split
    · rename_i h; rw [tripod_terminal_dual_arm _ _ _ _ ha hb hc,h]
    · split
      · rename_i h; rw [swap,tripod_terminal_dual_arm _ _ _ _ hb ha hc,h]
      · have h : x.1=C := by rcases hlen with h|h|h <;> subst_vars <;> simp_all
        rw [rot,tripod_terminal_dual_arm _ _ _ _ hc ha hb,h]
open Finset
def tripodRep (A B C : ℕ) : Fin 4 → ℕ × ℕ := ![(0,0),(A,B),(A,C),(B,C)]
def tripodBucket (A B C : ℕ) (x : ℕ × ℕ) : Fin 4 :=
  if x=(0,0) then 0 else if x=(A,B) then 1 else if x=(A,C) then 2 else 3

def tripodDistances (A B C : ℕ) (T : ℕ → ℚ) : Fin 4 → ℚ :=
  ![T A+T B+T C,T B+T A+T (A-B+C),T C+T (A+B-C)+T A,T C+T (A+B-C)+T B]

theorem tripod_rep_distance (A B C : ℕ) (hc : 0<C) (hbc : C ≤ B) (hab : B ≤ A)
    (i : Fin 4) (T : ℕ → ℚ) :
    tripodCellColumn A B C (tripodRep A B C i) (fun _ d => T d) =
      2*((T (A+B)+T (A+C)+T (B+C))+tripodDistances A B C T i) := by
  have hA : A≠0 := by omega
  have hB : B≠0 := by omega
  fin_cases i <;> simp [tripodRep,tripodDistances,tripodCellColumn,tripod_distance_column_formula,hA,hB,
    Nat.sub_add_cancel hab,Nat.sub_add_cancel hbc,Nat.sub_add_cancel (le_trans hbc hab),
    show A-C+B=A+B-C by omega,show B-C+A=A+B-C by omega]
  change ((if B=A then tripodArmColumn A B C C else tripodArmColumn B A C C) fun _ d => T d)=_
  by_cases eqAB : B=A
  · subst B
    simp [tripod_distance_column_formula,Nat.sub_add_cancel hbc,show A-C+A=A+A-C by omega]
  · rw [if_neg eqAB,tripod_distance_column_formula,show B-C+A=A+B-C by omega,Nat.sub_add_cancel hbc,add_comm B A]; ring

open Finset SimpleGraph in
theorem tripod_ordered_four_token_column_rank (A B C : ℕ) (hc : 0<C) (hbc : C ≤ B) (hab : B ≤ A)
    (S : Finset (ℕ × ℕ)) (valid : ∀ x ∈ S, tripodValid A B C x) (w : (ℕ × ℕ) → ℚ)
    (obs : ∀ Q : ℕ → ℕ → ℚ, (∑ x ∈ S,w x * tripodCellColumn A B C x Q)=0) :
    ∀ x ∈ S, w x=0 := by
  classical
  let E := S.filter fun x => w x≠0
  have nz (x) (hx : x∈E) := (mem_filter.mp hx).2
  have good (x) (hx : x∈E) := valid x (mem_filter.mp hx).1
  have ob (Q) : (∑ x ∈ E,w x * tripodCellColumn A B C x Q)=0 := by
    rw [show E=S.filter (fun x => w x≠0) from rfl,sum_filter]
    convert obs Q using 1
    apply sum_congr rfl; intro x _
    by_cases hh : w x=0 <;> simp [hh]
  have isolated (x) (hx : x∈E) (Q)
      (hQ : ∀ y ∈ E, tripodCellColumn A B C y Q = if y=x then 1 else 0) : False := by
    apply nz x hx
    have h := ob Q
    calc w x = ∑ y ∈ E,w y*(if y=x then (1:ℚ) else 0) := by simp [mul_ite,hx]
         _ = _ := (sum_congr rfl (fun y hy => congrArg (w y * ·) (hQ y hy).symm)).trans h
  have survives (x) (hx : x∈E) : x=(0,0) ∨
      (x.2=A ∨ x.2=B ∨ x.2=C) ∧ (x.1=A ∨ x.1=B ∨ x.1=C) ∧ x.2<x.1 := by
    rcases good x hx with h|⟨hl,hr⟩
    · exact Or.inl h
    right
    refine ⟨?_,hl,hr⟩
    by_cases hd : x.2=0
    · exfalso
      apply isolated x hx (tripodTerminalDual A B C (tripodPick x.1))
      intro y hy
      rw [tripod_terminal_cell_test _ _ _ (by omega) (by omega) hc y (good y hy)]
      by_cases he : y=x
      · subst y; simp [hd,show 0<x.1 by omega,tripodPick]
      · by_cases hf : y.1=x.1
        · have hn : y.2≠0 := fun hh => he (Prod.ext hf (hh.trans hd.symm))
          simp [he,hn]
        · simp [he,tripodPick,hf]
    · by_contra! hn
      apply isolated x hx (tripodRegularDual A B C x.2 (by omega) (tripodPick x.1))
      intro y hy
      rw [tripod_regular_cell_test A B C x.2 (by omega) hn.1 hn.2.1 hn.2.2 y (good y hy)]
      by_cases he : y=x
      · subst y; simp [tripodPick]
      · by_cases hf : y.1=x.1
        · have hn' : y.2≠x.2 := fun h => he (Prod.ext hf h)
          simp [he,hn']
        · simp [he,tripodPick,hf]
  let k := tripodBucket A B C
  have key (x) (hx : x∈E) : tripodRep A B C (k x)=x := by
    rcases survives x hx with rfl|⟨hr,hl,hd⟩
    · rfl
    dsimp [k,tripodBucket]
    split_ifs with hz hu hv
    · exact hz.symm
    · exact hu.symm
    · exact hv.symm
    · change (B,C)=x
      rcases x with ⟨f,r⟩
      simp only [Prod.mk.injEq] at *
      constructor <;> omega
  let M (i : Fin 4) := ∑ x ∈ E, if k x=i then w x else 0
  have factor (F : Fin 4 → ℚ) : (∑ x ∈ E,w x*F (k x))=∑ i,M i*F i := by
    simp only [M,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]; apply sum_congr rfl
    intro x _; simp
  have total : ∑ i,M i=0 := by
    have constant (x) : tripodCellColumn A B C x (fun _ _ => 1)=12 := by
      unfold tripodCellColumn; split_ifs <;> norm_num [tripodArmColumn,tripodThree]
    have ho := ob (fun _ _ => 1)
    simp_rw [constant] at ho
    rw [←sum_mul] at ho
    have ho' := (mul_eq_zero.mp ho).resolve_right (by norm_num)
    simpa using (factor (fun _ => 1)).symm.trans (by simpa using ho')
  have moments (T : ℕ → ℚ) : ∑ i,M i*tripodDistances A B C T i=0 := by
    let K := T (A+B)+T (A+C)+T (B+C)
    have hh (x) (hx : x∈E) : tripodCellColumn A B C x (fun _ d => T d)=2*(K+tripodDistances A B C T (k x)) :=
      (congrArg (fun z => tripodCellColumn A B C z (fun _ d => T d)) (key x hx).symm).trans
        (tripod_rep_distance A B C hc hbc hab (k x) T)
    have ho := ob (fun _ d => T d)
    have eq_ := sum_congr (s₁:=E) rfl (fun x hx => congrArg (w x * ·) (hh x hx))
    rw [eq_,factor (fun i => 2*(K+tripodDistances A B C T i))] at ho
    have dist (i : Fin 4) : M i*(2*(K+tripodDistances A B C T i)) = 2*(M i*K)+2*(M i*tripodDistances A B C T i) := by ring
    simp only [dist,sum_add_distrib,←mul_sum,←sum_mul,total,zero_mul,mul_zero,zero_add] at ho
    linarith
  have emptyM (i) (H : ∀ x ∈ E,k x≠i) : M i=0 := sum_eq_zero (fun x hx => if_neg (H x hx))
  have one (eqAB : A=B) : M 1=0 := by
    apply emptyM; intro x hx he
    have hh := key x hx; rw [he] at hh
    change (A,B)=x at hh; subst x
    rcases good _ hx with hz|⟨_,hh⟩ <;> simp_all
  have two (eqBC : B=C) : M 2=0 := by
    subst C; apply emptyM; intro x _; simp [k,tripodBucket]; split_ifs <;> decide
  have three (h : A=B ∨ B=C) : M 3=0 := by
    apply emptyM; intro x hx he
    have hh := key x hx; rw [he] at hh
    change (B,C)=x at hh; subst x
    rcases h with rfl|rfl
    · simp [k,tripodBucket,show A≠0 by omega] at he
      split at he <;> contradiction
    · rcases good _ hx with hz|⟨_,hh⟩ <;> simp_all
  have hfour := tripod_residual_distance_separation A B C hbc hab (M 0) (M 1) (M 2) (M 3) one two three
    (by simpa [Fin.sum_univ_four,add_assoc] using total)
    (fun T => by simpa [Fin.sum_univ_four,tripodDistances,add_assoc] using moments T)
  have zero (i : Fin 4) : M i=0 := by fin_cases i <;> tauto
  intro x hx
  by_contra hh
  have hE : x∈E := mem_filter.mpr ⟨hx,hh⟩
  apply hh
  calc w x = M (k x) := by
         unfold M
         symm
         rw [sum_eq_single x]
         · simp
         · intro y hy hne
           apply if_neg
           intro hky
           exact hne ((key y hy).symm.trans ((congrArg (tripodRep A B C) hky).trans (key x hE)))
         · exact fun no => (no hE).elim
       _ = 0 := zero _
