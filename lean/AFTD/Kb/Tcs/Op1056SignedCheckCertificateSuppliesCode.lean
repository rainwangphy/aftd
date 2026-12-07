import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056FourthPrefixResidualChecks

/-!
# op1056_signed_check_certificate_supplies_code

Topic: combinatorics   Node: dccf0c68c8ed

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2.

A valid signed modular difference certificate gives a six-coordinate systematic code of minimum distance four.
-/

namespace WCPResidualSix
private theorem diff_mod {d : ℕ} {a b : ℤ} (h : a%(d:ℤ)=b%(d:ℤ)) :
    (a-b)%(d:ℤ)=0 := by rw [Int.sub_emod,h,sub_self,Int.zero_emod]
private theorem indicator {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then 1 else 0) ≤ (if Q then 1 else (0:ℕ)) := by by_cases p : P <;> simp_all
private theorem certificate (A B C d m k Q : ℕ) (u v w : ℤ) (good : valid A B C d m k Q u v w=true)
    (X Y Z : ℤ) (bx : -(A:ℤ) ≤ X ∧ X ≤ A) (by' : -(B:ℤ) ≤ Y ∧ Y ≤ B)
    (bz : -(C:ℤ) ≤ Z ∧ Z ≤ C) (ne : ¬(X=0 ∧ Y=0 ∧ Z=0)) :
    (if X=0 then 1 else 0)+(if Y=0 then 1 else 0)+(if Z=0 then 1 else 0)+
      (if (X+Y+Z)%(d:ℤ)=0 then 1 else 0)+(if (X+2*Y+k*Z)%(m:ℤ)=0 then 1 else 0)+
      (if (u*X+v*Y+w*Z)%(Q:ℤ)=0 then 1 else 0) < (3:ℕ) := by
  simp only [valid,List.all_eq_true,List.mem_range,decide_eq_true_eq] at good
  have f (n : ℕ) (x : ℤ) (hn : -(n:ℤ)≤x ∧ x≤n) :
      ((x+n).toNat:ℤ)-n=x ∧ (x+n).toNat<2*n+1 := by omega
  obtain ⟨h1,h1'⟩ := f A X bx
  obtain ⟨h2,h2'⟩ := f B Y by'
  obtain ⟨h3,h3'⟩ := f C Z bz
  have h := good _ h1' _ h2' _ h3'
  rw [h1,h2,h3] at h
  simpa only [ne, false_or] using h
end WCPResidualSix

theorem op1056_signed_check_certificate_supplies_code (A B C d m k Q : ℕ) (u v w : ℤ)
    (hd : 0<d) (hm : 0< m) (hq : 0<Q) (good : WCPResidualSix.valid A B C d m k Q u v w=true) :
    ∃ F : (Fin (A+1) × Fin (B+1) × Fin (C+1)) → Fin 6 → ℕ,
      (∀ x,F x 0=x.1.val ∧ F x 1=x.2.1.val ∧ F x 2=x.2.2.val ∧
        F x 3 < d ∧ F x 4 < m ∧ F x 5 < Q) ∧
      ∀ x y,x≠y → 3 < hammingDist (F x) (F y) := by
  classical
  let V := Fin (A+1) × Fin (B+1) × Fin (C+1)
  let g (x : V) := u*x.1.val+v*x.2.1.val+w*x.2.2.val
  let F (x : V) : Fin 6 → ℕ := ![x.1.val,x.2.1.val,x.2.2.val,(x.1.val+x.2.1.val+x.2.2.val)%d,
    (x.1.val+2*x.2.1.val+k*x.2.2.val)%m,(g x%(Q:ℤ)).toNat]
  refine ⟨F,?_,?_⟩
  · intro x; refine ⟨rfl,rfl,rfl,Nat.mod_lt _ hd,Nat.mod_lt _ hm,?_⟩
    have h := Int.emod_lt_of_pos (g x) (show 0<(Q:ℤ) by omega)
    change (g x%(Q:ℤ)).toNat<Q; omega
  · intro x y ne
    let X := (x.1.val:ℤ)-y.1.val
    let Y := (x.2.1.val:ℤ)-y.2.1.val
    let Z := (x.2.2.val:ℤ)-y.2.2.val
    have x0:=x.1.isLt; have x1:=x.2.1.isLt; have x2:=x.2.2.isLt
    have y0:=y.1.isLt; have y1:=y.2.1.isLt; have y2:=y.2.2.isLt
    have nz : ¬(X=0 ∧ Y=0 ∧ Z=0) := by
      rintro ⟨h0,h1,h2⟩; apply ne; apply Prod.ext
      · apply Fin.ext; dsimp [X] at h0; omega
      · apply Prod.ext
        · apply Fin.ext; dsimp [Y] at h1; omega
        · apply Fin.ext; dsimp [Z] at h2; omega
    have ok := WCPResidualSix.certificate A B C d m k Q u v w good X Y Z
      (by dsimp [X]; omega) (by dsimp [Y]; omega) (by dsimp [Z]; omega) nz
    have e0 := WCPResidualSix.indicator (P:=F x 0=F y 0) (Q:=X=0) (by dsimp [F,X]; omega)
    have e1 := WCPResidualSix.indicator (P:=F x 1=F y 1) (Q:=Y=0) (by dsimp [F,Y]; omega)
    have e2 := WCPResidualSix.indicator (P:=F x 2=F y 2) (Q:=Z=0) (by dsimp [F,Z]; omega)
    have e3 := WCPResidualSix.indicator (P:=F x 3=F y 3) (Q:=(X+Y+Z)%(d:ℤ)=0) (by
      intro eq
      change (x.1.val+x.2.1.val+x.2.2.val)%d=(y.1.val+y.2.1.val+y.2.2.val)%d at eq
      have n : ((x.1.val:ℤ)+x.2.1.val+x.2.2.val)%(d:ℤ)=
          ((y.1.val:ℤ)+y.2.1.val+y.2.2.val)%(d:ℤ) := by exact_mod_cast eq
      convert WCPResidualSix.diff_mod n using 2 <;> dsimp [X,Y,Z] <;> ring)
    have e4 := WCPResidualSix.indicator (P:=F x 4=F y 4) (Q:=(X+2*Y+k*Z)%(m:ℤ)=0) (by
      intro eq
      change (x.1.val+2*x.2.1.val+k*x.2.2.val)%m=(y.1.val+2*y.2.1.val+k*y.2.2.val)%m at eq
      have n : ((x.1.val:ℤ)+2*x.2.1.val+k*x.2.2.val)%(m:ℤ)=
          ((y.1.val:ℤ)+2*y.2.1.val+k*y.2.2.val)%(m:ℤ) := by exact_mod_cast eq
      convert WCPResidualSix.diff_mod n using 2 <;> dsimp [X,Y,Z] <;> ring)
    have e5 := WCPResidualSix.indicator (P:=F x 5=F y 5) (Q:=(u*X+v*Y+w*Z)%(Q:ℤ)=0) (by
      intro eq
      change (g x%(Q:ℤ)).toNat=(g y%(Q:ℤ)).toNat at eq
      have nx := Int.emod_nonneg (g x) (show (Q:ℤ)≠0 by omega)
      have ny := Int.emod_nonneg (g y) (show (Q:ℤ)≠0 by omega)
      have m' : g x%(Q:ℤ)=g y%(Q:ℤ) := by omega
      convert WCPResidualSix.diff_mod m' using 2 <;> dsimp [X,Y,Z,g] <;> ring)
    have h := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin 6))) (fun i => F x i=F y i)
    change (Finset.univ.filter (fun i => F x i=F y i)).card+hammingDist (F x) (F y)=6 at h
    simp only [Finset.card_filter, Fin.sum_univ_six] at h
    omega
