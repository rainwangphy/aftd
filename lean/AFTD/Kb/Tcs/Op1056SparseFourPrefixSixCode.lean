import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# op1056_sparse_four_prefix_six_code

Topic: combinatorics   Node: 22ca136b0e34

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2.

If the final alphabet exceeds three times the first deficit plus twice the second deficit, the indicated six-coordinate systematic code separates every pair in at least four places.
-/

namespace WCPRawSix
set_option maxHeartbeats 1500000 in
private theorem triple (x y z l p q x' y' z' l' p' q' : ℕ)
    (hd : hammingDist (![x,y,z,l,p,q] : Fin 6 → ℕ) (![x',y',z',l',p',q'] : Fin 6 → ℕ) ≤ 3) :
    (x=x' ∧ y=y' ∧ z=z') ∨
      (x=x' ∧ y=y' ∧ l=l') ∨
      (x=x' ∧ y=y' ∧ p=p') ∨
      (x=x' ∧ y=y' ∧ q=q') ∨
      (x=x' ∧ z=z' ∧ l=l') ∨
      (x=x' ∧ z=z' ∧ p=p') ∨
      (x=x' ∧ z=z' ∧ q=q') ∨
      (x=x' ∧ l=l' ∧ p=p') ∨
      (x=x' ∧ l=l' ∧ q=q') ∨
      (x=x' ∧ p=p' ∧ q=q') ∨
      (y=y' ∧ z=z' ∧ l=l') ∨
      (y=y' ∧ z=z' ∧ p=p') ∨
      (y=y' ∧ z=z' ∧ q=q') ∨
      (y=y' ∧ l=l' ∧ p=p') ∨
      (y=y' ∧ l=l' ∧ q=q') ∨
      (y=y' ∧ p=p' ∧ q=q') ∨
      (z=z' ∧ l=l' ∧ p=p') ∨
      (z=z' ∧ l=l' ∧ q=q') ∨
      (z=z' ∧ p=p' ∧ q=q') ∨
      (l=l' ∧ p=p' ∧ q=q') := by
  by_cases h0 : x=x' <;> by_cases h1 : y=y' <;> by_cases h2 : z=z' <;> by_cases h3 : l=l' <;> by_cases h4 : p=p' <;> by_cases h5 : q=q' <;>
    simp_all [hammingDist,Finset.card_filter,Fin.sum_univ_succ]
private theorem short (m u v : ℕ) (hm : 0 < m) (e : u%m=v%m) (L : v < u+m) (U : u < v+m) : u=v := by
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp (show v ≡ u [MOD m] from e.symm)
  have pos : (0:ℤ) < m := by exact_mod_cast hm
  have Lz : (v:ℤ)<u+m := by exact_mod_cast L
  have Uz : (u:ℤ)<v+m := by exact_mod_cast U
  have l : -1 < k := (mul_lt_mul_iff_right₀ pos).mp (by push_cast at *; linarith)
  have r : k < 1 := (mul_lt_mul_iff_right₀ pos).mp (by push_cast at *; linarith)
  have z : k=0 := by omega
  rw [z,mul_zero] at hk; omega

set_option maxHeartbeats 1500000 in
private theorem sep (A B C d x y z x' y' z' : ℕ)
    (hx : x ≤ A) (hy : y ≤ B) (hz : z ≤ C) (hx' : x' ≤ A) (hy' : y' ≤ B) (hz' : z' ≤ C)
    (hd : C < d) (h : 3*A+2*B < d) (ne : (x,y,z)≠(x',y',z')) :
    3 < hammingDist (![x,y,z,(x+y+z)%d,3*x+2*y+z,4*x+3*y+z] : Fin 6 → ℕ)
      (![x',y',z',(x'+y'+z')%d,3*x'+2*y'+z',4*x'+3*y'+z'] : Fin 6 → ℕ) := by
  have get (e : (x+y+z)%d=(x'+y'+z')%d)
      (w : (x=x' ∧ y=y') ∨ (x=x' ∧ z=z') ∨ (y=y' ∧ z=z') ∨
           3*x+2*y+z=3*x'+2*y'+z' ∨ 4*x+3*y+z=4*x'+3*y'+z') :
      x+y+z=x'+y'+z' := by
    apply short d _ _ (by omega) e <;> rcases w with h|h|h|h|h <;> omega
  by_contra! low
  have H := triple _ _ _ _ _ _ _ _ _ _ _ _ low
  apply ne
  simp only [Prod.mk.injEq]
  rcases H with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · omega
  · have eq := get c (by tauto); omega
  · omega
  · omega
  · have eq := get c (by tauto); omega
  · omega
  · omega
  · have eq := get b (by tauto); omega
  · have eq := get b (by tauto); omega
  · omega
  · have eq := get c (by tauto); omega
  · omega
  · omega
  · have eq := get b (by tauto); omega
  · have eq := get b (by tauto); omega
  · omega
  · have eq := get b (by tauto); omega
  · have eq := get b (by tauto); omega
  · omega
  · have eq := get a (by tauto); omega
end WCPRawSix

theorem op1056_sparse_four_prefix_six_code (a b c d : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (sparse : 3*(a-1)+2*(b-1) < d) :
    let M := a+b+c+d-3
    ∃ F : (Fin a × Fin b × Fin c) → Fin 6 → ℕ,
      (∀ x,F x 0=x.1.val ∧ F x 1=x.2.1.val ∧ F x 2=x.2.2.val ∧ F x 3 < d ∧ F x 4 < M ∧ F x 5 < 2*M-1) ∧
      ∀ x y,x≠y → 3 < hammingDist (F x) (F y) := by
  dsimp only
  let F (v : Fin a × Fin b × Fin c) : Fin 6 → ℕ :=
    let x := v.1.val
    let y := v.2.1.val
    let z := v.2.2.val
    ![x,y,z,(x+y+z)%d,3*x+2*y+z,4*x+3*y+z]
  refine ⟨F,?_,?_⟩
  · intro v; have h0 := v.1.isLt; have h1 := v.2.1.isLt; have h2 := v.2.2.isLt
    exact ⟨rfl,rfl,rfl,Nat.mod_lt _ (by omega),by dsimp [F]; omega,by dsimp [F]; omega⟩
  · intro x y ne
    have x0:=x.1.isLt; have x1:=x.2.1.isLt; have x2:=x.2.2.isLt
    have y0:=y.1.isLt; have y1:=y.2.1.isLt; have y2:=y.2.2.isLt
    apply WCPRawSix.sep (a-1) (b-1) (c-1) d x.1.val x.2.1.val x.2.2.val y.1.val y.2.1.val y.2.2.val
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) sparse
    rintro eq; apply ne; rcases x with ⟨x,xx,xxx⟩; rcases y with ⟨y,yy,yyy⟩
    simpa only [Prod.mk.injEq,Fin.ext_iff] using eq
