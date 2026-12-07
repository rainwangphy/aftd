import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056ModularBadDifference

/-!
# op1056_short_word_modular_obstruction

Topic: combinatorics   Node: 432158ca1835

Provenance: helper lemma. OP-1056, well-covered powers of Cartesian products, https://arxiv.org/html/2611.03956 §5.2.

Suppose 2≤a≤b≤c≤d<a+b+c−2, m≥a+b+c+d−4, and k is 3, 4 or 5. Consider two distinct triples whose x digits lie below a, y digits below b, and z digits below c. If their five-symbol encodings (x,y,z,(x+y+z) mod d,(x+2y+kz) mod m) differ in at most two coordinates, some integer s satisfies the modular bad-difference predicate with parameters (a−1,b−1,c−1,d,m,k,s).
-/

namespace WCPFive
private theorem small_multiple (v m : ℤ) (hm : 0 < m) (L : -3*m < v) (U : v < 3*m) (dv : m∣v) :
    v=0 ∨ v=m ∨ v= -m ∨ v=2*m ∨ v= -(2*m) := by
  obtain ⟨q,rfl⟩ := dv
  have hq : -3 < q := (mul_lt_mul_iff_right₀ hm).mp (by linarith)
  have hq' : q < 3 := (mul_lt_mul_iff_right₀ hm).mp (by linarith)
  interval_cases q <;> simp <;> omega

private theorem pattern (x y z u v x' y' z' u' v' : ℕ)
    (hd : hammingDist (![x,y,z,u,v] : Fin 5 → ℕ) (![x',y',z',u',v'] : Fin 5 → ℕ) ≤ 2) :
    (x=x' ∧ y=y' ∧ z=z') ∨
    (((x=x' ∧ y=y') ∨ (x=x' ∧ z=z') ∨ (y=y' ∧ z=z')) ∧ (u=u' ∨ v=v')) ∨
    ((x=x' ∨ y=y' ∨ z=z') ∧ u=u' ∧ v=v') := by
  by_cases hx : x=x' <;> by_cases hy : y=y' <;> by_cases hz : z=z' <;>
    by_cases hu : u=u' <;> by_cases hv : v=v' <;>
    simp_all [hammingDist,Finset.card_filter,Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
private theorem bad_of_differences (A B C d m k X Y Z : ℤ)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hBC : B ≤ C) (hCd : C < d) (hd : d ≤ A+B+C)
    (hm : A+B+C+d-1≤ m) (hk : k=3 ∨ k=4 ∨ k=5)
    (hx : -A ≤ X ∧ X ≤ A) (hy : -B ≤ Y ∧ Y ≤ B) (hz : -C ≤ Z ∧ Z ≤ C)
    (hne : X≠0 ∨ Y≠0 ∨ Z≠0)
    (support : ((X=0 ∧ Y=0) ∨ (X=0 ∧ Z=0) ∨ (Y=0 ∧ Z=0)) ∨
      ((X=0 ∨ Y=0 ∨ Z=0) ∧ d∣X+Y+Z)) (weight : m∣X+2*Y+k*Z) :
    ∃ s,op1056_modular_bad_difference A B C d m k s := by
  have wm := small_multiple (X+2*Y+k*Z) m (by omega) (by rcases hk with rfl|rfl|rfl <;> omega)
    (by rcases hk with rfl|rfl|rfl <;> omega) weight
  clear weight
  rcases support with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨ho,div⟩
  · rcases le_total 0 Z with pos|neg
    · use Z; left; refine ⟨by clear wm; omega,by clear wm; omega,?_⟩; rcases hk with rfl|rfl|rfl <;> omega
    · use -Z; left; refine ⟨by clear wm; omega,by clear wm; omega,?_⟩; rcases hk with rfl|rfl|rfl <;> omega
  · exfalso; rcases hk with rfl|rfl|rfl <;> omega
  · exfalso; rcases hk with rfl|rfl|rfl <;> omega
  · have dm := small_multiple (X+Y+Z) d (by omega) (by rcases ho with h|h|h <;> omega)
        (by rcases ho with h|h|h <;> omega) div
    have casesum : X+Y+Z=0 ∨ X+Y+Z=d ∨ X+Y+Z= -d := by rcases ho with h|h|h <;> omega
    clear dm div
    rcases ho with rfl|rfl|rfl
    · rcases casesum with e|e|e
      · exfalso; rcases hk with rfl|rfl|rfl <;> omega
      · use Y; right; right; right; right; right; refine ⟨by clear wm; omega,by clear wm; omega,by clear wm; omega,by clear wm; omega,?_⟩
        rcases hk with rfl|rfl|rfl <;> omega
      · use -Y; right; right; right; right; right; refine ⟨by clear wm; omega,by clear wm; omega,by clear wm; omega,by clear wm; omega,?_⟩
        rcases hk with rfl|rfl|rfl <;> omega
    · rcases casesum with e|e|e
      · rcases le_total 0 X with pos|neg
        · use X; right; left; refine ⟨by clear wm; omega,by clear wm; omega,?_⟩; rcases hk with rfl|rfl|rfl <;> omega
        · use -X; right; left; refine ⟨by clear wm; omega,by clear wm; omega,?_⟩; rcases hk with rfl|rfl|rfl <;> omega
      · use X; right; right; right; right; left; refine ⟨by clear wm; omega,by clear wm; omega,by clear wm; omega,by clear wm; omega,?_⟩
        rcases hk with rfl|rfl|rfl <;> omega
      · use -X; right; right; right; right; left; refine ⟨by clear wm; omega,by clear wm; omega,by clear wm; omega,by clear wm; omega,?_⟩
        rcases hk with rfl|rfl|rfl <;> omega
    · rcases casesum with e|e|e
      · exfalso; rcases hk with rfl|rfl|rfl <;> omega
      · use X; right; right; right; left; refine ⟨by clear wm; omega,by clear wm; omega,by clear wm; omega,by clear wm; omega,?_⟩
        rcases hk with rfl|rfl|rfl <;> omega
      · use -X; right; right; right; left; refine ⟨by clear wm; omega,by clear wm; omega,by clear wm; omega,by clear wm; omega,?_⟩
        rcases hk with rfl|rfl|rfl <;> omega

end WCPFive

theorem op1056_short_word_modular_obstruction (a b c d m k x y z x' y' z' : ℕ)
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d < a+b+c-2)
    (hm : a+b+c+d-4≤ m) (hk : k=3 ∨ k=4 ∨ k=5)
    (hx : x < a) (hy : y < b) (hz : z < c) (hx' : x'<a) (hy' : y'<b) (hz' : z'<c)
    (hne : (x,y,z)≠(x',y',z'))
    (h : hammingDist (![x,y,z,(x+y+z)%d,(x+2*y+k*z)%m] : Fin 5 → ℕ)
      (![x',y',z',(x'+y'+z')%d,(x'+2*y'+k*z')%m] : Fin 5 → ℕ) ≤ 2) :
    ∃ s,op1056_modular_bad_difference ((a:ℤ)-1) ((b:ℤ)-1) ((c:ℤ)-1) d m k s := by
  let X := (x:ℤ)-x'
  let Y := (y:ℤ)-y'
  let Z := (z:ℤ)-z'
  have N : X≠0 ∨ Y≠0 ∨ Z≠0 := by dsimp [X,Y,Z]; by_contra! hn; apply hne; simp only [Prod.mk.injEq]; omega
  have gu (e : (x+y+z)%d=(x'+y'+z')%d) : (d:ℤ)∣X+Y+Z := by
    have hh := Nat.modEq_iff_dvd.mp (show x'+y'+z' ≡ x+y+z [MOD d] from e.symm)
    convert hh using 1 <;> dsimp [X,Y,Z] <;> push_cast <;> ring
  have gv (e : (x+2*y+k*z)%m=(x'+2*y'+k*z')%m) : (m:ℤ)∣X+2*Y+k*Z := by
    have hh := Nat.modEq_iff_dvd.mp (show x'+2*y'+k*z' ≡ x+2*y+k*z [MOD m] from e.symm)
    convert hh using 1 <;> dsimp [X,Y,Z] <;> push_cast <;> ring
  have Xb : -((a:ℤ)-1) ≤ X ∧ X ≤ (a:ℤ)-1 := by dsimp [X]; omega
  have Yb : -((b:ℤ)-1) ≤ Y ∧ Y ≤ (b:ℤ)-1 := by dsimp [Y]; omega
  have Zb : -((c:ℤ)-1) ≤ Z ∧ Z ≤ (c:ℤ)-1 := by dsimp [Z]; omega
  apply WCPFive.bad_of_differences _ _ _ _ _ _ X Y Z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) Xb Yb Zb N
  all_goals obtain ha'|⟨hs,he⟩|⟨hs,hu,hv⟩ := WCPFive.pattern _ _ _ _ _ _ _ _ _ _ h
  · dsimp [X,Y,Z] at N; omega
  · left; dsimp [X,Y,Z]; omega
  · right; refine ⟨?_,gu hu⟩; dsimp [X,Y,Z]; omega
  · dsimp [X,Y,Z] at N; omega
  · rcases he with hu|hv
    · exfalso
      have hh := gu hu
      have dm := WCPFive.small_multiple (X+Y+Z) (d:ℤ) (by omega) (by dsimp [X,Y,Z]; omega) (by dsimp [X,Y,Z]; omega) hh
      dsimp [X,Y,Z] at *; omega
    · exact gv hv
  · exact gv hv
