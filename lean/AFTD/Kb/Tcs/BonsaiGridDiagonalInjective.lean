import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiGridPoleRecovery
import AFTD.Kb.Tcs.C

/-!
# bonsai_grid_diagonal_injective

Topic: combinatorics   Node: b51d46cdd0f1

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Separation of rooted trees expanded by uniform paths. Experiment 66982.

Suppose M>N(N+1). Two series p,q differ from the geometric ratio by combinations on the positive diagonal. Suppose the two corrected first differences D+p−1 and E+q−1 are supported strictly below that diagonal, with D,E linked to f,g by forward differences at positive indices. If f and g agree under the degree-division functional at each index then p=q.
-/

namespace BonsaiBoxes
open BonsaiSeries
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
local notation "W" => PowerSeries (Polynomial ℝ)
variable {p q f g : W} {M N K : ℕ}
def diag (s k : ℕ) := s=k
def live (s k : ℕ) := s=k ∧ 0<s
def below (s k : ℕ) := k<s
def any (_ _ : ℕ) := True

lemma Built.smaller {G H : ℕ → ℕ → Prop} (a : Built M N G p) (nk : N ≤ K)
    (gh : ∀ s k, G s k → H s k) : Built M K H p := by
  induction a with
  | zero => exact .zero
  | single s k j g => exact .single (s.trans nk) k (j.trans_le nk) (gh _ _ g)
  | add _ _ i t => exact .add i t
  | scale z _ i => exact .scale z i
lemma Built.sub {G : ℕ → ℕ → Prop} (a : Built M N G p) (b : Built M N G q) :
    Built M N G (p-q) := by
  simpa [sub_eq_add_neg] using a.add (b.scale (-1))
lemma Built.neg {G : ℕ → ℕ → Prop} (a : Built M N G p) : Built M N G (-p) := by
  simpa using a.scale (-1)

lemma times (u : Built M N diag p) (v : Built M K diag q) : Built M (N+K) diag (p*q) := by
  induction u with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ h i => rw [add_mul]; exact .add h i
  | scale z _ h => rw [smul_mul_assoc]; exact .scale z h
  | @single s k j sn ks jn g =>
    induction v with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ h i => rw [mul_add]; exact .add h i
    | scale z _ h => rw [mul_smul_comm]; exact .scale z h
    | @single t l i tn lt' ik d =>
      have b (r : ℕ) (hr : r<N+K) : Built M (N+K) diag (atom M (s+t) (k+l) r) :=
        .single (Nat.add_le_add sn tn) (Nat.add_le_add ks lt') hr (congrArg₂ Nat.add g d)
      have e : atom M s k j * atom M t l i = atom M (s+t) (k+l) (j+i+1) -
          atom M (s+t) (k+l) j - atom M (s+t) (k+l) i := by
        simp only [atom,Nat.mul_add,pow_add]
        ring
      rw [e]
      exact ((b _ (by omega)).sub (b _ (by omega))).sub (b _ (by omega))

lemma diagonal (u : Built M N diag p) : Built M (N+1) live ((x*y)^M * p) := by
  induction u with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ h i => rw [mul_add]; exact .add h i
  | scale z _ h => rw [mul_smul_comm]; exact .scale z h
  | @single s k j sn ks jn g =>
    rw [show (x*y)^M * atom M s k j = atom M (s+1) (k+1) j by
      simp only [atom,Nat.mul_succ,pow_add,mul_pow]; ring]
    exact .single (by omega) (by omega) (by omega) ⟨congrArg Nat.succ g,by omega⟩

lemma vertical (u : Built M N any p) : Built M (N+1) below (x^M * p) := by
  induction u with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ h i => rw [mul_add]; exact .add h i
  | scale z _ h => rw [mul_smul_comm]; exact .scale z h
  | @single s k j sn ks jn g =>
    rw [show x^M * atom M s k j = atom M (s+1) k j by
      simp only [atom,Nat.mul_succ,pow_add]; ring]
    exact .single (by omega) (by omega) (by omega) (show k<s+1 by omega)

lemma corner (M N : ℕ) : Built M (N+1) diag (ratio-1) := by
  have t : Built M (N+1) diag (atom M 0 0 0) := .single (by omega) le_rfl (by omega) rfl
  simpa [atom] using t

lemma join (u : Built M N diag (p-1)) (v : Built M K diag (q-1)) :
    Built M (N+K) diag (p*q-1) := by
  rw [show p*q-1=(p-1)*(q-1)+(p-1)+(q-1) by ring]
  exact ((times u v).add (u.smaller (by omega) (fun _ _ h => h))).add
    (v.smaller (by omega) (fun _ _ h => h))

lemma topShift (M N : ℕ) (u : Built M N diag (p-1)) :
    Built M (N+1) live ((x*y)^M * (p-ratio)) := by
  rw [show p-ratio = (p-1)-(ratio-1) by ring,mul_sub]
  apply (diagonal u).sub
  have h : Built M (N+1) live (atom M 1 1 0) := .single (by omega) le_rfl (by omega) ⟨rfl,by omega⟩
  simpa [atom,mul_pow,mul_comm,mul_assoc,mul_left_comm] using h

def links (H D : W) := ∀ i : ℕ, 0< i →
  PowerSeries.coeff i D = PowerSeries.coeff (i+1) H - PowerSeries.coeff i H
lemma links.add {H D J E : W} (u : links H D) (v : links J E) : links (H+J) (D+E) := by
  intro i p
  rw [map_add,u i p,v i p,map_add,map_add]
  abel

lemma links.push {H D P : W} (h : links H D) :
    links ((1-x+x*y*P) + x*H) (1-(1-x+x*y*P)+x*(D+P-1)) := by
  intro i pos
  have e : PowerSeries.coeff i (1:W) = 0 := by simp [PowerSeries.coeff_one,pos.ne']
  have s (n : ℕ) (hn : 0<n) : PowerSeries.coeff n (1-x) = 0 := by
    rw [x,map_sub,PowerSeries.coeff_C]
    simp [PowerSeries.coeff_one,hn.ne']
  rw [map_add,map_sub,e,map_add,s i pos,zero_add,map_add,map_add,s _ (by omega),zero_add,
    map_add,map_add,s i pos,zero_add]
  rw [mul_assoc]
  have shift : PowerSeries.coeff (i+1) (y*P) = PowerSeries.coeff i P := by
    simpa [y] using PowerSeries.coeff_X_pow_mul P 1 i
  simp only [x,PowerSeries.coeff_C_mul,map_sub,map_add,h i pos,e,
    shift,sub_zero]
  ring

def certified (M N : ℕ) (P H : W) :=
  Built M N diag (P-1) ∧ ∃ D, links H D ∧ Built M N any D
def rooted (M N : ℕ) (P H : W) :=
  Built M N live (P-ratio) ∧ ∃ D, links H D ∧ Built M N below (D+P-1)

lemma empty (M : ℕ) : certified M 0 1 0 := by
  rw [certified,sub_self]
  exact ⟨.zero,0,by intro i _; simp,.zero⟩
lemma union (u : certified M N p f) (v : certified M K q g) :
    certified M (N+K) (p*q) (f+g) := by
  obtain ⟨a,D,h,t⟩ := u
  obtain ⟨b,E,j,r⟩ := v
  exact ⟨join a b,D+E,h.add j,
    (t.smaller (by omega) (fun _ _ h => h)).add (r.smaller (by omega) (fun _ _ h => h))⟩

lemma rooted.cert {P H : W} (u : rooted M (N+1) P H) :
    certified M (N+1) P H := by
  obtain ⟨a,D,h,t⟩ := u
  have b : Built M (N+1) diag (P-1) := by
    rw [show P-1 = P-ratio+(ratio-1) by ring]
    exact (a.smaller le_rfl (fun _ _ l => l.1)).add (corner M N)
  refine ⟨b,D,h,?_⟩
  rw [show D = D+P-1-(P-1) by ring]
  exact (t.smaller le_rfl (fun _ _ _ => trivial)).sub (b.smaller le_rfl (fun _ _ _ => trivial))

lemma fixRoot (hm : N*(N+1)<M) (u : rooted M N p f) (v : rooted M N q g)
    (h : ∀ i, read i f = read i g) : p=q := by
  obtain ⟨a,D,i,b⟩ := u
  obtain ⟨t,E,j,c⟩ := v
  have s := t.sub a
  have r := b.sub c
  have z := recover hm s r
  rw [show (q-ratio-(p-ratio))+(D+p-1-(E+q-1)) = D-E by ring] at z
  rw [show q-ratio-(p-ratio)=q-p by ring] at z
  apply Eq.symm
  apply sub_eq_zero.mp
  apply z
  intro l hl
  change integrate (PowerSeries.coeff l _) = _
  rw [map_sub,i l hl,j l hl,map_sub,map_sub,map_sub]
  change read _ f - read _ f - (read _ g - read _ g) = _
  rw [h,h,sub_self]

end
end BonsaiBoxes

theorem bonsai_grid_diagonal_injective {M N : ℕ} (hm : N*(N+1)<M)
    (p q f g D E : PowerSeries (Polynomial ℝ))
    (a : BonsaiBoxes.Built M N (fun s k => s=k ∧ 0<s) (p-BonsaiSeries.ratio))
    (b : BonsaiBoxes.Built M N (fun s k => s=k ∧ 0<s) (q-BonsaiSeries.ratio))
    (u : BonsaiBoxes.Built M N (fun s k => k<s) (D+p-1))
    (v : BonsaiBoxes.Built M N (fun s k => k<s) (E+q-1))
    (c : ∀ i : ℕ, 0< i → PowerSeries.coeff i D =
      PowerSeries.coeff (i+1) f - PowerSeries.coeff i f)
    (d : ∀ i : ℕ, 0< i → PowerSeries.coeff i E =
      PowerSeries.coeff (i+1) g - PowerSeries.coeff i g)
    (h : ∀ i, BonsaiSeries.read i f = BonsaiSeries.read i g) : p=q := by
  exact BonsaiBoxes.fixRoot hm ⟨a,D,c,u⟩ ⟨b,E,d,v⟩ h
