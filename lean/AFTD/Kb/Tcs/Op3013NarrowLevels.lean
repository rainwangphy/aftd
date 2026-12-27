import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013CalibratedResidual

/-!
# op_3013_narrow_levels

Topic: automata   Node: d2a721768be2

Provenance: helper lemma. OP-3013, arXiv:2612.05989, Section 5. Middle part of the short-suffix cover, developed in the campaign note narrow.md. Experiment 83427 checks the arithmetic on sparse words.

The prescribed powers of two and memory bounds satisfy all the level inequalities for M at least 2 to the m and each exponent b with b+48 at most m.
-/

namespace GateWidth.Thin

def dep (m b : ℕ) := (m-48-b)/24

def fee (M m b : ℕ) := (M/2^(dep m b))*(dep m b+12)^2 + M/2^b

/-- Removing the bottom depth leaves a prefix whose depths decrease by one
when m decreases by 24. The discarded block has at most 72 indices, including
the 48 indices above the largest window. -/
private lemma depth_fees (M m t : ℕ) (ht : 12 ≤ t) :
    (∑ b ∈ Finset.range (m+1), (M/2^(dep m b))*(dep m b+t)^2) ≤ 200*M*t^2 := by
  induction m using Nat.strong_induction_on generalizing M t with
  | h m ih =>
    let k := m-71
    have first : (∑ b ∈ Finset.range k, (M/2^(dep m b))*(dep m b+t)^2) ≤
        200*(M/2)*(t+1)^2 := by
      by_cases small : m < 72
      · have hk : k=0 := by unfold k; omega
        simp [hk]
      calc
        _ = ∑ b ∈ Finset.range k,
              ((M/2)/2^(dep (m-24) b))*(dep (m-24) b+(t+1))^2 := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          have lb : b < k := Finset.mem_range.mp hb
          have eq : dep m b = dep (m-24) b+1 := by
            unfold k at lb
            unfold dep
            omega
          rw [eq,pow_succ',Nat.div_div_eq_div_mul,
            show dep (m-24) b+1+t=dep (m-24) b+(t+1) by omega]
        _ ≤ ∑ b ∈ Finset.range (m-24+1),
              ((M/2)/2^(dep (m-24) b))*(dep (m-24) b+(t+1))^2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.range_mono (by unfold k; omega)
          · intro b _ _
            exact Nat.zero_le _
        _ ≤ _ := ih (m-24) (by omega) (M/2) (t+1) (by omega)
    have last : (∑ b ∈ Finset.range (m+1-k),
        (M/2^(dep m (k+b)))*(dep m (k+b)+t)^2) ≤ 72*M*t^2 := by
      calc
        _ ≤ ∑ _b ∈ Finset.range (m+1-k), M*t^2 := by
          refine Finset.sum_le_sum ?_
          intro b _
          have eq : dep m (k+b)=0 := by unfold dep k; omega
          simp [eq]
        _ = (m+1-k)*(M*t^2) := by simp
        _ ≤ 72*(M*t^2) := Nat.mul_le_mul_right _ (by unfold k; omega)
        _ = 72*M*t^2 := by ring
    have weight : 100*(t+1)^2+72*t^2 ≤ 200*t^2 := by
      nlinarith [Nat.mul_le_mul_right t ht]
    rw [show m+1=k+(m+1-k) by unfold k; omega,Finset.sum_range_add]
    calc
      _ ≤ 200*(M/2)*(t+1)^2+72*M*t^2 := Nat.add_le_add first last
      _ ≤ 100*M*(t+1)^2+72*M*t^2 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) le_rfl
      _ = M*(100*(t+1)^2+72*t^2) := by ring
      _ ≤ M*(200*t^2) := Nat.mul_le_mul_left _ weight
      _ = 200*M*t^2 := by ring

private lemma half_fees (M N : ℕ) :
    (∑ b ∈ Finset.range N, M/2^b) ≤ 2*M := by
  induction N generalizing M with
  | zero => simp
  | succ n ih =>
    rw [show n+1=1+n by omega,Finset.sum_range_add]
    simp only [Finset.sum_range_one,pow_zero,Nat.div_one,Nat.add_comm 1 n]
    have tail : (∑ b ∈ Finset.range n, M/2^(1+b)) ≤ 2*(M/2) := by
      simpa only [Nat.add_comm 1 _,pow_succ',Nat.div_div_eq_div_mul] using ih (M/2)
    omega

lemma fees (M m : ℕ) : (∑ b ∈ Finset.range (m+1), fee M m b) ≤ 100000*M := by
  unfold fee
  rw [Finset.sum_add_distrib]
  have a := depth_fees M m 12 (by decide)
  have b := half_fees M (m+1)
  norm_num at a
  omega

end GateWidth.Thin

namespace GateWidth.Thin

def hair (m b : ℕ) := 2^(b-10-3*dep m b)

structure Level (M B H k j h v : ℕ) : Prop where
  hh : 1 ≤ H
  kp : 1 ≤ k
  kj : k=2^j
  hp : 1 ≤ h
  vp : 1 ≤ v
  hd : h ∣ H
  vd : v ∣ 2*H
  hl : h ≤ H
  vl : v ≤ 2*H
  hq : H ≤ 1024*k^3*h
  vq : 2*H ≤ 1024*k^3*v
  hmem : 1024*k^3*(h-1) ≤ H
  mem : 2*(k+8)*((k+2)*(h-1)+(k+1)*(v-1))+1 ≤ 8*H
  edge : ((k^8+68)*H)*(2*(k^8+68)+1)+((k^8+12)*H)*2^(11*j+14)+1 ≤ B
  span : 256*(k^8+68)*H ≤ B
  lo : 512*B ≤ M
  hi : M ≤ 1024*B

def AllLevels : Prop :=
  ∀ (M m b : ℕ), 2^m ≤ M → b+48 ≤ m →
    Level M (M/512) (2^b) (2^dep m b) (dep m b) (hair m b) (hair m (b+1))

end GateWidth.Thin

namespace GateWidth.Thin

set_option maxHeartbeats 1200000

/-- A positive dyadic width is cut off at one letter. Only its excess
over one needs to be charged to the register. -/
private lemma hair_memory (a j i b : ℕ) (h : i+a ≤ b) :
    2^a*(2^j)^3*(2^(i-3*j)-1) ≤ 2^b := by
  by_cases hi : i ≤ 3*j
  · rw [Nat.sub_eq_zero_of_le hi]
    simp
  calc
    _ ≤ 2^a*(2^j)^3*2^(i-3*j) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ 2^b := by
      rw [← pow_mul,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma hair_bounds (m b : ℕ) :
    hair m b ∣ 2^b ∧ hair m b ≤ 2^b ∧ 2^b ≤ 1024*(2^dep m b)^3*hair m b ∧
      1024*(2^dep m b)^3*(hair m b-1) ≤ 2^b := by
  unfold hair
  refine ⟨pow_dvd_pow _ (by omega),Nat.pow_le_pow_right (by decide) (by omega),?_,?_⟩
  · rw [show (1024:ℕ)=2^10 by decide,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · by_cases low : b < 10
    · rw [Nat.sub_eq_zero_of_le (show b ≤ 10 by omega)]
      simp
    rw [show (1024:ℕ)=2^10 by decide]
    exact hair_memory 10 _ (b-10) b (by omega)

/-- Going up one width increases the window by at most a factor of sixteen
before the cutoff. -/
private lemma parent_hair (m b : ℕ) :
    2*2^b ≤ 1024*(2^dep m b)^3*hair m (b+1) ∧
      64*(2^dep m b)^3*(hair m (b+1)-1) ≤ 2^b := by
  have rel : dep m (b+1) ≤ dep m b ∧ dep m b ≤ dep m (b+1)+1 := by
    unfold dep
    omega
  constructor
  · rw [← pow_succ']
    unfold hair
    rw [show (1024:ℕ)=2^10 by decide,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold hair
    by_cases low : b+1-10 ≤ 3*dep m (b+1)
    · rw [Nat.sub_eq_zero_of_le low]
      simp
    calc
      _ ≤ 64*(2^dep m b)^3*2^(b+1-10-3*dep m (b+1)) :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ 2^b := by
        rw [show (64:ℕ)=2^6 by decide,← pow_mul,← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma level_memory (k H h v : ℕ) (kp : 1 ≤ k) (hh : 1 ≤ H)
    (hc : 1024*k^3*(h-1) ≤ H) (vc : 64*k^3*(v-1) ≤ H) :
    2*(k+8)*((k+2)*(h-1)+(k+1)*(v-1))+1 ≤ 8*H := by
  have sq : k^2 ≤ k^3 := Nat.pow_le_pow_right kp (by decide)
  calc
    _ ≤ 2*(9*k)*((3*k)*(h-1)+(2*k)*(v-1))+1 := by gcongr <;> omega
    _ = 54*k^2*(h-1)+36*k^2*(v-1)+1 := by ring
    _ ≤ 1024*k^3*(h-1)+64*k^3*(v-1)+1 := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
        (Nat.mul_le_mul_right _ (by omega))) le_rfl
    _ ≤ 8*H := by omega

private lemma level_space (M m b : ℕ) (mp : 2^m ≤ M) (mb : b+48 ≤ m) :
    549755813888*((2^dep m b)^24*2^b) ≤ M/512 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 512)).mpr
  apply le_trans _ mp
  rw [show (549755813888:ℕ)=2^39 by decide,show (512:ℕ)=2^9 by decide,
    ← pow_mul,← pow_add,← pow_add,← pow_add]
  unfold dep
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma level_edge (k j H B : ℕ) (kp : 1 ≤ k) (kj : k=2^j) (hh : 1 ≤ H)
    (space : 549755813888*(k^24*H) ≤ B) :
    ((k^8+68)*H)*(2*(k^8+68)+1)+((k^8+12)*H)*2^(11*j+14)+1 ≤ B ∧
      256*(k^8+68)*H ≤ B ∧ 1 ≤ B := by
  have p8 : 1 ≤ k^8 := Nat.pow_pos kp
  have hp : 1 ≤ k^24*H := Nat.mul_pos (Nat.pow_pos kp) hh
  have small (i : ℕ) (hi : i ≤ 24) : k^i*H ≤ k^24*H :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right kp hi)
  have code : (2:ℕ)^(11*j+14) = 16384*k^11 := by
    rw [kj,show (16384:ℕ)=2^14 by decide,← pow_mul,← pow_add,
      show 11*j+14=14+j*11 by omega]
  refine ⟨?_,?_,by omega⟩
  · rw [code]
    calc
      _ ≤ ((69*k^8)*H)*(139*k^8)+((13*k^8)*H)*(16384*k^11)+1 := by
        gcongr <;> omega
      _ = 9591*(k^16*H)+212992*(k^19*H)+1 := by ring
      _ ≤ B := by
        have := small 16 (by decide)
        have := small 19 (by decide)
        omega
  · calc
      _ ≤ 256*(69*k^8)*H := by gcongr <;> omega
      _ = 17664*(k^8*H) := by ring
      _ ≤ B := by
        have := small 8 (by decide)
        omega

theorem all_levels : AllLevels := by
  intro M m b mp mb
  have kp : 1 ≤ 2^dep m b := Nat.two_pow_pos _
  have hh : 1 ≤ 2^b := Nat.two_pow_pos _
  have hp : 1 ≤ hair m b := Nat.two_pow_pos _
  have vp : 1 ≤ hair m (b+1) := Nat.two_pow_pos _
  obtain ⟨hd,hl,hq,hmem⟩ := hair_bounds m b
  obtain ⟨vd,vl,_,_⟩ := hair_bounds m (b+1)
  rw [pow_succ'] at vd vl
  obtain ⟨vq,vmem⟩ := parent_hair m b
  obtain ⟨edge,span,bp⟩ := level_edge _ (dep m b) _ _ kp rfl hh (level_space M m b mp mb)
  exact ⟨hh,kp,rfl,hp,vp,hd,vd,hl,vl,hq,vq,hmem,
    level_memory _ _ _ _ kp hh hmem vmem,edge,span,by omega,by omega⟩

end GateWidth.Thin

theorem op_3013_narrow_levels : GateWidth.Thin.AllLevels := by exact GateWidth.Thin.all_levels
