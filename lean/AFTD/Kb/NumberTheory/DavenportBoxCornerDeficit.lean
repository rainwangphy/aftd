import AFTD.Prelude
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# davenport_box_corner_deficit

Topic: elementary_number_theory   Node: 42ee864ab470

Provenance: helper lemma. step towards davenport_box_minimal_zero_sum_card_le_of_support_three

For m at least two and integers s, t with 1 <= s, t <= 2m, if the three numbers m(s+t)-st, mt, ms have gcd 1, then 4m squared minus the corner area 2m(s+t)-st is at least the smallest prime not dividing m.
-/

/-- Primitive corner configuration: gcd(m(s+t)-st, mt, ms) = 1 forces the deficit (2m-s)(2m-t) to be at least q(m). -/
theorem davenport_box_corner_deficit (m s t : ℕ) (hm : 2 ≤ m) (hs : 1 ≤ s) (hs2 : s ≤ 2*m)
    (ht : 1 ≤ t) (ht2 : t ≤ 2*m)
    (hgcd : ((m*(s + t) - s*t).gcd (m*t)).gcd (m*s) = 1) :
    4*m^2 - (2*m*(s + t) - s*t) ≥ nat_least_prime_not_dvd m := by
  let u := 2*m-s
  let v := 2*m-t
  let A := m*(s+t)-s*t
  let H := 2*m*(s+t)-s*t
  have hu : s+u=2*m := by dsimp [u]; omega
  have hv : t+v=2*m := by dsimp [v]; omega
  have hsu : s*v+s*t=2*m*s := by
    calc
      _ = s*(v+t) := by ring
      _ = s*(2*m) := by rw [show v+t=2*m by omega]
      _ = _ := by ring
  have htv : t*u+t*s=2*m*t := by
    calc
      _ = t*(u+s) := by ring
      _ = t*(2*m) := by rw [show u+s=2*m by omega]
      _ = _ := by ring
  have hst : s*t ≤ m*(s+t) := by nlinarith [Nat.zero_le (s*v), Nat.zero_le (t*u)]
  have hst2 : s*t ≤ 2*m*(s+t) := by nlinarith
  have hA : A+s*t=m*(s+t) := by dsimp [A]; exact Nat.sub_add_cancel hst
  have hH : H+s*t=2*m*(s+t) := by dsimp [H]; exact Nat.sub_add_cancel hst2
  have hrect : (s+u)*(t+v)=(2*m)*(2*m) := by rw [hu,hv]
  have harea : u*v+H=4*m^2 := by nlinarith [hrect]
  have hdelta : 4*m^2 - H=u*v := by omega
  change nat_least_prime_not_dvd m ≤ 4*m^2-H
  rw [hdelta]
  by_contra! hsmall
  have hbad (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) (hpv : p ∣ u*v) : False := by
    have h2m : p ∣ 2*m := dvd_mul_of_dvd_right hpm 2
    have hsum : p ∣ u*v + 2*m*(s+t) :=
      dvd_add hpv (dvd_mul_of_dvd_left h2m (s+t))
    have h4 : p ∣ 4*m^2 := by
      have hh : p ∣ 4*m*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpm 4) m
      simpa [pow_two,mul_assoc] using hh
    have heq : u*v + 2*m*(s+t) = 4*m^2+s*t := by nlinarith [hrect]
    rw [heq] at hsum
    have hst' : p ∣ s*t := by
      have hh := Nat.dvd_sub hsum h4
      simpa using hh
    have hma : p ∣ m*(s+t) := dvd_mul_of_dvd_left hpm (s+t)
    have hpa : p ∣ A := by
      dsimp [A]
      exact Nat.dvd_sub hma hst'
    have hpt : p ∣ m*t := dvd_mul_of_dvd_left hpm t
    have hps : p ∣ m*s := dvd_mul_of_dvd_left hpm s
    have hd : p ∣ (A.gcd (m*t)).gcd (m*s) := Nat.dvd_gcd (Nat.dvd_gcd hpa hpt) hps
    have hg : (A.gcd (m*t)).gcd (m*s)=1 := hgcd
    rw [hg] at hd
    have hh := Nat.le_of_dvd (by omega : 0<1) hd
    have hh2 := hp.two_le
    omega
  rcases Nat.eq_zero_or_pos (u*v) with hz | hz
  · obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    exact hbad p hp hpm (hz ▸ dvd_zero p)
  · by_cases hone : u*v=1
    · have hud : u ∣ 1 := ⟨v,hone.symm⟩
      have hvd : v ∣ 1 := ⟨u,by nlinarith [hone]⟩
      have hu1 : u=1 := Nat.dvd_one.mp hud
      have hv1 : v=1 := Nat.dvd_one.mp hvd
      have hts : t=s := by omega
      have he : s*(s+1)=2*m*s := by
        calc
          _ = s*(2*m) := by rw [show s+1=2*m by omega]
          _ = _ := by ring
      have hAs : A=s := by
        rw [hts] at hA
        have hm1 : m*(s+s)=2*m*s := by ring
        rw [hm1] at hA
        have hs2 : s*(s+1)=s*s+s := by ring
        rw [hs2] at he
        omega
      have hpa : s ∣ A := by rw [hAs]
      have hpt : s ∣ m*t := by rw [hts]; exact dvd_mul_of_dvd_right (dvd_refl s) m
      have hps : s ∣ m*s := dvd_mul_of_dvd_right (dvd_refl s) m
      have hd : s ∣ (A.gcd (m*t)).gcd (m*s) := Nat.dvd_gcd (Nat.dvd_gcd hpa hpt) hps
      have hg : (A.gcd (m*t)).gcd (m*s)=1 := hgcd
      rw [hg] at hd
      have hle := Nat.le_of_dvd (by omega : 0<1) hd
      omega
    · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hone
      have hple : p ≤ u*v := Nat.le_of_dvd hz hpd
      have hlt : p < nat_least_prime_not_dvd m := by omega
      have hpm : p ∣ m := by
        by_contra h
        have hh := Nat.sInf_le (show p ∈ {q : ℕ | q.Prime ∧ ¬q ∣ m} from ⟨hp,h⟩)
        change nat_least_prime_not_dvd m ≤ p at hh
        omega
      exact hbad p hp hpm hpd
