import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.OaThreeFiveTernaryHoleRows

/-!
# has_index_one_oa_three_five_four_dvd

Topic: combinatorics   Node: 06fc58323844

Provenance: formalization of a published result. Source: Divisible-by-four case of J. Combin. Theory Ser. A 117 (2010), 236–247, https://doi.org/10.1016/j.jcta.2009.06.002, also stated in arXiv:2612.40199 Theorem 1.1. Independent proof with finite tables computed in experiment 79484.

For each positive natural number n divisible by four, there is an index-one orthogonal array of strength three, degree five and order n.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
namespace OAadditive
open OAternary

-- A parameter and the five differences required to recover it.
def Good (n : ℕ) : Prop :=
  ∃ (G : Type) (g : AddCommGroup G) (u : Fintype G), letI := g; letI := u; ∃ B C : G → G,
    Fintype.card G = n ∧
    (∀ i j, B i = B j → i = j) ∧ (∀ i j, C i = C j → i = j) ∧
    (∀ i j, C i - i = C j - j → i = j) ∧
    (∀ i j, C i - B i = C j - B j → i = j) ∧
    (∀ i j, C i - i - B i = C j - j - B j → i = j)

theorem mul {n m : ℕ} (h : Good n) (k : Good m) : Good (n*m) := by
  obtain ⟨G,g,u,B,C,hG,b,c,x,y,z⟩ := h
  obtain ⟨H,h,v,D,E,hH,d,e,r,s,t⟩ := k
  let := g
  let := h
  let := u
  let := v
  refine ⟨G × H, inferInstance, inferInstance,
    fun a => (B a.1,D a.2), fun a => (C a.1,E a.2), by simp [hG,hH], ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ he => Prod.ext (b _ _ (congrArg Prod.fst he)) (d _ _ (congrArg Prod.snd he))
  · exact fun _ _ he => Prod.ext (c _ _ (congrArg Prod.fst he)) (e _ _ (congrArg Prod.snd he))
  · exact fun _ _ he => Prod.ext (x _ _ (congrArg Prod.fst he)) (r _ _ (congrArg Prod.snd he))
  · exact fun _ _ he => Prod.ext (y _ _ (congrArg Prod.fst he)) (s _ _ (congrArg Prod.snd he))
  · exact fun _ _ he => Prod.ext (z _ _ (congrArg Prod.fst he)) (t _ _ (congrArg Prod.snd he))

theorem array {n : ℕ} (hn : 2 ≤ n) (h : Good n) : has_index_one_oa 3 5 n := by
  obtain ⟨G,g,u,B,C,hG,b,c,x,y,z⟩ := h
  let := g
  let := u
  let R (d : G × G × G) : Fin 5 → G :=
    ![d.1, d.1 + d.2.2, d.2.1, d.2.1 + B d.2.2, d.1 + d.2.1 + C d.2.2]
  refine to_array R ?_ hn hG (by simp [hG]; ring)
  intro i j k hij hik hjk d e hi hj hk
  have choices : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      let p := fun l => l=i ∨ l=j ∨ l=k
      let X := p 0 ∨ p 1
      let Y := p 2 ∨ p 3
      ((p 0 ∧ p 1) ∨ (p 2 ∧ p 3) ∨ (X ∧ Y ∧ p 4)) ∧
        ((X ∧ Y) ∨ (X ∧ p 4) ∨ (Y ∧ p 4)) := by decide +kernel
  let p (l : Fin 5) := l=i ∨ l=j ∨ l=k
  have agree (l) (hl : p l) : R d l = R e l := by
    rcases hl with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  have a0 : p 0 → d.1 = e.1 := agree 0
  have a1 : p 1 → d.1+d.2.2 = e.1+e.2.2 := agree 1
  have a2 : p 2 → d.2.1 = e.2.1 := agree 2
  have a3 : p 3 → d.2.1+B d.2.2 = e.2.1+B e.2.2 := agree 3
  have a4 : p 4 → d.1+d.2.1+C d.2.2 = e.1+e.2.1+C e.2.2 := agree 4
  have sub (a b c s t : G) : a+b+c-(a+s)-(b+t) = c-s-t := by abel
  obtain ⟨I,J⟩ := choices i j k hij hik hjk
  have par : d.2.2 = e.2.2 := by
    rcases I with ⟨l,r⟩|⟨l,r⟩|⟨l,r,m⟩
    · have H := a1 r
      rw [a0 l] at H
      exact add_left_cancel H
    · apply b
      have H := a3 r
      rw [a2 l] at H
      exact add_left_cancel H
    · have key (s t v w : G) (U : d.1+s = e.1+v) (V : d.2.1+t = e.2.1+w) :
          C d.2.2 - s - t = C e.2.2 - v - w := by
        rw [← sub d.1 d.2.1 (C d.2.2) s t, ← sub e.1 e.2.1 (C e.2.2) v w, U, V, a4 m]
      rcases l with l|l <;> rcases r with r|r
      · apply c
        simpa using key 0 0 0 0 (by rw [a0 l]) (by rw [a2 r])
      · apply y
        simpa using key 0 _ 0 _ (by rw [a0 l]) (a3 r)
      · apply x
        simpa using key _ 0 _ 0 (a1 l) (by rw [a2 r])
      · exact z _ _ (key _ _ _ _ (a1 l) (a3 r))
  have X : p 0 ∨ p 1 → d.1 = e.1 := by
    rintro (h|h)
    · exact a0 h
    · have H := a1 h
      rw [par] at H
      exact add_right_cancel H
  have Y : p 2 ∨ p 3 → d.2.1 = e.2.1 := by
    rintro (h|h)
    · exact a2 h
    · have H := a3 h
      rw [par] at H
      exact add_right_cancel H
  have Z (h : p 4) : d.1 + d.2.1 = e.1 + e.2.1 := by
    have H := a4 h
    rw [par] at H
    exact add_right_cancel H
  rcases J with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact Prod.ext (X l) (Prod.ext (Y r) par)
  · have h := Z r
    rw [X l] at h
    exact Prod.ext (X l) (Prod.ext (add_left_cancel h) par)
  · have h := Z r
    rw [Y l] at h
    exact Prod.ext (add_right_cancel h) (Prod.ext (Y l) par)

theorem scalar (R : Type) [CommRing R] [Fintype R] (a : R)
    (u : IsUnit a) (v : IsUnit (a-1)) (w : IsUnit (a-2)) : Good (Fintype.card R) := by
  refine ⟨R,inferInstance,inferInstance,id,fun i => a * i,rfl,?_,?_,?_,?_,?_⟩
  · exact fun _ _ h => h
  · exact fun _ _ h => u.mul_right_inj.mp h
  · intro i j h
    apply v.mul_right_inj.mp
    simpa [sub_mul] using h
  · intro i j h
    apply v.mul_right_inj.mp
    simpa [sub_mul] using h
  · intro i j h
    apply w.mul_right_inj.mp
    simpa [sub_mul,two_mul,sub_add_eq_sub_sub] using h

theorem primePower (p r : ℕ) (hp : Nat.Prime p) (hr : 4 ≤ p^r) : Good (p^r) := by
  classical
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let E := GaloisField p r
  let : Fintype E := Fintype.ofFinite E
  have hE : Fintype.card E = p^r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r (by rintro rfl; simp at hr)
  let s : Finset E := {0,1,2}
  have hlt : s.card < (Finset.univ : Finset E).card := by
    have one := Finset.card_insert_le (1 : E) {2}
    have zero := Finset.card_insert_le (0 : E) {1,2}
    rw [Finset.card_singleton] at one
    rw [Finset.card_univ,hE]
    unfold s
    omega
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [s,Finset.mem_insert,Finset.mem_singleton,not_or] at hx
  rw [← hE]
  exact scalar E x (isUnit_iff_ne_zero.mpr hx.1) (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx.2.1))
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx.2.2))

theorem rest (m : ℕ) (h₂ : ¬ 2 ∣ m) (h₃ : ¬ 3 ∣ m) : Good m := by
  let : NeZero m := ⟨by rintro rfl; exact h₂ (dvd_zero _)⟩
  have u : IsUnit (3 : ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 3 m).mpr
      (Nat.prime_three.coprime_iff_not_dvd.mpr h₃)
  have v : IsUnit (2 : ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 2 m).mpr
      (Nat.prime_two.coprime_iff_not_dvd.mpr h₂)
  simpa using scalar (ZMod m) 3 u (by rw [show (3 : ZMod m) - 1 = 2 by ring]; exact v)
    (by rw [show (3 : ZMod m) - 2 = 1 by ring]; exact isUnit_one)


abbrev Block12 := ZMod 3 × ZMod 2 × ZMod 2
def num12 (x : Block12) : ℕ := x.1.val * 4 + x.2.1.val * 2 + x.2.2.val * 1
def B12 (x : Block12) : Block12 :=
  match num12 x with
  | 0 => (0,0,0)
  | 1 => (2,1,1)
  | 2 => (0,1,0)
  | 3 => (0,1,1)
  | 4 => (1,1,0)
  | 5 => (2,0,1)
  | 6 => (2,1,0)
  | 7 => (0,0,1)
  | 8 => (1,0,0)
  | 9 => (1,0,1)
  | 10 => (2,0,0)
  | 11 => (1,1,1)
  | _ => 0
def C12 (x : Block12) : Block12 :=
  match num12 x with
  | 0 => (0,0,0)
  | 1 => (2,0,0)
  | 2 => (2,1,0)
  | 3 => (1,0,0)
  | 4 => (0,1,1)
  | 5 => (1,1,0)
  | 6 => (2,1,1)
  | 7 => (1,0,1)
  | 8 => (2,0,1)
  | 9 => (1,1,1)
  | 10 => (0,1,0)
  | 11 => (0,0,1)
  | _ => 0
theorem base12 : Good 12 := by
  refine ⟨Block12, inferInstance, inferInstance, B12, C12,
    by simp [Block12, Fintype.card_prod], ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

abbrev Block24 := ZMod 3 × ZMod 2 × ZMod 2 × ZMod 2
def num24 (x : Block24) : ℕ := x.1.val * 8 + x.2.1.val * 4 + x.2.2.1.val * 2 + x.2.2.2.val * 1
def B24 (x : Block24) : Block24 :=
  match num24 x with
  | 0 => (0,0,0,0)
  | 1 => (1,1,1,1)
  | 2 => (0,1,0,0)
  | 3 => (2,0,0,1)
  | 4 => (1,0,0,0)
  | 5 => (0,0,1,0)
  | 6 => (2,0,1,1)
  | 7 => (2,1,1,0)
  | 8 => (0,0,0,1)
  | 9 => (1,0,1,0)
  | 10 => (1,0,1,1)
  | 11 => (0,1,0,1)
  | 12 => (2,0,0,0)
  | 13 => (2,1,0,0)
  | 14 => (1,1,0,1)
  | 15 => (1,0,0,1)
  | 16 => (2,1,1,1)
  | 17 => (0,0,1,1)
  | 18 => (2,1,0,1)
  | 19 => (1,1,1,0)
  | 20 => (1,1,0,0)
  | 21 => (2,0,1,0)
  | 22 => (0,1,1,0)
  | 23 => (0,1,1,1)
  | _ => 0
def C24 (x : Block24) : Block24 :=
  match num24 x with
  | 0 => (0,0,0,0)
  | 1 => (2,0,1,1)
  | 2 => (0,1,1,1)
  | 3 => (2,1,1,1)
  | 4 => (2,1,0,1)
  | 5 => (0,0,1,1)
  | 6 => (1,1,0,1)
  | 7 => (1,0,1,0)
  | 8 => (2,1,1,0)
  | 9 => (1,1,1,0)
  | 10 => (2,0,1,0)
  | 11 => (2,1,0,0)
  | 12 => (0,0,1,0)
  | 13 => (1,0,0,1)
  | 14 => (0,1,0,1)
  | 15 => (1,1,0,0)
  | 16 => (0,0,0,1)
  | 17 => (2,0,0,0)
  | 18 => (0,1,1,0)
  | 19 => (2,0,0,1)
  | 20 => (1,0,1,1)
  | 21 => (1,0,0,0)
  | 22 => (0,1,0,0)
  | 23 => (1,1,1,1)
  | _ => 0
theorem base24 : Good 24 := by
  refine ⟨Block24, inferInstance, inferInstance, B24, C24,
    by simp [Block24, Fintype.card_prod], ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

end OAadditive

namespace OAadditive
theorem two (a : ℕ) (ha : 2 ≤ a) : Good (2^a) :=
  primePower 2 a Nat.prime_two (le_trans (by decide : 4 ≤ 2^2) (Nat.pow_le_pow_right (by decide) ha))

theorem paired (a b : ℕ) (ha : 2 ≤ a) : Good (2^a * 3^b) := by
  by_cases hb : b = 0
  · simpa [hb] using two a ha
  by_cases hb' : b = 1
  · subst b
    rcases (show a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with rfl|rfl|h
    · exact base12
    · exact base24
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ha
    subst a
    rw [pow_add,show 2^2 * 2^r * 3^1 = 12 * 2^r by ring]
    exact mul base12 (two _ (by omega))
  exact mul (two _ ha) (primePower 3 b Nat.prime_three
    (le_trans (by decide : 4 ≤ 3^2) (Nat.pow_le_pow_right (by decide) (by omega))))

end OAadditive

theorem has_index_one_oa_three_five_four_dvd {n : ℕ} (hn : 0 < n) (hd : 4 ∣ n) :
    has_index_one_oa 3 5 n := by
  apply OAadditive.array (by omega)
  obtain ⟨a,k,hk,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  have ha : 2 ≤ a := by
    by_contra! e
    interval_cases a <;> norm_num at h <;> omega
  have hk' : k ≠ 0 := fun e => hk (e ▸ dvd_zero _)
  obtain ⟨b,m,hm,h₃⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk' 3 (by decide)
  have h₂ : ¬ 2 ∣ m := fun e => hk (h₃.symm ▸ dvd_mul_of_dvd_right e (3^b))
  rw [h,h₃,← mul_assoc]
  exact OAadditive.mul (OAadditive.paired a b ha) (OAadditive.rest m h₂ hm)
