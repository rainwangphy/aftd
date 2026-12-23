import AFTD.Prelude
import AFTD.Kb.Tcs.ThetaThreePalindromeTails
import AFTD.Kb.Tcs.ThetaCommutingSquarePrefixes
import AFTD.Kb.Tcs.IsAntimorphicInvolution

/-!
# theta_four_square_prefixes

Topic: combinatorics   Node: 1462a5dc85d6

Provenance: helper lemma. OP-4089, arXiv:2612.29551 Sections 4 and 7. New overlap argument for square prefixes of the image word, using the two conjugate forms in Section 4. The source asks whether five is sharp. IN-2588, experiment 74184.

For any antimorphic involution on words, four square prefixes of strictly increasing root lengths with palindromic complementary suffixes force the entire word to be a palindrome under the involution.
-/

set_option maxHeartbeats 2400000
namespace ThetaCuts
variable {α : Type*} {w : List α}
def Agree (w : List α) (x n : ℕ) : Prop := ∀ i : ℕ, i<n → w[i]? = w[i+x]?

lemma first {x y : List α} (h : w=x++y) (i) (hi : i < x.length) :
    w[i]? = x[i]? := by rw [h,List.getElem?_append_left hi]

lemma block {x y : List α} (h : w=(x++x)++y) : Agree w x.length x.length := by
  intro i hi
  rw [h,List.append_assoc,List.getElem?_append_left hi,
    List.getElem?_append_right (by omega : x.length ≤ i+x.length),Nat.add_sub_cancel,
    List.getElem?_append_left hi]

lemma diff {b c : ℕ} (h : b<c) (B : Agree w b b) (C : Agree w c c) :
    Agree w (c-b) (b-(c-b)) := by
  intro i hi
  have u := B (i+(c-b)) (by omega)
  rw [show i+(c-b)+b=i+c by omega] at u
  exact (C i (by omega)).trans u.symm

lemma propagate {e f n : ℕ} (pos : 0 < e) (base : Agree w f e)
    (step : Agree w e (n+f-e)) : Agree w f n := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i < e
    · exact base i h
    have x := step (i-e) (by omega)
    have y := step (i-e+f) (by omega)
    rw [show i-e+e=i by omega] at x
    rw [show i-e+f+e=i+f by omega] at y
    exact x.symm.trans ((ih (i-e) (by omega) (by omega)).trans y)

lemma comm {x y p q : List α} (h : w=(x++x)++p) (g : w=(y++y)++q)
    (le : x.length ≤ y.length) (full : Agree w x.length y.length) :
    x++y=y++x := by
  rw [List.append_assoc] at h g
  apply List.ext_getElem?
  intro i
  by_cases hi : i < x.length + y.length
  · have eq (a b u v : List α) (ha : w=a++u) (hb : w=b++v)
        (per : Agree w a.length b.length) (lt : i < a.length + b.length) :
        (a++b)[i]? = w[i]? := by
      by_cases lo : i < a.length
      · rw [List.getElem?_append_left lo,first ha _ lo]
      rw [List.getElem?_append_right (by omega : a.length ≤ i),←first hb _ (by omega : i-a.length<b.length)]
      simpa only [Nat.sub_add_cancel (by omega : a.length ≤ i)] using per (i-a.length) (by omega)
    have small : Agree w y.length x.length := fun j hj =>
      block (show w=(y++y)++q by rw [List.append_assoc,g]) j (by omega)
    exact (eq _ _ _ _ h g full hi).trans (eq _ _ _ _ g h small (by omega)).symm
  rw [List.getElem?_eq_none (by simp;omega : (x++y).length ≤ i),
    List.getElem?_eq_none (by simp;omega : (y++x).length ≤ i)]

lemma overlap {b c d : ℕ} (B : Agree w b b) (C : Agree w c c) (D : Agree w d d)
    (bc : b<c) (cd : c<d) (limit : d ≤ 2*b) : Agree w b c := by
  have adj : Agree w (c-b) (d-c) := fun i hi => diff bc B C i (by omega)
  have extd : Agree w (c-b) b :=
    propagate (by omega) adj (by
      rw [show b+(c-b)-(d-c) = c-(d-c) by omega]
      exact diff cd C D)
  intro i hi
  by_cases lo : i<b
  · exact B i lo
  have h := extd (i+b-c) (by omega)
  rw [show i+b-c+(c-b) = i by omega] at h
  have g := C (i+b-c) (by omega)
  rw [show i+b-c+c=i+b by omega] at g
  exact h.symm.trans g

lemma longShift {d h : ℕ} (D : Agree w d d) (_hd : h<d) (early : Agree w h d) :
    Agree w h (2*d-h) := by
  intro i hi
  by_cases low : i<d
  · exact early i low
  have e := D (i-d) (by omega)
  have f := D (i-d+h) (by omega)
  rw [show i-d+d=i by omega] at e
  rw [show i-d+h+d=i+h by omega] at f
  exact e.symm.trans ((early (i-d) (by omega)).trans f)

lemma smallShift {c d h : ℕ} (C : Agree w c c) (D : Agree w d d)
    (cd : c<d) (lo : d ≤ 2*c) (pos : 0<h) (hd : h<d) (period : Agree w h d) :
    Agree w c d := by
  have transfer (s) (hs : 0<s) (sc : s≤c) (short : Agree w s d) : Agree w c d := by
    apply propagate hs (fun i hi => C i (by omega))
    intro i hi
    exact longShift D (show s<d by omega) short i (by omega)
  by_cases hsmall : h≤c
  · exact transfer h pos hsmall period
  apply transfer (d-h) (by omega) (by omega)
  intro i hi
  have e := longShift D hd period (i+(d-h)) (by omega)
  rw [show i+(d-h)+h=i+d by omega] at e
  exact (D i hi).trans e.symm

lemma fromTail {a h d : ℕ} (D : Agree w d d) (sep : a+h≤d)
    (part : ∀ i : ℕ, a ≤ i → i+h < w.length → w[i]? = w[i+h]?)
    (size : 2*d ≤ w.length) : Agree w h d := by
  intro i hi
  by_cases first : i < a
  · have e := part (i+d) (by omega) (by omega)
    rw [show i+d+h=i+h+d by omega] at e
    exact (D i hi).trans (e.trans (D (i+h) (by omega)).symm)
  exact part i (by omega) (by omega)

lemma tailShift {s p q z t : List α} (e : w=s++p) (f : p=z++q) (g : p=q++t) :
    ∀ i : ℕ, s.length ≤ i → i+z.length < w.length → w[i]? = w[i+z.length]? := by
  intro i hi sum
  have len := congrArg List.length (e.trans (congrArg (fun v => s++v) f))
  simp only [List.length_append] at len
  rw [e,List.getElem?_append_right hi,List.getElem?_append_right (by omega : s.length ≤ i+z.length)]
  have u := first g (i-s.length) (by omega)
  rw [u,f,List.getElem?_append_right (by omega : z.length ≤ i+z.length-s.length),
      show i+z.length-s.length-z.length = i-s.length by omega]
end ThetaCuts

open ThetaCuts

theorem theta_four_square_prefixes {α : Type*} (θ : List α → List α)
    (inv : is_antimorphic_involution θ)
    {w a b c d p q r s : List α} (ha : w=(a++a)++p) (hb : w=(b++b)++q)
    (hc : w=(c++c)++r) (hd : w=(d++d)++s)
    (pa : θ p=p) (pb : θ q=q) (pc : θ r=r) (pd : θ s=s)
    (ab : a.length < b.length) (bc : b.length < c.length) (cd : c.length < d.length) :
    θ w=w := by
  by_cases near : d.length ≤ 2*b.length
  · exact theta_commuting_square_prefixes θ inv hb hc pb pc bc
      (comm hb hc bc.le (overlap (block hb) (block hc) (block hd) bc cd near))
  by_cases wide : 2*b.length ≤ r.length+2*a.length
  · exact theta_three_palindrome_tails θ inv ha hb hc pa pb pc ab bc wide
  obtain ⟨z,f,_,zh,len⟩ := splitroots ha hb ab
  have flip : p=q++θ z := by rw [←pa,f,inv.1,pb]
  have part := tailShift ha f flip
  have sc := congrArg List.length hc
  have sd := congrArg List.length hd
  simp only [List.length_append] at sc sd
  have per : Agree w z.length d.length :=
    fromTail (block hd) (by rw [List.length_append];omega) part (by omega)
  exact theta_commuting_square_prefixes θ inv hc hd pc pd cd
    (comm hc hd cd.le (smallShift (block hc) (block hd) cd (by omega) zh (by omega) per))
