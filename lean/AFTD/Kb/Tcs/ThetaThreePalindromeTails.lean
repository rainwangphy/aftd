import AFTD.Prelude
import AFTD.Kb.Tcs.ThetaCommutingSquarePrefixes
import AFTD.Kb.Tcs.IsAntimorphicInvolution

/-!
# theta_three_palindrome_tails

Topic: combinatorics   Node: 0338370a4e7e

Provenance: helper lemma. OP-4089, arXiv:2612.29551 Sections 4 and 7. New overlap argument for square prefixes of the image word, using the two conjugate forms in Section 4. The source asks whether five is sharp. IN-2588, experiment 74184.

Suppose a word begins with three squares of strictly increasing root lengths a, b, c and each complementary suffix is a theta-palindrome. If the shortest of the three suffixes has length at least twice b minus twice a, the word is a theta-palindrome.
-/

set_option maxHeartbeats 2100000
open ThetaCuts

theorem theta_three_palindrome_tails {α : Type*} (θ : List α → List α)
    (inv : is_antimorphic_involution θ)
    {w a b c p q r : List α} (ha : w=(a++a)++p) (hb : w=(b++b)++q)
    (hc : w=(c++c)++r) (pa : θ p=p) (pb : θ q=q) (pc : θ r=r)
    (ab : a.length < b.length) (bc : b.length < c.length)
    (wide : 2*b.length ≤ r.length+2*a.length) : θ w=w := by
  obtain ⟨u,pu,bu,nu,lu⟩ := splitroots ha hb ab
  obtain ⟨v,qv,cv,nv,lv⟩ := splitroots hb hc bc
  have pe : u++q=q++θ u := by
    have h := pa
    rw [pu,inv.1,pb] at h
    exact h.symm
  have qe : v++r=r++θ v := by
    have h := pb
    rw [qv,inv.1,pc] at h
    exact h.symm
  have eq : q=r++θ v := qv.trans qe
  have s : u++q=r++(θ v++θ u) := by rw [pe,eq,List.append_assoc]
  obtain ⟨d,rd,_⟩ := peel s (by omega)
  have comm : u++v=v++u := by
    rw [qv,rd] at pe
    have h := congrArg List.length pe
    simp only [List.length_append] at h
    have eq' : (u++v)++(u++d) = (v++u)++(d++θ u) := by
      simpa only [List.append_assoc] using pe
    exact (List.append_inj eq' (by simp;omega)).1
  rcases parity u v comm with su|sv|suv
  · rw [hb]
    exact square_gap θ inv nu bu pb (pu ▸ pa) su
  · rw [hc]
    exact square_gap θ inv nv cv pc (qv ▸ pb) sv
  rw [hc]
  have uv : c++c=(a++a)++(u++v) := by rw [cv,bu,List.append_assoc]
  have pr : p=(u++v)++r := by rw [pu,qv,List.append_assoc]
  exact square_gap θ inv (by rw [List.length_append]; omega) uv pc (pr ▸ pa) suv
