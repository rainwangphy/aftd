import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_gap_rotation

Topic: combinatorics   Node: 487c286e87d5

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/rotation-3959.md

For a set S of t≥5 marked labels there is a permutation f of gaps 0 through t, acting on a word by reversing each gap list and sending it to gap f(i). Any common subsequence with the original of length at least t consists only of marks, whatever the mark filling. Each preimage of gap zero or t is at most t−2. There are indices r,j,k with r+4≤t, f(r)=t, j+2≤k≤t, |r−f(j)|≥2 and |j−f(k)|≥2.
-/

set_option maxHeartbeats 1000000
namespace UGapSpin
open UBound UPacket Finset
variable {n : ℕ} {S L : Pool n} {a b : Word n}

def tau (i : ℕ) := if i = 1 then 2 else if i = 2 then 1 else i

lemma range_tau {i u : ℕ} (h : 3 ≤ u) (hi : i < u) : tau i < u := by
  unfold tau
  split_ifs <;> omega

lemma inv_tau (i : ℕ) : tau (tau i) = i := by
  unfold tau
  split_ifs <;> omega

def spin (u v i : ℕ) := if i < u then v + tau i else tau (i-u)

lemma spin_bound {u v i : ℕ} (hu : 3 ≤ u) (hv : 3 ≤ v) (hi : i < u+v) :
    spin u v i < u+v := by
  unfold spin
  split
  · have := range_tau hu (i:=i) (by omega)
    omega
  have := range_tau hv (i:=i-u) (by omega)
  omega

lemma invert {u v i : ℕ} (hv : 3 ≤ v) (hi : i < u+v) :
    spin v u (spin u v i) = i := by
  by_cases h : i < u
  · simp only [spin,if_pos h,if_neg (show ¬v+tau i < v by omega),Nat.add_sub_cancel_left,inv_tau]
  have lt := range_tau hv (i:=i-u) (by omega)
  simp only [spin,if_neg h,if_pos lt,inv_tau]
  omega

lemma miss_eq (s : Same a b L) {x : Fin n} (hx : x ∈ L) :
    rk a S x + rk b (S \ L) x = rk b S x + rk a (S \ L) x := by
  have part (p : Word n) : rk p (S \ L) x + rk p (S ∩ L) x = rk p S x := by
    unfold rk
    rw [← card_union_of_disjoint,← filter_union,sdiff_union_inter]
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      (Disjoint.mono_right inter_subset_right disjoint_sdiff.symm)
  have co : rk a (S ∩ L) x = rk b (S ∩ L) x := by
    unfold rk
    apply congrArg Finset.card
    apply filter_congr
    exact fun y hy => s y (mem_inter.mp hy).2 x hx
  have h := part a
  rw [co] at h
  have := part b
  omega

lemma no_block {u v : ℕ} (hu : 3 ≤ u) (hv : 3 ≤ v) (uv : u ≤ v+1)
    (ne : (L \ S).Nonempty) (sz : S.card ≤ L.card) (s : Same a b L)
    (inj : Set.InjOn (rk a S) ↑(L \ S))
    (block : ∀ x ∈ L \ S, rk a S x < u ∧ rk b S x = v + tau (rk a S x)) : False := by
  let R := (L \ S).image (rk a S)
  have card : R.card = (L \ S).card := card_image_of_injOn inj
  have sub : R ⊆ range u := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (block x hx).1
  have inv : ¬(1 ∈ R ∧ 2 ∈ R) := by
    rintro ⟨one,two⟩
    obtain ⟨x,hx,ix⟩ := mem_image.mp one
    obtain ⟨y,hy,iy⟩ := mem_image.mp two
    have xy := pos_of_rk (show rk a S x < rk a S y by omega)
    have rel := s x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
    have h := rk_mono (S:=S) (rel.mp xy).le
    rw [(block x hx).2,(block y hy).2,ix,iy] at h
    simp [tau] at h
  have lim : R.card < u := by
    by_contra! bad
    have eq := eq_of_subset_of_card_le sub (by rwa [card_range])
    rw [eq] at inv
    apply inv
    simp only [mem_range]
    omega
  have charges (x) (hx : x ∈ L \ S) : v + tau (rk a S x) ≤ rk a S x + R.card := by
    have h := match_rank (S:=S) s.symm (mem_sdiff.mp hx).1
    rw [(block x hx).2] at h
    have := card_sdiff_add_card_inter L S
    omega
  have one : 1 ∉ R := by
    intro hr
    obtain ⟨x,hx,ix⟩ := mem_image.mp hr
    have m := charges x hx
    rw [ix,show tau 1 = 2 by rfl] at m
    omega
  have other : ∃ i ∈ R, i ≠ 2 := by
    by_contra! bad
    have low : R.card ≤ 1 := card_le_one.mpr fun x hx y hy => (bad x hx).trans (bad y hy).symm
    obtain ⟨x,hx⟩ := ne
    have m := charges x hx
    rw [bad _ (mem_image_of_mem (rk a S) hx),show tau 2 = 1 by rfl] at m
    omega
  obtain ⟨i,hi,hn⟩ := other
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  have m := charges z hz
  rw [tau,if_neg (show rk a S z ≠ 1 from fun e => one (e ▸ hi)),if_neg hn] at m
  have fill : R = (range u).erase 1 := by
    apply eq_of_subset_of_card_le
    · intro j hj
      exact mem_erase.mpr ⟨fun e => one (e ▸ hj),sub hj⟩
    rw [card_erase_of_mem (mem_range.mpr (by omega)),card_range]
    omega
  have at_r (j : ℕ) (hj : j < 4) (h1 : j ≠ 1) : ∃ x ∈ L \ S, rk a S x = j := by
    have h : j ∈ R := by
      rw [fill]
      exact mem_erase.mpr ⟨h1,mem_range.mpr (by omega)⟩
    exact mem_image.mp h
  obtain ⟨p,hp,ep⟩ := at_r 0 (by decide) (by decide)
  obtain ⟨q,hq,eq⟩ := at_r 2 (by decide) (by decide)
  obtain ⟨r,hr,er⟩ := at_r 3 (by decide) (by decide)
  have mp := miss_eq (S:=S) s (mem_sdiff.mp hp).1
  have mq := miss_eq (S:=S) s (mem_sdiff.mp hq).1
  have mr := miss_eq (S:=S) s (mem_sdiff.mp hr).1
  rw [(block p hp).2,ep,show tau 0 = 0 by rfl] at mp
  rw [(block q hq).2,eq,show tau 2 = 1 by rfl] at mq
  rw [(block r hr).2,er,show tau 3 = 3 by rfl] at mr
  have lo := rk_mono (S:=S \ L) ((s p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1).mp
    (pos_of_rk (show rk a S p < rk a S q by omega))).le
  have up := rk_mono (S:=S \ L) (pos_of_rk (show rk a S q < rk a S r by omega)).le
  have bd := rk_bound b (S \ L) r
  have hl := card_sdiff_add_card_inter L S
  have hs := card_sdiff_add_card_inter S L
  rw [inter_comm] at hs
  omega

lemma only_marks {u v : ℕ} (hu : 3 ≤ u) (hv : 3 ≤ v) (uv : u ≤ v+1) (vu : v ≤ u+1)
    (total : S.card+1 = u+v) (sz : S.card ≤ L.card) (s : Same a b L)
    (send : Sends S (spin u v) a b) : L ⊆ S := by
  have inv (x) (hx : x ∈ L \ S) : rk a S x = spin v u (rk b S x) := by
    rw [send.1 _ (mem_sdiff.mp hx).2,invert hv (by have := rk_bound a S x; omega)]
  have inj : Set.InjOn (rk a S) ↑(L \ S) := by
    have step (x) (hx : x ∈ L \ S) (y) (hy : y ∈ L \ S) (eq : rk a S x = rk a S y)
        (xy : pos a x < pos a y) : False :=
      (send.2 x (mem_sdiff.mp hx).2 y (mem_sdiff.mp hy).2 eq xy).asymm
        ((s x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1).mp xy)
    intro x hx y hy e
    rcases lt_trichotomy (pos a x) (pos a y) with lt|eq|gt
    · exact (step x hx y hy e lt).elim
    · exact pos_inj a eq
    exact (step y hy x hx e.symm gt).elim
  have binj : Set.InjOn (rk b S) ↑(L \ S) := by
    intro x hx y hy eq
    exact inj hx hy (by rw [inv x hx,inv y hy,eq])
  have right (x) (hx : x ∈ L \ S) (high : u ≤ rk a S x) : rk b S x < v := by
    rw [send.1 _ (mem_sdiff.mp hx).2,spin,if_neg high.not_gt]
    exact range_tau hv (by have := rk_bound a S x; omega)
  intro x xl
  by_contra xs
  have hx := mem_sdiff.mpr ⟨xl,xs⟩
  by_cases first : ∃ y ∈ L \ S, rk a S y < u
  · obtain ⟨y,hy,ey⟩ := first
    apply no_block hu hv uv ⟨x,hx⟩ sz s inj
    intro z hz
    have lt : rk a S z < u := by
      by_contra! ge
      have h := (s y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1).mp
        (pos_of_rk (lt_of_lt_of_le ey ge))
      have le := rk_mono (S:=S) h.le
      have := right z hz ge
      rw [send.1 y (mem_sdiff.mp hy).2,spin,if_pos ey] at le
      omega
    exact ⟨lt,by rw [send.1 _ (mem_sdiff.mp hz).2,spin,if_pos lt]⟩
  push Not at first
  apply no_block hv hu vu ⟨x,hx⟩ sz s.symm binj
  intro z hz
  have lt := right z hz (first z hz)
  exact ⟨lt,by rw [inv z hz,spin,if_pos lt]⟩

end UGapSpin
open UBound UPacket UGapSpin Finset

theorem ulam_gap_rotation {n : ℕ} (S : Pool n) (sc : 5 ≤ S.card) :
    ∃ (f : ℕ → ℕ) (r j k : ℕ), (∀ i ≤ S.card, f i ≤ S.card) ∧
      (∀ i ≤ S.card, ∀ l ≤ S.card, f i = f l → i = l) ∧
      (∀ i ≤ S.card, f i = 0 ∨ f i = S.card → i+2 ≤ S.card) ∧
      r+4 ≤ S.card ∧ f r = S.card ∧ j+2 ≤ k ∧ k ≤ S.card ∧
      (f j+2 ≤ r ∨ r+2 ≤ f j) ∧ (f k+2 ≤ j ∨ j+2 ≤ f k) ∧
      ∀ a b : Word n, Sends S f a b → ∀ L : Pool n, S.card ≤ L.card → Same a b L → L ⊆ S := by
  let u := (S.card+1)/2
  let v := S.card+1-u
  have hu : 3 ≤ u := by unfold u; omega
  have hv : 3 ≤ v := by unfold v u; omega
  have total : S.card+1 = u+v := by unfold v u; omega
  have mid : u ≤ v := by unfold u; omega
  have link : ∃ r j k : ℕ, r+4 ≤ S.card ∧ spin u v r = S.card ∧ j+2 ≤ k ∧ k ≤ S.card ∧
      (spin u v j+2 ≤ r ∨ r+2 ≤ spin u v j) ∧ (spin u v k+2 ≤ j ∨ j+2 ≤ spin u v k) := by
    by_cases three : u = 3
    · refine ⟨1,0,2,?_⟩
      simp only [spin,if_pos (show 1 < u by omega),if_pos (show 0 < u by omega),
        if_pos (show 2 < u by omega),show UGapSpin.tau 1 = 2 by rfl,show UGapSpin.tau 0 = 0 by rfl,
        show UGapSpin.tau 2 = 1 by rfl]
      omega
    refine ⟨u-1,u-1,u+2,?_⟩
    simp only [spin,if_pos (show u-1 < u by omega),if_neg (show ¬ u+2 < u by omega),
      Nat.add_sub_cancel_left,show UGapSpin.tau 2 = 1 by rfl,
      show UGapSpin.tau (u-1) = u-1 by unfold UGapSpin.tau; split_ifs <;> omega]
    omega
  obtain ⟨r,j,k,h1,h2,h3,h4,h5,h6⟩ := link
  refine ⟨spin u v,r,j,k,?_,?_,?_,h1,h2,h3,h4,h5,h6,
    fun _ _ h _ m s => only_marks hu hv (by omega) (by unfold u; omega) total m s h⟩
  · intro i hi
    have := spin_bound hu hv (i:=i) (by omega)
    omega
  · intro i hi j hj e
    have a := invert (u:=u) hv (i:=i) (by omega)
    rw [e,invert hv (by omega)] at a
    exact a.symm
  intro i hi hh
  have a := invert (u:=u) hv (i:=i) (by omega)
  rcases hh with e|e
  · rw [e,spin,if_pos (show 0 < v by omega),show UGapSpin.tau 0 = 0 by rfl] at a
    omega
  have b := invert (u:=u) hv (i:=r) (by omega)
  rw [e] at a
  rw [h2] at b
  omega
