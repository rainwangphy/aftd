import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionStarStability
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# anti_ramsey_partition_near_star_odd

Topic: combinatorics   Node: e5c9e41a196b

Provenance: helper lemma. AFTD OP-4114, arXiv:2612.30376 Question 6.1 and Sections 4–5. Large-order route from Sections 2–3 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026), with discrete shadow and layer estimates. Strengthen the outsider estimate for small top deficits to extend the circular argument below 36.

For an intersecting family of k-sets on 2k+1 points, k at least 10, let D be its deficit from a full star. If k²D is at most the size of a full star, some point is missed by at most (k−1)D members.
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace ARNear
open Finset

lemma numeric {k : ℕ} (hk : 10 ≤ k) (j : ℕ) (hj : 2 ≤ j) (jl : j ≤ 4) :
    (2*k).choose (k-1) < k*j*(2*k-1-j).choose (k-1) := by
  let C (i : ℕ) := (2*k-i).choose (k-1)
  have step (i a b : ℕ) (hi : i ≤ 4) (h : a*(2*k-i) ≤ b*(2*k-i-(k-1))) :
      a*C i ≤ b*C (i+1) := by
    have e := Nat.choose_mul_succ_eq (2*k-(i+1)) (k-1)
    rw [show 2*k-(i+1)+1 = 2*k-i by omega] at e
    change C (i+1) * (2*k-i) = C i * (2*k-i-(k-1)) at e
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*k-i-(k-1) by omega)
    calc
      _ = C (i+1) * (a*(2*k-i)) := by rw [mul_assoc a,← e]; ac_rfl
      _ ≤ C (i+1) * (b*(2*k-i-(k-1))) := Nat.mul_le_mul_left _ h
      _ = _ := by ac_rfl
  have s0 : 1*C 0 ≤ 2*C 1 := step 0 1 2 (by decide) (by omega)
  have s1 : 1*C 1 ≤ 2*C 2 := step 1 1 2 (by decide) (by omega)
  have s2 : 1*C 2 ≤ 2*C 3 := step 2 1 2 (by decide) (by omega)
  have s3 : 8*C 3 ≤ 17*C 4 := step 3 8 17 (by decide) (by omega)
  have s4 : 7*C 4 ≤ 16*C 5 := step 4 7 16 (by decide) (by omega)
  have pos (i : ℕ) (hi : i ≤ 5) : 0 < C i := Nat.choose_pos (by omega)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right j hk))
  rw [Nat.sub_sub]
  change C 0 < 10*j*C (1+j)
  interval_cases j
  · have := pos 3 (by decide)
    change C 0 < 20*C 3
    omega
  · have := pos 4 (by decide)
    change C 0 < 30*C 4
    omega
  have := pos 5 (by decide)
  change C 0 < 40*C 5
  omega

lemma mid {k : ℕ} (hk : 8 ≤ k) :
    (2*k+1)*(2*k).choose (k-1) < 4*k*(2*k-1).choose k := by
  have e := Nat.choose_mul_succ_eq (2*k-1) (k-1)
  rw [show 2*k-1+1 = 2*k by omega,show 2*k-(k-1) = k+1 by omega] at e
  rw [Nat.choose_symm_of_eq_add (show 2*k-1 = k+(k-1) by omega)]
  have pos : 0 < (2*k-1).choose (k-1) := Nat.choose_pos (by omega)
  apply Nat.lt_of_mul_lt_mul_right (a := k+1)
  calc
    _ = ((2*k+1)*(2*k))*(2*k-1).choose (k-1) := by rw [mul_assoc,← e]; ac_rfl
    _ < (4*k*(k+1))*(2*k-1).choose (k-1) :=
      Nat.mul_lt_mul_of_pos_right (by nlinarith) pos
    _ = _ := by ac_rfl

end ARNear

namespace ARNear

open Finset Finset.Colex ARShadow
open scoped FinsetFamily

lemma flip {r k : ℕ} (hk : 2 ≤ k) (U : Part r) (hu : U.card = 2*k-1)
    (C : Finset (Part r)) (hc : C ⊆ powersetCard k U) :
    ∃ A ⊆ powersetCard k U, A.card + (∂ C).card = U.card.choose k ∧
      (∂ A).card + C.card ≤ U.card.choose k := by
  have sh (F : Finset (Part r)) (hF : F ⊆ powersetCard k U) :
      ∂ F ⊆ powersetCard (k-1) U := by
    intro S hS
    obtain ⟨T,hT,sub,one⟩ := mem_shadow_iff_exists_sdiff.mp hS
    obtain ⟨tu,tc⟩ := mem_powersetCard.mp (hF hT)
    rw [card_sdiff_of_subset sub,tc] at one
    exact mem_powersetCard.mpr ⟨sub.trans tu,by omega⟩
  have inj (F : Finset (Part r)) (hF : F ⊆ powersetCard (k-1) U) :
      Set.InjOn (fun S => U \ S) (F : Set (Part r)) := by
    intro S hS T hT eq
    have su := (mem_powersetCard.mp (hF hS)).1
    have tu := (mem_powersetCard.mp (hF hT)).1
    change U \ S = U \ T at eq
    have e := congrArg (fun X : Part r => U \ X) eq
    simpa only [Finset.sdiff_sdiff_eq_self su,Finset.sdiff_sdiff_eq_self tu] using e
  have dual (S : Part r) (hs : S ∈ powersetCard (k-1) U) :
      U \ S ∈ powersetCard k U := by
    obtain ⟨su,sc⟩ := mem_powersetCard.mp hs
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset su,sc]; omega⟩
  let B := powersetCard (k-1) U \ ∂ C
  let A := B.image (fun S => U \ S)
  have b : B ⊆ powersetCard (k-1) U := sdiff_subset
  have a : A ⊆ powersetCard k U := by
    intro T ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    exact dual S (b hs)
  refine ⟨A,a,?_,?_⟩
  · have sub := sh C hc
    unfold A
    rw [card_image_of_injOn (inj B b)]
    unfold B
    rw [card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub),card_powersetCard]
    exact Nat.choose_symm_of_eq_add (by omega)
  have avoid : (∂ A).card ≤ (powersetCard k U \ C).card := by
    refine card_le_card_of_injOn (fun T => U \ T) ?_ (inj _ (sh A a))
    intro T ht
    have tu := dual T (sh A a ht)
    refine mem_sdiff.mpr ⟨tu,?_⟩
    intro hit
    obtain ⟨D,hd,td,_⟩ := mem_shadow_iff_exists_sdiff.mp ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hd
    obtain ⟨su,sc⟩ := mem_powersetCard.mp (b hs)
    have sub : S ⊆ U \ T := fun x hx =>
      mem_sdiff.mpr ⟨su hx,fun xt => (mem_sdiff.mp (td xt)).2 hx⟩
    apply (mem_sdiff.mp hs).2
    refine mem_shadow_iff_exists_mem_card_add_one.mpr ⟨U \ T,hit,sub,?_⟩
    rw [(mem_powersetCard.mp tu).2,sc]
    omega
  have sz := card_le_card hc
  rw [card_sdiff_of_subset hc,card_powersetCard] at avoid
  rw [card_powersetCard] at sz
  omega

end ARNear

namespace ARNear
open Finset Finset.Colex ARShadow
open scoped FinsetFamily

lemma band {r k : ℕ} (hk : 2 ≤ k) (U V : Part r) (hv : U ⊆ V)
    (hlo : k ≤ U.card) (hhi : V.card ≤ 2*k-2) (A : Finset (Part r))
    (hA : powersetCard k U ⊆ A) (hu : A ⊆ powersetCard k V) :
    U.card.choose (k-1) + A.card ≤ U.card.choose k + (∂ A).card := by
  have base : powersetCard (k-1) U ⊆ ∂ A := by
    intro s hs
    obtain ⟨su,sc⟩ := mem_powersetCard.mp hs
    have ne : (U \ s).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset su]
      omega
    obtain ⟨x,hx⟩ := ne
    obtain ⟨xu,xs⟩ := mem_sdiff.mp hx
    have m : insert x s ∈ A := hA (mem_powersetCard.mpr
      ⟨insert_subset xu su, by rw [card_insert_of_notMem xs]; omega⟩)
    have e := erase_mem_shadow m (mem_insert_self x s)
    rwa [erase_insert xs] at e
  let F := A \ powersetCard k U
  let G := (∂ A) \ powersetCard (k-1) U
  have ff : F ⊆ powersetCard k V := fun _ hs => hu (mem_sdiff.mp hs).1
  have sz : (A : Set (Part r)).Sized k := fun s hs => (mem_powersetCard.mp (hu hs)).2
  have lower (s : Part r) (hs : s ∈ F) :
      k-1 ≤ (G.bipartiteBelow (· ⊆ ·) s).card := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hs
    have ns : ¬ s ⊆ U := fun g => hn (mem_powersetCard.mpr ⟨g,sz ha⟩)
    obtain ⟨x,hx,xu⟩ := Finset.not_subset.mp ns
    have inj : Set.InjOn s.erase (↑(s.erase x) : Set (Fin r)) :=
      s.erase_injOn.mono (fun _ h => erase_subset x s h)
    calc
      k-1 = ((s.erase x).image s.erase).card := by
        rw [card_image_of_injOn inj, card_erase_of_mem hx, sz ha]
      _ ≤ _ := by
        apply card_le_card
        simp_rw [image_subset_iff, mem_bipartiteBelow]
        intro y hy
        obtain ⟨yx,ys⟩ := mem_erase.mp hy
        refine ⟨mem_sdiff.mpr ⟨erase_mem_shadow ha ys, ?_⟩, erase_subset _ _⟩
        exact fun g => xu ((mem_powersetCard.mp g).1 (mem_erase.mpr ⟨Ne.symm yx,hx⟩))
  have upper (s : Part r) (hs : s ∈ G) :
      (F.bipartiteAbove (· ⊆ ·) s).card ≤ k-1 := by
    have sa : s ∈ ∂ A := (mem_sdiff.mp hs).1
    refine le_trans (capacity ff s (sz.shadow sa) ?_ (by omega)) (by omega)
    obtain ⟨t,ht,x,_,rfl⟩ := mem_shadow_iff.mp sa
    exact (erase_subset _ _).trans (mem_powersetCard.mp (hu ht)).1
  have cmp : F.card * (k-1) ≤ G.card * (k-1) := by
    calc
      _ = ∑ _s ∈ F, (k-1) := by simp
      _ ≤ ∑ s ∈ F, (G.bipartiteBelow (· ⊆ ·) s).card := sum_le_sum lower
      _ = ∑ s ∈ G, (F.bipartiteAbove (· ⊆ ·) s).card := by
        rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
      _ ≤ ∑ _s ∈ G, (k-1) := sum_le_sum upper
      _ = _ := by simp
  have card := Nat.le_of_mul_le_mul_right cmp (show 0 < k-1 by omega)
  unfold F G at card
  rw [card_sdiff_of_subset hA, card_sdiff_of_subset base,
    card_powersetCard, card_powersetCard] at card
  have b := card_le_card base
  rw [card_powersetCard] at b
  omega

end ARNear

namespace ARNear
open Finset Finset.Colex ARShadow
open scoped FinsetFamily
variable {r k : ℕ}

def Thin (k D : ℕ) : Prop := k^2*D ≤ (2*k).choose (k-1) ∧ (k = 8 → D ≤ 164)

lemma strict {k D : ℕ} (hk : 8 ≤ k) (small : Thin k D)
    (j : ℕ) (hj : 2 ≤ j) (jl : j ≤ 4) :
    k^2*D < k*j*(2*k-1-j).choose (k-1) := by
  by_cases h : 10 ≤ k
  · exact small.1.trans_lt (numeric h j hj jl)
  have hp := small.1
  have hx := small.2
  interval_cases k <;> interval_cases j <;> norm_num [Nat.choose] at hp hx ⊢ <;> omega

lemma push (hk : 8 ≤ k) {D : ℕ} (small : Thin k D)
    (A : Finset (Part r)) (init : IsInitSeg A k)
    (gap : (∂ A).card ≤ A.card + D)
    (j : ℕ) (hj : 2 ≤ j) (jl : j ≤ 4) (V : Part r) (hv : V.card ≤ 2*k-2)
    (hA : A ⊆ powersetCard k V) (u : Fin r) (hu : u.val = 2*k-1-j) (sub : Iio u ⊆ V) :
    A ⊆ powersetCard k (Iio u) := by
  rcases init.total (init_range u k) with a|a
  · exact a
  have b := band (by omega : 2 ≤ k) _ _ sub
    (by rw [Fin.card_Iio];omega) hv A a hA
  rw [Fin.card_Iio,hu] at b
  let n := 2*k-1-j
  have e : n.choose (k-1) ≤ n.choose k + D := by unfold n;omega
  have rel := Nat.choose_succ_right_eq n (k-1)
  rw [show k-1+1=k by omega,show n-(k-1)=k-j by unfold n; omega] at rel
  have q := Nat.mul_le_mul_right k e
  have g : j*n.choose (k-1) ≤ k*D := by
    have y := congrArg (fun a : ℕ => n.choose (k-1)*a)
      (Nat.sub_add_cancel (by omega : j ≤ k))
    nlinarith only [rel,q,y]
  have z := Nat.mul_le_mul_left k g
  have m : k*j*n.choose (k-1) ≤ k^2*D := by nlinarith only [z]
  exact ((strict hk small j hj jl).not_ge m).elim

lemma contains_shadow (U : Part r) (A : Finset (Part r)) (hk : 0 < k)
    (hu : k ≤ U.card) (ha : powersetCard k U ⊆ A) :
    U.card.choose (k-1) ≤ (∂ A).card := by
  rw [← card_powersetCard]
  apply card_le_card
  intro S hs
  obtain ⟨su,sz⟩ := mem_powersetCard.mp hs
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U \ S).card by rw [card_sdiff_of_subset su]; omega)
  obtain ⟨ux,nx⟩ := mem_sdiff.mp hx
  have h := ha (mem_powersetCard.mpr ⟨insert_subset ux su,
    show (insert x S).card = k by rw [card_insert_of_notMem nx];omega⟩)
  simpa only [erase_insert nx] using erase_mem_shadow h (mem_insert_self x S)

lemma last_block (hr : r = 2*k+1) (hk : 8 ≤ k) {D : ℕ}
    (small : Thin k D)
    (A : Finset (Part r)) (init : IsInitSeg A k) (q : ℕ)
    (lo : (2*k-1).choose k ≤ r*q) (le : q < (2*k-2).choose (k-1))
    (h : (∂ A).card ≤ q) (t : q ≤ A.card+D) : False := by
  let u : Fin r := ⟨2*k-2,by omega⟩
  let v : Fin r := ⟨2*k-3,by omega⟩
  let w : Fin r := ⟨2*k-4,by omega⟩
  let z : Fin r := ⟨2*k-5,by omega⟩
  have eu : u.val = 2*k-2 := rfl
  have ev : v.val = 2*k-3 := rfl
  have ew : w.val = 2*k-4 := rfl
  have ez : z.val = 2*k-5 := rfl
  have a : A ⊆ powersetCard k (Iio u) := by
    rcases init.total (init_range u k) with a|a
    · exact a
    have b := contains_shadow _ A (by omega : 0 < k) (by rw [Fin.card_Iio];omega) a
    rw [Fin.card_Iio,eu] at b;omega
  have step := push hk small A init (h.trans t)
  have b := step 2 le_rfl (by omega) (Iio u) (by rw [Fin.card_Iio]) a v (by omega)
    (Iio_subset_Iio (by omega))
  have c := step 3 (by omega) (by omega) (Iio v) (by rw [Fin.card_Iio];omega) b w (by omega)
    (Iio_subset_Iio (by omega))
  have d := step 4 (by omega) le_rfl (Iio w) (by rw [Fin.card_Iio];omega) c z (by omega)
    (Iio_subset_Iio (by omega))
  have y := incidences (by omega : 0 < k) d (Subset.refl A) (fun _ ha hn => (hn ha).elim)
  rw [Nat.sub_self,Nat.add_zero,Fin.card_Iio,ez,show 2*k-5-(k-1)=k-4 by omega] at y
  have four : 4*q ≤ k*D := by
    have a := Nat.mul_le_mul_right (k-4) h
    have b := Nat.mul_le_mul_right k t
    have e := congrArg (fun i : ℕ => q*i) (Nat.sub_add_cancel (by omega : 4 ≤ k))
    nlinarith only [a,b,e,y]
  have x := Nat.mul_le_mul_left (4*k) lo
  have f := Nat.mul_le_mul_left (r*k) four
  have g := Nat.mul_le_mul_left r small.1
  have m := mid hk
  rw [← hr] at m
  nlinarith only [m,x,f,g]

end ARNear

namespace ARNear
open Finset Finset.Colex ARShadow
open scoped FinsetFamily
variable {r k : ℕ}

lemma concentrate (hr : r = 2*k+1) (hk : 8 ≤ k) {D : ℕ}
    (small : Thin k D)
    (X : Finset (Part r)) (hx : (X : Set (Part r)).Sized k)
    (hs : r * X.card ≤ (r-1) * (2*k-1).choose k)
    (d : (∂ X).card ≤ X.card + D) :
    X.card ≤ (k-1)*D := by
  let w : Fin r := ⟨2*k-1,by omega⟩
  let z : Fin r := ⟨2*k-2,by omega⟩
  let F := powersetCard k (Iio w)
  let G := powersetCard k (Iio z)
  have cw : (Iio w).card = 2*k-1 := Fin.card_Iio w
  have cz : (Iio z).card = 2*k-2 := Fin.card_Iio z
  have cf : F.card = (2*k-1).choose k := by unfold F; rw [card_powersetCard,cw]
  have cg : G.card = (2*k-2).choose k := by unfold G; rw [card_powersetCard,cz]
  by_cases hl : X.card ≤ G.card
  · obtain ⟨C,sub,size,init⟩ := init_exists (init_range z k) _ hl
    have sh := (kruskal_katona hx size.le init).trans d
    have a := incidences (by omega : 0 < k) sub (Subset.refl C) (fun _ ha hn => (hn ha).elim)
    rw [Nat.sub_self,Nat.add_zero,cz,show 2*k-2-(k-1)=k-1 by omega,size] at a
    have t := Nat.mul_le_mul_right (k-1) sh
    have e := congrArg (fun i : ℕ => X.card*i) (Nat.sub_add_cancel (by omega : 1 ≤ k))
    nlinarith only [a,t,e]
  have le : X.card ≤ F.card := by
    rw [cf]
    exact Nat.le_of_mul_le_mul_left (hs.trans
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) (by omega)
  obtain ⟨C,sub,size,init⟩ := init_exists (init_range w k) X.card le
  have sh := (kruskal_katona hx size.le init).trans d
  obtain ⟨A,as,ac,sc⟩ := ARNear.flip (by omega : 2 ≤ k) (Iio w) cw C sub
  rw [cw] at ac sc
  obtain ⟨B,_,bc,bi⟩ := init_exists (init_range w k) A.card (card_le_card as)
  have ba := kruskal_katona (show (A : Set (Part r)).Sized k from
    fun S a => (mem_powersetCard.mp (as a)).2) bc.le bi
  let q := (2*k-1).choose k - X.card
  have tot : q + X.card = (2*k-1).choose k := Nat.sub_add_cancel (le.trans_eq cf)
  have u : (2*k-1).choose k ≤ r*q := by
    have x := congrArg (fun i : ℕ => r*i) tot
    have y := congrArg (fun i : ℕ => i*(2*k-1).choose k)
      (Nat.sub_add_cancel (by omega : 1 ≤ r))
    nlinarith only [hs,x,y]
  have pas := Nat.choose_succ_left (2*k-2) k (by omega)
  rw [show 2*k-2+1=2*k-1 by omega] at pas
  exact (last_block hr hk small B bi q u (by omega) (by omega) (by omega)).elim

end ARNear

open Finset in
theorem ARNear.near {r k : ℕ} (hr : r = 2*k+1) (hk : 8 ≤ k)
    (H : Finset (Finset (Fin r))) (hint : (H : Set (Finset (Fin r))).Intersecting)
    (hu : (H : Set (Finset (Fin r))).Sized k)
    (small : ARNear.Thin k ((2*k).choose (k-1) - H.card)) :
    ∃ v : Fin r, (H.filter (fun X => v ∉ X)).card ≤
      (k-1)*((2*k).choose (k-1)-H.card) := by
  have hb := erdos_ko_rado hint hu (by omega : k ≤ r/2)
  rw [show r-1 = 2*k by omega] at hb
  obtain ⟨v,hv⟩ := ARShadow.pivot hr (by omega) H hu hb
  obtain ⟨X,hx,sz,sh⟩ := ARShadow.obstruct hr H hint hu v
  rw [← sz] at hv
  refine ⟨v,?_⟩
  rw [← sz]
  exact ARNear.concentrate hr hk small X hx hv (by omega)

open Finset in
theorem anti_ramsey_partition_near_star_odd {r k : ℕ} (hr : r = 2*k+1) (hk : 10 ≤ k)
    (H : Finset (Finset (Fin r))) (hint : (H : Set (Finset (Fin r))).Intersecting)
    (hu : (H : Set (Finset (Fin r))).Sized k)
    (small : k^2 * ((2*k).choose (k-1) - H.card) ≤ (2*k).choose (k-1)) :
    ∃ v : Fin r, (H.filter (fun X => v ∉ X)).card ≤
      (k-1)*((2*k).choose (k-1)-H.card) := ARNear.near hr (by omega) H hint hu ⟨small, by omega⟩
