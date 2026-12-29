import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainWindowFailures
import AFTD.Kb.Tcs.BalancedChainScaleSelection
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.BalancedChainLocalLaw
import AFTD.Kb.Tcs.BalancedChainEditedWindow
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.BalancedChainLocalLosses

/-!
# balanced_chain_window_average

Topic: combinatorics   Node: baf0b9aa4f26

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444. The size gap in §7 of arXiv:2612.39219. Finite sign edits and counts of paths through central even layers.

Suppose a product law gives positive mass u to the d-slice on 2d labels. A subset Γ of mass at least u/4 carries balanced reference paths at even ranks 2t with N≤t≤3N−3 and N=⌈d/4⌉. Use valid scales bounded by M with E≥100000, 2D+3≤N, 8D≤Q and 32(PQ+M)≤N. With U=8Nu it is impossible for the unnormalized expected number of excluded times on Γ to be at most 15U/E and the corresponding number of charged starts summed over anchors to be at most 252DU/E.
-/

namespace BCWindow
open Finset

def anchors (N : ℕ) : Finset ℤ := Ico (N : ℤ) (2*(N : ℤ))
def times (N : ℕ) : Finset ℤ := Icc (N : ℤ) (3*(N : ℤ)-3)
def starts (a : ℤ) (D : ℕ) : Finset ℤ := Ico a (a+D)
def stops (s : ℤ) (R : ℕ) : Finset ℤ := Ioc (s+R) (s+2*(R : ℤ))

lemma triple_bounds {N D R : ℕ} {a s b : ℤ} (rd : 2*R ≤ D) (dn : 2*D+3 ≤ N)
    (ha : a ∈ anchors N) (hs : s ∈ starts a D) (hb : b ∈ stops s R) :
    (N : ℤ) ≤ a ∧ a ≤ s ∧ s ≤ a+D ∧ s+R ≤ b ∧ b ≤ s+2*(R : ℤ) ∧
    b ≤ a+2*(D : ℤ) ∧ a+2*(D : ℤ) ≤ 3*(N : ℤ)-3 ∧
    a ∈ times N ∧ s ∈ times N ∧ b ∈ times N := by
  simp only [anchors,starts,stops,times,mem_Ico,mem_Ioc,mem_Icc] at ha hs hb ⊢
  omega

lemma overlap {α : Type*} (N D : ℕ) (V : Finset α) (t : α → ℤ) (f : α → ℕ) :
    ∑ a ∈ anchors N, ∑ y ∈ V.filter (fun y => t y ∈ Icc a (a+2*(D : ℤ))), f y
      ≤ (2*D+1) * ∑ y ∈ V, f y := by
  classical
  have count (y : α) :
      ((anchors N).filter fun a => t y ∈ Icc a (a+2*(D : ℤ))).card ≤ 2*D+1 := by
    have sub : ((anchors N).filter fun a => t y ∈ Icc a (a+2*(D : ℤ))) ⊆
        Icc (t y - 2*(D : ℤ)) (t y) := by
      intro a ha
      obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp ha).2
      exact mem_Icc.mpr ⟨by omega,l⟩
    refine (card_le_card sub).trans ?_
    rw [Int.card_Icc]
    omega
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (count y)

/- Count triples in coordinates (a,s−a,b−s). If any of the three times is bad,
that bad time and the two offsets recover the triple. Otherwise an exceptional
pair determines both offsets, or an exceptional start leaves R terminal choices. -/
set_option maxHeartbeats 1400000 in
lemma triple_count (N D R : ℕ) (_rd : 2*R ≤ D) (_dn : 2*D+3 ≤ N)
    (Bad : Finset ℤ) (F : ℤ → Finset (ℤ × ℤ)) (S : ℤ → Finset ℤ)
    (hit : ∀ a ∈ anchors N, ∀ s ∈ starts a D, ∀ b ∈ stops s R,
      a ∈ Bad ∨ s ∈ Bad ∨ b ∈ Bad ∨ (s,b) ∈ F a ∨ s ∈ S a) :
    N*D*R ≤ 3*D*R*Bad.card + (∑ a ∈ anchors N, (F a).card) +
      R * (∑ a ∈ anchors N, (S a).card) := by
  classical
  let I := starts 0 D
  let J := stops 0 R
  let W := anchors N ×ˢ (I ×ˢ J)
  let U := Bad ×ˢ (I ×ˢ J)
  let V := U.image (fun p => (p.1 - p.2.1, p.2))
  let T := U.image (fun p => (p.1 - p.2.2 - p.2.1, p.2))
  let P := fun a => (F a).image (fun p => (a, p.1-a, p.2-p.1))
  let H := fun a => (S a ×ˢ J).image (fun p => (a, p.1-a, p.2))
  have cover : W ⊆ U ∪ V ∪ T ∪ (anchors N).biUnion P ∪ (anchors N).biUnion H := by
    rintro ⟨a,i,j⟩ h
    obtain ⟨ha,hij⟩ := mem_product.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    have hs : a+i ∈ starts a D := by
      simp only [I,starts,mem_Ico] at hi ⊢
      omega
    have hb : a+i+j ∈ stops (a+i) R := by
      simp only [J,stops,mem_Ioc] at hj ⊢
      omega
    rcases hit a ha (a+i) hs (a+i+j) hb with ba|bs|bb|ff|ss
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_product.mpr ⟨ba,hij⟩))))
    · refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨(a+i,i,j),mem_product.mpr ⟨bs,hij⟩,?_⟩))))
      simp
    · refine mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨(a+i+j,i,j),mem_product.mpr ⟨bb,hij⟩,?_⟩)))
      simp
    · refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨a,ha,mem_image.mpr ⟨(a+i,a+i+j),ff,?_⟩⟩))
      simp
    · refine mem_union_right _ (mem_biUnion.mpr
        ⟨a,ha,mem_image.mpr ⟨(a+i,j),mem_product.mpr ⟨ss,hj⟩,?_⟩⟩)
      simp
  have ca : (anchors N).card = N := by rw [anchors,Int.card_Ico]; omega
  have ci : I.card = D := by
    unfold I starts
    rw [Int.card_Ico]
    omega
  have cj : J.card = R := by
    unfold J stops
    rw [Int.card_Ioc]
    omega
  have cw : W.card = N*D*R := by
    simp only [W,card_product,ca,ci,cj,mul_assoc]
  have cu : U.card = D*R*Bad.card := by
    simp only [U,card_product,ci,cj]
    ring
  have cv : V.card ≤ U.card := card_image_le
  have ct : T.card ≤ U.card := card_image_le
  have cp : ((anchors N).biUnion P).card ≤ ∑ a ∈ anchors N, (F a).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have ch : ((anchors N).biUnion H).card ≤ R * (∑ a ∈ anchors N, (S a).card) := by
    rw [mul_sum]
    refine card_biUnion_le.trans (sum_le_sum fun a _ => ?_)
    have c : (H a).card ≤ (S a ×ˢ J).card := card_image_le
    rwa [card_product,cj,mul_comm] at c
  have c : W.card ≤ U.card + V.card + T.card + ((anchors N).biUnion P).card +
      ((anchors N).biUnion H).card := by
    refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ le_rfl))
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ le_rfl)
    exact (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)
  rw [show 3*D*R*Bad.card = 3*(D*R*Bad.card) by ring]
  omega

end BCWindow

/-
For fixed signing Z, discard each start with a row larger than A' in
its next L steps, or a new site over the next 2R steps with more than
B' occurrences at a tested height. Charge all eligible weights to each
discarded start. One time can belong to at most L windows. Monotonicity
forces all starts witnessing a given new site to lie within 2R positions
of their first such start. Summing over levels and using the label
incidence estimate gives both deterministic bounds.
-/

namespace BCWindow
open Finset
variable {n : ℕ}

open scoped Classical in
noncomputable def badRows (G : Family n) (Z : Face n) (T : Finset ℤ) (L A' : ℕ) :=
  T.filter fun s : ℤ => ∃ t ∈ Ioc s (s+L), ∃ k : ℕ, k ≤ L ∧
    A' < (row (pop G Z (-(k:ℤ))) t).card

open scoped Classical in
noncomputable def badSites (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (T : Finset ℤ) (L R B' : ℕ) :=
  T.filter fun s : ℤ => ∃ x ∈ X (s+2*R) \ X s, ∃ k : ℕ, k ≤ L ∧
    B' < (locations G Z (-(k:ℤ)) x).card

lemma cap_charge {α : Type*} [DecidableEq α] (S : Finset ℤ) (U : Finset α)
    (I : ℤ → Finset α) (M : ℕ → α → ℕ) (L N B : ℕ)
    (active : ∀ s ∈ S, ∃ x ∈ U, x ∈ I s ∧ ∃ k : ℕ, k ≤ L ∧ B < M k x)
    (freq : ∀ x ∈ U, (S.filter fun s => x ∈ I s).card ≤ N) :
    B * S.card ≤ N * ∑ k ∈ range (L+1), ∑ x ∈ U, M k x := by
  let f := fun s k x => if x ∈ I s then M k x else 0
  have cost (s) (hs : s ∈ S) : B ≤ ∑ k ∈ range (L+1), ∑ x ∈ U, f s k x := by
    obtain ⟨x,xu,xi,k,kl,b⟩ := active s hs
    have hk : k ∈ range (L+1) := mem_range.mpr (by omega)
    have one : B ≤ f s k x := by simpa only [f, if_pos xi] using b.le
    exact one.trans ((single_le_sum (f := f s k) (fun _ _ => Nat.zero_le _) xu).trans
      (single_le_sum (f := fun i => ∑ z ∈ U, f s i z) (fun _ _ => Nat.zero_le _) hk))
  calc
    B * S.card = ∑ _s ∈ S, B := by simp [mul_comm]
    _ ≤ ∑ s ∈ S, ∑ k ∈ range (L+1), ∑ x ∈ U, f s k x := sum_le_sum cost
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun x hx => ?_
      unfold f
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (freq x hx)

lemma badRows_count (G : Family n) (Z : Face n) (T : Finset ℤ) (L A' : ℕ) :
    A' * (badRows G Z T L A').card ≤ L * ∑ k ∈ range (L+1),
      (pop G Z (-(k:ℤ))).card := by
  classical
  let S := badRows G Z T L A'
  let I := fun s : ℤ => Ioc s (s+L)
  let U := T.biUnion I
  let M := fun (k : ℕ) (t : ℤ) => (row (pop G Z (-(k:ℤ))) t).card
  have active : ∀ s ∈ S, ∃ t ∈ U, t ∈ I s ∧ ∃ k : ℕ, k ≤ L ∧ A' < M k t := by
    intro s hs
    obtain ⟨st,t,it,k,kl,h⟩ := mem_filter.mp hs
    exact ⟨t,mem_biUnion.mpr ⟨s,st,it⟩,it,k,kl,h⟩
  have freq (t) (_ht : t ∈ U) : (S.filter fun s => t ∈ I s).card ≤ L := by
    have sub : (S.filter fun s => t ∈ I s) ⊆ Ico (t-L) t := by
      intro s hs
      obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp hs).2
      exact mem_Ico.mpr ⟨by omega,l⟩
    refine (card_le_card sub).trans ?_
    rw [Int.card_Ico]
    omega
  refine (cap_charge S U I M L L A' active freq).trans (Nat.mul_le_mul_left _ ?_)
  refine sum_le_sum fun k _ => ?_
  simpa only [M,sub_zero] using row_count (pop G Z (-(k:ℤ))) U 0

lemma badSites_count (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (T : Finset ℤ) (L R B' : ℕ) (inc : Monotone X) :
    B' * (badSites G Z X T L R B').card ≤ (2*R) * ∑ k ∈ range (L+1),
      2 * ((pop G Z (-(k:ℤ))).card + (earlier G Z (-(k:ℤ))).card) := by
  classical
  let S := badSites G Z X T L R B'
  let I := fun s : ℤ => X (s+2*R) \ X s
  let M := fun (k : ℕ) (x : Fin n) => (locations G Z (-(k:ℤ)) x).card
  have active : ∀ s ∈ S, ∃ x ∈ univ, x ∈ I s ∧ ∃ k : ℕ, k ≤ L ∧ B' < M k x := by
    intro s hs
    obtain ⟨_,x,ix,k,kl,h⟩ := mem_filter.mp hs
    exact ⟨x,mem_univ _,ix,k,kl,h⟩
  have freq (x : Fin n) (_hx : x ∈ univ) :
      (S.filter fun s => x ∈ I s).card ≤ 2*R := by
    let W := S.filter fun s => x ∈ I s
    change W.card ≤ 2*R
    rcases W.eq_empty_or_nonempty with empty|ne
    · simp [empty]
    let z := W.min' ne
    have hz : x ∈ X (z+2*R) := (mem_sdiff.mp (mem_filter.mp (min'_mem W ne)).2).1
    have sub : W ⊆ Ico z (z+2*R) := by
      intro s hs
      refine mem_Ico.mpr ⟨min'_le W _ hs,lt_of_not_ge ?_⟩
      intro h
      exact (mem_sdiff.mp (mem_filter.mp hs).2).2 (inc h hz)
    refine (card_le_card sub).trans ?_
    rw [Int.card_Ico]
    omega
  refine (cap_charge S univ I M L (2*R) B' active freq).trans (Nat.mul_le_mul_left _ ?_)
  exact sum_le_sum fun k _ => locations_sum G Z (-(k:ℤ))

lemma ready_of_avoid (G : Family n) (Z : Face n) (X : ℤ → Face n) (T : Finset ℤ)
    (s : ℤ) (K L D R Q P A' B' : ℕ) (hs : s ∈ T)
    (rows : s ∉ badRows G Z T L A') (sites : s ∉ badSites G Z X T L R B')
    (gap : ∀ y ∈ row (pop G Z 0) s, dist (X s) y ≤ 8*D → dist (X s) y ≤ K)
    (size : (ball G (X s) (2*Q+4)).card ≤ P) :
    ready G Z X s K L D R Q P A' B' := by
  classical
  refine ⟨gap,size,?_,?_⟩
  · intro t ht k hk
    exact le_of_not_gt fun h => rows (mem_filter.mpr ⟨hs,t,ht,k,hk,h⟩)
  intro x hx k hk
  exact le_of_not_gt fun h => sites (mem_filter.mpr ⟨hs,x,hx,k,hk,h⟩)

end BCWindow

namespace BCWindow
open Finset
variable {n : ℕ}

def tube (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (T : Finset ℤ) (H r : ℕ) : ℕ :=
  ∑ t ∈ T, ((band G Z H t).filter fun y => dist (X t) y ≤ r).card

def load (G : Family n) (Z : Face n) (T : Finset ℤ) (H : ℕ) : ℕ :=
  ∑ t ∈ T, (band G Z H t).card

open scoped Classical in
noncomputable def far (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (T : Finset ℤ) (H D r : ℕ) := T.filter fun t => ¬ endpoint G Z X H D r t

lemma load_count (G : Family n) (Z : Face n) (T : Finset ℤ) (H : ℕ) :
    load G Z T H ≤ ∑ j ∈ Icc (-(H:ℤ)) (H:ℤ), (pop G Z j).card := by
  let V := G.filter fun y => |ht Z y| ≤ H
  have sub : V ⊆ (Icc (-(H:ℤ)) (H:ℤ)).biUnion (pop G Z) := by
    intro y hy
    obtain ⟨g,p⟩ := mem_filter.mp hy
    exact mem_biUnion.mpr ⟨ht Z y,mem_Icc.mpr (abs_le.mp p),mem_filter.mpr ⟨g,rfl⟩⟩
  refine le_trans ?_ ((card_le_card sub).trans card_biUnion_le)
  have e (t) : band G Z H t = row V (t-0) := by
    ext y
    simp [band,V,row,and_assoc,and_comm]
  unfold load
  simp_rw [e]
  exact row_count V T 0

lemma tube_le (G : Family n) (Z : Face n) (X : ℤ → Face n) (T : Finset ℤ) (H r : ℕ) :
    tube G Z X T H r ≤ load G Z T H := sum_le_sum fun _ _ => card_filter_le _ _

lemma tube_mono (G : Family n) (Z : Face n) (X : ℤ → Face n) (T : Finset ℤ) (H : ℕ) :
    Monotone (tube G Z X T H) := by
  intro r d le
  refine sum_le_sum fun t _ => card_le_card ?_
  intro y h
  obtain ⟨b,l⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨b,l.trans le⟩

lemma far_cost (G : Family n) (Z : Face n) (X : ℤ → Face n) (T : Finset ℤ)
    (H D r : ℕ) :
    (far G Z X T H D r).card + tube G Z X T H (min r (8*D)) ≤ tube G Z X T H (8*D) := by
  classical
  let b := fun t u => (band G Z H t).filter fun y => dist (X t) y ≤ u
  let F := fun t => ¬ endpoint G Z X H D r t
  have per (t) : (if F t then 1 else 0) + (b t (min r (8*D))).card ≤ (b t (8*D)).card := by
    have sub : b t (min r (8*D)) ⊆ b t (8*D) := by
      intro y hy
      obtain ⟨g,le⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨g,(le_min_iff.mp le).2⟩
    split
    next h =>
      have ss : b t (min r (8*D)) ⊂ b t (8*D) := by
        refine ⟨sub,fun rev => h ?_⟩
        intro y hy d
        exact (le_min_iff.mp (mem_filter.mp (rev (mem_filter.mpr ⟨hy,d⟩))).2).1
      have := card_lt_card ss
      omega
    next => simpa using card_le_card sub
  have eq : (far G Z X T H D r).card = ∑ t ∈ T, if F t then 1 else 0 := by simp only [far,F,card_filter]
  unfold tube
  rw [eq,← sum_add_distrib]
  exact sum_le_sum fun t _ => per t

def excess (T : Finset ℤ) (f : ℤ → ℕ) (H : ℕ) := T.filter fun s => H < f s

lemma over_cost (T : Finset ℤ) (f : ℤ → ℕ) (H : ℕ) :
    H*(excess T f H).card ≤ ∑ s ∈ T, f s := by
  calc
    _ = ∑ _s ∈ excess T f H, H := by simp [mul_comm]
    _ ≤ ∑ s ∈ excess T f H, f s := sum_le_sum fun s hs => (mem_filter.mp hs).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

open scoped Classical in
noncomputable def thick (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (T : Finset ℤ) (K L D : ℕ) := T.filter fun s => ∃ a : ℤ, Ioc a s ⊆ T ∧ s+L ≤ a+2*D ∧
      s+L ∈ T ∧ ∃ r : ℤ, s+K ≤ r ∧ r ≤ s+L ∧
        (r-s).toNat < 4*(((X r \ Z) \ (X s \ Z)) ∩ past G Z X a s).card

lemma thick_cost (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (N K L D : ℕ) (h : path G Z N (3*N-3) X) :
    (thick G Z X (times N) K L D).card ≤ 8 * (lag G Z X (times N) (K/8) (2*D)).card := by
  classical
  refine lag_thin G Z X _ _ h (times N) K L (2*D) _ ?_
  intro s hs
  obtain ⟨t,a,cover,room,b,r,l,u,c⟩ := mem_filter.mp hs
  exact ⟨a,(mem_Icc.mp t).1,cover,by omega,(mem_Icc.mp b).2,r,l,u,c⟩

noncomputable def bad (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (T : Finset ℤ) (s : Scale) (Q P : ℕ) :=
  excess T (fun t => (band G Z (2*s.H) t).card) s.J ∪
  excess T (fun t => (marks G (X t) (s.K+2*s.L)).card) s.H ∪
  excess T (fun t => (ball G (X t) (2*Q+4)).card) P ∪
  far G Z X T 0 s.D s.K ∪ far G Z X T s.H s.D s.P₀ ∪
  thick G Z X T s.K s.L s.D ∪ badRows G Z T s.L s.A' ∪
  badSites G Z X T s.L s.R s.B'

lemma avoid (G : Family n) (Z : Face n) (X : ℤ → Face n) (T : Finset ℤ)
    (c : Scale) (Q P : ℕ) (s : ℤ) (st : s ∈ T) (good : s ∉ bad G Z X T c Q P) :
    light G Z c.H c.J s ∧ (marks G (X s) (c.K+2*c.L)).card ≤ c.H ∧
    (ball G (X s) (2*Q+4)).card ≤ P ∧ endpoint G Z X c.H c.D c.P₀ s ∧
    ready G Z X s c.K c.L c.D c.R Q P c.A' c.B' ∧
    s ∉ thick G Z X T c.K c.L c.D := by
  classical
  simp only [bad,mem_union,not_or] at good
  obtain ⟨⟨⟨⟨⟨⟨⟨w,m⟩,p⟩,f⟩,b⟩,t⟩,r⟩,x⟩ := good
  have cap : (ball G (X s) (2*Q+4)).card ≤ P :=
    le_of_not_gt fun l => p (mem_filter.mpr ⟨st,l⟩)
  refine ⟨le_of_not_gt fun l => w (mem_filter.mpr ⟨st,l⟩),
    le_of_not_gt fun l => m (mem_filter.mpr ⟨st,l⟩),cap,
    Classical.byContradiction fun h => b (mem_filter.mpr ⟨st,h⟩),
    ready_of_avoid G Z X T s c.K c.L c.D c.R Q P c.A' c.B' st r x ?_ cap,t⟩
  have ef : endpoint G Z X 0 c.D c.K s := Classical.byContradiction
    fun h => f (mem_filter.mpr ⟨st,h⟩)
  intro y hy
  obtain ⟨p,tm⟩ := mem_filter.mp hy
  obtain ⟨gy,hty⟩ := mem_filter.mp p
  exact ef y (mem_filter.mpr ⟨mem_filter.mpr ⟨gy,tm⟩,by simp [hty]⟩)

open scoped Classical in
noncomputable def fails (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (c : Scale) (Q P : ℕ) (a : ℤ) :=
  (Icc a (a+2*c.D) ×ˢ Icc a (a+2*c.D)).filter fun h =>
    legal G Z X a h.1 h.2 c.K c.L c.D c.R Q P c.H c.J c.P₀ ∧
    ¬ repair G Z X a h.1 h.2 c.K c.L

open scoped Classical in
noncomputable def charged (N : ℕ) (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (c : Scale) (Q P : ℕ) (a : ℤ) :=
  (starts a c.D).filter fun s => s ∉ bad G Z X (times N) c Q P ∧
    ∃ b ∈ stops s c.R, repair G Z X a s b c.K c.L

lemma triples (N : ℕ) (G : Family n) (Z : Face n) (X : ℤ → Face n)
    (c : Scale) (Q P : ℕ) (lr : c.L ≤ c.R) (rd : 2*c.R ≤ c.D) (dn : 2*c.D+3 ≤ N) :
    N*c.D*c.R ≤ 3*c.D*c.R*(bad G Z X (times N) c Q P).card +
      (∑ a ∈ anchors N, (fails G Z X c Q P a).card) +
      c.R*(∑ a ∈ anchors N, (charged N G Z X c Q P a).card) := by
  classical
  apply triple_count N c.D c.R rd dn
  intro a ha s hs b hb
  obtain ⟨na,as',sd,rb,br,db,ad,at',st,bt⟩ := triple_bounds rd dn ha hs hb
  refine or_iff_not_imp_left.mpr fun ga => or_iff_not_imp_left.mpr fun gs =>
    or_iff_not_imp_left.mpr fun gb => ?_
  by_cases ok : repair G Z X a s b c.K c.L
  · exact .inr (mem_filter.mpr ⟨hs,gs,b,hb,ok⟩)
  obtain ⟨sw,m,p,_⟩ := avoid G Z X _ c Q P s st gs
  obtain ⟨bw,_,_,endpt,_⟩ := avoid G Z X _ c Q P b bt gb
  refine .inl (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨as',by omega⟩,mem_Icc.mpr ⟨by omega,db⟩⟩,?_,ok⟩)
  exact ⟨as',sd,by omega,br,(avoid G Z X _ c Q P a at' ga).1,sw,bw,m,p,endpt⟩
end BCWindow

namespace BCWindow
open Finset
variable {n : ℕ}
abbrev Proper (p : Fin n → ℝ) := ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4

def wt (p : Fin n → ℝ) (Ω : Family n) (f : Face n → ℕ) : ℝ :=
  ∑ Z ∈ Ω, mass p Z * f Z
def total (p : Fin n → ℝ) (Ω : Family n) : ℝ := ∑ Z ∈ Ω, mass p Z
variable {p : Fin n → ℝ} {Ω Γ : Family n} {f g : Face n → ℕ}

lemma total_nn (hp : Proper p) (Ω : Family n) : 0 ≤ total p Ω :=
  sum_nonneg (fun Z _ => nonneg p hp Z)

lemma wt_nn (hp : Proper p) (Ω : Family n) (f : Face n → ℕ) : 0 ≤ wt p Ω f :=
  sum_nonneg fun Z _ => mul_nonneg (nonneg p hp Z) (Nat.cast_nonneg _)

lemma wt_mono (hp : Proper p) (h : ∀ Z ∈ Ω, f Z ≤ g Z) : wt p Ω f ≤ wt p Ω g :=
  sum_le_sum fun Z hz => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h Z hz)) (nonneg p hp Z)

lemma wt_restrict (hp : Proper p) (h : Ω ⊆ Γ) (f : Face n → ℕ) : wt p Ω f ≤ wt p Γ f :=
  sum_le_sum_of_subset_of_nonneg h fun Z _ _ => mul_nonneg (nonneg p hp Z) (Nat.cast_nonneg _)

lemma wt_const (p : Fin n → ℝ) (Ω : Family n) (k : ℕ) :
    wt p Ω (fun _ => k) = total p Ω * k := (sum_mul _ _ _).symm

lemma wt_add (p : Fin n → ℝ) (Ω : Family n) (f g : Face n → ℕ) :
    wt p Ω (fun Z => f Z + g Z) = wt p Ω f + wt p Ω g := by
  simp only [wt,Nat.cast_add,mul_add,sum_add_distrib]

lemma wt_mul (p : Fin n → ℝ) (Ω : Family n) (a : ℕ) (f : Face n → ℕ) :
    wt p Ω (fun Z => a*f Z) = (a:ℝ) * wt p Ω f := by
  unfold wt
  rw [mul_sum]
  refine sum_congr rfl fun Z _ => ?_
  rw [Nat.cast_mul,mul_left_comm]

lemma wt_mul' (p : Fin n → ℝ) (Ω : Family n) (a : ℕ) (f : Face n → ℕ) :
    wt p Ω (fun Z => f Z*a) = wt p Ω f * (a:ℝ) := by
  unfold wt
  rw [sum_mul]
  refine sum_congr rfl fun Z _ => ?_
  rw [Nat.cast_mul,mul_assoc]

lemma wt_sum {ι : Type*} (p : Fin n → ℝ) (Ω : Family n) (I : Finset ι) (h : Face n → ι → ℕ) :
    wt p Ω (fun Z => ∑ i ∈ I, h Z i) = ∑ i ∈ I, wt p Ω (fun Z => h Z i) := by
  simp only [wt,Nat.cast_sum,mul_sum]
  rw [sum_comm]

lemma wt_sum_le {ι : Type*} (I : Finset ι) (h : Face n → ι → ℕ) (c : ℝ)
    (each : ∀ i ∈ I, wt p Ω (fun Z => h Z i) ≤ c) :
    wt p Ω (fun Z => ∑ i ∈ I, h Z i) ≤ I.card * c := by
  rw [wt_sum]
  simpa using sum_le_sum each

lemma wt_union (hp : Proper p) {α : Type*} [DecidableEq α] (Ω : Family n)
    (A B : Face n → Finset α) : wt p Ω (fun Z => (A Z ∪ B Z).card) ≤
      wt p Ω (fun Z => (A Z).card) + wt p Ω (fun Z => (B Z).card) := by
  rw [← wt_add]
  exact wt_mono hp (fun _ _ => card_union_le _ _)

lemma wt_cap {a b : ℕ} {u : ℝ} (hp : Proper p) (pos : 0 < a) (_nn : 0 ≤ u)
    (h : ∀ Z ∈ Ω, a * f Z ≤ b * g Z) {v : ℝ} (cost : wt p Ω g ≤ v)
    (scale : (b:ℝ)*v ≤ a*u) : wt p Ω f ≤ u := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pos : (0:ℝ) < a)
  rw [← wt_mul]
  refine (wt_mono hp h).trans ?_
  rw [wt_mul]
  exact (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)).trans scale

lemma wt_potential (hp : Proper p) (f : Face n → ℕ → ℕ) (m : ∀ Z ∈ Ω, Monotone (f Z))
    {v : ℝ} (b : ∀ i, wt p Ω (fun Z => f Z i) ≤ v) :
    potential v (fun i => wt p Ω (fun Z => f Z i)) :=
  ⟨fun _ _ h => wt_mono hp fun Z hz => m Z hz h,wt_nn hp _ _,b⟩

end BCWindow

namespace BCWindow
open Finset

lemma wt_pad {n d : ℕ} {β : Type*} (p : Fin n → ℝ) (Γ : Family n)
    (sub : Γ ⊆ slice n d) (F : Face n → Finset β) :
    wt p Γ (fun Z => (F Z).card) =
      sumP p d (fun Z => (if Z ∈ Γ then F Z else ∅).card) := by
  unfold wt sumP
  calc
    _ = ∑ Z ∈ Γ, mass p Z * ((if Z ∈ Γ then F Z else ∅).card : ℝ) := by
      refine sum_congr rfl fun Z hz => ?_
      rw [if_pos hz]
    _ = _ := sum_subset sub (fun Z _ hz => by simp [hz])

lemma wt_failure_scale (N E D R H T : ℕ) (u : ℝ) (nn : 0 ≤ u)
    (ep : 0 < E) (bill : E*289^H*T ≤ D*R) :
    (N:ℝ) * (289^H * (u*T)) ≤ (N:ℝ)*D*R*u/E := by
  have cap : (E:ℝ)*289^H*T ≤ (D:ℝ)*R := by exact_mod_cast bill
  apply (le_div_iff₀ (show (0:ℝ) < E by exact_mod_cast ep)).mpr
  calc
    _ = ((N:ℝ)*u) * ((E:ℝ)*289^H*T) := by ring
    _ ≤ ((N:ℝ)*u) * ((D:ℝ)*R) :=
      mul_le_mul_of_nonneg_left cap (mul_nonneg (Nat.cast_nonneg _) nn)
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
lemma wt_fails {N d C E M Q P : ℕ} (nd : 4*N ≤ d+3) (dN : d ≤ 4*N) (G Γ : Family (2*d)) (p : Fin (2*d) → ℝ)
    (X : Face (2*d) → ℤ → Face (2*d)) (c : Scale) (hp : Proper p)
    (sub : Γ ⊆ slice (2*d) d) (paths : ∀ Z ∈ Γ, path G Z N (3*N-3) (X Z))
    (valid : c.valid C E) (bd : c.bounded M) (ep : 0 < E) (dn : 2*c.D+3 ≤ N)
    (dq : 8*c.D ≤ Q) (cutoff : 32*(P*Q+M) ≤ N) :
    wt p Γ (fun Z => ∑ a ∈ anchors N, (fails G Z (X Z) c Q P a).card) ≤
      (N:ℝ)*c.D*c.R*total p (slice (2*d) d)/E := by
  classical
  obtain ⟨_,_,_,_,_,_,_,_,dp,_,_,_,_,rd,_,_,_,_,bill⟩ := valid
  obtain ⟨_,_,_,_,hm,_⟩ := bd
  have np : 0 < N := by omega
  have cut : 32*(P*(8*c.D)+c.H) ≤ N :=
    (Nat.mul_le_mul_left 32 (Nat.add_le_add (Nat.mul_le_mul_left P dq) hm)).trans cutoff
  let T := c.J*((2*c.R)*(2*c.R)+(2*c.D+1)*(c.J*(c.P₀*c.L)))*c.J
  let W := total p (slice (2*d) d)
  let B := (289:ℝ)^c.H * (W*T)
  have each (a : ℤ) (ha : a ∈ anchors N) :
      wt p Γ (fun Z => (fails G Z (X Z) c Q P a).card) ≤ B := by
    obtain ⟨na,an⟩ := mem_Ico.mp ha
    have ad : a+2*c.D ≤ 3*N-3 := by omega
    let A := fun Z => if Z ∈ Γ then fails G Z (X Z) c Q P a else ∅
    rw [wt_pad p Γ sub (fun Z => fails G Z (X Z) c Q P a)]
    refine balanced_chain_window_failures nd dN (by omega) G p hp c.K c.L c.D c.R Q P c.H c.J c.P₀
      rd dq cut a ad X A ?_
    intro Z _ s b h
    by_cases hz : Z ∈ Γ
    · have hf : (s,b) ∈ fails G Z (X Z) c Q P a := by simpa only [A,if_pos hz] using h
      exact ⟨subpath (paths Z hz) na ad,(mem_filter.mp hf).2⟩
    · simp [A,hz] at h
  have agg := wt_sum_le (p := p) (Ω := Γ) (anchors N)
    (fun Z a => (fails G Z (X Z) c Q P a).card) B each
  have count : (anchors N).card = N := by rw [anchors,Int.card_Ico]; omega
  rw [count] at agg
  exact agg.trans (wt_failure_scale N E c.D c.R c.H T W (total_nn hp _) ep bill)

lemma wt_triples {n : ℕ} (p : Fin n → ℝ) (Γ : Family n) (hp : Proper p)
    (N D R : ℕ) (b f h : Face n → ℕ)
    (count : ∀ Z ∈ Γ, N*D*R ≤ 3*D*R*b Z + f Z + R*h Z) :
    total p Γ * ((N:ℝ)*D*R) ≤
      3*(D:ℝ)*R*wt p Γ b + wt p Γ f + (R:ℝ)*wt p Γ h := by
  have k := wt_mono (Ω := Γ) (f := fun _ => N*D*R)
    (g := fun Z => 3*D*R*b Z + f Z + R*h Z) hp count
  rw [wt_const,wt_add,wt_add,wt_mul,wt_mul] at k
  push_cast at k
  exact k

lemma budget_conflict {N D R E u v b f h : ℝ}
    (np : 0 < N) (dp : 0 < D) (rp : 0 < R) (big : 100000 ≤ E)
    (up : 0 < u) (uv : u ≤ 4*v)
    (cover : v*(N*D*R) ≤ 3*D*R*b + f + R*h)
    (badBound : b ≤ 15*(8*N*u)/E) (failBound : f ≤ N*D*R*u/E)
    (chargeBound : h ≤ 252*D*(8*N*u)/E) : False := by
  have ep : 0 < E := by linarith only [big]
  have positive : 0 < N*D*R*u := by positivity
  have upper : E*(v*(N*D*R)) ≤ 2377*(N*D*R*u) := by
    have cb := mul_le_mul_of_nonneg_left ((le_div_iff₀ ep).mp badBound)
      (show 0 ≤ 3*D*R by positivity)
    have cf := (le_div_iff₀ ep).mp failBound
    have ch := mul_le_mul_of_nonneg_left ((le_div_iff₀ ep).mp chargeBound) rp.le
    have cc := mul_le_mul_of_nonneg_left cover ep.le
    linarith only [cb,cf,ch,cc]
  have lower := mul_le_mul_of_nonneg_right big positive.le
  have bound := mul_le_mul_of_nonneg_left uv (show 0 ≤ E*(N*D*R) by positivity)
  linarith only [positive,upper,lower,bound]

end BCWindow

open Finset BCWindow in
set_option maxHeartbeats 2500000 in
theorem balanced_chain_window_average {N d C E M Q P : ℕ} (nd : 4*N ≤ d+3) (dN : d ≤ 4*N) (G Γ : Family (2*d))
    (p : Fin (2*d) → ℝ) (X : Face (2*d) → ℤ → Face (2*d)) (c : Scale)
    (hp : BCWindow.Proper p) (sub : Γ ⊆ BCWindow.slice (2*d) d)
    (paths : ∀ Z ∈ Γ, BCWindow.path G Z N (3*N-3) (X Z))
    (valid : c.valid C E) (bd : c.bounded M) (big : 100000 ≤ E)
    (dn : 2*c.D+3 ≤ N) (dq : 8*c.D ≤ Q) (cutoff : 32*(P*Q+M) ≤ N) :
    let u := total p (BCWindow.slice (2*d) d)
    let U := (8:ℝ)*N*u
    0 < u → u ≤ 4*total p Γ →
    wt p Γ (fun Z => (bad G Z (X Z) (times N) c Q P).card) ≤ 15*U/E →
    wt p Γ (fun Z => ∑ a ∈ anchors N, (charged N G Z (X Z) c Q P a).card) ≤
      252*(c.D:ℝ)*U/E → False := by
  intro u U up uv badCost chargeCost
  have failCost := wt_fails nd dN G Γ p X c hp sub paths valid bd (by omega) dn dq cutoff
  obtain ⟨_,_,_,_,_,_,_,rp,dp,_,_,_,lr,rd,_⟩ := valid
  have np : 0 < N := by omega
  have cover := wt_triples p Γ hp N c.D c.R
    (fun Z => (bad G Z (X Z) (times N) c Q P).card)
    (fun Z => ∑ a ∈ anchors N, (fails G Z (X Z) c Q P a).card)
    (fun Z => ∑ a ∈ anchors N, (charged N G Z (X Z) c Q P a).card)
    (fun Z _ => triples N G Z (X Z) c Q P lr rd dn)
  exact budget_conflict (N := (N:ℝ)) (D := (c.D:ℝ)) (R := (c.R:ℝ)) (E := (E:ℝ))
    (by exact_mod_cast np) (by exact_mod_cast dp) (by exact_mod_cast rp)
    (by exact_mod_cast big) up uv cover badCost failCost chargeCost
