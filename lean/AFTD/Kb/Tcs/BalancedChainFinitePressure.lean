import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_finite_pressure

Topic: combinatorics   Node: 552f496f2c85

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444. The size gap in §7 of arXiv:2612.39219. Finite sign edits and counts of paths through central even layers.

For a finite collection of starting times let X be reference negative prefixes and U increasing sets containing them. Suppose the reference adds at least one distinct site per step between starts and at most a quarter of subsequent increments of lengths K through L already belong to U at the start. For each start assume an edited path with one edited negative per step, missing at most K reference negatives at the start. Within the path, its edited negative sites are exactly the original negatives in U at that start. Entering edited negatives outside the reference at horizon L must tag vertices in a bounded neighborhood at one of L+1 levels with rare incoming labels and bounded local widths and occurrence counts. For L at least 4K, the number of starts times L is at most twice (2K+1) times the sum over levels of AB times the number of rare labels plus the two specified intermediate counts for width and incidence.
-/

/- At one height let V be all vertices, V₀ the capped vertices and C the charged
ones. For each vertex y, q counts same-time vertices within distance Q and m
counts distinct times at which a given label enters a vertex within Q of y.
Each charge has a rare incoming label, and vertices with the same tag are
within Q of one another. Assume upper cutoffs A' and B' on the two local
counts at charged vertices for their tags. Outside the bands (A,A'] for q and
(B,B'] for m at q ≤ A, each tag can occur at most B times and at most A times
per time. Thus the number of charged vertices is at most A B times the number
of rare labels plus the sizes of the two bands, counting incoming pairs for
the second one. Only the pairwise distance bound is needed. -/
open Finset in
set_option maxHeartbeats 1200000 in
theorem balanced_chain_rare_targets {α β : Type*} [DecidableEq α]
    (d : β → β → ℕ) (t : β → ℤ) (f : β → Finset α)
    (V V₀ C : Finset β) (X : Finset α) (tag : β → α)
    (Q A A' B B' : ℕ) (cap : C ⊆ V₀) (inc : V₀ ⊆ V)
    (close : ∀ y ∈ C, ∀ z ∈ C, tag y = tag z → d y z ≤ Q) :
    let q := fun y => (V.filter fun z => d y z ≤ Q ∧ t z = t y).card
    let m := fun y x => ((V.filter fun z => d y z ≤ Q ∧ x ∈ f z).image t).card
    (∀ y ∈ C, tag y ∈ X ∧ tag y ∈ f y ∧ q y ≤ A' ∧ m y (tag y) ≤ B') →
    C.card ≤ A * B * X.card + (V₀.filter fun y => A < q y ∧ q y ≤ A').card +
      ∑ y ∈ V₀.filter (fun y => q y ≤ A), ((f y).filter fun x =>
        B < m y x ∧ m y x ≤ B').card := by
  classical
  intro q m charge
  let G := C.filter fun y => q y ≤ A ∧ m y (tag y) ≤ B
  have per (x : α) : (G.filter fun y => tag y = x).card ≤ A * B := by
    let F := G.filter fun y => tag y = x
    have data (y) (hy : y ∈ F) : y ∈ C ∧ tag y = x ∧ x ∈ f y ∧ q y ≤ A ∧ m y x ≤ B := by
      obtain ⟨hg,eq⟩ := mem_filter.mp hy
      obtain ⟨hc,ha,hb⟩ := mem_filter.mp hg
      subst x
      exact ⟨hc,rfl,(charge y hc).2.1,ha,hb⟩
    have rows : (F.image t).card ≤ B := by
      rcases F.eq_empty_or_nonempty with e|⟨y,hy⟩
      · simp [e]
      obtain ⟨cy,ey,_,_,my⟩ := data y hy
      refine le_trans (card_le_card ?_) my
      intro u hu
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
      obtain ⟨cz,ez,zx,_⟩ := data z hz
      exact mem_image_of_mem t (mem_filter.mpr
        ⟨inc (cap cz),close y cy z cz (ey.trans ez.symm),zx⟩)
    have row (u : ℤ) : (F.filter fun z => t z = u).card ≤ A := by
      rcases (F.filter fun z => t z = u).eq_empty_or_nonempty with e|⟨y,hy⟩
      · simp [e]
      obtain ⟨fy,ty⟩ := mem_filter.mp hy
      obtain ⟨cy,ey,_,qy,_⟩ := data y fy
      refine le_trans (card_le_card ?_) qy
      intro z hz
      obtain ⟨fz,tz⟩ := mem_filter.mp hz
      obtain ⟨cz,ez,_⟩ := data z fz
      exact mem_filter.mpr ⟨inc (cap cz),close y cy z cz (ey.trans ez.symm),tz.trans ty.symm⟩
    calc
      F.card = ∑ u ∈ F.image t, (F.filter fun y => t y = u).card := card_eq_sum_card_image t F
      _ ≤ ∑ _u ∈ F.image t, A := sum_le_sum fun u _ => row u
      _ = A * (F.image t).card := by simp [mul_comm]
      _ ≤ A * B := Nat.mul_le_mul_left _ rows
  have good : G.card ≤ A * B * X.card := by
    have maps : Set.MapsTo tag (↑G) (↑X) := by
      intro y hy
      exact (charge y (mem_filter.mp hy).1).1
    calc
      G.card = ∑ x ∈ X, (G.filter fun y => tag y = x).card := card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _x ∈ X, A * B := sum_le_sum fun x _ => per x
      _ = A * B * X.card := by simp [mul_comm]
  let R := V₀.filter fun y => A < q y ∧ q y ≤ A'
  let W := V₀.filter fun y => q y ≤ A
  let E := fun y => (f y).filter fun x => B < m y x ∧ m y x ≤ B'
  let J := W.filter fun y => 0 < (E y).card
  have cost : J.card ≤ ∑ y ∈ W, (E y).card := by
    calc
      J.card = ∑ _y ∈ J, 1 := card_eq_sum_ones J
      _ ≤ ∑ y ∈ J, (E y).card := sum_le_sum fun y hy => (mem_filter.mp hy).2
      _ ≤ ∑ y ∈ W, (E y).card := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have cover : C ⊆ (G ∪ R) ∪ J := by
    intro y hy
    obtain ⟨_,yx,qa,mb⟩ := charge y hy
    rcases le_or_gt (q y) A with ha|ha
    · rcases le_or_gt (m y (tag y)) B with hb|hb
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hy,ha,hb⟩))))
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨cap hy,ha⟩,
        card_pos.mpr ⟨tag y,mem_filter.mpr ⟨yx,hb,mb⟩⟩⟩))
    exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨cap hy,ha,qa⟩))))
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add good le_rfl)) cost))

open Finset in
set_option maxHeartbeats 1000000 in
theorem balanced_chain_finite_spacing {α : Type*} [DecidableEq α]
    (X U : ℤ → Finset α) (mu : Monotone U)
    (G : Finset ℤ) (K L : ℕ)
    (past : ∀ s ∈ G, X s ⊆ U s)
    (thin : ∀ s ∈ G, ∀ r : ℤ, s+K ≤ r → r ≤ s+L →
      4*((X r \ X s) ∩ U s).card ≤ (r-s).toNat)
    (growth : ∀ s ∈ G, ∀ r ∈ G, s ≤ r → (r-s).toNat ≤ (X r \ X s).card)
    (t : ℤ) (k : ℕ) (T : Finset α) :
    (G.filter fun s => s < t ∧ t ≤ s+L ∧ (T \ U s).card = k ∧
      (X s \ T).card ≤ K).card ≤ 2*K+1 := by
  classical
  let H := G.filter fun s => s < t ∧ t ≤ s+L ∧ (T \ U s).card = k ∧
      (X s \ T).card ≤ K
  change H.card ≤ _
  rcases H.eq_empty_or_nonempty with e|ne
  · simp [e]
  let s := H.min' ne
  obtain ⟨gs,_,ts,cs,_⟩ := mem_filter.mp (show s ∈ H from min'_mem _ ne)
  have sub : H ⊆ Icc s (s+2*(K:ℤ)) := by
    intro r hr
    have sr : s ≤ r := min'_le _ _ hr
    refine mem_Icc.mpr ⟨sr,?_⟩
    obtain ⟨gr,rt,_,cr,miss⟩ := mem_filter.mp hr
    by_cases big : s+K ≤ r
    · have eq : T \ U r = T \ U s := eq_of_subset_of_card_le
        (sdiff_subset_sdiff (Subset.refl _) (mu sr)) (by omega)
      have sub : X r \ X s ⊆ ((X r \ X s) ∩ U s) ∪ (X r \ T) := by
        intro x hx
        by_cases h : x ∈ T
        · refine mem_union_left _ (mem_inter.mpr ⟨hx,?_⟩)
          by_contra no
          have a : x ∈ T \ U r := by rw [eq]; exact mem_sdiff.mpr ⟨h,no⟩
          exact (mem_sdiff.mp a).2 (past r gr (mem_sdiff.mp hx).1)
        exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
      have b := (growth s gs r gr sr).trans ((card_le_card sub).trans (card_union_le _ _))
      have c := thin s gs r big (by omega)
      omega
    omega
  have := card_le_card sub
  rw [Int.card_Icc] at this
  omega

open Finset in
set_option maxHeartbeats 1000000 in
theorem balanced_chain_window_bill {α β : Type*} [DecidableEq α]
    (X U : ℤ → Finset α) (mu : Monotone U)
    (G : Finset ℤ) (K L : ℕ) (big : 4*K ≤ L)
    (past : ∀ s ∈ G, X s ⊆ U s)
    (thin : ∀ s ∈ G, ∀ r : ℤ, s+K ≤ r → r ≤ s+L →
      4*((X r \ X s) ∩ U s).card ≤ (r-s).toNat)
    (growth : ∀ s ∈ G, ∀ r ∈ G, s ≤ r → (r-s).toNat ≤ (X r \ X s).card)
    (A : Finset β) (time : β → ℤ) (cost : β → ℕ) (S : β → Finset α)
    (supply : ∀ s ∈ G, ∃ D : Finset α, D.card = L ∧ D ⊆ U s ∧ (D ∩ X s).card ≤ K ∧
      ∃ f : α → β, Set.InjOn f (↑(D \ X (s+L))) ∧
        ∀ x ∈ D \ X (s+L), f x ∈ A ∧ s < time (f x) ∧ time (f x) ≤ s+L ∧
          (S (f x) \ U s).card = cost (f x) ∧ (X s \ S (f x)).card ≤ K) :
    G.card * L ≤ 2 * (2*K+1) * A.card := by
  classical
  let H := fun y => G.filter fun s => s < time y ∧ time y ≤ s+L ∧
    (S y \ U s).card = cost y ∧ (X s \ S y).card ≤ K
  have upper (y) : (H y).card ≤ 2*K+1 :=
    balanced_chain_finite_spacing X U mu G K L past thin growth (time y) (cost y) (S y)
  have lower (s) (hs : s ∈ G) : L ≤ 2*(A.filter fun y => s ∈ H y).card := by
    obtain ⟨D,dc,du,b,f,inj,ok⟩ := supply s hs
    have sub : D ⊆ (D ∩ X s) ∪ ((X (s+L) \ X s) ∩ U s) ∪ (D \ X (s+L)) := by
      intro x hx
      by_cases h : x ∈ X s
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx,h⟩))
      by_cases a : x ∈ X (s+L)
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr
          ⟨mem_sdiff.mpr ⟨a,h⟩,du hx⟩))
      exact mem_union_right _ (mem_sdiff.mpr ⟨hx,a⟩)
    have raw := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have c := thin s hs (s+L) (by omega) le_rfl
    have pay : (D \ X (s+L)).card ≤ (A.filter fun y => s ∈ H y).card := by
      rw [← card_image_of_injOn inj]
      apply card_le_card
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨(ok x hx).1,mem_filter.mpr ⟨hs,(ok x hx).2⟩⟩
    omega
  calc
    _ = ∑ _s ∈ G, L := by simp
    _ ≤ ∑ s ∈ G, 2*(A.filter fun y => s ∈ H y).card := sum_le_sum lower
    _ = 2 * ∑ y ∈ A, (H y).card := by
      rw [← mul_sum]
      congr 1
      have eq : (∑ s ∈ G, ∑ y ∈ A, if s ∈ H y then (1:ℕ) else 0) =
          ∑ y ∈ A, ∑ s ∈ G, if s ∈ H y then (1:ℕ) else 0 := sum_comm
      simp only [sum_boole,Nat.cast_id] at eq
      rw [eq]
      refine sum_congr rfl fun y _ => congrArg card ?_
      ext s
      exact ⟨fun hs => (mem_filter.mp hs).2,fun hs => mem_filter.mpr ⟨(mem_filter.mp hs).1,hs⟩⟩
    _ ≤ 2 * ∑ _y ∈ A, (2*K+1) := Nat.mul_le_mul_left _ (sum_le_sum fun y _ => upper y)
    _ = _ := by simp; ring

open Finset in
set_option maxHeartbeats 900000 in
theorem balanced_chain_entrance_times {α : Type*} [DecidableEq α]
    (s b : ℤ) (s0 : 0 ≤ s) (sb : s ≤ b)
    (Y : ℤ → Finset α) (inc : Monotone Y)
    (size : ∀ t ∈ Icc s b, (Y t).card = t.toNat) :
    (Y b \ Y s).card = (b-s).toNat ∧ ∃ f : α → ℤ, Set.InjOn f (↑(Y b \ Y s)) ∧
      ∀ x ∈ Y b \ Y s, f x ∈ Ioc s b ∧ x ∈ Y (f x) \ Y (f x-1) := by
  classical
  constructor
  · rw [card_sdiff_of_subset (inc sb),size b (by simp [sb]),size s (by simp [sb])]
    omega
  have h (x : α) : ∃ t : ℤ, x ∈ Y b \ Y s → t ∈ Ioc s b ∧ x ∈ Y t \ Y (t-1) := by
    by_cases hx : x ∈ Y b \ Y s
    · let D := (Icc s b).filter fun t => x ∈ Y t
      have ne : D.Nonempty := ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨sb,le_rfl⟩,
        (mem_sdiff.mp hx).1⟩⟩
      let t := D.min' ne
      obtain ⟨it,xt⟩ := mem_filter.mp (show t ∈ D from min'_mem _ ne)
      obtain ⟨st,tb⟩ := mem_Icc.mp it
      have lt : s < t := lt_of_le_of_ne st (by
        intro e
        exact (mem_sdiff.mp hx).2 (e.symm ▸ xt))
      refine ⟨t,fun _ => ⟨mem_Ioc.mpr ⟨lt,tb⟩,mem_sdiff.mpr ⟨xt,?_⟩⟩⟩
      intro xp
      have c : t ≤ t-1 := min'_le D (t-1) (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,by omega⟩,xp⟩)
      omega
    exact ⟨s,fun e => (hx e).elim⟩
  choose f hf using h
  refine ⟨f,?_,hf⟩
  intro x hx y hy eq
  obtain ⟨t,mx⟩ := hf x hx
  have my := (hf y hy).2
  rw [← eq] at my
  obtain ⟨l,u⟩ := mem_Ioc.mp t
  have small : (Y (f x) \ Y (f x-1)).card ≤ 1 := by
    rw [card_sdiff_of_subset (inc (by omega)),size _ (mem_Icc.mpr ⟨l.le,u⟩),
      size _ (mem_Icc.mpr ⟨by omega,by omega⟩)]
    omega
  exact card_le_one_iff.mp small mx my

open Finset in
set_option maxHeartbeats 1400000 in
theorem balanced_chain_edited_steps {α : Type*} [DecidableEq α]
    (s : ℤ) (s0 : 0 ≤ s) (L K : ℕ)
    (Y : ℤ → Finset α) (inc : Monotone Y)
    (Z E U P Q : Finset α)
    (size : ∀ t ∈ Icc s (s+L), (Y t \ E).card = t.toNat)
    (time : Finset α → ℤ) (rank : ∀ t ∈ Icc s (s+L), time (Y t) = t)
    (localEdit : ∀ x ∈ Y (s+L), x ∉ E ↔ x ∉ Z ∧ x ∈ U)
    (near : (P \ (Y s \ Z)).card ≤ K)
    (A : Finset (Finset α))
    (tag : ∀ t ∈ Ioc s (s+L), ∀ x ∈ Y t \ Y (t-1), x ∉ E → x ∉ Q → Y t ∈ A) :
    ∃ D : Finset α, D.card = L ∧ D ⊆ U ∧ (D ∩ P).card ≤ K ∧
      ∃ f : α → Finset α, Set.InjOn f (↑(D \ Q)) ∧
        ∀ x ∈ D \ Q, f x ∈ A ∧ s < time (f x) ∧ time (f x) ≤ s+L ∧
          ((f x \ Z) \ U).card = (f x \ Z).card - (time (f x)).toNat ∧
          (P \ (f x \ Z)).card ≤ K := by
  classical
  let W := fun t => Y t \ E
  have wm : Monotone W := fun t u h => sdiff_subset_sdiff (inc h) (Subset.refl _)
  obtain ⟨length,g,gi,gt⟩ := balanced_chain_entrance_times s (s+L) s0 (by omega) W wm size
  let D := W (s+L) \ W s
  have info (x) (h : x ∈ D) : x ∈ Y (s+L) ∧ x ∉ E ∧ x ∈ U ∧ x ∉ Y s := by
    obtain ⟨hx,hs⟩ := mem_sdiff.mp h
    obtain ⟨y,e⟩ := mem_sdiff.mp hx
    exact ⟨y,e,((localEdit x y).mp e).2,fun xs => hs (mem_sdiff.mpr ⟨xs,e⟩)⟩
  refine ⟨D,by simpa [D] using length,fun x hx => (info x hx).2.2.1,?_,fun x => Y (g x),?_,?_⟩
  · refine le_trans (card_le_card ?_) near
    intro x hx
    obtain ⟨d,p⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨p,fun c => (info x d).2.2.2 (mem_sdiff.mp c).1⟩
  · intro x hx y hy eq
    have a := (mem_sdiff.mp hx).1
    have b := (mem_sdiff.mp hy).1
    apply gi a b
    have c := congrArg time eq
    change time (Y (g x)) = time (Y (g y)) at c
    rw [rank _ (Ioc_subset_Icc_self (gt x a).1),rank _ (Ioc_subset_Icc_self (gt y b).1)] at c
    exact c
  intro x h
  obtain ⟨d,q⟩ := mem_sdiff.mp h
  obtain ⟨it,w⟩ := gt x d
  obtain ⟨l,u⟩ := mem_Ioc.mp it
  have c := Ioc_subset_Icc_self it
  have z := (info x d).2.1
  have step : x ∈ Y (g x) \ Y (g x-1) := by
    obtain ⟨e,h⟩ := mem_sdiff.mp w
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,fun a => h (mem_sdiff.mpr ⟨a,z⟩)⟩
  rw [rank _ c]
  refine ⟨tag _ it _ step z q,l,u,?_,?_⟩
  · have eq : (Y (g x) \ Z) ∩ U = Y (g x) \ E := by
      ext y
      by_cases h : y ∈ Y (g x)
      · simp [h,localEdit y (inc u h)]
      simp [h]
    have e := card_sdiff_add_card_inter (Y (g x) \ Z) U
    rw [eq,size _ c] at e
    dsimp only
    omega
  exact le_trans (card_le_card (sdiff_subset_sdiff (Subset.refl _)
    (sdiff_subset_sdiff (inc l.le) (Subset.refl _)))) near

open Finset in
set_option maxHeartbeats 2500000 in
theorem balanced_chain_finite_pressure {α : Type*} [DecidableEq α]
    (Z : Finset α) (X U : ℤ → Finset α) (mu : Monotone U)
    (G : Finset ℤ) (K L : ℕ) (big : 4*K ≤ L)
    (past : ∀ s ∈ G, 0 ≤ s ∧ X s ⊆ U s)
    (thin : ∀ s ∈ G, ∀ r : ℤ, s+K ≤ r → r ≤ s+L →
      4*((X r \ X s) ∩ U s).card ≤ (r-s).toNat)
    (growth : ∀ s ∈ G, ∀ r ∈ G, s ≤ r → (r-s).toNat ≤ (X r \ X s).card)
    (t : Finset α → ℤ) (d : Finset α → Finset α → ℕ)
    (V W : ℕ → Finset (Finset α)) (inc : ∀ k ≤ L, W k ⊆ V k)
    (f : Finset α → Finset α) (R : Finset α)
    (Q A A' B B' : ℕ) (N : Finset (Finset α)) (near : ∀ y ∈ N, ∀ z ∈ N, d y z ≤ Q) :
    let q := fun k y => ((V k).filter fun z => d y z ≤ Q ∧ t z = t y).card
    let m := fun k y x => (((V k).filter fun z => d y z ≤ Q ∧ x ∈ f z).image t).card
    (∀ s ∈ G, ∃ (Y : ℤ → Finset α) (E : Finset α), Monotone Y ∧
      (∀ u ∈ Icc s (s+L), (Y u \ E).card = u.toNat) ∧
      (∀ u ∈ Icc s (s+L), t (Y u) = u) ∧
      (∀ x ∈ Y (s+L), x ∉ E ↔ x ∉ Z ∧ x ∈ U s) ∧
      (X s \ (Y s \ Z)).card ≤ K ∧
      ∀ u ∈ Ioc s (s+L), ∀ x ∈ Y u \ Y (u-1), x ∉ E → x ∉ X (s+L) →
        ∃ k ≤ L, Y u ∈ W k ∧ Y u ∈ N ∧ x ∈ R ∧ x ∈ f (Y u) ∧
          q k (Y u) ≤ A' ∧ m k (Y u) x ≤ B') →
    G.card * L ≤ 2 * (2*K+1) * ∑ k ∈ range (L+1),
      (A * B * R.card + ((W k).filter fun y => A < q k y ∧ q k y ≤ A').card +
       ∑ y ∈ (W k).filter (fun y => q k y ≤ A), ((f y).filter fun x =>
         B < m k y x ∧ m k y x ≤ B').card) := by
  classical
  intro q m edit
  let C := fun k => (W k).filter fun y => y ∈ N ∧ ∃ x ∈ R, x ∈ f y ∧
      q k y ≤ A' ∧ m k y x ≤ B'
  let T := (range (L+1)).biUnion C
  let cost := fun y : Finset α => (y \ Z).card - (t y).toNat
  have bill : G.card * L ≤ 2 * (2*K+1) * T.card := by
    apply balanced_chain_window_bill X U mu G K L big (fun s h => (past s h).2)
      thin growth T t cost (fun y => y \ Z)
    intro s hs
    obtain ⟨Y,E,mono,size,rank,localE,few,hit⟩ := edit s hs
    refine balanced_chain_edited_steps s (past s hs).1 L K Y mono Z E (U s)
      (X s) (X (s+L)) size t rank localE few T ?_
    intro u hu x hx xe xf
    obtain ⟨k,lk,w,n,a,b,c,e⟩ := hit u hu x hx xe xf
    exact mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_filter.mpr ⟨w,n,x,a,b,c,e⟩⟩
  refine bill.trans (Nat.mul_le_mul_left _ (card_biUnion_le.trans (sum_le_sum ?_)))
  intro k hk
  rcases (C k).eq_empty_or_nonempty with ce|ne
  · simp [ce]
  have existsTag (y : Finset α) : ∃ x, y ∈ C k →
      x ∈ R ∧ x ∈ f y ∧ q k y ≤ A' ∧ m k y x ≤ B' := by
    by_cases h : y ∈ C k
    · obtain ⟨x,hx,rest⟩ := (mem_filter.mp h).2.2
      exact ⟨x,fun _ => ⟨hx,rest⟩⟩
    obtain ⟨z,hz⟩ := ne
    obtain ⟨x,_⟩ := (mem_filter.mp hz).2.2
    exact ⟨x,fun e => (h e).elim⟩
  choose tag ht using existsTag
  refine balanced_chain_rare_targets d t f (V k) (W k) (C k) R tag Q A A' B B'
    (filter_subset _ _) (inc k (Nat.le_of_lt_succ (mem_range.mp hk))) ?_ ht
  intro y hy z hz _
  exact near y (mem_filter.mp hy).2.1 z (mem_filter.mp hz).2.1
