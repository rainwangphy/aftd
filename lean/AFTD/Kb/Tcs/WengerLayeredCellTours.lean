import AFTD.Prelude
import AFTD.Kb.Tcs.WengerCoarseTour
import AFTD.Kb.Tcs.CommonComplementLayeredTours

/-!
# wenger_layered_cell_tours

Topic: graphs   Node: dd44b180e1b0

Provenance: helper lemma. OP-4398, extension fields, arXiv:2612.38329 (7).

Use the projected words in an invariant quotient over a field of characteristic p. Suppose the subgroups H at projected levels generate the vertical subgroup V and admit a common complement D inside V. A fine cell with representative s at a projected level consists of the words whose bases differ from s by an element of the corresponding H. Assume each such cell has S words. Then the total number of words is m times |D| times S for some positive m. For each power p^j at most |D| there is a directed tour of m times p^j disjoint cells. Each link has a witness that adds a multiple of the moment vector at the current word level.
-/

namespace WGCoarse
lemma size {X I : Type*} [Finite I] [Finite X] (S : ℕ) (P : I → X → Prop)
    (uniform : ∀ i, Nat.card {x // P i x}=S)
    (cover : ∀ x, ∃ i, P i x)
    (sep : ∀ i j x, P i x → P j x → i=j) : Nat.card I * S = Nat.card X := by
  classical
  let := Fintype.ofFinite I
  let f : (Σ i, {x // P i x}) → X := fun t => t.2.val
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨i,h⟩ := cover x
    exact ⟨⟨i,x,h⟩,rfl⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ e
    change x=y at e
    subst y
    obtain rfl := sep i j x hx hy
    rfl
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩),Nat.card_sigma]
  simp [uniform,Nat.card_eq_fintype_card]

variable {F : Type*} [Field F] {n : ℕ}
abbrev Cell (l : F →+ F) (H : F → AddSubgroup (Fin (n+1) → F))
    (s x : Fin (n+1) → F) := base l x - s ∈ H (s 0)

lemma base_shift (l : F →+ F) (x z : Fin (n+1) → F) (hz : z 0=0) :
    base l (x+z)=base l x + z := by
  simp only [base,Pi.add_apply,hz,add_zero]
  abel

end WGCoarse

open WGCoarse in
theorem wenger_layered_cell_tours (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (n : ℕ) (hn : n+1 ≤ Fintype.card F)
    (l : F →+ F) (hl : ∀ t, l (l t) = l t) (V D : AddSubgroup (Fin (n+1) → F))
    (hz : ∀ x ∈ V, x 0=0) (hs : ∀ a : F, ∀ x ∈ V, shear n a x ∈ V)
    (hd : D ≤ V) (H : F → AddSubgroup (Fin (n+1) → F))
    (inside : ∀ a, l a=a → H a ≤ V)
    (gen : ∀ U : AddSubgroup (Fin (n+1) → F), (∀ a, l a=a → H a ≤ U) → V ≤ U)
    (splitV : ∀ a, l a=a → ∀ z ∈ V, ∃ d : D, d.val - z ∈ H a)
    (dis : ∀ a, l a=a → ∀ d : D, d.val ∈ H a → d=0)
    (S : ℕ) (uniform : ∀ x : Fin (n+1) → F, l (x 0)=x 0 → Nat.card {y // Cell l H x y}=S) :
    ∃ m : ℕ, 0 < m ∧ m * Nat.card D * S = (Fintype.card F)^(n+1) ∧
      ∀ j : ℕ, p^j ≤ Nat.card D →
        ∃ t : ℕ → Fin (n+1) → F, t (m*p^j)=t 0 ∧
          (∀ i < m*p^j, l (t i 0) = t i 0) ∧
          (∀ i < m*p^j, ∀ k < m*p^j, ∀ y, Cell l H (t i) y → Cell l H (t k) y → i=k) ∧
          ∀ i < m*p^j, ∃ (x : Fin (n+1) → F) (a : F), Cell l H (t i) x ∧ Cell l H (t (i+1)) (x + a • v n (x 0)) := by
  classical
  obtain ⟨m,s,hm,cl,norm,sep,cov,arcs⟩ := wenger_coarse_tour F p n hn l hl V hz hs
  let W := Fin (n+1) → F
  let z (i : ℕ) (d : D) := s i + d.val
  have coord (i : ℕ) (d : D) : z i d 0 = s i 0 := by simp [z,hz _ (hd d.property)]
  have fix (i : ℕ) (hi : i < m) (d : D) : l (z i d 0) = z i d 0 := by
    rw [coord,norm i hi]
  have shadow (i : ℕ) (hi : i < m) (d : D) (y : W) (h : Cell l H (z i d) y) :
      base l y - s i ∈ V := by
    simpa only [z,sub_add_eq_sub_sub,sub_add_cancel] using
      V.add_mem (inside _ (fix i hi d) h) (hd d.property)
  have unique (i : ℕ) (hi : i < m) (k : ℕ) (hk : k < m) (d e : D) (y : W)
      (h : Cell l H (z i d) y) (h' : Cell l H (z k e) y) : i=k ∧ d=e := by
    have eq : i=k := sep i hi k hk (by
      simpa only [sub_sub_sub_cancel_left] using V.sub_mem (shadow k hk e y h') (shadow i hi d y h))
    subst k
    refine ⟨rfl,sub_eq_zero.mp (dis _ (norm i hi) (d-e) ?_)⟩
    unfold Cell at h h'
    rw [coord] at h h'
    change d.val-e.val ∈ H (s i 0)
    simpa only [z,sub_sub_sub_cancel_left,add_sub_add_left_eq_sub] using (H _).sub_mem h' h
  have full (y : W) : ∃ r : Fin m × D, Cell l H (z r.1.val r.2) y := by
    obtain ⟨i,hi,h⟩ := cov y
    obtain ⟨d,h'⟩ := splitV _ (norm i hi) _ (V.neg_mem h)
    refine ⟨(⟨i,hi⟩,d),?_⟩
    change base l y - z i d ∈ H (z i d 0)
    rw [coord]
    convert (H _).neg_mem h' using 1
    unfold z
    abel
  refine ⟨m,hm,?_,?_⟩
  · have eq := size S (fun r : Fin m × D => Cell l H (z r.1.val r.2))
      (fun r => uniform _ (fix _ r.1.isLt r.2)) full (by
        rintro ⟨i,d⟩ ⟨k,e⟩ y h h'
        obtain ⟨u,rfl⟩ := unique _ i.isLt _ k.isLt d e y h h'
        rw [Fin.ext u])
    rw [Nat.card_prod,Nat.card_fin,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := F)] at eq
    exact eq
  intro j hj
  let B (i : ℕ) := H (s i 0)
  have inc (i : ℕ) (hi : i < m) : B i ≤ V := inside _ (norm i hi)
  have gen' (U : AddSubgroup W) (hU : ∀ i < m, B i ≤ U) : V ≤ U := by
    apply gen
    intro a ha
    let y : Fin (n+1) → F := fun _ => a
    obtain ⟨i,hi,h⟩ := cov y
    have e := hz _ h
    rw [Pi.sub_apply,base_level,show y 0=a from rfl,ha,sub_eq_zero] at e
    rw [← e]
    exact hU i hi
  have step (i : ℕ) (hi : i < m) : s ((i+1)%m)=s (i+1) := by
    by_cases lt : i+1 < m
    · rw [Nat.mod_eq_of_lt lt]
    rw [show i+1=m by omega,Nat.mod_self,cl]
  have pair (i : ℕ) : ∃ (x : Fin (n+1) → F) (a : F), i < m → base l x - s i ∈ V ∧
      base l (x + a • v n (x 0)) - s ((i+1)%m) ∈ V := by
    by_cases hi : i < m
    · obtain ⟨x,a,hx,hy⟩ := arcs i hi
      refine ⟨x,a,fun _ => ⟨?_,?_⟩⟩
      · simpa using V.neg_mem hx
      · rw [step i hi]
        simpa using V.neg_mem hy
    exact ⟨0,0,fun h => (hi h).elim⟩
  choose x a hp using pair
  let y (i : ℕ) := x i + a i • v n (x i 0)
  have tors (w : W) : p • w=0 := by
    funext t
    simp [nsmul_eq_mul]
  obtain ⟨r,rc,ri,rh⟩ := common_complement_layered_tours p m hm tors D V hd B inc gen'
    (fun i hi => splitV _ (norm i hi)) (dis _ (norm 0 hm))
    (fun i => base l (x i) - s i) (fun i => base l (y i) - s ((i+1)%m))
    (fun i hi => (hp i hi).1) (fun i hi => (hp i hi).2) j hj
  refine ⟨fun i => z (i%m) (r i),by simp [rc],fun i _ => fix _ (Nat.mod_lt i hm) _,?_,?_⟩
  · intro i hi k hk w h h'
    obtain ⟨e,f⟩ := unique _ (Nat.mod_lt i hm) _ (Nat.mod_lt k hm) (r i) (r k) w h h'
    exact ri hi hk (Prod.ext e f)
  · intro i hi
    obtain ⟨u,hu,hx,hy⟩ := rh i hi
    have zero := hz _ hu
    refine ⟨x (i%m)+u,a (i%m),?_,?_⟩
    · unfold Cell
      dsimp only
      rw [coord,base_shift _ _ _ zero]
      unfold B at hx
      convert hx using 1
      unfold z
      abel
    · unfold Cell
      dsimp only
      have e : x (i%m) + u + a (i%m) • v n ((x (i%m)+u) 0) = y (i%m)+u := by
        rw [Pi.add_apply,zero,add_zero]
        unfold y
        abel
      rw [coord,e,base_shift _ _ _ zero]
      unfold B at hy
      rw [Nat.mod_add_mod] at hy
      convert hy using 1
      unfold z
      abel
