import AFTD.Prelude
import AFTD.Kb.Tcs.RipsFacewiseSkewComparison

/-!
# rips_projection_skew_comparison

Topic: combinatorics   Node: 950fd8d4fa9e

Provenance: helper lemma. Proposed here for OP-4251. See state/campaigns/hypercube_rips_top_parity_basis/specialization.md.

For an orthogonality representation of Y with a fixed isotropic anchor space, suppose that on every new clique the old nonedges have a projected bipartite pairing across a bit. A strict bound on the sum of the old skew cap on the clique and the new skew cap on its link follows if saturation of the projected spans is impossible.
-/

section
open scoped Classical
namespace RipsBudget
noncomputable section
open Finset Module
variable {F : Type*} [Field F] {V H : Type*}
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup H] [Module F H] [FiniteDimensional F H]

theorem tri {ι : Type*} (x : ι → V) (y : ι → Module.Dual F V) (ord : ι → ℕ)
    (ho : Function.Injective ord) (S T : Submodule F V) (hst : S ≤ T)
    (I : Finset ι) (hx : ∀ i ∈ I, x i ∈ T)
    (hs : ∀ i ∈ I, ∀ z ∈ S, y i z = 0)
    (hd : ∀ i ∈ I, y i (x i) ≠ 0)
    (hc : ∀ i ∈ I, ∀ j ∈ I, ord i < ord j → y j (x i) = 0) :
    finrank F S + I.card ≤ finrank F T := by
  induction I using Finset.strongInductionOn generalizing T with
  | _ I ih =>
    by_cases hem : I.Nonempty
    · obtain ⟨j,hj,hmax⟩ := I.exists_max_image ord hem
      let T' := T ⊓ LinearMap.ker (y j)
      have ht : T' < T := lt_of_le_not_ge inf_le_left (fun he => hd j hj ((he (hx j hj)).2))
      have hs' : S ≤ T' := fun z hz => ⟨hst hz,hs j hj z hz⟩
      have hle : I.erase j ⊆ I := erase_subset _ _
      have hm : ∀ i ∈ I.erase j, x i ∈ T' := by
        intro i hi
        exact ⟨hx i (hle hi), hc i (hle hi) j hj (lt_of_le_of_ne (hmax i (hle hi))
          (fun e => (mem_erase.mp hi).1 (ho e)))⟩
      have h := ih (I.erase j) (erase_ssubset hj) T' hs' hm (fun i hi => hs i (hle hi))
        (fun i hi => hd i (hle hi)) (fun i hi k hk => hc i (hle hi) k (hle hk))
      have he := card_erase_add_one hj
      have hlt := Submodule.finrank_lt_finrank_of_lt ht
      omega
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hem] using Submodule.finrank_mono hst

theorem injMap (π : V →ₗ[F] H) (T : Submodule F V)
    (hr : finrank F T ≤ finrank F (T.map π)) :
    Set.InjOn π ↑T := by
  have h := (π.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h
  have hi : Function.Injective (π.domRestrict T) :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  intro x hx y hy e
  exact congrArg Subtype.val (hi (show π.domRestrict T ⟨x,hx⟩ = π.domRestrict T ⟨y,hy⟩ from e))

variable {G : Type*}
abbrev space (A : Submodule F V) (p : G → V) (W : Set G) :=
  A ⊔ Submodule.span F (p '' W)
lemma in_space (A : Submodule F V) (p : G → V) {W : Set G} {x : G} (h : x ∈ W) :
    p x ∈ space A p W :=
  (show Submodule.span F (p '' W) ≤ space A p W from le_sup_right)
    (Submodule.subset_span ⟨_, h,rfl⟩)
lemma space_le {A L : Submodule F V} {p : G → V} {W : Set G}
    (ha : A ≤ L) (hp : ∀ i ∈ W, p i ∈ L) : space A p W ≤ L := by
  apply sup_le ha
  rw [Submodule.span_le]
  rintro _ ⟨i,hi,rfl⟩
  exact hp _ hi
lemma vanish {A : Submodule F V} {p : G → V} {W : Set G} (f : Module.Dual F V)
    (ha : ∀ z ∈ A, f z = 0) (hp : ∀ i ∈ W, f (p i) = 0) :
    ∀ z ∈ space A p W, f z = 0 := by
  have h : space A p W ≤ LinearMap.ker f := space_le (fun z hz => ha z hz) hp
  exact fun _ hz => h hz

theorem isotropic (B : LinearMap.BilinForm F V) (A : Submodule F V) (p : G → V)
    (W : Set G) (haa : A ≤ B.orthogonal A)
    (hap : ∀ i ∈ W, p i ∈ B.orthogonal A)
    (hpa : ∀ i ∈ W, ∀ z ∈ A, B (p i) z = 0)
    (hpp : ∀ i ∈ W, ∀ j ∈ W, B (p i) (p j) = 0) :
    space A p W ≤ B.orthogonal (space A p W) := by
  intro y hy x hx
  apply vanish (B.flip y) _ _ _ hx
  · intro z hz
    exact vanish (B z) (fun w hw => haa hw z hz) (fun i hi => hap i hi z hz) y hy
  · intro i hi
    exact vanish (B (p i)) (hpa i hi) (hpp i hi) y hy

theorem linkBound (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate)
    (A : Submodule F V) (p : G → V) (haa : A ≤ B.orthogonal A)
    (U : Set G) (hap : ∀ i ∈ U, p i ∈ B.orthogonal A) (hpa : ∀ i ∈ U, ∀ z ∈ A, B (p i) z = 0)
    (W : Set G) (hsub : W ⊆ U) (hw : ∀ i ∈ W, ∀ j ∈ W, B (p i) (p j) = 0)
    {k : ℕ} (x y : Fin k → G) (hm : ∀ i, x i ∈ U ∧ y i ∈ U)
    (hxw : ∀ i, ∀ j ∈ W, B (p (x i)) (p j) = 0)
    (hwx : ∀ i, ∀ j ∈ W, B (p j) (p (x i)) = 0)
    (hwy : ∀ i, ∀ j ∈ W, B (p j) (p (y i)) = 0)
    (hxx : ∀ i j, B (p (x i)) (p (x j)) = 0)
    (hd : ∀ i, B (p (x i)) (p (y i)) ≠ 0)
    (hc : ∀ i j, i < j → B (p (x i)) (p (y j)) = 0) :
    2 * (finrank F (space A p W) + k) ≤ finrank F V := by
  let Z := W ∪ Set.range x
  let T := space A p Z
  have ht : space A p W ≤ T :=
    space_le le_sup_left (fun i hi => in_space A p (show i ∈ Z from Or.inl hi))
  have hi : T ≤ B.orthogonal T := by
    have hsu : Z ⊆ U := by
      rintro i (hi|⟨j,rfl⟩)
      · exact hsub hi
      · exact (hm j).1
    apply isotropic B A p Z haa (fun i hi => hap i (hsu hi)) (fun i hi => hpa i (hsu hi))
    rintro i (hi|⟨a,rfl⟩) j (hj|⟨b,rfl⟩)
    · exact hw _ hi _ hj
    · exact hwx _ _ hi
    · exact hxw _ _ hj
    · exact hxx _ _
  have hle := Submodule.finrank_mono hi
  rw [LinearMap.BilinForm.finrank_orthogonal hB] at hle
  have h := tri (fun i => p (x i)) (fun i => B.flip (p (y i))) Fin.val Fin.val_injective
    _ _ ht univ (fun i _ => in_space A p (show x i ∈ Z from Or.inr ⟨i,rfl⟩))
    (fun i _ => vanish (B.flip (p (y i))) (fun z hz => hap _ (hm i).2 z hz) (hwy i))
    (fun i _ => hd i) (fun i _ j _ hij => hc i j hij)
  rw [card_univ, Fintype.card_fin] at h
  omega

theorem orient {k : ℕ} (X : G → G → Prop) (sym : ∀ i j, X i j → X j i)
    (W : Set G) (bit : G → Bool)
    (same : ∀ i ∈ W, ∀ j ∈ W, bit i = bit j → X i j)
    (v w : Fin k → G) (hm : ∀ i, v i ∈ W ∧ w i ∈ W)
    (hp : ∀ i j, X (v i) (v j)) (hd : ∀ i, ¬ X (w i) (v i))
    (hc : ∀ i j, j < i → X (w i) (v j)) :
    ∃ (x y : Fin k → G) (o : Fin k → ℕ), Function.Injective o ∧
      (∀ i, o i ≤ 2*k) ∧
      (∀ i, x i ∈ W ∧ bit (x i) = false ∧ y i ∈ W ∧ bit (y i) = true) ∧
      (∀ i, ¬ X (x i) (y i)) ∧ (∀ i j, o i < o j → X (x i) (y j)) := by
  let x := fun i => if bit (v i) then w i else v i
  let y := fun i => if bit (v i) then v i else w i
  let o := fun i : Fin k => if bit (v i) then 2*k-i.val else i.val
  refine ⟨x,y,o,?_,?_,?_,?_,?_⟩
  · intro i j h
    apply Fin.ext
    unfold o at h
    split_ifs at h <;> omega
  · intro i
    unfold o
    split <;> omega
  · intro i
    have ha : bit (w i) ≠ bit (v i) :=
      fun e => hd i (same _ (hm i).2 _ (hm i).1 e)
    cases he : bit (v i) <;> cases hf : bit (w i) <;> simp [he,hf,x,y,(hm i).1,(hm i).2] at ha ⊢
  · intro i
    unfold x y
    split
    · exact hd i
    · exact fun h => hd i (sym _ _ h)
  · intro i j h
    unfold o at h
    unfold x y
    split_ifs at h ⊢
    · exact hc i j (by omega)
    · omega
    · exact hp _ _
    · exact sym _ _ (hc j i (by omega))

theorem projected {k : ℕ} (X : G → G → Prop) (sym : ∀ i j, X i j → X j i)
    (W : Set G) (bit : G → Bool)
    (same : ∀ i ∈ W, ∀ j ∈ W, bit i = bit j → X i j)
    (π : V →ₗ[F] H) (C : LinearMap.BilinForm F H)
    (A : Submodule F V) (p : G → V) (q : G → H)
    (ha : finrank F (A.map π) = finrank F A)
    (hac : ∀ y ∈ W, bit y = true → ∀ z ∈ A, C (π z) (q y) = 0)
    (hx : ∀ x ∈ W, bit x = false → ∀ y ∈ W, bit y = true →
      (X x y ↔ C (π (p x)) (q y) = 0))
    (v w : Fin k → G) (hm : ∀ i, v i ∈ W ∧ w i ∈ W)
    (hp : ∀ i j, X (v i) (v j)) (hd : ∀ i, ¬ X (w i) (v i))
    (hc : ∀ i j, j < i → X (w i) (v j)) :
    finrank F A + k ≤ finrank F ((space A p {x ∈ W | bit x = false}).map π) ∧
    k ≤ finrank F (Submodule.span F (q '' {x ∈ W | bit x = true})) := by
  obtain ⟨x,y,o,ho,hb,hxy,hne,hlt⟩ := orient X sym W bit same v w hm hp hd hc
  let u := fun i => π (p (x i))
  let z := fun i => q (y i)
  have eq (i j) : X (x i) (y j) ↔ C (u i) (z j) = 0 :=
    hx _ (hxy i).1 (hxy i).2.1 _ (hxy j).2.2.1 (hxy j).2.2.2
  have dg (i) : C (u i) (z i) ≠ 0 := fun e => hne i ((eq i i).mpr e)
  constructor
  · let L := space A p {x ∈ W | bit x = false}
    have hl : A.map π ≤ L.map π := Submodule.map_mono le_sup_left
    have hz (i) (_ : i ∈ univ) : ∀ a ∈ A.map π, C.flip (z i) a = 0 := by
      rintro _ ⟨a,ha',rfl⟩
      exact hac _ (hxy i).2.2.1 (hxy i).2.2.2 a ha'
    have hr := tri u (fun i => C.flip (z i)) o ho _ _ hl univ
      (fun i _ => ⟨p (x i), in_space A p (show x i ∈ {x ∈ W | bit x = false} from
        ⟨(hxy i).1,(hxy i).2.1⟩),rfl⟩) hz (fun i _ => dg i)
      (fun i _ j _ h => (eq i j).mp (hlt i j h))
    rwa [ha, card_univ, Fintype.card_fin] at hr
  · let M := Submodule.span F (q '' {x ∈ W | bit x = true})
    let o' := fun i => 2*k - o i
    have ho' : Function.Injective o' := by
      intro i j h
      apply ho
      have h1 := hb i
      have h2 := hb j
      unfold o' at h
      omega
    have hr := tri z (fun i => C (u i)) o' ho' ⊥ M bot_le univ
      (fun i _ => Submodule.subset_span ⟨y i,(hxy i).2.2,rfl⟩)
      (fun i _ a ha' => by change a = 0 at ha'; rw [ha',map_zero]) (fun i _ => dg i)
      (fun i _ j _ h => (eq j i).mp (hlt j i (by unfold o' at h; omega)))
    simpa using hr

theorem strict {k : ℕ} (X : G → G → Prop) (sym : ∀ i j, X i j → X j i)
    (W : Set G) (bit : G → Bool)
    (same : ∀ i ∈ W, ∀ j ∈ W, bit i = bit j → X i j)
    (π : V →ₗ[F] H) (C : LinearMap.BilinForm F H)
    (A : Submodule F V) (p : G → V) (q : G → H)
    (ha : finrank F (A.map π) = finrank F A)
    (hac : ∀ y ∈ W, bit y = true → ∀ z ∈ A, C (π z) (q y) = 0)
    (hx : ∀ x ∈ W, bit x = false → ∀ y ∈ W, bit y = true →
      (X x y ↔ C (π (p x)) (q y) = 0))
    (hrigid : let T := space A p W
              let L := space A p {x ∈ W | bit x = false}
              let M := Submodule.span F (q '' {x ∈ W | bit x = true})
              L = T → Set.InjOn π ↑T → finrank F T ≤ finrank F A + finrank F M → False)
    (v w : Fin k → G) (hm : ∀ i, v i ∈ W ∧ w i ∈ W)
    (hp : ∀ i j, X (v i) (v j)) (hd : ∀ i, ¬ X (w i) (v i))
    (hc : ∀ i j, j < i → X (w i) (v j)) :
    finrank F A + k < finrank F (space A p W) := by
  let T := space A p W
  let L := space A p {x ∈ W | bit x = false}
  have hle : L ≤ T := space_le le_sup_left (fun i hi => in_space _ _ hi.1)
  obtain ⟨h1,h2⟩ := projected X sym W bit same π C A p q ha hac hx v w hm hp hd hc
  by_contra hfail
  have hlo := Submodule.finrank_map_le π L
  have ht : finrank F T ≤ finrank F A + k := le_of_not_gt hfail
  have e := Submodule.eq_of_le_of_finrank_le hle (ht.trans (h1.trans hlo))
  apply hrigid e
  · apply injMap
    change finrank F T ≤ finrank F (T.map π)
    rw [← e]
    exact (Submodule.finrank_mono hle).trans (ht.trans h1)
  · exact ht.trans (Nat.add_le_add_left h2 _)

end
end RipsBudget
end

section
open scoped Classical
namespace RipsBudget
noncomputable section
open Finset Module RipsCompare
variable {F : Type*} [Field F] {V H : Type*}
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup H] [Module F H] [FiniteDimensional F H]
  {G : Type*} [Fintype G] [LinearOrder G]

theorem budget (Y : G → G → Prop) (sym : ∀ i j, Y i j → Y j i)
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate)
    (A : Submodule F V) (p : G → V) (haa : A ≤ B.orthogonal A)
    (U : Finset G) (hap : ∀ i ∈ U, p i ∈ B.orthogonal A)
    (hpa : ∀ i ∈ U, ∀ z ∈ A, B (p i) z = 0)
    (hy : ∀ i ∈ U, ∀ j ∈ U, Y i j ↔ B (p i) (p j) = 0)
    (W : Finset G) (hsub : W ⊆ U) (hw : face Y W) :
    ∃ b : ℕ, 2 * (finrank F (space A p ↑W) + b) ≤ finrank F V ∧
      cap Y ((U \ W).filter (fun x => ∀ y ∈ W, Y x y)) b := by
  have hface : ∀ i ∈ (↑W : Set G), ∀ j ∈ (↑W : Set G), B (p i) (p j) = 0 :=
    fun i hi j hj => (hy i (hsub hi) j (hsub hj)).mp (hw i hi j hj)
  let d := finrank F (space A p ↑W)
  have hd : 2*d ≤ finrank F V := by
    have hi := isotropic B A p ↑W haa (fun i hi => hap i (hsub hi))
      (fun i hi => hpa i (hsub hi)) hface
    have h := Submodule.finrank_mono hi
    rw [LinearMap.BilinForm.finrank_orthogonal hB] at h
    unfold d
    omega
  refine ⟨finrank F V / 2 - d,by change 2 * (d + _) ≤ _; omega,?_⟩
  intro k x y hm hp hdiag hcross
  have hxu i := (mem_sdiff.mp (mem_filter.mp (hm i).1).1).1
  have hyu i := (mem_sdiff.mp (mem_filter.mp (hm i).2).1).1
  have h := linkBound B hB A p haa ↑U hap hpa ↑W hsub hface x y
    (fun i => ⟨hxu i,hyu i⟩)
    (fun i j hj => (hy _ (hxu i) _ (hsub hj)).mp ((mem_filter.mp (hm i).1).2 _ hj))
    (fun i j hj => (hy _ (hsub hj) _ (hxu i)).mp (sym _ _ ((mem_filter.mp (hm i).1).2 _ hj)))
    (fun i j hj => (hy _ (hsub hj) _ (hyu i)).mp (sym _ _ ((mem_filter.mp (hm i).2).2 _ hj)))
    (fun i j => (hy _ (hxu i) _ (hxu j)).mp (hp _ _))
    (fun i he => hdiag i (sym _ _ ((hy _ (hxu i) _ (hyu i)).mpr he)))
    (fun i j hij => (hy _ (hxu i) _ (hyu j)).mp (sym _ _ (hcross _ _ hij)))
  change 2 * (d+k) ≤ _ at h
  omega

theorem comparison (N : ℕ) (X Y : G → G → Prop)
    (xs : ∀ i j, X i j → X j i) (ys : ∀ i j, Y i j → Y j i)
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate)
    (A : Submodule F V) (p : G → V) (haa : A ≤ B.orthogonal A)
    (hdim : finrank F V ≤ 2 * (N + finrank F A))
    (U : Finset G) (hap : ∀ i ∈ U, p i ∈ B.orthogonal A)
    (hpa : ∀ i ∈ U, ∀ z ∈ A, B (p i) z = 0)
    (hy : ∀ i ∈ U, ∀ j ∈ U, Y i j ↔ B (p i) (p j) = 0)
    (bit : G → Bool)
    (same : ∀ i ∈ U, ∀ j ∈ U, Y i j → bit i = bit j → X i j)
    (π : V →ₗ[F] H) (C : LinearMap.BilinForm F H) (q : G → H)
    (ha : finrank F (A.map π) = finrank F A)
    (hac : ∀ y ∈ U, bit y = true → ∀ z ∈ A, C (π z) (q y) = 0)
    (hx : ∀ x ∈ U, bit x = false → ∀ y ∈ U, bit y = true → Y x y →
      (X x y ↔ C (π (p x)) (q y) = 0))
    (hrigid : ∀ W ⊆ U, face Y W → ¬ face X W →
              let T := space A p ↑W
              let L := space A p {x ∈ (↑W : Set G) | bit x = false}
              let M := Submodule.span F (q '' {x ∈ (↑W : Set G) | bit x = true})
              L = T → Set.InjOn π ↑T → finrank F T ≤ finrank F A + finrank F M → False) :
    ∀ W ⊆ U, face Y W → ¬ face X W →
      ∃ a b : ℕ, a + b < N ∧ cap X W a ∧
        cap Y ((U \ W).filter (fun x => ∀ y ∈ W, Y x y)) b := by
  intro W hs hw hn
  obtain ⟨b,hb,hyb⟩ := budget Y ys B hB A p haa U hap hpa hy W hs hw
  have ha' : ∀ (k : ℕ) (v w : Fin k → G),
      (∀ i, v i ∈ W ∧ w i ∈ W) → (∀ i j, X (v i) (v j)) →
      (∀ i, ¬ X (w i) (v i)) → (∀ i j, j < i → X (w i) (v j)) →
      finrank F A + k < finrank F (space A p ↑W) := by
    intro k v w
    apply strict X xs ↑W bit (fun i hi j hj => same _ (hs hi) _ (hs hj) (hw i hi j hj))
      π C A p q ha (fun y hy' => hac _ (hs hy'))
      (fun x hx' hxb y hy' hyb' => hx _ (hs hx') hxb _ (hs hy') hyb' (hw x hx' y hy'))
      (hrigid W hs hw hn) v w
  have h0 := ha' 0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0)
  refine ⟨finrank F (space A p ↑W) - finrank F A - 1,b,by omega,?_,hyb⟩
  intro k v w hm hp hd hc
  have := ha' k v w hm hp hd hc
  omega

end
end RipsBudget
end

open RipsBudget RipsCompare Finset Module in
open scoped Classical in
theorem rips_projection_skew_comparison {F : Type*} [Field F] {V H : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup H] [Module F H] [FiniteDimensional F H]
    {G : Type*} [Fintype G] [LinearOrder G]
    (N : ℕ) (X Y : G → G → Prop)
    (xs : ∀ i j, X i j → X j i) (ys : ∀ i j, Y i j → Y j i)
    (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate)
    (A : Submodule F V) (p : G → V) (haa : A ≤ B.orthogonal A)
    (hdim : finrank F V ≤ 2 * (N + finrank F A))
    (U : Finset G) (hap : ∀ i ∈ U, p i ∈ B.orthogonal A)
    (hpa : ∀ i ∈ U, ∀ z ∈ A, B (p i) z = 0)
    (hy : ∀ i ∈ U, ∀ j ∈ U, Y i j ↔ B (p i) (p j) = 0)
    (bit : G → Bool)
    (same : ∀ i ∈ U, ∀ j ∈ U, Y i j → bit i = bit j → X i j)
    (π : V →ₗ[F] H) (C : LinearMap.BilinForm F H) (q : G → H)
    (ha : finrank F (A.map π) = finrank F A)
    (hac : ∀ y ∈ U, bit y = true → ∀ z ∈ A, C (π z) (q y) = 0)
    (hx : ∀ x ∈ U, bit x = false → ∀ y ∈ U, bit y = true → Y x y →
      (X x y ↔ C (π (p x)) (q y) = 0))
    (hrigid : ∀ W ⊆ U, face Y W → ¬ face X W →
              let T := space A p ↑W
              let L := space A p {x ∈ (↑W : Set G) | bit x = false}
              let M := Submodule.span F (q '' {x ∈ (↑W : Set G) | bit x = true})
              L = T → Set.InjOn π ↑T → finrank F T ≤ finrank F A + finrank F M → False) :
    ∀ W ⊆ U, face Y W → ¬ face X W →
      ∃ a b : ℕ, a + b < N ∧ cap X W a ∧
        cap Y ((U \ W).filter (fun x => ∀ y ∈ W, Y x y)) b := by
  exact RipsBudget.comparison N X Y xs ys B hB A p haa hdim U hap hpa hy bit same π C q ha hac hx hrigid
