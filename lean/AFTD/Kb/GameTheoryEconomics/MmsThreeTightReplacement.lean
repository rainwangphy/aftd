import AFTD.Prelude

/-!
# mms_three_tight_replacement

Topic: fair_division   Node: 861b20b40733

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 Lemma 3 and arXiv:2612.31277 §4. Tight replacement after keeping a whole class in reserve. Experiment 80142.

Consider arbitrary winning predicates on finite sets, a finite pool M, and at least three colors. Each color has pairwise disjoint classes. No three different colors have disjoint wins in the pool. For every two disjoint wins of different colors in the pool and every third color, the intersections of their union with two distinct classes of the third color both win for it. Then there cannot be three disjoint wins in the pool with two of one color and one of another.
-/

namespace MmsTight
open Finset
variable {α ι : Type} [DecidableEq α] {W : ι → Finset α → Prop} {G : Finset α}
    {i j k : ι} {S T U : Finset α}

def State (W : ι → Finset α → Prop) (G : Finset α) (i j : ι) (S : Finset α) : Prop :=
  ∃ T U, W i S ∧ W i T ∧ W j U ∧ Disjoint S T ∧ Disjoint S U ∧ Disjoint T U ∧
    S ∪ (T ∪ U) ⊆ G

lemma State.swap (a : State W G i j S) :
    ∃ T, State W G i j T ∧ Disjoint S T := by
  obtain ⟨T,U,s,t,u,d,e,f,h⟩ := a
  exact ⟨T,⟨S,U,t,s,u,d.symm,f,e,by rw [union_left_comm]; exact h⟩,d⟩

lemma State.sub (a : State W G i j S) : S ⊆ G := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := a
  exact subset_union_left.trans h

lemma State.win (a : State W G i j S) : W i S := by
  obtain ⟨_,_,w,_⟩ := a
  exact w

lemma State.tight (a : State W G i j S)
    (mn : ∀ P ⊆ G, ∀ x y V, x ≠ y → State W P x y V → G ⊆ P)
    (ij : i ≠ j) (w : W i T) (ts : T ⊆ S) : S ⊆ T := by
  obtain ⟨A,B,_,u,v,d,e,f,h⟩ := a
  have h' := mn (T ∪ (A ∪ B)) ((union_subset_union ts (Subset.refl _)).trans h) i j T ij
    ⟨A,B,w,u,v,Disjoint.mono_left ts d,Disjoint.mono_left ts e,f,Subset.rfl⟩
  intro z hz
  exact (mem_union.mp (h' (h (mem_union_left _ hz)))).resolve_right
    (disjoint_left.mp (disjoint_union_right.mpr ⟨d,e⟩) hz)

lemma swing {A B C S : Finset α} {z : α} (za : z ∈ A) (zb : z ∈ B) (zc : z ∈ C)
    (off : Disjoint S A) :
    let f := fun X : Finset α => A \ (C \ (B \ X))
    f (f S) ⊆ f S ∧ ¬ f S ⊆ f (f S) := by
  dsimp only
  constructor
  · intro x hx
    have h : x ∈ S → x ∉ A := fun e => disjoint_left.mp off e
    simp only [mem_sdiff] at hx ⊢
    tauto
  · intro h
    have n : z ∉ S := fun e => disjoint_left.mp off e za
    have g := @h z
    simp [za,zb,zc,n] at g

end MmsTight

open MmsTight Finset

theorem mms_three_tight_replacement {α ι β : Type} [DecidableEq α]
    (W : ι → Finset α → Prop) (C : ι → β → Finset α) (M : Finset α)
    (dc : ∀ i, Pairwise fun a b => Disjoint (C i a) (C i b))
    (stop : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ∀ S T U, S ⊆ M → T ⊆ M → U ⊆ M → W i S → W j T → W k U →
      Disjoint S T → Disjoint S U → Disjoint T U → False)
    (replace : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ∀ S T, S ⊆ M → T ⊆ M → W i S → W j T → Disjoint S T →
      ∃ a b, a ≠ b ∧ W k (C k a ∩ (S ∪ T)) ∧ W k (C k b ∩ (S ∪ T)))
    (i j k : ι) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (S T U : Finset α) (s : S ⊆ M) (t : T ⊆ M) (u : U ⊆ M)
    (ws : W i S) (wt : W i T) (wu : W j U)
    (st : Disjoint S T) (su : Disjoint S U) (tu : Disjoint T U) : False := by
  classical
  let H := fun P => ∃ a b R, a ≠ b ∧ State W P a b R
  let L := M.powerset.filter H
  have init : M ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    i,j,S,ij,T,U,ws,wt,wu,st,su,tu,union_subset s (union_subset t u)⟩
  obtain ⟨G,g,least⟩ := exists_min_image L Finset.card ⟨M,init⟩
  have gm := mem_powerset.mp (mem_filter.mp g).1
  have mn : ∀ P ⊆ G, ∀ x y V, x ≠ y → State W P x y V → G ⊆ P := by
    intro P p x y V ne a
    exact (eq_of_subset_of_card_le p (least P (mem_filter.mpr
      ⟨mem_powerset.mpr (p.trans gm),x,y,V,ne,a⟩))).symm.subset
  obtain ⟨x,y,V,xy,a⟩ := (mem_filter.mp g).2
  obtain ⟨r,xr,yr⟩ : ∃ r, x ≠ r ∧ y ≠ r := by
    by_cases h : x = i
    · subst x
      by_cases e : y = j
      · exact ⟨k,ik,e ▸ jk⟩
      exact ⟨j,ij,e⟩
    by_cases e : y = i
    · subst y
      by_cases f : x = j
      · exact ⟨k,f ▸ jk,ik⟩
      exact ⟨j,f,ij⟩
    exact ⟨i,h,e⟩
  have step {p q l : ι} {A : Finset α} (pq : p ≠ q) (pl : p ≠ l) (ql : q ≠ l)
      (a : State W G p q A) :
      ∃ b c, b ≠ c ∧ State W G l p ((G ∩ C l b) \ A) ∧
        State W G l p ((G ∩ C l c) \ A) ∧
        G \ A ⊆ C l b ∪ C l c := by
    obtain ⟨B,D,w,v,h,d,e,f,g'⟩ := a
    have gg := (union_subset_iff.mp g').2
    obtain ⟨b,c,ne,hb,hc⟩ := replace p q l pq pl ql B D
      ((union_subset_iff.mp gg).1.trans gm) ((union_subset_iff.mp gg).2.trans gm) v h f
    let P := C l b ∩ (B ∪ D)
    let Q := C l c ∩ (B ∪ D)
    have pp : P ⊆ B ∪ D := inter_subset_right
    have qq : Q ⊆ B ∪ D := inter_subset_right
    have ad := disjoint_union_right.mpr ⟨d,e⟩
    have f' : Disjoint P Q := Disjoint.mono inter_subset_left inter_subset_left (dc l ne)
    have pg : A ∪ (P ∪ Q) ⊆ G :=
      union_subset (union_subset_iff.mp g').1 ((union_subset pp qq).trans gg)
    have ap : Disjoint A P := Disjoint.mono_right pp ad
    have aq : Disjoint A Q := Disjoint.mono_right qq ad
    have v1 : State W (A ∪ (P ∪ Q)) l p P :=
      ⟨Q,A,hb,hc,w,f',ap.symm,aq.symm,by rw [← union_assoc,union_comm (P ∪ Q)]⟩
    have cover := mn _ pg _ _ _ pl.symm v1
    have eq : G \ A = B ∪ D := by
      apply Subset.antisymm
      · intro z hz
        exact union_subset pp qq ((mem_union.mp (cover (mem_sdiff.mp hz).1)).resolve_left (mem_sdiff.mp hz).2)
      · intro z hz
        exact mem_sdiff.mpr ⟨gg hz,disjoint_left.mp ad.symm hz⟩
    have eq' (m) : (G ∩ C l m) \ A = C l m ∩ (B ∪ D) := by
      rw [← eq]
      ext z
      simp only [mem_sdiff,mem_inter]
      tauto
    refine ⟨b,c,ne,?_,?_,?_⟩
    · rw [eq']
      exact ⟨Q,A,hb,hc,w,f',ap.symm,aq.symm, by
        change P ∪ (Q ∪ A) ⊆ G
        rw [← union_assoc,union_comm (P ∪ Q)]
        exact pg⟩
    · rw [eq']
      exact ⟨P,A,hc,hb,w,f'.symm,aq.symm,ap.symm,by
        change Q ∪ (P ∪ A) ⊆ G
        rw [← union_assoc,union_comm Q P,union_comm (P ∪ Q)]
        exact pg⟩
    · intro z hz
      rcases mem_union.mp ((mem_union.mp (cover (mem_sdiff.mp hz).1)).resolve_left (mem_sdiff.mp hz).2) with b|c
      · exact mem_union_left _ (mem_inter.mp b).1
      · exact mem_union_right _ (mem_inter.mp c).1
  have get {p q l : ι} {A : Finset α} (pq : p ≠ q) (pl : p ≠ l) (ql : q ≠ l)
      (a : State W G p q A) {z : α} (zg : z ∈ G) :
      ∃ b, z ∈ C l b ∧ State W G l p ((G ∩ C l b) \ A) := by
    have outside {D : Finset α} (v : State W G p q D) (zd : z ∉ D) :
        ∃ b, z ∈ C l b ∧ State W G l p ((G ∩ C l b) \ D) := by
      obtain ⟨b,c,_,u,v,h⟩ := step pq pl ql v
      rcases mem_union.mp (h (mem_sdiff.mpr ⟨zg,zd⟩)) with e|e
      · exact ⟨b,e,u⟩
      · exact ⟨c,e,v⟩
    by_cases h : z ∈ A
    · obtain ⟨D,v,ad⟩ := a.swap
      obtain ⟨b,zb,w⟩ := outside v (disjoint_left.mp ad h)
      obtain ⟨c,d,_,u,v,h'⟩ := step pq pl ql a
      by_cases e : b = c
      · exact ⟨c,e ▸ zb,u⟩
      by_cases f : b = d
      · exact ⟨d,f ▸ zb,v⟩
      have sub : (G ∩ C l b) \ D ⊆ A := by
        intro t ht
        have ⟨tg,tb⟩ := mem_inter.mp (mem_sdiff.mp ht).1
        by_contra n
        exact (disjoint_left.mp (disjoint_union_right.mpr ⟨dc l e,dc l f⟩) tb)
          (h' (mem_sdiff.mpr ⟨tg,n⟩))
      obtain ⟨B,L,_,bw,lw,ab,al,bl,bg⟩ := a
      have p' := union_subset_iff.mp (union_subset_iff.mp bg).2
      exact (stop p q l pq pl ql B L _ (p'.1.trans gm) (p'.2.trans gm)
        (w.sub.trans gm) bw lw w.win bl (Disjoint.mono_right sub ab.symm)
        (Disjoint.mono_right sub al.symm)).elim
    exact outside a h
  obtain ⟨z,zg⟩ : G.Nonempty := by
    by_contra h
    have no := not_nonempty_iff_eq_empty.mp h
    obtain ⟨_,_,_,f,_⟩ := step xy xr yr a
    have ze {A : Finset α} (s : A ⊆ G) : A = ∅ := by simpa [no] using s
    obtain ⟨B,H,_,v,w,_,_,_,g'⟩ := a
    have g'' := union_subset_iff.mp (union_subset_iff.mp g').2
    apply stop x y r xy xr yr ∅ ∅ ∅ (empty_subset _) (empty_subset _) (empty_subset _)
    · exact ze g''.1 ▸ v
    · exact ze g''.2 ▸ w
    · simpa [no] using f.win
    all_goals simp
  obtain ⟨b,zb,f⟩ := get xy xr yr a zg
  obtain ⟨c,zc,h⟩ := get xr.symm yr.symm xy f zg
  obtain ⟨d,zd,l⟩ := get yr xy.symm xr.symm h zg
  have go {p q m : ι} {A : Finset α} (pq : p ≠ q) (pm : p ≠ m) (qm : q ≠ m)
      (w : State W G p q A) {e : β} (ze : z ∈ C m e) : State W G m p ((G ∩ C m e) \ A) := by
    obtain ⟨e',ze',w'⟩ := get pq pm qm w zg
    by_cases eq : e' = e
    · exact eq ▸ w'
    exact (disjoint_left.mp (dc m eq) ze' ze).elim
  obtain ⟨e,f',ne,he,hf,_⟩ := step yr xy.symm xr.symm h
  obtain ⟨R,rw',off⟩ : ∃ R, State W G x y R ∧ Disjoint R (G ∩ C x d) := by
    by_cases q : e = d
    · exact ⟨_,hf,Disjoint.mono (sdiff_subset.trans inter_subset_right)
        inter_subset_right (dc x (by exact q ▸ ne.symm))⟩
    exact ⟨_,he,Disjoint.mono (sdiff_subset.trans inter_subset_right)
      inter_subset_right (dc x q)⟩
  let F := fun P => (G ∩ C x d) \ ((G ∩ C y c) \ ((G ∩ C r b) \ P))
  have move {P} (w : State W G x y P) : State W G x y (F P) :=
    go yr xy.symm xr.symm (go xr.symm yr.symm xy (go xy xr yr w zb) zc) zd
  have bad := swing (mem_inter.mpr ⟨zg,zd⟩) (mem_inter.mpr ⟨zg,zb⟩)
    (mem_inter.mpr ⟨zg,zc⟩) off
  exact bad.2 ((move rw').tight mn xy (move (move rw')).win bad.1)
