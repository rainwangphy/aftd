import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056EdistEqHammingDist
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered

/-!
# op1056_systematic_blocked_fibre

Topic: combinatorics   Node: 3cd66db04138

Provenance: helper lemma. OP-1056, well-covered powers of Cartesian products, https://arxiv.org/html/2611.03956 §5.2.

Let I be information coordinates in a mixed Hamming graph and j a remaining coordinate with minimum alphabet size among the remaining coordinates. All alphabets have at least two letters and a j is at most the sum of a i−1 over I. If every information word is encoded faithfully with Hamming distance greater than t−|I| between distinct codewords, then the graph power at t−|I| is not well-covered.
-/

theorem op1056_systematic_blocked_fibre (t : ℕ) (a : Fin t → ℕ) (ha : ∀ i,2≤a i)
    (I : Finset (Fin t)) (j : Fin t) (hj : j∉I)
    (hsmall : ∀ i∉I,a j≤a i) (hfail : a j≤∑ i∈I,(a i-1))
    (F : ((i : I) → Fin (a i.val)) → ((i : Fin t) → Fin (a i)))
    (hF : ∀ x (i : I),F x i.val=x i)
    (hsep : ∀ x y,x≠y → t-I.card<hammingDist (F x) (F y)) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-I.card)) := by
  classical
  let P := (i : I) → Fin (a i.val)
  let W := (i : Fin t) → Fin (a i)
  let K := Iᶜ
  let d := t-I.card
  have hk : K.card=d := by simp [K,d,Finset.card_compl]
  let G := simple_graph_power (cartesian_product_complete_graphs a) d
  let π (w : W) (i : I) := w i.val
  let bad (w z : W) := Finset.univ.filter (fun i => w i≠z i)
  have adj (w z : W) : G.Adj w z ↔ w≠z ∧ (bad w z).card≤d := by
    change (w≠z ∧ (cartesian_product_complete_graphs a).edist w z≤(d:ℕ∞)) ↔ _
    rw [op1056_edist_eq_hamming_dist]
    simp [bad,hammingDist]
  have same (w z : W) (e : π w=π z) : (bad w z).card≤d := by
    rw [←hk]; apply Finset.card_le_card
    intro i hi; apply Finset.mem_compl.mpr
    intro h; exact (Finset.mem_filter.mp hi).2 (congrFun e ⟨i,h⟩)
  let base (i : I) : Fin (a i.val) := ⟨0,by have := ha i.val; omega⟩
  let A := (Σ i : I,Fin (a i.val-1))
  have hA : a j≤Fintype.card A := by
    change a j≤Fintype.card (Σ i : I,Fin (a i.val-1))
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    rw [I.sum_coe_sort (fun i => a i-1)]; exact hfail
  let tag (l : Fin (a j)) := (Fintype.equivFin A).symm (Fin.castLE hA l)
  have htag : Function.Injective tag := by
    intro l k e; have hh := (Fintype.equivFin A).symm.injective e
    apply Fin.ext; exact congrArg (fun z : Fin (Fintype.card A) => z.val) hh
  let neighbor (p : A) (i : I) : Fin (a i.val) :=
    if h : i=p.1 then ⟨p.2.val+1,by have := p.2.isLt; have := ha i.val; subst i; omega⟩ else base i
  have hnz (p : A) : (neighbor p p.1).val≠0 := by simp [neighbor]
  have hneigh : Function.Injective neighbor := by
    rintro ⟨i,u⟩ ⟨k,v⟩ h
    have hi : i=k := by
      by_contra hne
      have hh := congrArg Fin.val (congrFun h i)
      simp [neighbor,hne,base] at hh
    subst k
    have hh := congrArg Fin.val (congrFun h i)
    have huv : u=v := by apply Fin.ext; simpa [neighbor] using hh
    subst v; rfl
  let w (l : Fin (a j)) (i : Fin t) : Fin (a i) :=
    if h : i∈I then neighbor (tag l) ⟨i,h⟩ else ⟨l.val,l.isLt.trans_le (hsmall i h)⟩
  have wp (l : Fin (a j)) : π (w l)=neighbor (tag l) := by funext i; simp [π,w,i.property]
  have notbase (l : Fin (a j)) : π (w l)≠base := by
    intro hh; rw [wp] at hh
    exact hnz (tag l) (congrArg Fin.val (congrFun hh (tag l).1))
  have wsep (l k : Fin (a j)) (hne : l≠k) : d<(bad (w l) (w k)).card := by
    rw [←hk]; apply Finset.card_lt_card
    have sub : K⊆bad (w l) (w k) := by
      intro i hi; have h : i∉I := Finset.mem_compl.mp hi
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      intro e; apply hne; apply Fin.ext
      simpa [w,h] using congrArg Fin.val e
    apply (Finset.ssubset_iff_of_subset sub).mpr
    have ne : π (w l)≠π (w k) := by rw [wp,wp]; exact hneigh.ne (htag.ne hne)
    obtain ⟨i,hi⟩ : ∃ i,π (w l) i≠π (w k) i := by by_contra! h; exact ne (funext h)
    exact ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,by simpa [K] using i.property⟩
  have block (z : W) (hz : π z=base) : (bad z (w (z j))).card≤d := by
    let l := z j
    let i₀ := (tag l).1.val
    have sub : bad z (w l) ⊆ insert i₀ (K.erase j) := by
      intro k hk₁
      have hne := (Finset.mem_filter.mp hk₁).2
      by_cases hi : k=i₀
      · simp [hi]
      by_cases hm : k∈I
      · exfalso; apply hne
        have hh := congrFun hz ⟨k,hm⟩
        have nd : (⟨k,hm⟩ : I)≠(tag l).1 := fun e => hi (congrArg Subtype.val e)
        simpa [π,w,hm,neighbor,nd] using hh
      · apply Finset.mem_insert_of_mem; apply Finset.mem_erase.mpr
        refine ⟨?_,Finset.mem_compl.mpr hm⟩
        rintro rfl; apply hne; apply Fin.ext; simp [w,hm,l]
    have hk' : j∈K := Finset.mem_compl.mpr hj
    calc (bad z (w l)).card ≤ (insert i₀ (K.erase j)).card := Finset.card_le_card sub
         _ ≤ (K.erase j).card+1 := Finset.card_insert_le ..
         _ = d := (Finset.card_erase_add_one hk').trans hk
  let S := Finset.univ.image F
  let T := Finset.univ.image w
  have hS : G.IsIndepSet (S : Set W) := by
    intro x hx y hy ne he
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    exact (not_lt_of_ge (adj _ _ |>.mp he).2) (hsep _ _ (fun h => ne (congrArg F h)))
  have hT : G.IsIndepSet (T : Set W) := by
    intro x hx y hy ne he
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    exact (not_lt_of_ge (adj _ _ |>.mp he).2) (wsep _ _ (fun h => ne (congrArg w h)))
  obtain ⟨U,hSU,hU⟩ := Finite.exists_le_maximal (p:=fun X : Finset W => G.IsIndepSet (X : Set W)) hS
  obtain ⟨V,hTV,hV⟩ := Finite.exists_le_maximal (p:=fun X : Finset W => G.IsIndepSet (X : Set W)) hT
  have left : Fintype.card P≤U.card := by
    let f (x : P) : U := ⟨F x,hSU (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)⟩
    have hf : Function.Injective f := by
      intro x y e; funext i; rw [←hF x i,←hF y i]
      exact congrFun (congrArg Subtype.val e) i.val
    simpa using Fintype.card_le_of_injective f hf
  let pv (z : V) := π z.val
  have hvinj : Function.Injective pv := by
    intro x y h; apply Subtype.ext; by_contra ne
    exact hV.prop x.property y.property ne ((adj _ _).mpr ⟨ne,same _ _ h⟩)
  have hmiss : base ∉ Set.range pv := by
    rintro ⟨z,hz⟩
    let l := z.val j
    have ne : z.val≠w l := fun e => notbase l ((congrArg π e).symm.trans hz)
    have hw : w l∈V := hTV (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩)
    exact hV.prop z.property hw ne ((adj _ _).mpr ⟨ne,block _ hz⟩)
  have right : V.card<Fintype.card P := by simpa only [Fintype.card_coe] using Fintype.card_lt_of_injective_of_notMem pv hvinj hmiss
  intro h; exact (ne_of_gt (right.trans_le left)) (h U V hU hV)
