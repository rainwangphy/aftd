import AFTD.Prelude
import AFTD.Kb.Tcs.TwoConnectedGraphHasBipolarPrefixSuffixOrder
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSet
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# two_connected_marked_connected_set_balanced_gap_bound

Topic: graphs   Node: 90371b02acb0

Provenance: helper lemma. Multiroot block estimate for arXiv:2612.00029, Conjectures 1 and 51, sections 8.3 and 8.4. The classical st-numbering theorem is proved here from vertex-deletion connectivity.

In any finite two-connected simple graph of order n at least three, let S be a nonempty set of l marked vertices. Write n-l=q*l+r with 0≤r<l. At least 1+(l-r) choose(q+1,2)+r choose(q+2,2) connected induced vertex sets contain S.
-/

section
namespace BipolarCut1491
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem bridge_union (G : SimpleGraph V) (L R : Finset V) {s t : V}
    (hl : Conn G L) (hr : Conn G R) (hs : s∈L) (ht : t∈R) (he : G.Adj s t) :
    Conn G (L∪R) := by
  let T := L∪R
  have h1 : (L:Set V) ⊆ (T:Set V) := fun _ h => Finset.mem_union_left _ h
  have h2 : (R:Set V) ⊆ (T:Set V) := fun _ h => Finset.mem_union_right _ h
  let f := G.induceHomOfLE h1
  let g := G.induceHomOfLE h2
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨s,h1 hs⟩,fun z => ?_⟩
  rcases Finset.mem_union.mp z.property with h|h
  · exact (hl (⟨s,hs⟩ : (L:Set V)) ⟨z.val,h⟩).map f.toHom
  · have ha : (G.induce (T:Set V)).Adj ⟨s,h1 hs⟩ ⟨t,h2 ht⟩ := he
    exact ha.reachable.trans ((hr (⟨t,ht⟩ : (R:Set V)) ⟨z.val,h⟩).map g.toHom)

def cutout (f : V → ℕ) (a d : ℕ) := Finset.univ.filter (fun v => f v < a ∨ a+d ≤ f v)
@[simp] theorem mem_cutout (f : V → ℕ) (a d : ℕ) (v : V) :
    v∈cutout f a d ↔ f v < a ∨ a+d ≤ f v := by simp [cutout]

theorem interval_conn {G : SimpleGraph V} {s t : V} {n : ℕ} (b : Layout G s t n) (he : G.Adj s t)
    {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (hk : a+d ≤ n) :
    Conn G (cutout b.rank a d) := by
  let L := Finset.univ.filter (fun v => b.rank v < a)
  let R := Finset.univ.filter (fun v => a+d ≤ b.rank v)
  have hL := (b.sides a ha (by omega)).1
  have hh : cutout b.rank a d=L∪R := by ext; simp [L,R]
  rw [hh]
  by_cases hj : a+d < n
  · have hR := (b.sides (a+d) (by omega) hj).2
    exact bridge_union G L R hL hR (by simp [L,b.zero,ha]) (by simp [R,b.last]; omega) he
  · have hR : R=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      have hb := b.bound v
      omega
    simpa [hR] using hL

theorem cutout_inj {G : SimpleGraph V} {s t : V} {n : ℕ} (b : Layout G s t n)
    {a d x y : ℕ} (hd : 0 < d) (hy : 0 < y) (h1 : a+d ≤ n) (h2 : x+y ≤ n)
    (he : cutout b.rank a d=cutout b.rank x y) : a=x ∧ d=y := by
  have compare (i : ℕ) (hi : i < n) : (a ≤ i ∧ i < a+d) ↔ (x ≤ i ∧ i < x+y) := by
    obtain ⟨v,hv⟩ := b.surj i hi
    have h := Finset.ext_iff.mp he v
    simp only [mem_cutout,hv] at h
    omega
  have hl := (compare a (by omega)).1 ⟨le_rfl,by omega⟩
  have hr := (compare x (by omega)).2 ⟨le_rfl,by omega⟩
  have hp := (compare (a+d-1) (by omega)).1 ⟨by omega,by omega⟩
  have hq := (compare (x+y-1) (by omega)).2 ⟨by omega,by omega⟩
  omega

theorem cutout_proper {G : SimpleGraph V} {s t : V} {n : ℕ} (b : Layout G s t n)
    {a d : ℕ} (hd : 0 < d) (h1 : a+d ≤ n) : cutout b.rank a d≠Finset.univ := by
  intro he
  obtain ⟨v,hv⟩ := b.surj a (by omega)
  have hm : v∈cutout b.rank a d := he ▸ Finset.mem_univ _
  rw [mem_cutout,hv] at hm
  omega

def hits (v d : ℕ) := Finset.Ico (v+1-d) (v+1)
def starts (f : V → ℕ) (S : Finset V) (s : V) (n d : ℕ) :=
  Finset.Icc 1 (n-d) \ ((S.erase s).biUnion (fun v => hits (f v) d))

theorem starts_spec {f : V → ℕ} {S : Finset V} {s : V} {n d a : ℕ} (h0 : f s=0)
    (hd : d ≤ n) (ha : a∈starts f S s n d) :
    0 < a ∧ a+d ≤ n ∧ S⊆cutout f a d := by
  obtain ⟨hg,hh⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hg
  refine ⟨by omega,by omega,?_⟩
  intro z hz
  apply (mem_cutout _ _ _ _).2
  by_cases he : z=s
  · left; rw [he,h0]; omega
  · by_contra! hbad
    apply hh
    apply Finset.mem_biUnion.mpr
    exact ⟨z,Finset.mem_erase.mpr ⟨he,hz⟩,Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩

theorem starts_bound (f : V → ℕ) (S : Finset V) (s : V) (hs : s∈S) (n d : ℕ) (hd : d ≤ n) :
    n-S.card*d ≤ (starts f S s n d).card := by
  classical
  let bad := (S.erase s).biUnion (fun v => hits (f v) d)
  have hb : bad.card ≤ (S.erase s).card*d := calc
    _ ≤ ∑ v∈S.erase s,(hits (f v) d).card := Finset.card_biUnion_le
    _ ≤ ∑ _v∈S.erase s,d := Finset.sum_le_sum (fun v _ => by simp [hits]; omega)
    _ = _ := by simp
  let A := Finset.Icc 1 (n-d)
  have hcover : A ⊆ starts f S s n d ∪ bad := by
    intro v hv
    by_cases hh : v∈bad
    · exact Finset.mem_union_right _ hh
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,hh⟩)
  have htot := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hA : A.card=n-d := by simp [A]
  have he : (S.erase s).card+1=S.card := Finset.card_erase_add_one hs
  have hmul := congrArg (·*d) he
  simp only [Nat.add_mul,one_mul] at hmul
  rw [hA] at htot
  omega
end BipolarCut1491
end

section
namespace BipolarCut1491
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem layout_bound {G : SimpleGraph V} {s t : V} {n : ℕ} (b : Layout G s t n)
    (he : G.Adj s t) (hc : G.Connected) (S : Finset V) (hs : s∈S) (k : ℕ) (hk : k ≤ n) :
    1+∑ i∈Finset.range k,(n-S.card*(i+1)) ≤ connected_vertex_subset_count_through_set G S := by
  classical
  let A := (Finset.range k).sigma (fun i => starts b.rank S s n (i+1))
  let F := fun p : (i : ℕ) × ℕ => cutout b.rank p.2 (p.1+1)
  let X := A.image F
  let Y := Finset.univ.filter (fun T : Finset V => S⊆T ∧ (G.induce (T:Set V)).Connected)
  have spec (p : (i : ℕ) × ℕ) (hp : p∈A) :
      0 < p.2 ∧ p.2+(p.1+1) ≤ n ∧ S⊆F p := by
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp hp
    exact starts_spec b.zero (by have := Finset.mem_range.mp hi; omega) hj
  have hinj : Set.InjOn F (A:Set ((i : ℕ) × ℕ)) := by
    intro p hp m hm eq
    obtain ⟨ha,hd⟩ := cutout_inj b (by omega : 0 < p.1+1) (by omega : 0 < m.1+1)
      (spec p hp).2.1 (spec m hm).2.1 eq
    have hi : p.1=m.1 := by omega
    cases p; cases m; simp_all
  have hX : X.card=A.card := Finset.card_image_of_injOn hinj
  have hu : (Finset.univ : Finset V)∉X := by
    intro h
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
    exact cutout_proper b (by omega : 0 < p.1+1) (spec p hp).2.1 he
  have sub : insert (Finset.univ : Finset V) X⊆Y := by
    intro T hT
    rcases Finset.mem_insert.mp hT with h|h
    · subst T
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.subset_univ _,by
        rw [Finset.coe_univ]; exact G.induceUnivIso.connected_iff.mpr hc⟩
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h1,h2,h3⟩ := spec p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3,interval_conn b he h1 (by omega) h2⟩
  have hcard := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hu,hX] at hcard
  have hA : A.card=∑ i∈Finset.range k,(starts b.rank S s n (i+1)).card := Finset.card_sigma _ _
  rw [hA] at hcard
  have hsum : (∑ i∈Finset.range k,(n-S.card*(i+1))) ≤ ∑ i∈Finset.range k,(starts b.rank S s n (i+1)).card :=
    Finset.sum_le_sum (fun i hi => starts_bound _ _ _ hs n (i+1) (by have := Finset.mem_range.mp hi; omega))
  have hY : connected_vertex_subset_count_through_set G S=Y.card := by
    unfold connected_vertex_subset_count_through_set
    apply congrArg Finset.card
    ext T; simp [Y]
  rw [hY]
  omega

theorem balance (n l q r : ℕ) (hl : 1 ≤ l) (hr : r < l) (he : n=l+q*l+r) :
    (∑ i∈Finset.range (q+1),(n-l*(i+1))) =
      (l-r)*(q+1).choose 2+r*(q+2).choose 2 := by
  have term (i : ℕ) (hi : i∈Finset.range (q+1)) : n-l*(i+1)=(q-i)*l+r := by
    have hle : i ≤ q := by have := Finset.mem_range.mp hi; omega
    have eq := congrArg (·*l) (Nat.sub_add_cancel hle)
    simp only [Nat.add_mul] at eq
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm l i]
    omega
  rw [Finset.sum_congr rfl term,Finset.sum_add_distrib,←Finset.sum_mul]
  have rev : (∑ i∈Finset.range (q+1),(q-i))=∑ i∈Finset.range (q+1),i := by
    simpa using (Finset.sum_range_reflect (fun i : ℕ => i) (q+1))
  have tri : (∑ i∈Finset.range (q+1),i)=(q+1).choose 2 := by
    rw [Finset.sum_range_id,Nat.choose_two_right]
  have suc : (q+2).choose 2=(q+1).choose 2+(q+1) := by
    rw [Nat.choose_succ_succ]; simp [Nat.add_comm]
  rw [rev,tri,suc,Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]
  have eq := congrArg (·*((q+1).choose 2)) (Nat.sub_add_cancel (le_of_lt hr))
  simp only [Nat.add_mul] at eq
  nlinarith only [eq]

theorem multiroot_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hsize : 3 ≤ Fintype.card V) (hG : G.Connected)
    (hdel : ∀v:V,(G.induce ({v}ᶜ : Set V)).Connected)
    (S : Finset V) (hs : S.Nonempty) :
    let n := Fintype.card V
    let l := S.card
    let q := (n-l)/l
    let r := (n-l)%l
    1+(l-r)*(q+1).choose 2+r*(q+2).choose 2 ≤ connected_vertex_subset_count_through_set G S := by
  classical
  obtain ⟨s,hs⟩ := hs
  obtain ⟨u,v,huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  have other : ∃v : V,s≠v := by
    by_cases h : s=u
    · exact ⟨v,h ▸ huv⟩
    · exact ⟨u,h⟩
  obtain ⟨v,hv⟩ := other
  obtain ⟨w⟩ := hG s v
  have nb : ∃t,G.Adj s t := by
    cases w with
    | nil => exact (hv rfl).elim
    | cons e _ => exact ⟨_,e⟩
  obtain ⟨t,ht⟩ := nb
  have hdel' (v : V) : Conn G ({v}ᶜ : Finset V) := by
    have heq : (({v}ᶜ : Finset V) : Set V)=({v}ᶜ : Set V) := by ext; simp
    change (G.induce _).Connected
    rw [heq]; exact hdel v
  obtain ⟨b⟩ := layout_exists G hdel' s t (G.ne_of_adj ht)
  let n := Fintype.card V
  let l := S.card
  let q := (n-l)/l
  let r := (n-l)%l
  have hl : 1 ≤ l := Finset.card_pos.mpr ⟨s,hs⟩
  have hln : l ≤ n := Finset.card_le_univ _
  have hr : r < l := Nat.mod_lt _ hl
  have hqr := Nat.mod_add_div (n-l) l
  have decomp : n=l+q*l+r := by
    change r+l*q=n-l at hqr
    rw [Nat.mul_comm l q] at hqr
    omega
  have hq : q+1 ≤ n := by
    have hmul := Nat.mul_le_mul_left q hl
    simp only [Nat.mul_one] at hmul
    omega
  have hh := layout_bound b ht hG S hs (q+1) hq
  change 1+(∑ i∈Finset.range (q+1),(n-l*(i+1))) ≤ _ at hh
  rw [balance n l q r hl hr decomp] at hh
  change 1+(l-r)*(q+1).choose 2+r*(q+2).choose 2 ≤ _
  omega
end BipolarCut1491
end

theorem two_connected_marked_connected_set_balanced_gap_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hsize : 3 ≤ Fintype.card V) (hG : G.Connected)
    (hdel : ∀v:V,(G.induce ({v}ᶜ : Set V)).Connected)
    (S : Finset V) (hs : S.Nonempty) :
    let n := Fintype.card V
    let l := S.card
    let q := (n-l)/l
    let r := (n-l)%l
    1+(l-r)*(q+1).choose 2+r*(q+2).choose 2 ≤ connected_vertex_subset_count_through_set G S := by exact BipolarCut1491.multiroot_bound G hsize hG hdel S hs
