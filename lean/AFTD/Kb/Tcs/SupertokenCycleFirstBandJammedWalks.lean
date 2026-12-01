import AFTD.Prelude
import AFTD.Kb.Tcs.OddCycleFarthestVerticesAndAdjacency
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.Delta

/-!
# supertoken_cycle_first_band_jammed_walks

Topic: graphs   Node: 5550421a51eb

Provenance: formalization of a published result. Source: Specialization of Proposition 4.4 of arXiv:2611.06275. Independent potential-function formalization for the first congested band.

For m at least three, s at least two and 2s ≤ k ≤ 3s, two configurations on the odd cycle of length 2m+1 require at least km+1 single-token moves in any connecting walk.
-/

open SimpleGraph Finset
open Fin.CommRing
namespace FirstTokenJam
variable {V : Type*} [DecidableEq V] {k s : ℕ} {G : SimpleGraph V}
private abbrev load (x : Fin k → V) (v : V) := (univ.filter fun i => x i = v).card
private abbrev C (V : Type*) [DecidableEq V] (k s : ℕ) := {x : Fin k → V // ∀ v, load x v ≤ s}

private theorem noEntry (z : C V k s) {S : Finset (Fin k)} (sc : S.card=s) {w : V}
    (keep : ∀ l ∈ S, z.val l=w) (i : Fin k) (hi : i ∉ S) : z.val i ≠ w := by
  classical
  intro eq
  have sub : insert i S ⊆ univ.filter (fun j => z.val j=w) := by
    intro l hl
    apply mem_filter.mpr
    exact ⟨mem_univ _, (mem_insert.mp hl).elim (fun h => h ▸ eq) (keep l)⟩
  have hle := (card_le_card sub).trans (z.property w)
  simp [hi,sc] at hle

private theorem delta {f g : Fin k → ℕ} (i : Fin k) (h : ∀ j, j ≠ i → f j=g j) :
    (∑ j, f j) + g i = (∑ j, g j) + f i := by
  classical
  rw [← insert_erase (mem_univ i) (s := (univ : Finset (Fin k)))]
  simp only [sum_insert,notMem_erase,not_false_eq_true]
  rw [sum_congr rfl (fun j hj => h j (ne_of_mem_erase hj))]
  ac_rfl

private theorem locked (G : SimpleGraph V) (hc : G.Connected) {k s m : ℕ} (x y : C V k s)
    (A B : Finset (Fin k)) (hA : A.card=s) (hB : B.card=s) (dis : Disjoint A B)
    (u v : V) (srcA : ∀ i ∈ A, x.val i=u) (srcB : ∀ i ∈ B, x.val i=v)
    (dest : ∀ i, G.dist (x.val i) (y.val i)=m)
    (extraA : ∀ i ∈ A, ∀ w, G.Adj u w → w ≠ v → m ≤ G.dist w (y.val i))
    (extraB : ∀ i ∈ B, ∀ w, G.Adj v w → w ≠ u → m ≤ G.dist w (y.val i))
    (hs : 0 < s) (hm : 0 < m) (p : (supertoken_graph G k s).Walk x y) : k*m+1 ≤ p.length := by
  classical
  let J (z : C V k s) := ∀ i ∈ A ∪ B, z.val i=x.val i
  let P (z : C V k s) := (∑ i, G.dist (z.val i) (y.val i)) + if J z then 1 else 0
  have step {z t : C V k s} (h : (supertoken_graph G k s).Adj z t) : P z ≤ P t + 1 := by
    obtain ⟨i,adj,same⟩ := h
    have ds := delta (f := fun j => G.dist (z.val j) (y.val j))
      (g := fun j => G.dist (t.val j) (y.val j)) i (fun l hl => by rw [same l hl])
    have triangle := hc.dist_triangle (u := z.val i) (v := t.val i) (w := y.val i)
    have edgeD := G.dist_eq_one_iff_adj.mpr adj
    simp only [P]
    by_cases jz : J z
    · rw [if_pos jz]
      by_cases jt : J t
      · rw [if_pos jt]; omega
      rw [if_neg jt]
      have mem : i ∈ A ∪ B := by
        by_contra ne
        apply jt
        intro l hl
        have li : l ≠ i := by rintro rfl; exact ne hl
        exact (same l li).symm.trans (jz l hl)
      have start := jz i mem
      have goal := dest i
      have stay : m ≤ G.dist (t.val i) (y.val i) := by
        rcases mem_union.mp mem with ia|ib
        · refine extraA i ia _ ((start.trans (srcA i ia)) ▸ adj) ?_
          exact noEntry t hB (fun l lb => by
            have li : l ≠ i := by rintro rfl; exact disjoint_left.mp dis ia lb
            exact (same l li).symm.trans ((jz l (mem_union_right _ lb)).trans (srcB l lb)))
            i (disjoint_left.mp dis ia)
        · refine extraB i ib _ ((start.trans (srcB i ib)) ▸ adj) ?_
          exact noEntry t hA (fun l la => by
            have li : l ≠ i := by rintro rfl; exact disjoint_left.mp dis la ib
            exact (same l li).symm.trans ((jz l (mem_union_left _ la)).trans (srcA l la)))
            i (disjoint_left.mp dis.symm ib)
      rw [start] at ds
      omega
    · rw [if_neg jz]
      split_ifs <;> omega
  have bound {z t : C V k s} (q : (supertoken_graph G k s).Walk z t) : P z ≤ P t+q.length := by
    induction q with
    | nil => simp
    | cons e _ ih =>
      have he := step e
      rw [Walk.length_cons]
      omega
  have jx : J x := fun _ _ => rfl
  have jy : ¬J y := by
    obtain ⟨i,hi⟩ := card_pos.mp (hA ▸ hs : 0 < A.card)
    intro h
    have eq := h i (mem_union_left _ hi)
    have he := dest i
    rw [eq,SimpleGraph.dist_self] at he
    omega
  simpa [P,jx,jy,dest] using bound p

private theorem initial_segment (k b : ℕ) (hb : b ≤ k) :
    (univ.filter (fun i : Fin k => i.val < b)).card=b := by
  by_cases e : b=k
  · subst b; simp
  have he : univ.filter (fun i : Fin k => i.val<b) = Iio (⟨b,by omega⟩ : Fin k) := by
    ext i
    simp [Fin.lt_iff_val_lt_val]
  rw [he,Fin.card_Iio]

private theorem classes (k s : ℕ) (hk : 2*s ≤ k) (hmax : k ≤ 3*s) :
    ∃ f : Fin k → Fin 3, load f 0=s ∧ load f 1=s ∧ ∀ v, load f v ≤ s := by
  classical
  let f (i : Fin k) : Fin 3 := if i.val<s then 0 else if i.val<2*s then 1 else 2
  let A := univ.filter (fun i : Fin k => i.val<s)
  let T := univ.filter (fun i : Fin k => i.val<2*s)
  have ha : A.card=s := initial_segment _ _ (by omega)
  have ht : T.card=2*s := initial_segment _ _ hk
  have sub : A ⊆ T := by intro i hi; simp [A] at hi; simp [T]; omega
  have e0 : univ.filter (fun i => f i=0) = A := by ext i; simp [f,A]; split_ifs <;> simp_all
  have e1 : univ.filter (fun i => f i=1) = T \ A := by
    ext i; simp [f,T,A]; split_ifs <;> simp_all <;> omega
  have e2 : univ.filter (fun i => f i=2) = univ \ T := by
    ext i; simp [f,T]; split_ifs <;> simp_all <;> omega
  have z : load f 0 = s := by simpa [load,e0] using ha
  have o : load f 1 = s := by simp [load,e1,card_sdiff_of_subset sub,ha,ht]; omega
  refine ⟨f,z,o,?_⟩
  intro v; fin_cases v
  · exact z.le
  · exact o.le
  · simp [load,e2,card_sdiff_of_subset (subset_univ T),ht]; omega

private theorem capped_map {W : Type*} [DecidableEq W] (f : Fin k → W)
    (hf : ∀ v, load f v ≤ s) (g : W → V) (hg : Function.Injective g) :
    ∀ v, load (fun i => g (f i)) v ≤ s := by
  classical
  intro v
  by_cases h : ∃ w, g w=v
  · obtain ⟨w,rfl⟩ := h
    simpa only [load,hg.eq_iff] using hf w
  · have he : (univ.filter (fun i => g (f i)=v))=∅ := filter_eq_empty_iff.mpr
      (fun i _ hi => h ⟨f i,hi⟩)
    simp [load,he]

end FirstTokenJam
namespace FirstJamMetric
private theorem farPlus (m : ℕ) (hm : 1 ≤ m) (u : Fin (2*m+1)) {j : ℕ} (hj : j ≤ 1) :
    (cycleGraph (2*m+1)).dist u (u+((m+j:ℕ):Fin (2*m+1))) = m := by
  apply (odd_cycle_farthest_vertices_and_adjacency m hm _ _).2.2.mpr
  have hc : (⟨m,by omega⟩ : Fin (2*m+1)) = (m:Fin (2*m+1)) :=
    Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)])
  rw [hc]
  interval_cases j <;> simp [add_assoc]
end FirstJamMetric

theorem supertoken_cycle_first_band_jammed_walks (m s k : ℕ) (hm : 3 ≤ m) (hs : 2 ≤ s)
    (hk : 2*s ≤ k) (hk' : k ≤ 3*s) :
    ∃ x y : {f : Fin k → Fin (2*m+1) // ∀ v, (Finset.univ.filter (fun i => f i = v)).card ≤ s},
      ∀ p : (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k s).Walk x y, k*m+1 ≤ p.length := by
  classical
  let n := 2*m+1
  let G := SimpleGraph.cycleGraph (2*m+1)
  obtain ⟨c,h0,h1,hcap⟩ := FirstTokenJam.classes k s hk hk'
  let src (t : Fin 3) : Fin (2*m+1) := (t.val:Fin (2*m+1))
  let endPos (t : Fin 3) : Fin (2*m+1) := ((t.val+m+(if t=0 then 0 else 1):ℕ):Fin (2*m+1))
  have vv (t : Fin 3) : (src t).val=t.val := by
    dsimp only [src]; rw [Fin.val_natCast,Nat.mod_eq_of_lt (by have := t.isLt; omega)]
  have gg (t : Fin 3) : (endPos t).val = t.val+m+(if t=0 then 0 else 1) := by
    dsimp only [endPos]; rw [Fin.val_natCast,Nat.mod_eq_of_lt]
    have := t.isLt; split <;> omega
  have sinj : Function.Injective src := by
    intro a b h
    apply Fin.ext
    simpa only [vv] using congrArg Fin.val h
  have einj : Function.Injective endPos := by
    intro a b h
    have hh := congrArg Fin.val h
    simp only [gg] at hh
    apply Fin.ext
    split_ifs at hh with ha hb hb <;> subst_vars
    all_goals try simp only [Fin.val_zero] at hh ⊢
    all_goals omega
  let x : FirstTokenJam.C (Fin (2*m+1)) k s := ⟨fun i => src (c i),FirstTokenJam.capped_map c hcap src sinj⟩
  let y : FirstTokenJam.C (Fin (2*m+1)) k s := ⟨fun i => endPos (c i),FirstTokenJam.capped_map c hcap endPos einj⟩
  let A := Finset.univ.filter fun i => c i=0
  let B := Finset.univ.filter fun i => c i=1
  refine ⟨x,y,fun p => FirstTokenJam.locked G (SimpleGraph.cycleGraph_connected (n := 2*m)) x y A B h0 h1
    ?_ 0 1 ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) p⟩
  · apply Finset.disjoint_left.mpr
    intro i ia ib
    have e0 := (Finset.mem_filter.mp ia).2
    have e1 := (Finset.mem_filter.mp ib).2
    exact (by decide : (0:Fin 3) ≠ 1) (e0.symm.trans e1)
  · intro i hi; change src (c i)=0; rw [(Finset.mem_filter.mp hi).2]; rfl
  · intro i hi; change src (c i)=1; rw [(Finset.mem_filter.mp hi).2]; rfl
  · intro i
    have eq : endPos (c i) = src (c i)+((m+(if c i=0 then 0 else 1):ℕ):Fin (2*m+1)) := by
      dsimp [endPos,src]; push_cast; abel
    change G.dist (src (c i)) (endPos (c i)) = m
    rw [eq]
    exact FirstJamMetric.farPlus m (by omega) _ (by split <;> decide)
  · intro i hi w adj ne
    have e := (odd_cycle_farthest_vertices_and_adjacency m (by omega) _ _).1.1 adj
    have e0 : (0:Fin (2*m+1)) = w+1 := e.resolve_right (by simpa using ne)
    have id : endPos (c i) = w+((m+1:ℕ):Fin (2*m+1)) := by
      rw [(Finset.mem_filter.mp hi).2]
      simp only [endPos,Fin.val_zero,Nat.zero_add,if_true,Nat.add_zero,Nat.cast_add,Nat.cast_one]
      linear_combination e0
    change m ≤ G.dist w (endPos (c i))
    rw [id]
    exact (FirstJamMetric.farPlus m (by omega) w (j := 1) (by decide)).ge
  · intro i hi w adj ne
    have e := (odd_cycle_farthest_vertices_and_adjacency m (by omega) _ _).1.1 adj
    have e2 : w = 1+1 := e.resolve_left (by
      intro h; apply ne; linear_combination -h)
    have id : endPos (c i) = w+((m+0:ℕ):Fin (2*m+1)) := by
      rw [(Finset.mem_filter.mp hi).2]
      simp [endPos,e2]; ring
    change m ≤ G.dist w (endPos (c i))
    rw [id]
    exact (FirstJamMetric.farPlus m (by omega) w (j := 0) (by decide)).ge
