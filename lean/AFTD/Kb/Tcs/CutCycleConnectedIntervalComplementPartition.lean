import AFTD.Prelude
import AFTD.Kb.Tcs.CycleGraphAdjIffSuccMod
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# cut_cycle_connected_interval_complement_partition

Topic: graphs   Node: d19e489c4b6a

Provenance: helper lemma. Structural reduction for Conjecture 1, arXiv:2612.00029, section 8.4.

A connected induced vertex set of the numbered cycle is the full cycle, an ordinary nonempty positive-index interval, or the complement of such an interval.
-/

section
namespace CycleCut1491
variable {n : ℕ}

def band (p : Fin n × Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun t => p.1.val ≤ t.val ∧ t.val ≤ p.2.val)

def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => 0 < p.1.val ∧ p.1.val ≤ p.2.val)

@[simp] theorem mem_band (p : Fin n × Fin n) (v : Fin n) :
    v ∈ band p ↔ p.1.val ≤ v.val ∧ v.val ≤ p.2.val := by simp [band]

@[simp] theorem mem_pairs (p : Fin n × Fin n) :
    p ∈ pairs n ↔ 0 < p.1.val ∧ p.1.val ≤ p.2.val := by simp [pairs]

theorem adjacent (hn : 2 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔
    u.val+1=v.val ∨ v.val+1=u.val ∨ (u.val+1=n ∧ v.val=0) ∨
    (v.val+1=n ∧ u.val=0) := by
  rw [cycle_graph_adj_iff_succ_mod n hn]
  have hmod (x : Fin n) : (x.val+1)%n = if x.val+1=n then 0 else x.val+1 := by
    split
    · rename_i h; rw [h, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  rw [hmod,hmod]
  have := u.isLt
  have := v.isLt
  split <;> split <;> omega

theorem line (hn : 2 ≤ n) (S : Finset (Fin n)) (u v : Fin n) (huv : u.val ≤ v.val)
    (hS : ∀ x : Fin n, u.val ≤ x.val → x.val ≤ v.val → x ∈ S) :
    ((SimpleGraph.cycleGraph n).induce (S : Set (Fin n))).Reachable
      ⟨u,hS u (le_refl _) huv⟩ ⟨v,hS v huv (le_refl _)⟩ := by
  by_cases he : u = v
  · subst v; exact .rfl
  have hne : u.val ≠ v.val := fun h => he (Fin.ext h)
  let w : Fin n := ⟨v.val-1,by have := v.isLt; omega⟩
  have huw : u.val ≤ w.val := by dsimp [w]; omega
  have hwv : w.val+1 = v.val := by dsimp [w]; omega
  have hr := line hn S u w huw (fun x hx hx' => hS x hx (by omega))
  apply hr.trans
  apply SimpleGraph.Adj.reachable
  exact (adjacent hn w v).2 (Or.inl hwv)
termination_by v.val-u.val
decreasing_by omega

theorem stays (hn : 2 ≤ n) (S : Finset (Fin n)) (a b : Fin n)
    (ha : a ∉ S) (hb : b ∉ S) {u v : (S : Set (Fin n))}
    (w : ((SimpleGraph.cycleGraph n).induce (S : Set (Fin n))).Walk u v)
    (hu : a.val < u.val.val ∧ u.val.val < b.val) :
    a.val < v.val.val ∧ v.val.val < b.val := by
  induction w with
  | nil => exact hu
  | @cons x y z hxy rest ih =>
    apply ih
    have hy : y.val ∈ S := y.property
    have hya : y.val.val ≠ a.val := by
      intro he
      exact ha ((Fin.ext he : y.val = a) ▸ hy)
    have hyb : y.val.val ≠ b.val := by
      intro he
      exact hb ((Fin.ext he : y.val = b) ▸ hy)
    have h := (adjacent hn x.val y.val).1 hxy
    have := b.isLt
    omega

theorem band_conn (hn : 2 ≤ n) (p : Fin n × Fin n) (hp : p ∈ pairs n) :
    ((SimpleGraph.cycleGraph n).induce (band p : Set (Fin n))).Connected := by
  obtain ⟨_,hab⟩ := (mem_pairs p).1 hp
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨p.1,(mem_band p _).2 ⟨le_rfl,hab⟩⟩,?_⟩
  intro x
  have hx := (mem_band p _).1 x.property
  exact line hn (band p) p.1 x.val hx.1 (fun t h1 h2 => (mem_band p t).2 ⟨h1,h2.trans hx.2⟩)

theorem complement_conn (hn : 2 ≤ n) (p : Fin n × Fin n) (hp : p ∈ pairs n) :
    ((SimpleGraph.cycleGraph n).induce (((band p)ᶜ : Finset (Fin n)) : Set (Fin n))).Connected := by
  obtain ⟨ha,hab⟩ := (mem_pairs p).1 hp
  let z : Fin n := ⟨0,by omega⟩
  have hz : z ∈ (band p)ᶜ := by simp [z,show ¬p.1.val ≤ 0 by omega]
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨z,hz⟩,?_⟩
  intro x
  have hx : x.val ∉ band p := Finset.mem_compl.mp x.property
  rw [mem_band] at hx
  by_cases hlow : x.val.val < p.1.val
  · exact line hn (band p)ᶜ z x.val (Nat.zero_le _) (by
      intro t ht ht'
      exact Finset.mem_compl.mpr fun h => by have := ((mem_band p t).1 h).1; omega)
  · have hhigh : p.2.val < x.val.val := by omega
    let last : Fin n := ⟨n-1,by omega⟩
    have hlast : x.val.val ≤ last.val := by dsimp [last]; have := x.val.isLt; omega
    have r := line hn (band p)ᶜ x.val last hlast (by
      intro t ht ht'
      exact Finset.mem_compl.mpr fun h => by have := ((mem_band p t).1 h).2; omega)
    apply SimpleGraph.Reachable.trans _ r.symm
    apply SimpleGraph.Adj.reachable
    apply (adjacent hn z last).2
    dsimp [z,last]
    omega

theorem all_conn (hn : 2 ≤ n) :
    ((SimpleGraph.cycleGraph n).induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  let z : Fin n := ⟨0,by omega⟩
  refine ⟨⟨z,Finset.mem_univ _⟩,fun x => ?_⟩
  exact line hn _ z x.val (Nat.zero_le _) (fun _ _ _ => Finset.mem_univ _)

theorem characterize (hn : 2 ≤ n) (S : Finset (Fin n)) :
    ((SimpleGraph.cycleGraph n).induce (S : Set (Fin n))).Connected ↔
    S=Finset.univ ∨ ∃ p ∈ pairs n, S=band p ∨ S=(band p)ᶜ := by
  classical
  let z : Fin n := ⟨0,by omega⟩
  constructor
  · intro hcon
    by_cases hfull : S=Finset.univ
    · exact Or.inl hfull
    right
    by_cases hz : z ∈ S
    · have hne : Sᶜ.Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro he
        exact hfull (by simpa using congrArg (fun U : Finset (Fin n) => Uᶜ) he)
      let a := Sᶜ.min' hne
      let b := Sᶜ.max' hne
      have ha : a ∉ S := Finset.mem_compl.mp (Finset.min'_mem Sᶜ hne)
      have hb : b ∉ S := Finset.mem_compl.mp (Finset.max'_mem Sᶜ hne)
      have haz : 0 < a.val := by
        by_contra! h
        have h' : a=z := Fin.ext (by dsimp [z]; omega)
        exact ha (h' ▸ hz)
      have hab : a ≤ b := Finset.min'_le _ b (Finset.max'_mem _ _)
      refine ⟨(a,b),(mem_pairs _).2 ⟨haz,hab⟩,Or.inr ?_⟩
      ext t
      simp only [Finset.mem_compl,mem_band]
      constructor
      · intro ht hh
        have hta : a.val ≠ t.val := fun he => ha ((Fin.ext he : a=t) ▸ ht)
        have htb : b.val ≠ t.val := fun he => hb ((Fin.ext he : b=t) ▸ ht)
        obtain ⟨w⟩ := hcon (⟨t,ht⟩ : (S : Set (Fin n))) ⟨z,hz⟩
        have hstay := stays hn S a b ha hb w (by change a.val<t.val ∧ t.val<b.val; omega)
        change a.val < 0 ∧ 0 < b.val at hstay
        omega
      · intro hno
        by_contra hnot
        have hmem := Finset.mem_compl.mpr hnot
        exact hno ⟨Finset.min'_le _ t hmem,Finset.le_max' _ t hmem⟩
    · obtain ⟨x⟩ := hcon.nonempty
      have hne : S.Nonempty := ⟨x.val,x.property⟩
      let a := S.min' hne
      let b := S.max' hne
      have ha : a ∈ S := Finset.min'_mem _ _
      have hb : b ∈ S := Finset.max'_mem _ _
      have haz : 0 < a.val := by
        by_contra! h
        have h' : a=z := Fin.ext (by dsimp [z]; omega)
        exact hz (h' ▸ ha)
      have hab : a ≤ b := Finset.min'_le S b hb
      refine ⟨(a,b),(mem_pairs _).2 ⟨haz,hab⟩,Or.inl ?_⟩
      ext t
      rw [mem_band]
      constructor
      · intro ht; exact ⟨Finset.min'_le _ t ht,Finset.le_max' _ t ht⟩
      · intro hh
        change a.val ≤ t.val ∧ t.val ≤ b.val at hh
        by_contra ht
        have hta : a.val ≠ t.val := fun he => ht ((Fin.ext he : a=t) ▸ ha)
        have htb : b.val ≠ t.val := fun he => ht ((Fin.ext he : b=t) ▸ hb)
        obtain ⟨w⟩ := hcon (⟨a,ha⟩ : (S : Set (Fin n))) ⟨b,hb⟩
        have hstay := stays hn S z t hz ht w (by change 0<a.val ∧ a.val<t.val; omega)
        change 0<b.val ∧ b.val<t.val at hstay
        omega
  · rintro (rfl | ⟨p,hp,rfl | rfl⟩)
    · exact all_conn hn
    · exact band_conn hn p hp
    · exact complement_conn hn p hp
end CycleCut1491
end

theorem cut_cycle_connected_interval_complement_partition (n : ℕ) (hn : 2≤n) (S : Finset (Fin n)) :
    ((SimpleGraph.cycleGraph n).induce (S : Set (Fin n))).Connected ↔
      S=Finset.univ ∨ ∃ p : Fin n × Fin n, 0<p.1.val ∧ p.1.val≤p.2.val ∧
      (S=Finset.univ.filter (fun t : Fin n => p.1.val≤t.val ∧ t.val≤p.2.val) ∨
       S=(Finset.univ.filter (fun t : Fin n => p.1.val≤t.val ∧ t.val≤p.2.val))ᶜ) := by exact (by simpa only [CycleCut1491.mem_pairs,CycleCut1491.band,and_assoc] using CycleCut1491.characterize hn S)
