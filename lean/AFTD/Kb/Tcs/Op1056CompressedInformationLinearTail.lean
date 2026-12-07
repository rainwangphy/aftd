import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056SystematicBlockedFibre
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# op1056_compressed_information_linear_tail

Topic: combinatorics   Node: 711a396a2b4f

Provenance: original. Related work: OP-1056, https://arxiv.org/html/2611.03956 §5.2, Lemma 5.10 and Proposition 5.11.

Let a be a nondecreasing length-t tuple with all a(i)≥2, and fix zero-based indices l<j. Write P for the product of all a(i) with i<j and i different from l. Suppose a(j)≤Σ_{i<j}(a(i)−1), P≤a(j), and for every i>j assume a(i)≥a(l)+(i−j+1)(P−1). Then power t−j of the Cartesian product of the complete graphs of orders a(i) is not well-covered.
-/

namespace WCPSlopes
private theorem short (d x y : ℕ) (hd : 0 < d) (eq : x%d=y%d) (L : y < x+d) (U : x < y+d) : x=y := by
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp (show y ≡ x [MOD d] from eq.symm)
  have pos : (0:ℤ) < d := by exact_mod_cast hd
  have Lz : (y:ℤ) < x+d := by exact_mod_cast L
  have Uz : (x:ℤ) < y+d := by exact_mod_cast U
  have l : -1 < k := (mul_lt_mul_iff_right₀ pos).mp (by linarith)
  have r : k < 1 := (mul_lt_mul_iff_right₀ pos).mp (by linarith)
  have z : k=0 := by omega
  rw [z,mul_zero] at hk; omega
private theorem close (d x y u v k : ℕ) (hx : x < d) (hy : y < d) (hu : u < d) (hv : v < d)
    (eq : x+k*u=y+k*v) : x+u < y+v+d ∧ y+v < x+u+d := by
  rcases le_total u v with h|h
  · have := Nat.mul_le_mul_left k h; omega
  · have := Nat.mul_le_mul_left k h; omega
end WCPSlopes

private theorem op1056_two_digit_checksum_slopes (d x y u v r s : ℕ) (ne : r ≠ s)
    (hx : x < d) (hy : y < d) (hu : u < d) (hv : v < d) :
    let L := fun k z w : ℕ => if k=1 then (z+w)%d else z+k*w
    L r x u=L r y v → L s x u=L s y v → x=y ∧ u=v := by
  intro L h1 h2
  have raw (k t : ℕ) (diff : k≠t) (eq : L k x u=L k y v) (oth : L t x u=L t y v) :
      x+k*u=y+k*v := by
    by_cases one : k=1
    · subst k; have nt : t≠1 := Ne.symm diff
      have R : x+t*u=y+t*v := by simpa [L,nt] using oth
      obtain ⟨l,h⟩ := WCPSlopes.close d x y u v t hx hy hu hv R
      simpa using WCPSlopes.short d _ _ (by omega) (by simpa [L] using eq) h l
    · simpa [L,one] using eq
  have h := raw r s ne h1 h2
  have h' := raw s r ne.symm h2 h1
  have hz : ((r:ℤ)-s)*((u:ℤ)-v)=0 := by
    have f : (x:ℤ)+r*u=y+r*v := by exact_mod_cast h
    have g : (x:ℤ)+s*u=y+s*v := by exact_mod_cast h'
    nlinarith
  have uv : u=v := by
    rcases mul_eq_zero.mp hz with e|e
    · exact False.elim (ne (by omega))
    · omega
  rw [uv] at h
  exact ⟨by omega,uv⟩

theorem op1056_compressed_information_linear_tail {t : ℕ} (a : Fin t → ℕ) (l j : Fin t) (hl : l < j)
    (ha : ∀ i,2 ≤ a i) (mono : Monotone a) (fail : a j ≤ ∑ i∈Finset.Iio j,(a i-1))
    (small : ∏ i∈(Finset.Iio j).erase l,a i ≤ a j)
    (cap : ∀ i,j < i → a l+(i.val-j.val+1)*((∏ k∈(Finset.Iio j).erase l,a k)-1) ≤ a i) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  let I := Finset.Iio j
  let K := I.erase l
  let P := (i : I) → Fin (a i.val)
  let Q := (i : K) → Fin (a i.val)
  let N := ∏ i∈K,a i
  have incl : K ⊆ I := Finset.erase_subset _ _
  have meml : l∈I := Finset.mem_Iio.mpr hl
  let z (x : P) := (x ⟨l,meml⟩).val
  let sub (x : P) (i : K) := x ⟨i.val,incl i.property⟩
  let e := Fintype.equivFin Q
  let h (x : P) := (e (sub x)).val
  have sz : Fintype.card Q=N := by simp [Q,N,Fintype.card_pi,Finset.prod_attach]
  have bh (x : P) : h x < N := by simpa only [←sz] using (e (sub x)).isLt
  have bz (x : P) : z x < a l := (x ⟨l,meml⟩).isLt
  have zD (x : P) : z x < a j := (bz x).trans_le (mono hl.le)
  have hD (x : P) : h x < a j := (bh x).trans_le small
  have id (x y : P) (hz : z x=z y) (hh : h x=h y) : x=y := by
    have s : sub x=sub y := e.injective (Fin.ext hh)
    funext i; by_cases eq : i.val=l
    · have ei : i=⟨l,meml⟩ := Subtype.ext eq; rw [ei]; exact Fin.ext hz
    · exact congrFun s ⟨i.val,Finset.mem_erase.mpr ⟨eq,i.property⟩⟩
  let slope (i : Fin t) := if i=l then 0 else i.val-j.val+1
  let L (r x u : ℕ) := if r=1 then (x+u)%(a j) else x+r*u
  let raw (x : P) (i : Fin t) := if hi : i∈K then (x ⟨i,incl hi⟩).val else L (slope i) (z x) (h x)
  have outside (i : Fin t) (hi : i∉K) : i=l ∨ j ≤ i := by
    by_cases eq : i=l
    · exact Or.inl eq
    · exact Or.inr (le_of_not_gt (fun lt => hi (Finset.mem_erase.mpr ⟨eq,Finset.mem_Iio.mpr lt⟩)))
  have sn {i k : Fin t} (hi : i∉K) (hk : k∉K) (hs : slope i=slope k) : i=k := by
    rcases outside i hi with rfl|i' <;> rcases outside k hk with rfl|k'
    · rfl
    · by_contra ne; simp [slope,Ne.symm ne] at hs
    · by_contra ne; simp [slope,ne] at hs
    · have il : i≠l := (hl.trans_le i').ne.symm; have kl : k≠l := (hl.trans_le k').ne.symm
      simp only [slope,if_neg il,if_neg kl] at hs
      apply Fin.ext; change j.val ≤ i.val at i'; change j.val ≤ k.val at k'; omega
  have bound (x : P) (i : Fin t) : raw x i < a i := by
    dsimp only [raw]; split_ifs with hi
    · exact Fin.isLt _
    · rcases outside i hi with rfl|ji
      · simpa [L,slope] using bz x
      by_cases eq : i=j
      · subst i; simpa [L,slope,hl.ne.symm] using Nat.mod_lt (z x+h x) (show 0 < a j by have := ha j; omega)
      have gt : j < i := lt_of_le_of_ne ji (Ne.symm eq)
      have il : i≠l := (hl.trans gt).ne.symm
      have vi : j.val < i.val := gt
      have hcap := cap i gt
      have B := Nat.mul_le_mul_left (i.val-j.val+1) (show h x ≤ N-1 by have := bh x; omega)
      change a l+(i.val-j.val+1)*(N-1) ≤ a i at hcap
      simp only [L,slope,if_neg il,if_neg (show i.val-j.val+1 ≠ 1 by omega)]
      have := bz x; omega
  let F (x : P) (i : Fin t) : Fin (a i) := ⟨raw x i,bound x i⟩
  have faithful (x : P) (i : I) : F x i.val=x i := by
    apply Fin.ext; by_cases eq : i.val=l
    · have E : i=⟨l,meml⟩ := Subtype.ext eq; subst i; simp [F,raw,K,L,slope,z]
    · have mem : i.val∈K := Finset.mem_erase.mpr ⟨eq,i.property⟩
      simp [F,raw,mem]
  have ic : I.card=j.val := by simp [I]
  rw [←ic]
  apply op1056_systematic_blocked_fibre t a ha I j (by simp [I])
    (fun i hi => mono (le_of_not_gt (by simpa [I] using hi))) fail F faithful
  intro x y ne
  let E := Finset.univ.filter (fun i => F x i=F y i)
  have agree (i : Fin t) (hi : i∈E\K) : L (slope i) (z x) (h x)=L (slope i) (z y) (h y) := by
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hi
    simpa [F,raw,hn] using congrArg Fin.val (Finset.mem_filter.mp hm).2
  have one : (E\K).card ≤ 1 := by
    rw [Finset.card_le_one]; intro i hi k hk
    by_contra dif
    have sh := op1056_two_digit_checksum_slopes (a j) (z x) (z y) (h x) (h y) (slope i) (slope k)
      (fun e => dif (sn (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hk).2 e)) (zD x) (zD y) (hD x) (hD y)
      (agree i hi) (agree k hk)
    exact ne (id x y sh.1 sh.2)
  have icard := Finset.card_erase_add_one meml
  change K.card+1=I.card at icard
  have boundE : E.card < I.card := by
    have tot := Finset.card_inter_add_card_sdiff E K
    have subK : E∩K ⊆ K := Finset.inter_subset_right
    by_contra! large
    have eqK : E∩K=K := Finset.eq_of_subset_of_card_le subK (by omega)
    have hs : sub x=sub y := by
      funext k
      have mem : k.val∈E∩K := eqK.symm ▸ k.property
      have eq := (Finset.mem_filter.mp (Finset.mem_inter.mp mem).1).2
      simpa [F,raw,k.property] using eq
    have hh : h x=h y := congrArg (fun w : Q => (e w).val) hs
    have kk := Finset.card_le_card subK
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (E\K).card by omega)
    have comp := agree k hk
    rw [hh] at comp
    have zz : z x=z y := by
      by_cases c : slope k=1
      · have v : z x+h y ≡ z y+h y [MOD a j] := by
          change (z x+h y)%(a j)=(z y+h y)%(a j); simpa [L,c] using comp
        have g := Nat.ModEq.add_right_cancel' (h y) v
        change z x%(a j)=z y%(a j) at g
        simpa [Nat.mod_eq_of_lt (zD x),Nat.mod_eq_of_lt (zD y)] using g
      · simpa [L,c] using comp
    exact ne (id x y zz hh)
  have tot := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin t))) (fun i => F x i=F y i)
  change E.card+hammingDist (F x) (F y)=Finset.univ.card at tot
  simp only [Finset.card_univ,Fintype.card_fin] at tot
  omega
