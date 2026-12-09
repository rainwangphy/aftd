import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarCornerOppositeSideSequence
import AFTD.Kb.NumberTheory.DavenportCornerTwoSideNearOffsets
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd

/-!
# davenport_box_corner_opposite_sides_extremal

Topic: elementary_number_theory   Node: 81a7baed4471

Provenance: original. Related work: AFTD research on arXiv:2610.16562, Conjecture 1.

A minimal zero sum on a corner and the open interiors of the opposite two edges of the radius-m square, with all three parts nonempty, has length at most 4m²−q(m) for every m≥2. Equality forces a single offset on each side, with product q(m). There is no bound on the number of support points assumed.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

private theorem planar_corner_opposite_side_sequence_sums (m k : ℕ) (S T : Multiset ℕ) :
    (planar_corner_opposite_side_sequence m k S T).sum =
      ((k:ℤ)*m - (S.card:ℤ)*m + (T.card:ℤ)*m-T.sum,
       (k:ℤ)*m + (S.card:ℤ)*m-S.sum-(T.card:ℤ)*m) := by
  have sl (U : Multiset ℕ) : (U.map (fun s : ℕ => (-(m:ℤ),(m:ℤ)-s))).sum =
      (-(U.card:ℤ)*m, (U.card:ℤ)*m-U.sum) := by
    induction U using Multiset.induction_on with
    | empty => ext <;> simp
    | cons s U ih => rw [map_cons,sum_cons,ih,card_cons,sum_cons]; push_cast; ext <;> simp <;> ring
  have sr (U : Multiset ℕ) : (U.map (fun t : ℕ => ((m:ℤ)-t,-(m:ℤ)))).sum =
      ((U.card:ℤ)*m-U.sum,-(U.card:ℤ)*m) := by
    induction U using Multiset.induction_on with
    | empty => ext <;> simp
    | cons s U ih => rw [map_cons,sum_cons,ih,card_cons,sum_cons];push_cast;ext <;> simp <;> ring
  simp only [planar_corner_opposite_side_sequence,sum_add,sum_replicate,sl,sr]
  ext <;> simp [nsmul_eq_mul] <;> ring

private theorem planar_corner_opposite_side_sequence_sub (m : ℕ) {k K : ℕ} {S T U V : Multiset ℕ}
    (h : k ≤ K) (s : S ≤ U) (t : T ≤ V) :
    planar_corner_opposite_side_sequence m k S T ≤ planar_corner_opposite_side_sequence m K U V :=
  add_le_add (add_le_add ((replicate_le_replicate _).mpr h) (map_le_map s)) (map_le_map t)

private def boundaryTriple (a b c : ℕ) : Multiset ℕ :=
  replicate a 1 + replicate b 2 + replicate c 3

private theorem boundaryTriple_bounds (S : Multiset ℕ) (good : ∀ x ∈ S,0 < x ∧ x < 4) :
    S = boundaryTriple (S.count 1) (S.count 2) (S.count 3) := by
  apply Multiset.ext.mpr
  intro v
  by_cases hv : v ∈ S
  · obtain ⟨pos,lt⟩ := good v hv
    interval_cases v <;> simp [boundaryTriple,count_replicate]
  · by_cases c : v = 1 ∨ v = 2 ∨ v = 3
    · rcases c with rfl|rfl|rfl <;> simp [boundaryTriple,count_replicate]
    · simp [boundaryTriple,count_eq_zero.mpr hv,count_replicate,Ne.symm (show v ≠ 1 by tauto),
        Ne.symm (show v ≠ 2 by tauto),Ne.symm (show v ≠ 3 by tauto)]

private theorem two_side_seven_counts (A B C D E F G : ℕ)
    (x : 2*A+E = 2*(B+C+D)+G) (y : 2*A+B = D+2*(E+F+G)) (long : 13 ≤ A+B+C+D+E+F+G)
    (minimal : ∀ a b c d e f g : ℕ, a ≤ A → b ≤ B → c ≤ C → d ≤ D → e ≤ E → f ≤ F → g ≤ G →
      2*a+e = 2*(b+c+d)+g → 2*a+b = d+2*(e+f+g) → 0 < a+b+c+d+e+f+g →
      a+b+c+d+e+f+g = A+B+C+D+E+F+G) :
    (A = 5 ∧ B = 2 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0 ∧ G = 6) ∨
      (A = 5 ∧ B = 0 ∧ C = 0 ∧ D = 6 ∧ E = 2 ∧ F = 0 ∧ G = 0) := by
  have end0 (h0 : 1 ≤ A) (h2 : 1 ≤ C) (h5 : 1 ≤ F) : False := by
    have h := minimal 1 0 1 0 0 1 0 h0 (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (by decide) (by decide) (by decide)
    omega
  have end1 (h0 : 2 ≤ A) (h2 : 1 ≤ C) (h6 : 2 ≤ G) : False := by
    have h := minimal 2 0 1 0 0 0 2 h0 (Nat.zero_le _) h2 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (by decide) (by decide) (by decide)
    omega
  have end2 (h0 : 2 ≤ A) (h3 : 2 ≤ D) (h5 : 1 ≤ F) : False := by
    have h := minimal 2 0 0 2 0 1 0 h0 (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) h5 (Nat.zero_le _) (by decide) (by decide) (by decide)
    omega
  have end3 (h0 : 1 ≤ A) (h1 : 2 ≤ B) (h4 : 2 ≤ E) : False := by
    have h := minimal 1 2 0 0 2 0 0 h0 h1 (Nat.zero_le _) (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (by decide) (by decide) (by decide)
    omega
  have end4 (h0 : 3 ≤ A) (h3 : 2 ≤ D) (h6 : 2 ≤ G) : False := by
    have h := minimal 3 0 0 2 0 0 2 h0 (Nat.zero_le _) (Nat.zero_le _) h3 (Nat.zero_le _) (Nat.zero_le _) h6 (by decide) (by decide) (by decide)
    omega
  have end5 (h0 : 2 ≤ A) (h1 : 2 ≤ B) (h4 : 1 ≤ E) (h5 : 1 ≤ F) (h6 : 1 ≤ G) : False := by
    have h := minimal 2 2 0 0 1 1 1 h0 h1 (Nat.zero_le _) (Nat.zero_le _) h4 h5 h6 (by decide) (by decide) (by decide)
    omega
  have end6 (h0 : 2 ≤ A) (h1 : 2 ≤ B) (h5 : 3 ≤ F) : False := by
    have h := minimal 2 2 0 0 0 3 0 h0 h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h5 (Nat.zero_le _) (by decide) (by decide) (by decide)
    omega
  have end7 (h0 : 2 ≤ A) (h1 : 1 ≤ B) (h2 : 1 ≤ C) (h3 : 1 ≤ D) (h4 : 2 ≤ E) : False := by
    have h := minimal 2 1 1 1 2 0 0 h0 h1 h2 h3 h4 (Nat.zero_le _) (Nat.zero_le _) (by decide) (by decide) (by decide)
    omega
  have end8 (h0 : 2 ≤ A) (h2 : 3 ≤ C) (h4 : 2 ≤ E) : False := by
    have h := minimal 2 0 3 0 2 0 0 h0 (Nat.zero_le _) h2 (Nat.zero_le _) h4 (Nat.zero_le _) (Nat.zero_le _) (by decide) (by decide) (by decide)
    omega
  have end9 (h0 : 5 ≤ A) (h1 : 2 ≤ B) (h6 : 6 ≤ G) : A = 5 ∧ B = 2 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0 ∧ G = 6 := by
    have h := minimal 5 2 0 0 0 0 6 h0 h1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h6 (by decide) (by decide) (by decide)
    omega
  have end10 (h0 : 5 ≤ A) (h3 : 6 ≤ D) (h4 : 2 ≤ E) : A = 5 ∧ B = 0 ∧ C = 0 ∧ D = 6 ∧ E = 2 ∧ F = 0 ∧ G = 0 := by
    have h := minimal 5 0 0 6 2 0 0 h0 (Nat.zero_le _) (Nat.zero_le _) h3 h4 (Nat.zero_le _) (Nat.zero_le _) (by decide) (by decide) (by decide)
    omega
  by_cases h1 : 2 ≤ A
  · by_cases h2 : 3 ≤ A
    · by_cases h3 : 5 ≤ A
      · by_cases h4 : 2 ≤ B
        · by_cases h5 : 2 ≤ E
          · exact False.elim (end3 (by omega) (by omega) (by omega))
          · by_cases h7 : 3 ≤ F
            · exact False.elim (end6 (by omega) (by omega) (by omega))
            · by_cases h9 : 2 ≤ G
              · by_cases h10 : 1 ≤ C
                · exact False.elim (end1 (by omega) (by omega) (by omega))
                · by_cases h12 : 2 ≤ D
                  · exact False.elim (end4 (by omega) (by omega) (by omega))
                  · by_cases h14 : 6 ≤ G
                    · exact Or.inl (end9 (by omega) (by omega) (by omega))
                    · by_cases h16 : 1 ≤ E
                      · by_cases h17 : 1 ≤ F
                        · exact False.elim (end5 (by omega) (by omega) (by omega) (by omega) (by omega))
                        · exfalso;omega
                      · exfalso;omega
              · exfalso;omega
        · by_cases h22 : 1 ≤ C
          · by_cases h23 : 1 ≤ F
            · exact False.elim (end0 (by omega) (by omega) (by omega))
            · by_cases h25 : 2 ≤ G
              · exact False.elim (end1 (by omega) (by omega) (by omega))
              · by_cases h27 : 2 ≤ E
                · by_cases h28 : 3 ≤ C
                  · exact False.elim (end8 (by omega) (by omega) (by omega))
                  · by_cases h30 : 1 ≤ D
                    · by_cases h31 : 6 ≤ D
                      · exact Or.inr (end10 (by omega) (by omega) (by omega))
                      · by_cases h33 : 1 ≤ B
                        · exact False.elim (end7 (by omega) (by omega) (by omega) (by omega) (by omega))
                        · exfalso;omega
                    · exfalso;omega
                · exfalso;omega
          · by_cases h38 : 2 ≤ D
            · by_cases h39 : 1 ≤ F
              · exact False.elim (end2 (by omega) (by omega) (by omega))
              · by_cases h41 : 2 ≤ G
                · exact False.elim (end4 (by omega) (by omega) (by omega))
                · by_cases h43 : 2 ≤ E
                  · by_cases h44 : 6 ≤ D
                    · exact Or.inr (end10 (by omega) (by omega) (by omega))
                    · exfalso;omega
                  · exfalso;omega
            · exfalso;omega
      · by_cases h49 : 2 ≤ B
        · by_cases h50 : 2 ≤ E
          · exact False.elim (end3 (by omega) (by omega) (by omega))
          · by_cases h52 : 3 ≤ F
            · exact False.elim (end6 (by omega) (by omega) (by omega))
            · exfalso;omega
        · by_cases h55 : 1 ≤ C
          · by_cases h56 : 2 ≤ G
            · exact False.elim (end1 (by omega) (by omega) (by omega))
            · by_cases h58 : 1 ≤ F
              · exact False.elim (end0 (by omega) (by omega) (by omega))
              · by_cases h60 : 2 ≤ E
                · by_cases h61 : 3 ≤ C
                  · exact False.elim (end8 (by omega) (by omega) (by omega))
                  · exfalso;omega
                · exfalso;omega
          · exfalso;omega
    · exfalso;omega
  · exfalso;omega

private theorem davenport_corner_two_side_radius_two_near (k : ℕ) (S T : Multiset ℕ)
    (left : ∀ v ∈ S, 0 < v ∧ v < 4) (right : ∀ v ∈ T, 0 < v ∧ v < 4)
    (minimal : multiset_is_minimal_zero_sum (planar_corner_opposite_side_sequence 2 k S T))
    (near : 13 ≤ k+S.card+T.card) :
    k+S.card+T.card = 13 ∧
    ((S = replicate 2 1 ∧ T = replicate 6 3) ∨ (S = replicate 6 3 ∧ T = replicate 2 1)) := by
  let B := S.count 1
  let C := S.count 2
  let D := S.count 3
  let E := T.count 1
  let F := T.count 2
  let G := T.count 3
  have es : S = boundaryTriple B C D := boundaryTriple_bounds S left
  have et : T = boundaryTriple E F G := boundaryTriple_bounds T right
  have sz (a b c : ℕ) : (boundaryTriple a b c).card = a+b+c := by simp [boundaryTriple]
  have sm (a b c : ℕ) : (boundaryTriple a b c).sum = a+2*b+3*c := by simp [boundaryTriple,nsmul_eq_mul];omega
  have le {a b c A B C : ℕ} (la : a ≤ A) (lb : b ≤ B) (lc : c ≤ C) : boundaryTriple a b c ≤ boundaryTriple A B C :=
    add_le_add (add_le_add ((replicate_le_replicate _).mpr la) ((replicate_le_replicate _).mpr lb)) ((replicate_le_replicate _).mpr lc)
  have eq (a b c d e f g : ℕ) : (planar_corner_opposite_side_sequence 2 a (boundaryTriple b c d) (boundaryTriple e f g)).sum = 0 ↔
      2*a+e = 2*(b+c+d)+g ∧ 2*a+b = d+2*(e+f+g) := by
    rw [planar_corner_opposite_side_sequence_sums,Prod.ext_iff]
    simp only [sz,sm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Prod.fst_zero,Prod.snd_zero]
    omega
  obtain ⟨x,y⟩ := (eq k B C D E F G).mp (es ▸ et ▸ minimal.2.1)
  have n := near
  rw [es,et,sz,sz] at n
  have h := two_side_seven_counts k B C D E F G x y (by omega) (by
    intro a b c d e f g ak bB cC dD eE fF gG xx yy pos
    let W := planar_corner_opposite_side_sequence 2 a (boundaryTriple b c d) (boundaryTriple e f g)
    have sub : W ≤ planar_corner_opposite_side_sequence 2 k S T := es ▸ et ▸ planar_corner_opposite_side_sequence_sub _ ak (le bB cC dD) (le eE fF gG)
    have card : W.card = a+b+c+d+e+f+g := by simp [W,planar_corner_opposite_side_sequence,sz];omega
    have nz : W ≠ 0 := card_pos.mp (card ▸ pos)
    have all := congrArg Multiset.card (minimal.2.2 W sub nz ((eq a b c d e f g).mpr ⟨xx,yy⟩))
    simpa only [card,planar_corner_opposite_side_sequence,card_add,card_map,card_replicate,es,et,sz,Nat.add_assoc] using all)
  rcases h with ⟨hk,b,c,d,e,f,g⟩|⟨hk,b,c,d,e,f,g⟩
  all_goals simp only [b,c,d] at es; simp only [e,f,g] at et
  all_goals simp [boundaryTriple] at es et
  all_goals simp [hk,es,et]

theorem davenport_box_corner_opposite_sides_extremal
    (m k : ℕ) (hm : 2 ≤ m) (S T : Multiset ℕ) (hk : 0 < k) (sl : S ≠ 0) (tl : T ≠ 0)
    (left : ∀ v ∈ S,0 < v ∧ v < 2*m) (right : ∀ v ∈ T,0 < v ∧ v < 2*m)
    (minimal : multiset_is_minimal_zero_sum (planar_corner_opposite_side_sequence m k S T)) :
    k+S.card+T.card ≤ 4*m^2-nat_least_prime_not_dvd m ∧
    (k+S.card+T.card = 4*m^2-nat_least_prime_not_dvd m →
      ∃ g h : ℕ, g*h = nat_least_prime_not_dvd m ∧ S = replicate S.card g ∧ T = replicate T.card h) := by
  let L := k+S.card+T.card
  let q := nat_least_prime_not_dvd m
  have qle : q ≤ 4*m^2 := by
    have h := (nat_least_prime_not_dvd_spec_and_bounds m hm).2.2.2
    dsimp only [q];omega
  have near (long : 4*m^2 ≤ L+q) : L+q = 4*m^2 ∧
      ∃ g h : ℕ, g*h = q ∧ S = replicate S.card g ∧ T = replicate T.card h := by
    by_cases two : m=2
    · subst m
      have val : q=3 := by
        have spec := nat_least_prime_not_dvd_spec_and_bounds 2 hm
        have up : q ≤ 3 := Nat.sInf_le (s:={p:ℕ|p.Prime ∧ ¬p∣2}) (show (3:ℕ).Prime ∧ ¬3∣2 by decide)
        have low : 2 ≤ q := spec.1.two_le
        have wrong : q≠2 := fun h => spec.2.1 (by change q∣2;rw [h])
        omega
      have hit : 13 ≤ k+S.card+T.card := by dsimp only [L] at long;norm_num at long;omega
      obtain ⟨size,cases⟩ := davenport_corner_two_side_radius_two_near k S T left right minimal hit
      refine ⟨by dsimp only [L];norm_num;omega,?_⟩
      rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨1,3,by omega,by simp,by simp⟩
      · exact ⟨3,1,by omega,by simp,by simp⟩
    · exact davenport_corner_two_side_near_offsets m k (by omega) S T hk sl tl left right minimal long
  change L ≤ 4*m^2-q ∧ (L=4*m^2-q → _)
  constructor
  · by_contra! high
    have h := (near (by omega)).1
    omega
  · intro h
    exact (near (by omega)).2
