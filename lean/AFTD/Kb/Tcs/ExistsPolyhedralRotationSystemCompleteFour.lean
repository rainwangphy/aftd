import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPolyhedralRotationSystem
import AFTD.Kb.Tcs.SimpleGraphRotationFacePerm
import AFTD.Kb.Tcs.SimpleGraphIsRotationSystem

/-!
# exists_polyhedral_rotation_system_complete_four

Topic: graphs   Node: 5ec9dd00b9df

Provenance: helper lemma. arXiv:2612.12823 Sec. 1

The complete graph K_4 on four vertices admits a polyhedral rotation system: there exists a permutation σ of the darts of ⊤ : SimpleGraph (Fin 4) such that simple_graph_is_polyhedral_rotation_system (⊤ : SimpleGraph (Fin 4)) σ.
-/

def exists_polyhedral_rotation_system_complete_four_next : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 3, 1, 2], ![2, 1, 3, 0], ![3, 0, 2, 1], ![1, 2, 0, 3]]

def exists_polyhedral_rotation_system_complete_four_prev : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 2, 3, 1], ![3, 1, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3]]

def exists_polyhedral_rotation_system_complete_four_rot
    (d : (⊤ : SimpleGraph (Fin 4)).Dart) : (⊤ : SimpleGraph (Fin 4)).Dart :=
  ⟨(d.fst, exists_polyhedral_rotation_system_complete_four_next d.fst d.snd), by
    have hd : d.fst ≠ d.snd := d.adj
    revert hd
    generalize d.fst = u
    generalize d.snd = v
    fin_cases u <;> fin_cases v <;> decide⟩

def exists_polyhedral_rotation_system_complete_four_rot_inv
    (d : (⊤ : SimpleGraph (Fin 4)).Dart) : (⊤ : SimpleGraph (Fin 4)).Dart :=
  ⟨(d.fst, exists_polyhedral_rotation_system_complete_four_prev d.fst d.snd), by
    have hd : d.fst ≠ d.snd := d.adj
    revert hd
    generalize d.fst = u
    generalize d.snd = v
    fin_cases u <;> fin_cases v <;> decide⟩

def exists_polyhedral_rotation_system_complete_four_sigma :
    Equiv.Perm (⊤ : SimpleGraph (Fin 4)).Dart where
  toFun := exists_polyhedral_rotation_system_complete_four_rot
  invFun := exists_polyhedral_rotation_system_complete_four_rot_inv
  left_inv d := by
    ext
    · rfl
    · dsimp [exists_polyhedral_rotation_system_complete_four_rot,
             exists_polyhedral_rotation_system_complete_four_rot_inv]
      have hd : d.fst ≠ d.snd := d.adj
      revert hd
      generalize d.fst = u
      generalize d.snd = v
      fin_cases u <;> fin_cases v <;> decide
  right_inv d := by
    ext
    · rfl
    · dsimp [exists_polyhedral_rotation_system_complete_four_rot,
             exists_polyhedral_rotation_system_complete_four_rot_inv]
      have hd : d.fst ≠ d.snd := d.adj
      revert hd
      generalize d.fst = u
      generalize d.snd = v
      fin_cases u <;> fin_cases v <;> decide

theorem exists_polyhedral_rotation_system_complete_four_polyhedral :
    simple_graph_is_polyhedral_rotation_system
      (⊤ : SimpleGraph (Fin 4))
      exists_polyhedral_rotation_system_complete_four_sigma := by
  dsimp [simple_graph_is_polyhedral_rotation_system, simple_graph_is_rotation_system]
  decide

/-- The complete graph on four vertices admits a polyhedral rotation system. -/
theorem exists_polyhedral_rotation_system_complete_four :
    ∃ σ : Equiv.Perm (⊤ : SimpleGraph (Fin 4)).Dart,
      simple_graph_is_polyhedral_rotation_system (⊤ : SimpleGraph (Fin 4)) σ := ⟨exists_polyhedral_rotation_system_complete_four_sigma,
   exists_polyhedral_rotation_system_complete_four_polyhedral⟩
