module

public import RieszChaos.ProofsB.SignCore.SgePathOuter
public import RieszChaos.ProofsB.SignCore.SgePathRecurrence
public import RieszChaos.ProofsB.SignCore.SgePathScale

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

/-- Scale every initial mark and the output of the given path family. -/
noncomputable def sgePathCoordinates {N : ℕ} (row : ScalesRow)
    (P : ℝ → Config N → Phase) (u : ℝ) (x : Config N) : Phase :=
  scalePhase (signBPrime row N) (signH row N)
    (P u (fun j => unscalePhase (signBPrime row N) (signH row N) (x j)))

def sgeBackgroundStep (n t : ℕ) : SgePathStep :=
  if t + 1 = n then .fine else .coarse

/-- The actual force update in scaled mark coordinates. -/
noncomputable def sgeCoordinateUpdate {N : ℕ} (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (e : SgePathStep) (p : Fin N) (S : Finset (Fin N))
    (P : ℝ → Config N → Phase) (Q : Fin N → ℝ → Config N → Phase)
    (u : ℝ) (x : Config N) : Phase :=
  freeScaled (signH row N) u (x p) +
    ∑ q ∈ S, sgePathKick (signBPrime row N) (signH row N) u (fun v =>
      sgePathOuter α χ row N (e.radius row N) (signBPrime row N) (signH row N)
        (sgePathCoordinates row P v x, sgePathCoordinates row (Q q) v x))

theorem sge_background_coordinates_succ {N : ℕ} {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n t : ℕ} {s u : ℝ} {i j p : Fin N}
    (x : Config N) (hN : 1 ≤ N) (hu : 0 ≤ u) (hp : p ∈ predictionIndexSet i j)
    (hcont : ∀ q ∈ (predictionIndexSet i j).erase p,
      let Z := fun k => unscalePhase (signBPrime row N) (signH row N) (x k)
      ContinuousOn (sgePathForce α χ row N ((sgeBackgroundStep n t).radius row N)
        (fun v => backgroundPath α χ row Φ n s N i j t p v Z)
        (fun v => backgroundPath α χ row Φ n s N i j t q v Z)) (Icc 0 u)) :
    sgePathCoordinates row (backgroundPath α χ row Φ n s N i j (t+1) p) u x =
      sgeCoordinateUpdate α χ row (sgeBackgroundStep n t) p ((predictionIndexSet i j).erase p)
        (backgroundPath α χ row Φ n s N i j t p) (backgroundPath α χ row Φ n s N i j t) u x := by
  let b := signBPrime row N
  let h := signH row N
  let Z := fun k => unscalePhase b h (x k)
  have hb := (signBPrime_pos' row hN).ne'
  have hh := (signH_pos' row hN).ne'
  have he : (sgeBackgroundStep n t).radius row N =
      if t + 1 = n then signBPrime row N else signB row N := by
    by_cases hn : t+1 = n <;> simp [sgeBackgroundStep, hn, SgePathStep.radius]
  change scalePhase b h (backgroundPath α χ row Φ n s N i j (t+1) p u Z) = _
  rw [sge_background_succ Z hb hh hu hp (by simpa only [← he] using hcont), ← he]
  have hZ : scalePhase b h (Z p) = x p := scalePhase_unscalePhase hb hh _
  rw [hZ]
  unfold sgeCoordinateUpdate
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  funext v
  exact (sge_path_outer_force hb hh
    (fun v => backgroundPath α χ row Φ n s N i j t p v Z)
    (fun v => backgroundPath α χ row Φ n s N i j t q v Z) v).symm

theorem sge_tested_coordinates_succ {N : ℕ} {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n t : ℕ} {s u : ℝ} {i j p : Fin N}
    (x : Config N) (hN : 1 ≤ N) (hu : 0 ≤ u)
    (hcont : ∀ q ∈ predictionIndexSet i j,
      let Z := fun k => unscalePhase (signBPrime row N) (signH row N) (x k)
      ContinuousOn (sgePathForce α χ row N (signB row N)
        (fun v => testedPath α χ row Φ n s N i j p t v Z)
        (fun v => backgroundPath α χ row Φ n s N i j n q v Z)) (Icc 0 u)) :
    sgePathCoordinates row (testedPath α χ row Φ n s N i j p (t+1)) u x =
      sgeCoordinateUpdate α χ row .tested p (predictionIndexSet i j)
        (testedPath α χ row Φ n s N i j p t) (backgroundPath α χ row Φ n s N i j n) u x := by
  let b := signBPrime row N
  let h := signH row N
  let Z := fun k => unscalePhase b h (x k)
  have hb := (signBPrime_pos' row hN).ne'
  have hh := (signH_pos' row hN).ne'
  change scalePhase b h (testedPath α χ row Φ n s N i j p (t+1) u Z) = _
  rw [sge_tested_succ Z hb hh hu hcont]
  have hZ : scalePhase b h (Z p) = x p := scalePhase_unscalePhase hb hh _
  rw [hZ]
  unfold sgeCoordinateUpdate
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  funext v
  exact (sge_path_outer_force hb hh
    (fun v => testedPath α χ row Φ n s N i j p t v Z)
    (fun v => backgroundPath α χ row Φ n s N i j n q v Z) v).symm

#print axioms sge_background_coordinates_succ
#print axioms sge_tested_coordinates_succ

end RieszChaos.ProofsB
