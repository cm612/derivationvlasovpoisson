module
public import RepulsiveChaos.Stress.Pressure.Kernel

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

theorem pressure_spaceTime_apply {d : ℕ} (t : ℝ) (x : Space d) (i : Fin (d+1)) :
    spaceTimeVector t x i = Fin.cases t (fun j => x j) i := by
  unfold spaceTimeVector
  simp

theorem pressure_sum_enum {n : ℕ} {M : Type*} [AddCommMonoid M]
    (m : Finset (Fin n)) (f : Fin n → M) :
    (∑ i : Fin m.card, f ((m.orderIsoOfFin rfl i : m) : Fin n)) = ∑ i ∈ m, f i := by
  classical
  let e := m.orderIsoOfFin rfl
  change (∑ i : Fin m.card, f (e i).val) = _
  apply Finset.sum_bij (fun i _ => (e i).val)
  · intro i _
    exact (e i).property
  · intro i _ j _ hij
    exact e.injective (Subtype.ext hij)
  · intro j hj
    exact ⟨e.symm ⟨j,hj⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩
  · simp

theorem pressure_pair_sum_enum {n : ℕ} {M : Type*} [AddCommMonoid M]
    (m : Finset (Fin n)) (f : Fin n → Fin n → M) :
    (∑ i : Fin m.card, ∑ j ∈ Finset.Ioi i,
      f ((m.orderIsoOfFin rfl i : m) : Fin n) ((m.orderIsoOfFin rfl j : m) : Fin n)) =
      ∑ i ∈ m, ∑ j ∈ m.filter (fun j => i<j), f i j := by
  classical
  let e := m.orderIsoOfFin rfl
  change (∑ i : Fin m.card, ∑ j ∈ Finset.Ioi i, f (e i).val (e j).val) = _
  rw [← pressure_sum_enum m (fun i => ∑ j ∈ m.filter (fun j => i<j), f i j)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_bij (fun j _ => (e j).val)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(e j).property, e.lt_iff_lt.mpr (Finset.mem_Ioi.mp hj)⟩
  · intro j _ k _ hjk
    exact e.injective (Subtype.ext hjk)
  · intro j hj
    obtain ⟨hjm,hij⟩ := Finset.mem_filter.mp hj
    let k := e.symm ⟨j,hjm⟩
    have he : e k = ⟨j,hjm⟩ := e.apply_symm_apply _
    exact ⟨k, Finset.mem_Ioi.mpr (e.lt_iff_lt.mp (by rw [he]; exact hij)), congrArg Subtype.val he⟩
  · intro j hj
    rfl

theorem pressure_projected_difference {d : ℕ} (P : CoordinateProj d) (v w b : Pos) :
    projection P (v-b) - projection P (w-b) = projection P (v-w) := by
  ext i
  change (v (P i)-b (P i))-(w (P i)-b (P i)) = v (P i)-w (P i)
  ring

theorem pressure_cubeVel_PSD {n : ℕ} (a : StressPaths n) (H τ : ℝ)
    (m : Finset (Fin n)) : PSD (cubeVel a H τ m) := by
  unfold cubeVel
  apply pressure_PSD_sum
  intro i _
  apply pressure_PSD_sum
  intro j _
  exact pressure_PSD_outer _

theorem pressure_cubeForce_PSD {n : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (H τ : ℝ) (m : Finset (Fin n)) : PSD (cubeForce p a H τ m) := by
  unfold cubeForce
  apply pressure_PSD_sum
  intro i _
  apply pressure_PSD_sum
  intro j _
  exact pressure_PSD_smul (pressure_PSD_outer _) (pressure_scaledStress_nonneg p a hp H τ i j)

theorem pressure_cube_pressure_block {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (m : Finset (Fin n)) :
    (∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j),
      scaledStress p a H τ i j • outerMatrix (frameP a P H τ i j)) =
      Matrix.of (fun (i j : Fin (d+1)) => Fin.cases (0 : ℝ) (fun k =>
        Fin.cases (0 : ℝ) (fun l => projectMatrix P (cubeForce p a H τ m) k l) j) i) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.sum_apply, frameP, pressure_spaceTime_apply, outerMatrix,
      cubeForce, projectMatrix, projection]

theorem pressure_cube_velocity_block {n d : ℕ} (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (m : Finset (Fin n)) :
    (∑ i : Fin m.card, ∑ j ∈ Finset.Ioi i,
      outerMatrix (projection P (scaledV a H τ (m.orderIsoOfFin rfl i).val-frameVec b) -
        projection P (scaledV a H τ (m.orderIsoOfFin rfl j).val-frameVec b))) =
      projectMatrix P (cubeVel a H τ m) := by
  simp only [pressure_projected_difference]
  rw [pressure_pair_sum_enum m (fun i j => outerMatrix (projection P (scaledV a H τ i - scaledV a H τ j)))]
  ext i j
  simp [cubeVel, projectMatrix, Matrix.sum_apply, outerMatrix, scaledW, projection]

theorem pressure_cube_det_of_input
    (hX5 : ∀ {d m : ℕ}, 1 ≤ m → ∀ (V : Fin m → Space d)
      (S : Matrix (Fin d) (Fin d) ℝ),
      Matrix.det ((∑ i, outerMatrix (spaceTimeVector 1 (V i))) +
        Matrix.of (fun (i j : Fin (d+1)) => Fin.cases (0 : ℝ) (fun a =>
          Fin.cases (0 : ℝ) (fun b => S a b) j) i)) =
      (m : ℝ) * Matrix.det
        ((m : ℝ)⁻¹ • (∑ i, ∑ j ∈ Finset.Ioi i, outerMatrix (V i-V j)) + S))
    {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (m : Finset (Fin n)) :
    (m.Nonempty → (cubeMatrix p a P H τ b m).det =
      (m.card:ℝ)*(projectMatrix P ((m.card:ℝ)⁻¹ • cubeVel a H τ m +
        cubeForce p a H τ m)).det) ∧
    (m=∅ → cubeMatrix p a P H τ b m=0) := by
  constructor
  · intro hm
    have hcard : 1 ≤ m.card := Finset.card_pos.mpr hm
    have h := hX5 hcard (fun i => projection P (scaledV a H τ (m.orderIsoOfFin rfl i).val-
      frameVec b)) (projectMatrix P (cubeForce p a H τ m))
    change ((∑ i : Fin m.card, outerMatrix (frameH a P H τ b (m.orderIsoOfFin rfl i).val)) +
      _).det = _ at h
    rw [pressure_sum_enum m (fun i => outerMatrix (frameH a P H τ b i))] at h
    rw [← pressure_cube_pressure_block] at h
    rw [pressure_cube_velocity_block] at h
    unfold cubeMatrix
    rw [h]
    rfl
  · rintro rfl
    simp [cubeMatrix]

end RepulsiveChaos
