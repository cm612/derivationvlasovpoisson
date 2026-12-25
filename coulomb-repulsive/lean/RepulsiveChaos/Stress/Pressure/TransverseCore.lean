module
public import RepulsiveChaos.Stress.Pressure.MixCore

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

theorem pressure_transverse_fintype {ι : Type*} [Fintype ι] (v n : ι → Pos)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hn : ∀ i, ‖n i‖ = 1) :
    let A := ∑ i, outerMatrix (v i)
    let S := ∑ i, a i • outerMatrix (n i)
    (∑ i, Real.sqrt (a i) * ‖v i - (inner ℝ (v i) (n i)) • n i‖) ≤
      Real.sqrt 6 * Real.sqrt (mixedTrace A S) := by
  let e := (Fintype.equivFin ι).symm
  have h := transverse_tensor_bound (v ∘ e) (n ∘ e) (a ∘ e) (fun i => ha (e i)) (fun i => hn (e i))
  dsimp only [Function.comp_apply] at h
  change _ ≤ Real.sqrt 6 * Real.sqrt (mixedTrace (∑ i, outerMatrix (v (e i))) (∑ i, a (e i) • outerMatrix (n (e i)))) at h
  rw [e.sum_comp (fun i => Real.sqrt (a i)*‖v i-(inner ℝ (v i) (n i)) • n i‖),
    e.sum_comp (fun i => outerMatrix (v i)),e.sum_comp (fun i => a i • outerMatrix (n i))] at h
  exact h

/-- Unordered edges internal to a fixed velocity bin and physical cube. -/
noncomputable def pressureCubeEdges {n : ℕ} (m : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (m.product m).filter (fun ij => ij.1 < ij.2)

theorem pressure_cubeEdges_sum {n : ℕ} {M : Type*} [AddCommMonoid M]
    (m : Finset (Fin n)) (f : Fin n → Fin n → M) :
    (∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j), f i j) =
      ∑ ij : {x // x ∈ pressureCubeEdges m}, f ij.1.1 ij.1.2 := by
  rw [← Finset.sum_subtype (pressureCubeEdges m) (fun _ => Iff.rfl) (fun ij : Fin n × Fin n => f ij.1 ij.2)]
  unfold pressureCubeEdges
  rw [Finset.sum_filter]
  change _ = ∑ ij ∈ m ×ˢ m, if ij.1 < ij.2 then f ij.1 ij.2 else 0
  rw [Finset.sum_product m m (fun ij => if ij.1 < ij.2 then f ij.1 ij.2 else 0)]
  simp_rw [Finset.sum_filter]

noncomputable def pressureScaledPerp {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : Pos :=
  scaledW a H τ i j - (inner ℝ (scaledW a H τ i j) (scaledN a H τ i j)) • scaledN a H τ i j

theorem pressure_scaledPerp_one {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) :
    pressureScaledPerp a 1 t i j = perpV a t i j := by
  simp [pressureScaledPerp,perpV,scaledW,scaledV,scaledN,relV]

theorem pressure_transverse_cube {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H τ : ℝ) (ht : τ/H ∈ Icc 0 p.T) (m : Finset (Fin n)) :
    (∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j),
      Real.sqrt (scaledStress p a H τ i j)*‖pressureScaledPerp a H τ i j‖) ≤
      Real.sqrt 6 * Real.sqrt (mixedTrace (cubeVel a H τ m) (cubeForce p a H τ m)) := by
  let ι := {x // x ∈ pressureCubeEdges m}
  let v (q : ι) := scaledW a H τ q.1.1 q.1.2
  let N (q : ι) := scaledN a H τ q.1.1 q.1.2
  let w (q : ι) := scaledStress p a H τ q.1.1 q.1.2
  have hN (q : ι) : ‖N q‖ = 1 :=
    pressure_scaledN_unit p a ha H τ ht _ _ (Finset.mem_filter.mp q.2).2.ne
  have hw (q : ι) : 0 ≤ w q := pressure_scaledStress_nonneg p a ha.valid H τ _ _
  have h := pressure_transverse_fintype v N w hw hN
  dsimp only at h
  unfold cubeVel cubeForce
  rw [pressure_cubeEdges_sum,pressure_cubeEdges_sum,pressure_cubeEdges_sum]
  exact h

end RepulsiveChaos
