module

public import VPFPChaos.Tracking.H4.Close.BJ2
public import VPFPChaos.Tracking.H4.Close.BDomain
public import VPFPChaos.Tracking.H4.Close.BExchC
public import VPFPChaos.Tracking.H2.Close.FinM

/-!
# Lintegral form of the flux majorant

Integrating the weighted flux majorant `wt · ψ · (B + N^{-1} Σ_{j ≥ k} |A(x_i - x_j)|)` against the
sample law gives, with `n ≤ N`, at most
`∫ ψ (B h_k + e^L A_k) dz`, where `A_k(z) = ∫ |A(z_i - y)| h_{k+1}(z,y) dy`.
The `B`-part is the density identity at level `k`; the `A`-part uses exchangeability to move every
label `j ≥ k` to the label `k`, and domination at level `k+1`.

Main declarations: `trkH4b_weight_eq`, `trkH4b_Ak`, `trkH4b_Ak_measurable`, `trkH4b_flux_lint`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The H2 weight is the H4 weight. -/
theorem trkH4b_weight_eq (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n k : ℕ} (hk : k ≤ n) (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (mfun : ℝ → ℝ) :
    trkH2_weight φ m N b M0 T E k hk α u Gfun mfun = trkH4_weight φ m N b M0 T E k hk α u Gfun mfun := by
  rw [VPFPChaos.Tracking.H2.trkH2_weight_eq_trkH3]
  rfl

/-- A finite sum of lintegrals. -/
theorem trkH4b_lint_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, AEMeasurable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hj]
    rw [lintegral_add_left' (hf j (Finset.mem_insert_self _ _)), ih hs]

/-- The one-label density integral `A_k(z) = ∫ |A(z_i - y)| h_{k+1}(z, y) dy`. -/
noncomputable def trkH4b_Ak (φ : Pos → ℝ) (N : ℕ) {k : ℕ} (i : Fin k)
    (h : (Fin (k + 1) → Phase) → ℝ) (z : Fin k → Phase) : ℝ≥0∞ :=
  ∫⁻ y : Fin 1 → Phase, ENNReal.ofReal ‖trkH2_A φ (trkH2_a N) ((z i).1 - (y 0).1)‖
    * ENNReal.ofReal (h (Fin.append z y))

/-- `A_k` is measurable when the density is. -/
theorem trkH4b_Ak_measurable (φ : Pos → ℝ) (hφ : trkH2_Mollifier φ) (N : ℕ) (hN : 1 ≤ N)
    {k : ℕ} (i : Fin k) {h : (Fin (k + 1) → Phase) → ℝ} (hh : Measurable h) :
    Measurable (trkH4b_Ak φ N i h) := by
  have hA : Measurable (fun x : Pos => ENNReal.ofReal ‖trkH2_A φ (trkH2_a N) x‖) :=
    ENNReal.measurable_ofReal.comp
      (VPFPChaos.Tracking.H2.Close.trkH2f_A_meas hφ hN).norm
  have m1 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => (p.1 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  have m2 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => (p.2 0).1) :=
    measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)
  have hF : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      ENNReal.ofReal ‖trkH2_A φ (trkH2_a N) ((p.1 i).1 - (p.2 0).1)‖
        * ENNReal.ofReal (h (Fin.append p.1 p.2))) :=
    (hA.comp (m1.sub m2)).mul
      (ENNReal.measurable_ofReal.comp (hh.comp (trkH4b_append_measurable k 1)))
  exact hF.lintegral_prod_right'

end VPFPChaos.Tracking.H4.Close
