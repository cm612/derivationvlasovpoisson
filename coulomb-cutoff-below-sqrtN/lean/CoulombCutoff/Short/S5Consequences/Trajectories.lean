module

public import CoulombCutoff.Short.S5Consequences.ForceDefect
public import CoulombCutoff.Short.S5Consequences.Gronwall

/-!
# Remark 5: trajectories

Realises Remark 5 "Trajectories" of rev4 (L755-766, R4.5.1; node A.S5.2): with
`Z̄_i(t) = φ_{t,0}(Z_i(0))` the Vlasov characteristic started from the same initial point,
* `E ∑_i |ΔF_i|² ≲ 1/ε` (`E_forceDefect_sq_le`, A.S5.3),
* `E sup_{t ≤ T} |Z_1(t) - Z̄_1(t)|² ≲_T ∫_0^T E|ΔF_1|² dt ≲_T 1/(N ε)` (A.S5.3, A.S5.4:
  Gronwall and exchangeability),
* "coupling equal labels gives propagation of chaos on path space".

Lean form (`TrajectoryStatement`, `trajectory_error_holds`): three clauses with one constant `C`
depending only on `ω, T, c, M, B`:
1. the force defect bound at each `t ∈ [0, T]`;
2. the sup bound for *every* label `i` (the paper writes `Z_1`; exchangeability gives all labels,
   and the statement for all labels is what the proof yields);
3. the path-space chaos sentence read as the statement it implies: the coupling of the law of the
   first `k` trajectories (`trajectoryLaw`) and the law of `k` independent characteristics
   (`characteristicLaw`, i.i.d. initial points `f_in dz`), namely the pair
   `((Z_i)_{i<k}, (Z̄_i)_{i<k})` under the initial law, has expected path-space squared distance
   `E sup_{t≤T} ∑_{i<k} d(Z_i(t), Z̄_i(t))² ≤ C k/(N ε)`. The statement asserts the existence of
   a probability coupling with the two marginals (the explicit coupling is the one above).
Differs from the paper: the chaos assertion is only a sentence there (nothing displayed); `|Z|²` is
`phaseDist²`; expectations are `lintegral`s (`ENNReal`), no measurability claimed; `N ≥ 2` with
enlarged constants (D6); `φ` is any characteristic of `f` (unique, A.I4.1).

Main declarations: `trajectoryLaw`, `characteristicLaw`, `pathSqDist`, `TrajectoryStatement`,
`trajectory_error_holds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Law on path space of the first `k` interacting trajectories `(t ↦ Z_i(t))_{i<k}`, `Z(0)`
distributed as `(f_in dz)^{⊗N}` (R4.5.1; A.S5.2). -/
noncomputable def trajectoryLaw {N : ℕ} (Φ : ℝ → Config N → Config N) (fin : Phase → ℝ) (k : ℕ)
    (h : k ≤ N) : Measure (Fin k → ℝ → Phase) :=
  (initialLaw fin N).map (fun Z₀ i t => Φ t Z₀ (Fin.castLE h i))

/-- Law on path space of `k` independent Vlasov characteristics `t ↦ φ_{t,0}(Y_i)` started from
i.i.d. points `Y_i ~ f_in dz` (R4.5.1; A.S5.2). -/
noncomputable def characteristicLaw (φ : ℝ → ℝ → Phase → Phase) (fin : Phase → ℝ) (k : ℕ) :
    Measure (Fin k → ℝ → Phase) :=
  (Measure.pi (fun _ : Fin k => initialMeasure fin)).map (fun Y i t => φ t 0 (Y i))

/-- Squared path-space distance on `[0, T]`: `sup_{t ≤ T} ∑_{i<k} d(γ_i(t), γ'_i(t))²`
(`ENNReal`-valued; R4.5.1; A.S5.2). -/
noncomputable def pathSqDist {k : ℕ} (T : ℝ) (γ γ' : Fin k → ℝ → Phase) : ENNReal :=
  ⨆ t ∈ Set.Icc (0 : ℝ) T, ENNReal.ofReal (∑ i, phaseDist (γ i t) (γ' i t) ^ 2)

/-- **Remark 5** (rev4 L755-766; R4.5.1; A.S5.2), clause by clause (see the module docstring). -/
def TrajectoryStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ,
    ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin → ∀ φ : ℝ → ℝ → Phase → Phase,
      IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          ∫⁻ Z₀, ENNReal.ofReal (∑ i, ‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2) ∂(initialLaw fin N) ≤
            ENNReal.ofReal (C * (shortCutoff N)⁻¹)) ∧
        (∀ i : Fin N,
          ∫⁻ Z₀, ⨆ t ∈ Set.Icc (0 : ℝ) T,
              ENNReal.ofReal (phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ^ 2) ∂(initialLaw fin N) ≤
            ENNReal.ofReal (C / ((N : ℝ) * shortCutoff N))) ∧
        (∀ (k : ℕ) (h : k ≤ N), ∃ π : Measure ((Fin k → ℝ → Phase) × (Fin k → ℝ → Phase)),
          IsProbabilityMeasure π ∧ π.map Prod.fst = trajectoryLaw Φ fin k h ∧
          π.map Prod.snd = characteristicLaw φ fin k ∧
          ∫⁻ γ, pathSqDist T γ.1 γ.2 ∂π ≤
            ENNReal.ofReal (C * k / ((N : ℝ) * shortCutoff N)))

/-- Remark 5 holds (A.S5.2): from `E_forceDefect_sq_le` (A.S5.3), `sup_Z_sub_barZ_sq_le` (A.S5.4,
with the Lipschitz constant of `E_t` from `eq:bounds`, A.S2.1), exchangeability, and the explicit
coupling. -/
theorem trajectory_error_holds : TrajectoryStatement := by
  sorry

end CoulombCutoff
