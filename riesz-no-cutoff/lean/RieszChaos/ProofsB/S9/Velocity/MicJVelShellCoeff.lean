module

public import RieszChaos.ProofsB.S9.Velocity.MicJVelShellAux

/-!
# S9 velocity shell: shell coefficients, integrands and dyadic constants

The shell restriction of `predictionJCoeff`, its partition into dyadic
shells, the coefficient bounds, the joint measurable integrand, and the
dyadic constants `U_k`, `c_k`, `micJVelShellConst`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Restriction of the coefficient `predictionJCoeff` to the `k`-th
velocity shell. -/
noncomputable def micJVelShellCoeff (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z : Phase) (k : ℕ) (p : ℝ × Phase) : ℝ := by
  classical
  let W : Pos := velocity (independentRel Φ s p.1 z p.2)
  exact if (1 / 2 : ℝ) ^ (k + 1) < predictionRho row N lval W ∧
        predictionRho row N lval W ≤ (1 / 2 : ℝ) ^ k then
    predictionJCoeff row N lval Φ s z p.2 p.1
  else 0

lemma micJVelShellCoeff_apply (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z : Phase) (k : ℕ) (u : ℝ) (z' : Phase) :
    micJVelShellCoeff row N lval Φ s z k (u, z') =
      if (1 / 2 : ℝ) ^ (k + 1) <
            predictionRho row N lval (velocity (independentRel Φ s u z z')) ∧
          predictionRho row N lval (velocity (independentRel Φ s u z z')) ≤ (1 / 2 : ℝ) ^ k then
        predictionJCoeff row N lval Φ s z z' u
      else 0 := rfl

/-- Partition of `predictionJCoeff` into its dyadic velocity shells. -/
lemma micJVelJCoeff_eq_tsum_shell
    {row : ScalesRow} (hd1 : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z : Phase) (u : ℝ) (z' : Phase) :
    predictionJCoeff row N lval Φ s z z' u =
      ∑' k : ℕ, micJVelShellCoeff row N lval Φ s z k (u, z') := by
  classical
  let W : Pos := velocity (independentRel Φ s u z z')
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W (predictionTheta_pos row hN hl)
  have hρle : predictionRho row N lval W ≤ 1 :=
    predictionRho_le_one hd1 hN hl hlh W
  obtain ⟨k0, ⟨hlo, hhi⟩, huniq⟩ := micJVel_dyadic_shell_unique hρpos hρle
  rw [tsum_eq_single k0]
  · rw [micJVelShellCoeff_apply]
    have hcond : (1 / 2 : ℝ) ^ (k0 + 1) <
          predictionRho row N lval (velocity (independentRel Φ s u z z')) ∧
        predictionRho row N lval (velocity (independentRel Φ s u z z')) ≤
          (1 / 2 : ℝ) ^ k0 := by
      constructor
      · simpa [W] using hlo
      · simpa [W] using hhi
    rw [if_pos hcond]
  · intro k hk
    rw [micJVelShellCoeff_apply]
    have hcond : ¬ ((1 / 2 : ℝ) ^ (k + 1) <
          predictionRho row N lval (velocity (independentRel Φ s u z z')) ∧
        predictionRho row N lval (velocity (independentRel Φ s u z z')) ≤
          (1 / 2 : ℝ) ^ k) := by
      intro hmemk
      have hmemW : W ∈ micJVelShellSet row N lval k := by
        simpa [W, micJVelShellSet] using hmemk
      exact hk (huniq k hmemW)
    rw [if_neg hcond]

lemma micJVelShellCoeff_nonneg
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (z : Phase) (k : ℕ) (u : ℝ) (z' : Phase) :
    0 ≤ micJVelShellCoeff row N lval Φ s z k (u, z') := by
  classical
  rw [micJVelShellCoeff_apply]
  by_cases h : (1 / 2 : ℝ) ^ (k + 1) <
        predictionRho row N lval (velocity (independentRel Φ s u z z')) ∧
      predictionRho row N lval (velocity (independentRel Φ s u z z')) ≤ (1 / 2 : ℝ) ^ k
  · rw [if_pos h]
    exact predictionJCoeff_nonneg row hN hl Φ s z z' u
  · rw [if_neg h]




/-- On shell `k`, the shell coefficient is bounded by
`2 U⁻¹ c^{-(2-d)}`. -/
lemma micJVelShellCoeff_le_bound
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd1 : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z : Phase) (k : ℕ) (u : ℝ) (z' : Phase) :
    micJVelShellCoeff row N lval Φ s z k (u, z') ≤
      2 * ((1 / 2 : ℝ) ^ k)⁻¹ *
        (lval * ((1 / 2 : ℝ) ^ k) ^ (-(predictionP row))) ^ (-(2 - (row.d : ℝ))) := by
  classical
  rw [micJVelShellCoeff_apply]
  by_cases h :
      (1 / 2 : ℝ) ^ (k + 1) <
          predictionRho row N lval (velocity (independentRel Φ s u z z')) ∧
        predictionRho row N lval (velocity (independentRel Φ s u z z')) ≤
          (1 / 2 : ℝ) ^ k
  · rw [if_pos h]
    have hmemW : velocity (independentRel Φ s u z z') ∈
        micJVelShellSet row N lval k := by
      simpa [micJVelShellSet] using h
    have hgeom := micJVel_shell_geometry (row := row) hd1 hN hl hlh
      (k := k) (W := velocity (independentRel Φ s u z z')) hmemW
    obtain ⟨hU0, hc0, hρgt, hρle, hBge, hBle, _, hcoeff⟩ := hgeom
    have hnonneg : 0 ≤ 2 * ((1 / 2 : ℝ) ^ k)⁻¹ *
        (lval * ((1 / 2 : ℝ) ^ k) ^ (-(predictionP row))) ^ (-(2 - (row.d : ℝ))) := by
      have hpow : 0 < (lval * ((1 / 2 : ℝ) ^ k) ^ (-(predictionP row))) ^
          (-(2 - (row.d : ℝ))) :=
        Real.rpow_pos_of_pos hc0 _
      positivity
    by_cases hY : ‖position (independentRel Φ s u z z')‖ ≤
        3 * predictionRadius row N lval (velocity (independentRel Φ s u z z'))
    · have hJC : predictionJCoeff row N lval Φ s z z' u =
          1 / (predictionRho row N lval (velocity (independentRel Φ s u z z')) *
            predictionRadius row N lval (velocity (independentRel Φ s u z z')) ^
              (2 - (row.d : ℝ))) := by
        simp [predictionJCoeff, hY]
      rw [hJC]
      exact hcoeff
    · have hJC : predictionJCoeff row N lval Φ s z z' u = 0 := by
        simp [predictionJCoeff, hY]
      rw [hJC]
      exact hnonneg
  · rw [if_neg h]
    have hU0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have hc0 : 0 < lval * ((1 / 2 : ℝ) ^ k) ^ (-(predictionP row)) :=
      mul_pos hl (Real.rpow_pos_of_pos hU0 _)
    have hpow : 0 < (lval * ((1 / 2 : ℝ) ^ k) ^ (-(predictionP row))) ^
        (-(2 - (row.d : ℝ))) := Real.rpow_pos_of_pos hc0 _
    exact le_trans le_rfl (by positivity)

/-- Joint measurability in `(u, z')` of the shell coefficient. -/
lemma measurable_micJVelShellCoeff
    (flow : IndependentVlasovFlow α T f)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (s : ℝ) (z : Phase) (k : ℕ) :
    Measurable (micJVelShellCoeff row N lval flow.Φ s z k) := by
  classical
  have hmap2 : Measurable (fun p : ℝ × Phase => ((s + p.1, s), p.2)) :=
    (((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_snd)
  have hmap1 : Measurable (fun p : ℝ × Phase => ((s + p.1, s), z)) :=
    (((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_const)
  have hψ2 : Measurable (fun p : ℝ × Phase => flow.Φ (s + p.1) s p.2) :=
    flow.measurable.comp hmap2
  have hψ1 : Measurable (fun p : ℝ × Phase => flow.Φ (s + p.1) s z) :=
    flow.measurable.comp hmap1
  have hrel : Measurable (fun p : ℝ × Phase => independentRel flow.Φ s p.1 z p.2) :=
    hψ1.sub hψ2
  have hvel_meas : Measurable (fun p : ℝ × Phase =>
      velocity (independentRel flow.Φ s p.1 z p.2)) := by
    have hcontr : Continuous (fun q : Phase => velocity q) := by
      simpa [velocity] using (continuous_snd : Continuous (fun q : Phase => q.2))
    exact hcontr.measurable.comp hrel
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρmeas : Measurable (fun p : ℝ × Phase =>
      predictionRho row N lval (velocity (independentRel flow.Φ s p.1 z p.2))) :=
    (contDiff_predictionRho row N lval hθ).continuous.measurable.comp hvel_meas
  have hcond : MeasurableSet {p : ℝ × Phase |
      (1 / 2 : ℝ) ^ (k + 1) <
          predictionRho row N lval (velocity (independentRel flow.Φ s p.1 z p.2)) ∧
        predictionRho row N lval (velocity (independentRel flow.Φ s p.1 z p.2)) ≤
          (1 / 2 : ℝ) ^ k} :=
    (measurableSet_lt measurable_const hρmeas).inter
      (measurableSet_le hρmeas measurable_const)
  have hCmeas : Measurable (fun p : ℝ × Phase =>
      predictionJCoeff row N lval flow.Φ s z p.2 p.1) :=
    measurable_predictionJCoeff_snd (flow := flow) (s := s)
      (row := row) (N := N) hN hl z
  have hite : Measurable (fun p : ℝ × Phase =>
      if p ∈ {p : ℝ × Phase |
          (1 / 2 : ℝ) ^ (k + 1) <
              predictionRho row N lval (velocity (independentRel flow.Φ s p.1 z p.2)) ∧
            predictionRho row N lval (velocity (independentRel flow.Φ s p.1 z p.2)) ≤
              (1 / 2 : ℝ) ^ k}
      then predictionJCoeff row N lval flow.Φ s z p.2 p.1 else 0) :=
    Measurable.ite hcond hCmeas measurable_const
  convert hite using 1
  funext p
  simp only [micJVelShellCoeff, Set.mem_setOf_eq]


/-- The `k`-th shell integrand, as a function on `(u, z')`. -/
noncomputable def micJVelShellIntegrand (flow : IndependentVlasovFlow α T f)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (s : ℝ) (z : Phase) (ζ : Pos) (k : ℕ) :
    ℝ × Phase → ℝ :=
  fun p => micJVelShellCoeff row N lval flow.Φ s z k p *
    ‖rieszKernel α (position p.2 - ζ)‖

lemma measurable_micJVelShellIntegrand
    (flow : IndependentVlasovFlow α T f)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (s : ℝ) (z : Phase) (ζ : Pos) (k : ℕ) :
    Measurable (micJVelShellIntegrand (f := f) flow row N lval s z ζ k) := by
  have h1 : Measurable (micJVelShellCoeff row N lval flow.Φ s z k) :=
    measurable_micJVelShellCoeff (f := f) flow row hN hl s z k
  have hpos : Measurable (fun p : ℝ × Phase => position p.2 - ζ) := by
    have hpos_cont : Continuous (fun q : Phase => position q) := by
      simpa [position] using (continuous_fst : Continuous (fun q : Phase => q.1))
    have hcont : Continuous (fun p : ℝ × Phase => position p.2) :=
      hpos_cont.comp continuous_snd
    exact hcont.measurable.sub measurable_const
  have h2 : Measurable (fun p : ℝ × Phase => ‖rieszKernel α (position p.2 - ζ)‖) :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos).norm
  exact h1.mul h2


/-- `l θ_l^{-(p+1)} = h` for the prediction scales of TeX 1291–1294. -/
lemma micJVel_lval_theta_pow
    {row : ScalesRow} (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    lval * predictionTheta row N lval ^ (-(predictionP row) - 1) = signH row N := by
  have hp : 0 < predictionP row := predictionP_pos_s1 hd
  have hposH : 0 < signH row N := signH_pos' row hN
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hratio_pos : 0 < lval / signH row N := div_pos hl hposH
  have hθpow : predictionTheta row N lval ^ (1 + predictionP row) =
      lval / signH row N := by
    unfold predictionTheta
    rw [← Real.rpow_mul hratio_pos.le]
    have h1p : 1 + predictionP row ≠ 0 := by positivity
    have hexp : (1 / (1 + predictionP row)) * (1 + predictionP row) = 1 := by
      field_simp [h1p]
    rw [hexp, Real.rpow_one]
  have hpowadd : predictionTheta row N lval ^ (-(predictionP row) - 1) *
      predictionTheta row N lval ^ (1 + predictionP row) = 1 := by
    rw [← Real.rpow_add hθpos]
    have hexp : -(predictionP row) - 1 + (1 + predictionP row) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hθne : predictionTheta row N lval ≠ 0 := hθpos.ne'
  calc lval * predictionTheta row N lval ^ (-(predictionP row) - 1)
      = (lval * predictionTheta row N lval ^ (-(predictionP row) - 1) *
            predictionTheta row N lval ^ (1 + predictionP row)) /
          predictionTheta row N lval ^ (1 + predictionP row) := by
        field_simp [hθne]
    _ = lval / (lval / signH row N) := by
        rw [mul_assoc, hpowadd, mul_one, hθpow]
    _ = signH row N := by
        field_simp [hl.ne', hposH.ne']


noncomputable def micJVelU (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

noncomputable def micJVelC (row : ScalesRow) (lval : ℝ) (k : ℕ) : ℝ :=
  lval * (micJVelU k) ^ (-(predictionP row))

/-- The per-shell constant in the velocity-shell estimate. -/
noncomputable def micJVelShellConst (row : ScalesRow) (Cv Cw : ℝ) : ℝ :=
  let p := predictionP row
  let d := (row.d : ℝ)
  let Cr := (3 / 2 : ℝ) * (2 : ℝ) ^ p
  2 * (Cv * 8 * (3 * (2 : ℝ) ^ p) ^ (1 + d) + (Cw * Cr ^ 3) / (1 - d))

lemma micJVelU_pos (k : ℕ) : 0 < micJVelU k := by
  unfold micJVelU; positivity

lemma micJVelC_pos {row : ScalesRow} {lval : ℝ} (hl : 0 < lval) (k : ℕ) :
    0 < micJVelC row lval k := by
  unfold micJVelC
  exact mul_pos hl (Real.rpow_pos_of_pos (micJVelU_pos k) _)

lemma micJVelShellConst_nonneg {row : ScalesRow} (hd1 : (row.d : ℝ) < 1)
    {Cv Cw : ℝ} (hCv : 0 ≤ Cv) (hCw : 0 ≤ Cw) :
    0 ≤ micJVelShellConst row Cv Cw := by
  unfold micJVelShellConst
  have hp : 0 < predictionP row := predictionP_pos_s1 hd1
  have h2p : 0 < (2 : ℝ) ^ predictionP row := Real.rpow_pos_of_pos (by norm_num) _
  have hCr0 : 0 < (3 / 2 : ℝ) * (2 : ℝ) ^ predictionP row := by positivity
  have h3p : 0 < (3 : ℝ) * (2 : ℝ) ^ predictionP row := by positivity
  have h1d : 0 < 1 - (row.d : ℝ) := by linarith
  have hA : 0 ≤ Cv * 8 * (3 * (2 : ℝ) ^ predictionP row) ^ (1 + (row.d : ℝ)) := by
    have := Real.rpow_nonneg h3p.le (1 + (row.d : ℝ))
    positivity
  have hB : 0 ≤ (Cw * ((3 / 2 : ℝ) * (2 : ℝ) ^ predictionP row) ^ 3) /
      (1 - (row.d : ℝ)) := by
    have hpow : 0 ≤ ((3 / 2 : ℝ) * (2 : ℝ) ^ predictionP row) ^ 3 := by positivity
    positivity
  linarith


/-- The pointwise coefficient bound on shell `k`. -/
noncomputable def micJVelCoeffBnd (row : ScalesRow) (lval : ℝ) (k : ℕ) : ℝ :=
  2 * (micJVelU k)⁻¹ * (micJVelC row lval k) ^ (-(2 - (row.d : ℝ)))

/-- The `eq:weighted` constant on a shell. -/
noncomputable def micJVelBforce (row : ScalesRow) (Cw : ℝ) : ℝ :=
  Cw * ((3 / 2 : ℝ) * (2 : ℝ) ^ (predictionP row)) ^ 3

/-- The coordinate-change constant on a shell. -/
noncomputable def micJVelAforce (row : ScalesRow) (Cv : ℝ) : ℝ :=
  Cv * 8 * (3 * (2 : ℝ) ^ (predictionP row)) ^ (1 + (row.d : ℝ))

/-- The `eq:weighted` pointwise bound for the force integral on shell `k`. -/
noncomputable def micJVelQ (row : ScalesRow) (Cw lval : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  micJVelBforce row Cw * (micJVelC row lval k) ^ 3 *
    (micJVelC row lval k + u) ^ (-2 + (row.d : ℝ))

/-- The coordinate-change bound for the force integral on shell `k`. -/
noncomputable def micJVelForceCoordBnd (row : ScalesRow) (Cv lval : ℝ) (k : ℕ) : ℝ :=
  micJVelAforce row Cv * (micJVelU k) ^ 3 * (micJVelC row lval k) ^ (1 + (row.d : ℝ))

end RieszChaos
