module

public import RieszChaos.ProofsB.S5.Uniform.UniformGrowth
public import RieszChaos.ProofsB.S5.Assembly.S5FiberAssembly
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.M2RadiusOne
open RieszChaos.ProofsB.S5TwoPreimage

set_option maxHeartbeats 400000 in
/-- The exact missing uniform scaled perturbation estimate on the radius-one
`fiberGoodZone`: a single sequence `Δ N → 0`, independent of the offset `u`,
with the optimal linear factor `u / h` in front. -/
def UniformScaledPerturbation
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) : Prop :=
  ∃ Δ : ℕ → ℝ,
    Tendsto Δ atTop (𝓝 0) ∧
    (∀ᶠ N : ℕ in atTop, 0 ≤ Δ N) ∧
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T → 0 ≤ T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ), 1 ≤ n →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        ∀ z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j j Z n) u)
              (scalePhase (signBPrime row N) (signH row N) z') -
            freeScaledCLM (signH row N) u‖ ≤
          (u / signH row N) * Δ N

set_option maxHeartbeats 400000 in
/-- The scaling adapter yields the exact `S5FiberInput` x- and v-section
bounds on `fiberGoodZone` from any linear-in-`u/h` scaled perturbation bound
with coefficient `Δ ≤ 1/20`. -/
lemma fiberGoodZone_section_deriv_close_twentieth_of_scaled_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} {N : ℕ} {i j : Fin N} (hij : i ≠ j) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    {Z : Config N} (n : ℕ) (_hn : 1 ≤ n)
    {u Δ : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) (signH row N))
    (hΔ0 : 0 ≤ Δ) (hΔ20 : Δ ≤ (1 / 20 : ℝ))
    (hδ : ∀ z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j j Z n) u)
          (scalePhase (signBPrime row N) (signH row N) z') -
        freeScaledCLM (signH row N) u‖ ≤ (u / signH row N) * Δ) :
    ∀ z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
      (‖fderiv ℝ (fun x' : Pos =>
          fiberX α χ row flow n s N i j u Z (x', velocity z'))
          (position z') - (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ)) ∧
      (‖fderiv ℝ (fun v' : Pos =>
          fiberX α χ row flow n s N i j u Z (position z', v'))
          (velocity z') - u • (1 : Pos →L[ℝ] Pos)‖ ≤ u / 20) := by
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu.1.le, hu.2⟩
  have hδ_u : ∀ z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j j Z n) u)
          (scalePhase (signBPrime row N) (signH row N) z') -
        freeScaledCLM (signH row N) u‖ ≤ (u / signH row N) * Δ := hδ
  intro z' hz'
  obtain ⟨H, _⟩ := testedFamily_step_inputs_all (α := α) (T := T) (f := f)
    (Φ := flow.Φ) (χ := χ) hα hχ hf flow.characteristic hrow hd hdα hN hs hT
    n i j j Z (Or.inr rfl)
  have hcd : ContDiff ℝ 1 (scaledPath (signBPrime row N) (signH row N)
      (testedFamily α χ row flow.Φ n s N i j j Z n) u) :=
    (H n).contDiff u huIcc
  have hΓ : HasFDerivAt (scaledPath (signBPrime row N) (signH row N)
      (testedFamily α χ row flow.Φ n s N i j j Z n) u)
      (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
        (scalePhase (signBPrime row N) (signH row N) z'))
      (scalePhase (signBPrime row N) (signH row N) z') :=
    (hcd.differentiable (by simp) (scalePhase (signBPrime row N) (signH row N) z')).hasFDerivAt
  have hx := fiberX_x_deriv_close_of_scaled (flow := flow) (n := n) (s := s)
    (N := N) (i := i) (j := j) hij hN hΓ (hδ_u z' hz')
  have hv := fiberX_v_deriv_close_of_scaled (flow := flow) (n := n) (s := s)
    (N := N) (i := i) (j := j) hij hN hΓ (hδ_u z' hz')
  have hratio : u / signH row N ≤ 1 := (div_le_one hhpos).mpr hu.2
  have hΔ20' : Δ ≤ (20 : ℝ)⁻¹ := by simpa using hΔ20
  have hδle : (u / signH row N) * Δ ≤ (1 / 20 : ℝ) := by
    have h1 : (u / signH row N) * Δ ≤ 1 * Δ :=
      mul_le_mul_of_nonneg_right hratio hΔ0
    have h2 : (1 : ℝ) * Δ = Δ := one_mul Δ
    have h3 : (1 / 20 : ℝ) = (20 : ℝ)⁻¹ := one_div 20
    linarith [h1, h2, h3, hΔ20']
  have hδu : signH row N * ((u / signH row N) * Δ) ≤ u / 20 := by
    have heq : signH row N * ((u / signH row N) * Δ) = u * Δ := by
      field_simp [hhpos.ne']
    have h3 : u / 20 = u * (20 : ℝ)⁻¹ := by ring
    rw [heq, h3]
    exact mul_le_mul_of_nonneg_left hΔ20' hu.1.le
  exact ⟨hx.trans hδle, hv.trans hδu⟩

set_option maxHeartbeats 600000 in
/-- **Conditional uniform all-offset assembly from a linear-in-`u/h` scaled
perturbation bound.**  If a nonnegative coefficient `Δ N ≤ 1/20` eventually
bounds the scaled perturbation by `(u / signH row N) * Δ N` uniformly for all
offsets `u ∈ (0, signH row N]`, then every field of `S5FiberInput` is filled
uniformly: the scaling adapter gives the exact section derivative bounds, then
the determinant lower bounds and the two two-preimage fields follow. -/
theorem eventually_nonempty_S5FiberInput_uniform_of_scaled_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {Δ : ℕ → ℝ}
    (hΔnn : ∀ᶠ N : ℕ in atTop, 0 ≤ Δ N)
    (hΔ20 : ∀ᶠ N : ℕ in atTop, Δ N ≤ (1 / 20 : ℝ))
    (hPertEv : ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T → 0 ≤ T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ), 1 ≤ n →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        ∀ z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j j Z n) u)
              (scalePhase (signBPrime row N) (signH row N) z') -
            freeScaledCLM (signH row N) u‖ ≤
          (u / signH row N) * Δ N) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ), 1 ≤ n →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        Nonempty (S5FiberInput α T f χ row flow n s N i j u Z) := by
  have hT : 0 ≤ T := hf.hT.le
  have hfC2 : C2Profile α T f := hf.toBaseProfile.toC2
  have hsmallEv :=
    eventually_local_smallness_actual_structures
      (α := α) hα hχ row hrow hd hdα (C := (1 : ℝ)) zero_le_one
  have hlipEv :=
    eventually_vlasovField_lipschitz_absorption (α := α) (T := T) (f := f)
      hf row hrow
  have hgapEv := eventually_two_preimage_scale_gap row hrow
  filter_upwards [eventually_ge_atTop (1 : ℕ), hPertEv, hΔnn, hΔ20,
    hsmallEv, hlipEv, hgapEv]
    with N hNge hpertN hΔnnN hΔ20N hsmallAll hlip hgap
  intro s hs i j hij Z n hn u hu
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu.1.le, hu.2⟩
  let S : Set Phase := fiberGoodZone (χ := χ) (row := row) flow n s N i j Z
  have hgoodZone : ∀ z z' : Phase,
      fiberGood α T f χ row flow n s N i j Z z →
      fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1 → z' ∈ S :=
    fiberGoodZone_good_zone (χ := χ) (row := row) flow n s N i j Z
  have hdiffX : ∀ z ∈ S, DifferentiableAt ℝ
      (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
      (position z) := fun z _ =>
    fiberX_x_section_differentiableAt (flow := flow) (s := s) (N := N)
      (i := i) (j := j) hα hχ hf hrow hd hdα hNge hij hs hT n huIcc Z z
  have hdiffV : ∀ z ∈ S, DifferentiableAt ℝ
      (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
      (velocity z) := fun z _ =>
    fiberX_v_section_differentiableAt (flow := flow) (s := s) (N := N)
      (i := i) (j := j) hα hχ hf hrow hd hdα hNge hij hs hT n huIcc Z z
  have hderiv := fiberGoodZone_section_deriv_close_twentieth_of_scaled_bound
    (flow := flow) (s := s) (N := N) (i := i) (j := j) hij hNge hs hT
    hα hχ hf hrow hd hdα n hn hu hΔnnN hΔ20N
    (fun z' hz' => hpertN s hs hT i j hij Z n hn u hu z' hz')
  have hderivX : ∀ z ∈ S,
      ‖fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
          (position z) - ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ) :=
    fun z hz => (hderiv z hz).1
  have hderivV : ∀ z ∈ S,
      ‖fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
          (velocity z) - u • ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ) * u := by
    intro z hz
    have h := (hderiv z hz).2
    have hdiv : u / 20 = (1 / 20 : ℝ) * u := by ring
    have hone : (1 : Pos →L[ℝ] Pos) = ContinuousLinearMap.id ℝ Pos := rfl
    rw [hdiv, hone] at h
    exact h
  have hdetX : ∀ z ∈ S,
      (1 / 2 : ℝ) ≤
        |(fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
          (position z)).det| :=
    fun z hz => det_ge_half_of_norm_sub_id_le_twenty _ (hderivX z hz)
  have hdetV : ∀ z ∈ S,
      u ^ 3 / 2 ≤
        |(fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
          (velocity z)).det| :=
    fun z hz => det_ge_cube_half_of_norm_sub_smul_id_le_twenty u hu.1 _ (hderivV z hz)
  let hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1 :=
    orderOneForceDerivInputSignB hα hχ row hrow hd hdα hNge
  let hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1 :=
    orderOneForceDerivInputSignBPrime hα hχ row hrow hd hdα hNge
  have hsmallCore : LocalSmallnessCore row N 1 (hQ0.C 1) (hQ1.C 1) :=
    hsmallAll hNge
  have hpre := fiberX_preimage_close_x_v_of_local_good_and_deriv
    (flow := flow) (s := s) (N := N) (i := i) (j := j) hij
    hα hχ hf hrow hd hNge hs hT hQ0 hQ1 hsmallCore n hu.1 hu.2 hlip hgap
    hgoodZone hdiffX hderivX hdiffV hderivV
  refine ⟨{
    S := S
    measurable_good :=
      measurableSet_fiberGood_of_profile hα hfC2 hχ flow hs Z
    continuous_X := fun z _ =>
      (fiberX_differentiableAt (flow := flow) (s := s) (N := N) (i := i) (j := j)
        hα hχ hf hrow hd hdα hNge hij hs hT n huIcc Z z).continuousAt.continuousWithinAt
    good_zone := hgoodZone
    diff_x := hdiffX
    deriv_x_bound := hderivX
    diff_v := hdiffV
    deriv_v_bound := hderivV
    det_x_lower := hdetX
    det_v_lower := hdetV
    preimage_close_x := hpre.1
    preimage_close_v := hpre.2
  }⟩

/-- Conditional uniform all-offset assembly from the `o(1)` linear-in-`u/h`
scaled perturbation estimate `UniformScaledPerturbation`. -/
theorem eventually_nonempty_S5FiberInput_uniform_of_scaledPerturbation
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    (hPert : UniformScaledPerturbation (α := α) (T := T) (f := f)
      (χ := χ) (row := row) flow) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ), 1 ≤ n →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        Nonempty (S5FiberInput α T f χ row flow n s N i j u Z) := by
  rcases hPert with ⟨Δ, hΔlim, hΔnn, hPertEv⟩
  have hΔ20 : ∀ᶠ N : ℕ in atTop, Δ N ≤ (1 / 20 : ℝ) :=
    hΔlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))
  exact eventually_nonempty_S5FiberInput_uniform_of_scaled_bound
    flow hα hχ hf hrow hd hdα hΔnn hΔ20 hPertEv

/-- The minimal threshold form: the exact missing uniform perturbative
estimate is `‖∂ γ - free‖ ≤ u / (20 h)` eventually and uniformly over all
offsets `u ∈ (0, h]`. -/
theorem eventually_nonempty_S5FiberInput_uniform_of_scaled_bound20
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    (hPertEv : ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T → 0 ≤ T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ), 1 ≤ n →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        ∀ z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j j Z n) u)
              (scalePhase (signBPrime row N) (signH row N) z') -
            freeScaledCLM (signH row N) u‖ ≤
          (u / signH row N) * (1 / 20 : ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ), 1 ≤ n →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        Nonempty (S5FiberInput α T f χ row flow n s N i j u Z) :=
  eventually_nonempty_S5FiberInput_uniform_of_scaled_bound
    flow hα hχ hf hrow hd hdα
    (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall fun _ => le_rfl) hPertEv

end RieszChaos.ProofsB.S5Uniform

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos
open Filter

