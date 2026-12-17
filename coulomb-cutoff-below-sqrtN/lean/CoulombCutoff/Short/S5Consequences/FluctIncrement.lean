module

public import CoulombCutoff.Short.S5Consequences.FluctIdentity
public import CoulombCutoff.Short.S5Consequences.Transfer
public import CoulombCutoff.Short.S2Log.Bootstrap
public import CoulombCutoff.Short.S2Log.ExceptionalTimes
public import CoulombCutoff.Short.S2Log.Velocities
public import CoulombCutoff.Infra.Flow.Group
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Remark 7, step (4): `⟨𝒵_N(t), φ⟩ = ⟨𝒵_N(0), b_0⟩ + O_ℙ(p/√N)`

Realises the sentence "Proposition 3 and `eq:transfer` therefore give
`⟨𝒵_N(t), φ⟩ = ⟨𝒵_N(0), b_0⟩ + O_ℙ(p/√N)`" of rev4 Remark 7 (L823-826; part of node A.S5.11,
helper file of the DECOMPOSE step, harness/notes/A.S5.9-11.md).

Lean form (`fluct_increment_tendsto`): for an adjoint solution `b` (`C²_b`) and `t ∈ [0, T]`,
`N^{-1/2} |∑_i (b_t(z_i(t)) - ∫ b_t dμ_t) - ∑_i (b_0(z_i(0)) - ∫ b_0 dμ_0)| → 0` in probability
under `initialLaw`.
Route, as in the bootstrap step of Theorem 1 (`bootstrap_event_le`): `g(u) = -∑_i(...)(u)` has
derivative `𝓡 + O(1)` (A.S5.10, `hasDerivAt_fluctSum_flow`); Proposition 3
(`fixed_time_of_averaging`) for the family `ψ = ∇_v b`, clamped in time to
`[-1/2, T + 1/2]` so that it is jointly continuous on `[-1, T+1]` (`clampedVGrad`), gives `P, Q`;
`increment_bound_of_exceptional_times` integrates on a trajectory, and the bad events (large
initial velocity, bad endpoints, long exceptional times) are small by `initial_velocities_le`,
`transfer_fixed_time_estimates` (with `A = |C| + 2`) and `exceptional_times_small`.
Differs from the paper: the constant `A` is fixed (no doubling), since `eq:log` is already
available; the bound is in probability with a polynomial rate, not `1 - C_D N^{-D}`.

Main declarations: `adjointClamp`, `clampedVGrad`, `fluct_increment_measure_le`,
`fluct_increment_tendsto`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- The clamp `s ↦ max (-1/2) (min s (T + 1/2))` of times into `[-1/2, T + 1/2]` (A.S5.11
helper). -/
noncomputable def adjointClamp (T s : ℝ) : ℝ := max (-(1 / 2 : ℝ)) (min s (T + 1 / 2))

/-- The clamp is the identity on `[0, T]`. -/
lemma adjointClamp_of_mem {T s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) : adjointClamp T s = s := by
  unfold adjointClamp
  rw [min_eq_left (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]

/-- The clamp takes values in `[-1/2, T + 1/2]` (for `T ≥ 0`). -/
lemma adjointClamp_mem {T : ℝ} (hT : 0 ≤ T) (s : ℝ) :
    adjointClamp T s ∈ Set.Icc (-(1 / 2 : ℝ)) (T + 1 / 2) := by
  unfold adjointClamp
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- The clamp is continuous. -/
lemma continuous_adjointClamp (T : ℝ) : Continuous (adjointClamp T) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- The family `ψ_s = ∇_v b_{clamp s}` used in Proposition 3 for Remark 7 (A.S5.11 helper). -/
noncomputable def clampedVGrad (T : ℝ) (b : ℝ → Phase → ℝ) (s : ℝ) : Phase → Pos :=
  vGrad b (adjointClamp T s)

/-- A.S5.11 piece: `clampedVGrad T b` is an admissible family for Proposition 3, with bound `Λ`.
Joint continuity: `∇_v b` is jointly continuous on the open window (`b` jointly `C¹` there,
partial derivative via `gradient_slice_eq`/`velGrad`), composed with the continuous clamp into
`[-1/2, T+1/2]`; `C¹` and bounds from `AdjointC2b` (`norm_velGrad_le`,
`norm_iteratedFDeriv_one`, `norm_iteratedFDeriv_fderiv`), as in `score_boundedC1_family`. -/
theorem isBoundedC1Family_clampedVGrad {ω T Λ : ℝ} {f b : ℝ → Phase → ℝ} (hT : 0 < T)
    (hbe : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b) :
    IsBoundedC1Family T Λ (clampedVGrad T b) := by
  have hmem : ∀ s, adjointClamp T s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s => by
    have := adjointClamp_mem hT.le s
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hmemo : ∀ s, adjointClamp T s ∈ Set.Ioo (-1 : ℝ) (T + 1) := fun s => by
    have := adjointClamp_mem hT.le s
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  -- `ψ_s = velGrad ∘ fderiv b_{clamp s}`
  have hform : ∀ s, clampedVGrad T b s =
      fun z => velGrad (fderiv ℝ (b (adjointClamp T s)) z) := by
    intro s
    funext z
    exact gradient_slice_eq (((hbC.contDiff _ (hmem s)).differentiable (by norm_num)) z)
  have hnorm1 : ‖velGrad‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun ℓ => by simpa using norm_velGrad_le ℓ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- joint continuity
    set F : ℝ × Phase → ℝ := fun p => b p.1 p.2 with hFdef
    set U : Set (ℝ × Phase) := Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ with hU
    have hUo : IsOpen U := isOpen_Ioo.prod isOpen_univ
    set Θ : (ℝ × Phase →L[ℝ] ℝ) →L[ℝ] (Phase →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ Phase (ℝ × Phase) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ Phase)
      with hΘ
    have hdF : ContinuousOn (fderiv ℝ F) U :=
      hbe.contDiffOn.continuousOn_fderiv_of_isOpen hUo le_rfl
    have hcl : Continuous (fun p : ℝ × Phase => (adjointClamp T p.1, p.2)) :=
      ((continuous_adjointClamp T).comp continuous_fst).prodMk continuous_snd
    have hc : Continuous (fun p : ℝ × Phase =>
        velGrad (Θ (fderiv ℝ F (adjointClamp T p.1, p.2)))) := by
      refine velGrad.continuous.comp (Θ.continuous.comp ?_)
      exact hdF.comp_continuous hcl (fun p => ⟨hmemo p.1, Set.mem_univ _⟩)
    refine (hc.congr ?_).continuousOn
    intro ⟨s, z⟩
    have hdiff : DifferentiableAt ℝ F (adjointClamp T s, z) :=
      (hbe.contDiffOn.differentiableOn (by norm_num)).differentiableAt
        (hUo.mem_nhds ⟨hmemo s, Set.mem_univ _⟩)
    have hFd : HasFDerivAt (fun z => b (adjointClamp T s) z)
        ((fderiv ℝ F (adjointClamp T s, z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase)) z :=
      hdiff.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (adjointClamp T s) z)
    show velGrad (Θ (fderiv ℝ F (adjointClamp T s, z))) = clampedVGrad T b s z
    rw [hform s]
    show _ = velGrad (fderiv ℝ (fun z => b (adjointClamp T s) z) z)
    rw [hFd.fderiv]
    rfl
  · intro t _
    rw [hform t]
    exact velGrad.contDiff.comp ((hbC.contDiff _ (hmem t)).fderiv_right (m := 1) (by norm_num))
  · intro t _ z
    rw [hform t]
    refine (norm_velGrad_le _).trans ?_
    have := hbC.bound _ (hmem t) 1 (by norm_num) z
    rwa [norm_iteratedFDeriv_one] at this
  · intro t _ z
    rw [hform t]
    have hcd := hbC.contDiff _ (hmem t)
    have hd : DifferentiableAt ℝ (fderiv ℝ (b (adjointClamp T t))) z :=
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z
    rw [show (fun z => velGrad (fderiv ℝ (b (adjointClamp T t)) z)) =
      velGrad ∘ (fderiv ℝ (b (adjointClamp T t))) from rfl,
      fderiv_comp z velGrad.differentiableAt hd, velGrad.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h2 := hbC.bound _ (hmem t) 2 le_rfl z
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h2
    nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ (b (adjointClamp T t))) z),
      norm_nonneg (velGrad)]

/-- On `[0, T]` the clamped family gives the same `𝓡`. -/
lemma Rcal_clampedVGrad {T : ℝ} {b : ℝ → Phase → ℝ} {ω : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    Rcal (clampedVGrad T b) ω f N s Z = Rcal (vGrad b) ω f N s Z := by
  simp only [Rcal, clampedVGrad, adjointClamp_of_mem hs]

/-- A.S5.11 piece (deterministic size of `𝓡`): for `‖ψ_s‖ ≤ Ψ` and `μ_s` a probability measure,
`|𝓡(s, Z)| ≤ 8 Ψ N³` (`|K_ε| ≤ ε^{-2} = N^{51/50}`, `|U| ≤ 4 sup |h|`, `≤ N²` pairs). -/
theorem abs_Rcal_le_of_norm_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {s Ψ : ℝ} {ψ : ℝ → Phase → Pos} (hμ : IsProbabilityMeasure (vlasovMeasure f s))
    (hψ : ∀ z, ‖ψ s z‖ ≤ Ψ) {N : ℕ} (hN : 1 ≤ N) (Z : Config N) :
    |Rcal ψ ω f N s Z| ≤ 8 * Ψ * (N : ℝ) ^ 3 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hε : 0 < shortCutoff N := by unfold shortCutoff; positivity
  have hΨ : 0 ≤ Ψ := (norm_nonneg _).trans (hψ 0)
  set K := maxCutoffKernel ω (shortCutoff N) with hK
  set μ := vlasovMeasure f s with hμdef
  set e := (shortCutoff N ^ 2)⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have heN : e ≤ (N : ℝ) ^ 2 := by
    rw [he, shortCutoff_inv_sq N hN]
    have := Real.rpow_le_rpow_of_exponent_le hN1 (show (51 / 50 : ℝ) ≤ (2 : ℕ) from by norm_num)
    simpa using this
  -- `|h| ≤ 2 Ψ e`
  have hh : ∀ z z', |hQ (ψ s) K z z'| ≤ 2 * Ψ * e := by
    intro z z'
    unfold hQ
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖ψ s z - ψ s z'‖ ≤ 2 * Ψ := (norm_sub_le _ _).trans (by linarith [hψ z, hψ z'])
    have h2 : ‖K (z.1 - z'.1)‖ ≤ e := norm_maxCutoffKernel_le hω hε _
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hint : ∀ g : Phase → ℝ, (∀ z, |g z| ≤ 2 * Ψ * e) → |∫ z, g z ∂μ| ≤ 2 * Ψ * e := by
    intro g hg
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := 2 * Ψ * e)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hg z)
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
    exact this
  have hP1 : ∀ z', |projFirst μ (hQ (ψ s) K) z'| ≤ 2 * Ψ * e := fun z' =>
    hint _ fun z => hh z z'
  have hP2 : ∀ z, |projSecond μ (hQ (ψ s) K) z| ≤ 2 * Ψ * e := fun z =>
    hint _ fun z' => hh z z'
  have hP12 : |∫ w, projSecond μ (hQ (ψ s) K) w ∂μ| ≤ 2 * Ψ * e := hint _ hP2
  have hU : ∀ z z', |UQ μ (ψ s) K z z'| ≤ 8 * Ψ * e := by
    intro z z'
    unfold UQ
    have := hh z z'; have := hP1 z'; have := hP2 z
    calc _ ≤ |hQ (ψ s) K z z'| + |projFirst μ (hQ (ψ s) K) z'| +
          |projSecond μ (hQ (ψ s) K) z| + |∫ w, projSecond μ (hQ (ψ s) K) w ∂μ| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ _ := by linarith
  have hrow : ∀ i, |∑ j ∈ Finset.Ioi i, UQ μ (ψ s) K (Z i) (Z j)| ≤ (N : ℝ) * (8 * Ψ * e) := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j ∈ Finset.Ioi i, 8 * Ψ * e := Finset.sum_le_sum fun j _ => hU _ _
      _ ≤ ∑ j : Fin N, 8 * Ψ * e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => by positivity)
      _ = _ := by simp
  unfold Rcal
  rw [abs_mul, abs_neg, abs_inv, abs_of_pos hNpos]
  calc (N : ℝ)⁻¹ * |∑ i, ∑ j ∈ Finset.Ioi i, UQ μ (ψ s) K (Z i) (Z j)|
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((N : ℝ) * (8 * Ψ * e))) := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ i : Fin N, (N : ℝ) * (8 * Ψ * e) := Finset.sum_le_sum fun i _ => hrow i
          _ = _ := by simp
    _ = (N : ℝ) * (8 * Ψ * e) := by field_simp
    _ ≤ (N : ℝ) * (8 * Ψ * (N : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

/-- A.S5.11 piece (A.S5.10 along a trajectory): `u ↦ ∑_i(b_u(z_i(u)) - ∫ b_u dμ_u)` is
differentiable on `[0, T]` and its derivative is `-𝓡 + O(1 + N ε²)`. From
`fluct_derivative_identity` at `(u, Φ_u Z₀)` and the group property
`Φ_r ∘ Φ_u = Φ_{r+u}` (`flow_add`, the cutoff field being Lipschitz). -/
theorem hasDerivAt_fluctSum_flow :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
        ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ Z₀ : Config N, ∀ u ∈ Set.Icc (0 : ℝ) T,
            HasDerivAt (fun u' => fluctSum f b u' (Φ u' Z₀))
              (deriv (fun u' => fluctSum f b u' (Φ u' Z₀)) u) u ∧
            |deriv (fun u' => fluctSum f b u' (Φ u' Z₀)) u +
                Rcal (vGrad b) ω f N u (Φ u Z₀)| ≤ C * (1 + (N : ℝ) * shortCutoff N ^ 2) := by
  intro ω hω T hT c hc M B Λ
  obtain ⟨C, hC⟩ := fluct_derivative_identity ω hω T hT c hc M B Λ
  refine ⟨C, fun fin hfin f hf h0 b hbe hbC N hN Φ hΦ Z₀ u hu => ?_⟩
  obtain ⟨d, hd, hdC⟩ := hC fin hfin f hf h0 b hbe hbC N hN Φ hΦ u hu (Φ u Z₀)
  -- the particle field is Lipschitz, so `Φ_r ∘ Φ_u = Φ_{r+u}`
  have hε : 0 < shortCutoff N := by
    unfold shortCutoff; have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  obtain ⟨C₀, hC₀, hK⟩ := isCutoffKernel_maxCutoffKernel_of_pos (ω := ω) hε
  have hF := (isParticleFlow_iff_isFlow _ Φ).1 hΦ
  have hL : LipschitzWith (Real.toNNReal (1 + 2 * C₀ * (shortCutoff N ^ 3)⁻¹))
      (particleField (maxCutoffKernel ω (shortCutoff N)) : Config N → Config N) := by
    apply LipschitzWith.of_dist_le_mul
    intro Z Z'
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact particleField_sub_le hε hC₀ hK Z Z'
  set g : ℝ → ℝ := fun u' => fluctSum f b u' (Φ u' Z₀) with hg
  have hd' : HasDerivAt (fun r => g (r + u)) d 0 := by
    have : (fun r => g (r + u)) = fun r => fluctSum f b (u + r) (Φ r (Φ u Z₀)) := by
      funext r
      simp only [hg]
      rw [flow_add hL hF r u Z₀, add_comm r u]
    rw [this]
    exact hd
  have hgd : HasDerivAt g d u := by
    have h1 : HasDerivAt (fun r => g (r + u)) d (u - u) := by rwa [sub_self]
    have := h1.comp_sub_const u u
    simpa using this
  rw [hgd.deriv]
  exact ⟨hgd, hdC⟩

/-- A.S5.11 piece (Proposition 3 + transfer, integrated on `[0, t]`): there are `C₂, C₃, N₀`
with `ℙ(|∑_i(...)(t) - ∑_i(...)(0)| > C₂ p) ≤ C₃ N^{-1/2}` for `N ≥ N₀`. Proof: Proposition 3
(`fixed_time_of_averaging`, family `clampedVGrad`, `A = |C| + 2` with `C` of
`transfer_fixed_time_estimates`, `δ = 1`); off (i) `∃ i, |v_i(0)| > N` (`initial_velocities_le`,
then `velocities_le_of_initial`), (ii) `Z₀ ∈ G_0` or `Φ_t Z₀ ∈ G_t` (transfer), (iii) the
exceptional times having length `> q_N` (`exceptional_times_small`, slices bounded by transfer),
(iv) the null set of clause 2 (`initialLaw_absolutelyContinuous`),
`increment_bound_of_exceptional_times` with `g = -fluctSum`, `q = P`,
`a = C₁ + C A p`, `L = 8ΛN³ + C₁` (`abs_Rcal_le_of_norm_le`), `Lq = N^κ` gives
`|Δ| ≤ (C₁ + CAp) T + (L + N^κ) q_N + 2p ≤ C₂ p`. Lean choice: `q_N = N^{-(3 + κ⁺)}` and
`D = 2(3 + κ⁺) + 1` in transfer, so that each slice is `≤ q_N²` for `N` large and
`(L + N^κ) q_N ≤ 8|Λ| + 2|C₁| + 1` is bounded. -/
theorem fluct_increment_measure_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ C₂ C₃ : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
          ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
            initialLaw fin N
                {Z₀ | C₂ * pScale N < |fluctSum f b t (Φ t Z₀) - fluctSum f b 0 Z₀|} ≤
              ENNReal.ofReal (C₃ * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro ω hω T hT c hc M B Λ fin hfin f hf h0 b hbe hbC t ht
  classical
  -- the constants
  obtain ⟨C₁, hC₁⟩ := hasDerivAt_fluctSum_flow ω hω T hT c hc M B Λ
  obtain ⟨Ctr, hCtr⟩ := transfer_fixed_time_estimates ω hω T hT c hc M B
  obtain ⟨Cf, κ, N₁, hfx⟩ := fixed_time_of_averaging ω hω T hT c hc M B Λ
  obtain ⟨Nv, hNv⟩ := velocities_le_of_initial T hT
  obtain ⟨c', -, Cb, hVP⟩ := vp_bounds_holds ω hω T hT c hc M B
  set A : ℝ := |Ctr| + 2 with hA
  have hA1 : 1 ≤ A := by linarith [abs_nonneg Ctr]
  have hAC : 2 ≤ A - Ctr := by linarith [le_abs_self Ctr]
  obtain ⟨N₂, hN₂⟩ := hfx A hA1 1 one_pos
  set κp : ℝ := max κ 0 with hκp
  have hκp0 : 0 ≤ κp := le_max_right _ _
  set a : ℝ := 3 + κp with ha
  set D : ℝ := 2 * a + 1 with hD
  have hD0 : 0 < D := by rw [hD, ha]; linarith
  obtain ⟨C_D, hCD⟩ := hCtr D hD0
  obtain ⟨CV, hCV⟩ := initial_velocities_le c hc M D hD0
  have hψ := isBoundedC1Family_clampedVGrad hT hbe hbC
  obtain ⟨P, Q, hQb, hint, hGex⟩ := hN₂ fin hfin f hf h0 (clampedVGrad T b) hψ
  set CD' : ℝ := max C_D 0 with hCD'
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ Nv ≤ N ∧ N₁ ≤ N ∧ N₂ ≤ N ∧ 2 * CD' ≤ (N : ℝ) ∧
      (N : ℝ) ^ (2 * a) * Real.exp (-(2 * pScale N)) < 1 / 2 :=
    (eventually_ge_atTop 2).and ((eventually_ge_atTop Nv).and ((eventually_ge_atTop N₁).and
      ((eventually_ge_atTop N₂).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
      (eventually_rpow_mul_exp_lt 2 (2 * a) (1 / 2) (by norm_num) (by norm_num))))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  set C₂ : ℝ := (2 * |C₁| + |Cf| * A) * T + (8 * |Λ| + 2 * |C₁| + 1) + 2 with hC₂
  set C₃ : ℝ := max CV 0 + 2 + T with hC₃
  refine ⟨C₂, C₃, N₀, fun N hN Φ hΦ => ?_⟩
  obtain ⟨hN2, hNv', hN₁', hN₂', hCDN, hexp⟩ := hN₀ N hN
  have := isProbabilityMeasure_initialLaw hfin N
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set p := pScale N with hp
  have hp1 : 1 ≤ p := Real.one_le_rpow hN1r (by norm_num)
  obtain ⟨G, hGm, hGp⟩ := hGex N hN₂'
  have hI : ∀ r ∈ Set.Icc (0 : ℝ) T, r ∈ Set.Icc (-1 : ℝ) (T + 1) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  -- the length scale of exceptional times, `q = N^{-a}`
  set q : ℝ := (N : ℝ) ^ (-a) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hNpos _
  have hq2 : q ^ 2 = (N : ℝ) ^ (-(2 * a)) := by
    rw [hq, pow_two, ← Real.rpow_add hNpos]; congr 1; ring
  have hhalf : ∀ x : ℝ, 1 / 2 ≤ x → (N : ℝ) ^ (-x) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
  have hq2half : q ^ 2 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hq2]; exact hhalf _ (by linarith)
  -- slices of the bad set are small at every time
  have hslice : ∀ r ∈ Set.Icc (0 : ℝ) T,
      initialLaw fin N {Z₀ | Φ r Z₀ ∈ Prod.mk r ⁻¹' G} ≤ ENNReal.ofReal (q ^ 2) := by
    intro r hr
    refine (hCD fin hfin f hf h0 N hN2 Φ hΦ r hr A (by linarith) _ (hGp r hr).2).trans ?_
    have hND : (N : ℝ) ^ (-D) = (N : ℝ) ^ (-(2 * a)) * (N : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos]; congr 1; rw [hD]; ring
    have hNa0 : 0 < (N : ℝ) ^ (-(2 * a)) := Real.rpow_pos_of_pos hNpos _
    have hNa : (N : ℝ) ^ (-(2 * a)) * (N : ℝ) ^ (2 * a) = 1 := by
      rw [← Real.rpow_add hNpos]; simp
    have he1 : Real.exp (-((A - Ctr) * p)) ≤ (N : ℝ) ^ (-(2 * a)) / 2 := by
      have h1 : Real.exp (-((A - Ctr) * p)) ≤ Real.exp (-(2 * p)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h2 : Real.exp (-(2 * p)) =
          (N : ℝ) ^ (-(2 * a)) * ((N : ℝ) ^ (2 * a) * Real.exp (-(2 * p))) := by
        rw [← mul_assoc, hNa, one_mul]
      rw [h2] at h1
      calc _ ≤ _ := h1
        _ ≤ (N : ℝ) ^ (-(2 * a)) * (1 / 2) := mul_le_mul_of_nonneg_left hexp.le hNa0.le
        _ = _ := by ring
    have he2 : CD' * (N : ℝ) ^ (-D) ≤ (N : ℝ) ^ (-(2 * a)) / 2 := by
      rw [hND]
      have : CD' * (N : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hNpos]; linarith
      calc CD' * ((N : ℝ) ^ (-(2 * a)) * (N : ℝ)⁻¹)
          = (N : ℝ) ^ (-(2 * a)) * (CD' * (N : ℝ)⁻¹) := by ring
        _ ≤ (N : ℝ) ^ (-(2 * a)) * (1 / 2) := mul_le_mul_of_nonneg_left this hNa0.le
        _ = _ := by ring
    have hCD0 : 0 ≤ CD' * (N : ℝ) ^ (-D) :=
      mul_nonneg (le_max_right _ _) (Real.rpow_pos_of_pos hNpos _).le
    calc ENNReal.ofReal (Real.exp (-((A - Ctr) * p))) + ENNReal.ofReal (C_D * (N : ℝ) ^ (-D))
        ≤ ENNReal.ofReal (Real.exp (-((A - Ctr) * p))) + ENNReal.ofReal (CD' * (N : ℝ) ^ (-D)) := by
          gcongr; exact le_max_left _ _
      _ = ENNReal.ofReal (Real.exp (-((A - Ctr) * p)) + CD' * (N : ℝ) ^ (-D)) :=
          (ENNReal.ofReal_add (Real.exp_pos _).le hCD0).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [hq2]; linarith)
  -- the exceptional times
  set E' : Set (ℝ × Config N) := {x | (x.1, Φ x.1 x.2) ∈ G} with hE'
  have hE'm : MeasurableSet E' :=
    hGm.preimage (measurable_fst.prodMk (continuous_particleFlow hΦ hN1).measurable)
  have hX := exceptional_times_small (initialLaw fin N) hE'm ht.1 hq0
    (fun r hr => hslice r ⟨hr.1, hr.2.trans ht.2⟩)
  have hae := (initialLaw_absolutelyContinuous hfin N).ae_le (hint N hN₁' Φ hΦ)
  -- deterministic facts
  have hNe : (N : ℝ) * shortCutoff N ^ 2 ≤ 1 := by
    have h1 : shortCutoff N ^ 2 = ((N : ℝ) ^ (51 / 50 : ℝ))⁻¹ := by
      rw [← shortCutoff_inv_sq N hN1, inv_inv]
    have h2 : (N : ℝ) ≤ (N : ℝ) ^ (51 / 50 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hN1r (show (1 : ℝ) ≤ 51 / 50 by norm_num)
      rwa [Real.rpow_one] at this
    rw [h1, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
    exact h2
  have hNe0 : 0 ≤ (N : ℝ) * shortCutoff N ^ 2 := by positivity
  have hC1e : C₁ * (1 + (N : ℝ) * shortCutoff N ^ 2) ≤ 2 * |C₁| := by
    have : C₁ * (1 + (N : ℝ) * shortCutoff N ^ 2) ≤ |C₁| * (1 + (N : ℝ) * shortCutoff N ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    nlinarith [abs_nonneg C₁]
  have hRb : ∀ u ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
      |Rcal (vGrad b) ω f N u Z| ≤ 8 * |Λ| * (N : ℝ) ^ 3 := by
    intro u hu Z
    have hb := hψ.bound u (hI u hu)
    simp only [clampedVGrad, adjointClamp_of_mem hu] at hb
    refine (abs_Rcal_le_of_norm_le hω (vlasovMeasure_isProbability (hVP fin hfin f hf h0 u (hI u hu)))
      (fun z => (hb z).trans (le_abs_self Λ)) hN1 Z).trans ?_
    exact le_rfl
  set V : Set (Config N) := {Z₀ | ∃ i, (N : ℝ) < ‖(Z₀ i).2‖} with hV
  set S₀ : Set (Config N) := {Z₀ | Φ 0 Z₀ ∈ Prod.mk 0 ⁻¹' G} with hS₀
  set St : Set (Config N) := {Z₀ | Φ t Z₀ ∈ Prod.mk t ⁻¹' G} with hSt
  set X : Set (Config N) := {x | ENNReal.ofReal q <
    volume {r | r ∈ Set.Icc 0 t ∧ (r, x) ∈ E'}} with hXdef
  have hsub : {Z₀ | C₂ * p < |fluctSum f b t (Φ t Z₀) - fluctSum f b 0 Z₀|} ≤ᵐ[initialLaw fin N]
      (V ∪ S₀ ∪ St ∪ X : Set (Config N)) := by
    filter_upwards [hae] with Z₀ hZ₀ hbad
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨⟨hVn, hS0n⟩, hStn⟩, hXn⟩ := hcon
    have hVn' : ∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ) := fun i => not_lt.1 fun hlt => hVn ⟨i, hlt⟩
    have hT0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    have hIt : ∀ u ∈ Set.Icc (0 : ℝ) t, u ∈ Set.Icc (0 : ℝ) T := fun u hu =>
      ⟨hu.1, hu.2.trans ht.2⟩
    -- `|P| ≤ p` at the endpoints
    have hPend : ∀ r ∈ Set.Icc (0 : ℝ) T, Φ r Z₀ ∉ Prod.mk r ⁻¹' G →
        |P N r (Φ r Z₀)| ≤ p := by
      intro r hr hG
      by_contra hcon
      exact hG ((hGp r hr).1 (Or.inl (by rw [one_mul]; exact not_le.1 hcon)))
    have hP0 := hPend 0 hT0 hS0n
    have hPt := hPend t ht hStn
    -- the exceptional times along the trajectory
    set Eset : Set ℝ := {r | r ∈ Set.Icc 0 t ∧ (r, Z₀) ∈ E'} with hEset
    have hEm : MeasurableSet Eset :=
      measurableSet_Icc.inter (hE'm.preimage measurable_prodMk_right)
    have hEη : volume Eset ≤ ENNReal.ofReal q := not_lt.1 hXn
    -- the derivative of `g = -fluctSum` along the trajectory
    set F : ℝ → ℝ := fun u' => fluctSum f b u' (Φ u' Z₀) with hF
    have hD : ∀ u ∈ Set.Icc (0 : ℝ) T, HasDerivAt F (deriv F u) u ∧
        |deriv F u + Rcal (vGrad b) ω f N u (Φ u Z₀)| ≤ C₁ * (1 + (N : ℝ) * shortCutoff N ^ 2) :=
      fun u hu => hC₁ fin hfin f hf h0 b hbe hbC N hN2 Φ hΦ Z₀ u hu
    set L : ℝ := 8 * |Λ| * (N : ℝ) ^ 3 + 2 * |C₁| with hL
    have hgL : ∀ u ∈ Set.Icc (0 : ℝ) t, |-deriv F u| ≤ L := by
      intro u hu
      have h1 := (hD u (hIt u hu)).2
      have h2 := hRb u (hIt u hu) (Φ u Z₀)
      rw [abs_neg]
      have h3 := abs_sub (deriv F u + Rcal (vGrad b) ω f N u (Φ u Z₀))
        (Rcal (vGrad b) ω f N u (Φ u Z₀))
      rw [add_sub_cancel_right] at h3
      linarith
    set a' : ℝ := 2 * |C₁| + |Cf| * A * p with ha'
    have hgood : ∀ u ∈ Set.Icc (0 : ℝ) t \ Eset, |-deriv F u - Q N u (Φ u Z₀)| ≤ a' := by
      intro u ⟨hu, huE⟩
      have huT := hIt u hu
      have huG : (u, Φ u Z₀) ∉ G := fun hG' => huE ⟨hu, hG'⟩
      have hRQ : |Rcal (vGrad b) ω f N u (Φ u Z₀) - Q N u (Φ u Z₀)| ≤ Cf * A * p := by
        by_contra hcon
        refine huG ((hGp u huT).1 (Or.inr ?_))
        rw [Rcal_clampedVGrad huT]
        exact not_le.1 hcon
      have h3 : Cf * A * p ≤ |Cf| * A * p := by
        have : 0 ≤ A * p := by positivity
        nlinarith [le_abs_self Cf]
      have h1 := (hD u huT).2
      have h4 : -deriv F u - Q N u (Φ u Z₀) =
          (Rcal (vGrad b) ω f N u (Φ u Z₀) - Q N u (Φ u Z₀)) -
            (deriv F u + Rcal (vGrad b) ω f N u (Φ u Z₀)) := by ring
      rw [h4]
      refine (abs_sub _ _).trans ?_
      linarith
    obtain ⟨hQint, hqeq⟩ := hZ₀ 0 hT0 t ⟨ht.1, ht.2⟩
    have hκ0 : 0 ≤ (N : ℝ) ^ κ := (Real.rpow_pos_of_pos hNpos _).le
    have hinc := increment_bound_of_exceptional_times (g := fun r => -F r)
      (q := fun r => P N r (Φ r Z₀)) (g' := fun r => -deriv F r)
      (Qt := fun r => Q N r (Φ r Z₀)) (s := 0) (t := t) (a := a') (L := L)
      (Lq := (N : ℝ) ^ κ) (η := q) ht.1 (by positivity) (by positivity) hκ0 hq0.le
      (fun u hu => (hD u (hIt u hu)).1.neg) hgL hQint hqeq
      (fun u hu => hQb N hN₁' u (hIt u hu) _ (hNv N hNv' ω hω Φ hΦ Z₀ hVn' u (hIt u hu)))
      hEm hEη hgood
    -- `(L + N^κ) q ≤ 8|Λ| + 2|C₁| + 1`
    have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1r (by rw [ha]; linarith)
    have hN3q : (N : ℝ) ^ 3 * q ≤ 1 := by
      rw [← Real.rpow_natCast, hq, ← Real.rpow_add hNpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1r (by rw [ha]; push_cast; linarith)
    have hNκq : (N : ℝ) ^ κ * q ≤ 1 := by
      rw [hq, ← Real.rpow_add hNpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1r
        (by rw [ha]; linarith [le_max_left κ 0])
    have hLq : (L + (N : ℝ) ^ κ) * q ≤ 8 * |Λ| + 2 * |C₁| + 1 := by
      have e : (L + (N : ℝ) ^ κ) * q =
          8 * |Λ| * ((N : ℝ) ^ 3 * q) + 2 * |C₁| * q + (N : ℝ) ^ κ * q := by
        rw [hL]; ring
      rw [e]
      have h1 : 8 * |Λ| * ((N : ℝ) ^ 3 * q) ≤ 8 * |Λ| :=
        mul_le_of_le_one_right (by positivity) hN3q
      have h2 : 2 * |C₁| * q ≤ 2 * |C₁| := mul_le_of_le_one_right (by positivity) hq1
      linarith
    have ha'T : a' * (t - 0) ≤ a' * T :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
    have hF0 : F 0 = fluctSum f b 0 Z₀ := by simp only [hF, hΦ.zero]
    have hbad' : C₂ * p < |F t - F 0| := by rw [hF0]; exact hbad
    have hΔ : |F t - F 0| ≤ |(-F t - -F 0) - (P N t (Φ t Z₀) - P N 0 (Φ 0 Z₀))| +
        |P N t (Φ t Z₀)| + |P N 0 (Φ 0 Z₀)| := by
      have e : F t - F 0 = -((-F t - -F 0) - (P N t (Φ t Z₀) - P N 0 (Φ 0 Z₀))) -
          (P N t (Φ t Z₀) - P N 0 (Φ 0 Z₀)) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      have := abs_sub (P N t (Φ t Z₀)) (P N 0 (Φ 0 Z₀))
      linarith
    have hfin1 : a' * T + (8 * |Λ| + 2 * |C₁| + 1) + 2 * p ≤ C₂ * p := by
      have h1 : 2 * |C₁| * T ≤ 2 * |C₁| * T * p := le_mul_of_one_le_right (by positivity) hp1
      have h2 : 8 * |Λ| + 2 * |C₁| + 1 ≤ (8 * |Λ| + 2 * |C₁| + 1) * p :=
        le_mul_of_one_le_right (by positivity) hp1
      have e : C₂ * p = 2 * |C₁| * T * p + |Cf| * A * p * T + (8 * |Λ| + 2 * |C₁| + 1) * p +
          2 * p := by rw [hC₂]; ring
      have e2 : a' * T = 2 * |C₁| * T + |Cf| * A * p * T := by rw [ha']; ring
      linarith
    have : |F t - F 0| ≤ C₂ * p := by
      linarith [hinc]
    linarith [hbad']
  -- the measures of the four bad events
  set n : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) with hn
  have hn0 : 0 ≤ n := (Real.rpow_pos_of_pos hNpos _).le
  have hVm : initialLaw fin N V ≤ ENNReal.ofReal (max CV 0 * n) :=
    (hCV B fin hfin N hN2).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul (le_max_left _ _) (hhalf D (by rw [hD, ha]; linarith))
        (Real.rpow_pos_of_pos hNpos _).le (le_max_right _ _)))
  have hS₀m : initialLaw fin N S₀ ≤ ENNReal.ofReal n :=
    (hslice 0 ⟨le_rfl, hT.le⟩).trans (ENNReal.ofReal_le_ofReal hq2half)
  have hStm : initialLaw fin N St ≤ ENNReal.ofReal n :=
    (hslice t ht).trans (ENNReal.ofReal_le_ofReal hq2half)
  have hXm : initialLaw fin N X ≤ ENNReal.ofReal (T * n) := by
    refine hX.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [sub_zero]
    exact mul_le_mul ht.2 (hhalf a (by rw [ha]; linarith)) hq0.le hT.le
  calc initialLaw fin N {Z₀ | C₂ * p < |fluctSum f b t (Φ t Z₀) - fluctSum f b 0 Z₀|}
      ≤ initialLaw fin N (V ∪ S₀ ∪ St ∪ X) := measure_mono_ae hsub
    _ ≤ initialLaw fin N V + initialLaw fin N S₀ + initialLaw fin N St + initialLaw fin N X := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (max CV 0 * n) + ENNReal.ofReal n + ENNReal.ofReal n +
          ENNReal.ofReal (T * n) := by gcongr
    _ = ENNReal.ofReal (C₃ * n) := by
        have h1 : 0 ≤ max CV 0 * n := mul_nonneg (le_max_right _ _) hn0
        have h2 : 0 ≤ T * n := mul_nonneg hT.le hn0
        rw [← ENNReal.ofReal_add h1 hn0, ← ENNReal.ofReal_add (by positivity) hn0,
          ← ENNReal.ofReal_add (by positivity) h2, hC₃]
        congr 1; ring

/-- A.S5.11 piece (arithmetic): a bound `C₃ N^{-1/2}` on `{|Δ_N| > C₂ p}` gives
`N^{-1/2} |Δ_N| → 0` in probability, since `δ N^{1/2} > C₂ N^{7/50}` eventually
(`p/√N = N^{-9/25} → 0`). -/
theorem tendsto_measure_of_increment_le {m : (N : ℕ) → Measure (Config N)}
    {Δ : (N : ℕ) → Config N → ℝ} {C₂ C₃ δ : ℝ} {N₀ : ℕ} (hδ : 0 < δ)
    (h : ∀ N ≥ N₀, m N {Z | C₂ * pScale N < |Δ N Z|} ≤
      ENNReal.ofReal (C₃ * (N : ℝ) ^ (-(1 / 2 : ℝ)))) :
    Tendsto (fun N : ℕ => m N {Z | δ < (N : ℝ) ^ (-(1 / 2 : ℝ)) * |Δ N Z|}) atTop (𝓝 0) := by
  -- eventually `C₂ ≤ δ N^{9/25}`
  have hev : ∀ᶠ N : ℕ in atTop, N₀ ≤ N ∧ 1 ≤ N ∧ C₂ / δ ≤ (N : ℝ) ^ (9 / 25 : ℝ) :=
    (eventually_ge_atTop N₀).and ((eventually_ge_atTop 1).and
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 25)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop _))
  have hup : Tendsto (fun N : ℕ => ENNReal.ofReal (C₃ * (N : ℝ) ^ (-(1 / 2 : ℝ)))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => C₃ * (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 (C₃ * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul C₃
    simpa using ENNReal.tendsto_ofReal h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun N => zero_le) ?_
  filter_upwards [hev] with N ⟨hN₀, hN1, hC⟩
  refine le_trans (measure_mono ?_) (h N hN₀)
  intro Z hZ
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hp : pScale N = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(9 / 25 : ℝ)) := by
    unfold pScale; rw [← Real.rpow_add hNpos]; norm_num
  have h925 : (N : ℝ) ^ (9 / 25 : ℝ) * (N : ℝ) ^ (-(9 / 25 : ℝ)) = 1 := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hpos1 : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hpos2 : 0 < (N : ℝ) ^ (-(9 / 25 : ℝ)) := Real.rpow_pos_of_pos hNpos _
  -- `C₂ p ≤ δ N^{1/2}`
  have h1 : C₂ * pScale N ≤ δ * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have : C₂ ≤ δ * (N : ℝ) ^ (9 / 25 : ℝ) := by rwa [div_le_iff₀ hδ, mul_comm] at hC
    rw [hp]
    calc C₂ * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(9 / 25 : ℝ)))
        ≤ δ * (N : ℝ) ^ (9 / 25 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(9 / 25 : ℝ))) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = δ * (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (9 / 25 : ℝ) * (N : ℝ) ^ (-(9 / 25 : ℝ))) := by
          ring
      _ = _ := by rw [h925, mul_one]
  -- `δ N^{1/2} < |Δ|`
  have h2 : δ * (N : ℝ) ^ (1 / 2 : ℝ) < |Δ N Z| := by
    have := mul_lt_mul_of_pos_left hZ hpos1
    calc δ * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * δ := mul_comm _ _
      _ < (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * |Δ N Z|) := this
      _ = |Δ N Z| := by rw [← mul_assoc, hsq, one_mul]
  linarith

/-- **Remark 7, step (4)** (rev4 L823-826; A.S5.11): for an adjoint solution `b` in `C²_b` and
`t ∈ [0, T]`, `⟨𝒵_N(t), b_t⟩ - ⟨𝒵_N(0), b_0⟩ → 0` in probability. -/
theorem fluct_increment_tendsto :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
        ∀ Φ : (N : ℕ) → ℝ → Config N → Config N,
          (∀ N : ℕ, 2 ≤ N → IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) (Φ N)) →
          ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ δ : ℝ, 0 < δ →
            Tendsto (fun N : ℕ => initialLaw fin N {Z₀ | δ < (N : ℝ) ^ (-(1 / 2 : ℝ)) *
              |fluctSum f b t (Φ N t Z₀) - fluctSum f b 0 Z₀|}) atTop (𝓝 0) := by
  intro ω hω T hT c hc M B Λ fin hfin f hf h0 b hbe hbC Φ hΦ t ht δ hδ
  obtain ⟨C₂, C₃, N₀, h⟩ :=
    fluct_increment_measure_le ω hω T hT c hc M B Λ fin hfin f hf h0 b hbe hbC t ht
  exact tendsto_measure_of_increment_le (m := fun N => initialLaw fin N)
    (Δ := fun N Z₀ => fluctSum f b t (Φ N t Z₀) - fluctSum f b 0 Z₀) (N₀ := max N₀ 2) hδ
    (fun N hN => h N (le_of_max_le_left hN) (Φ N) (hΦ N (le_of_max_le_right hN)))

end CoulombCutoff
