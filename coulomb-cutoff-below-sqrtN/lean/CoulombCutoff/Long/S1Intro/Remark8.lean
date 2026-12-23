module

public import CoulombCutoff.Long.Statement
public import CoulombCutoff.Long.S1Intro.Visits
public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Long.S1Intro.VacuumAux
public import CoulombCutoff.Infra.Flow.Density
public import CoulombCutoff.Infra.Probability.Entropy

/-!
# Remark 8 of rev3: symmetric non-i.i.d. initial laws

Realises Remark 8 of rev3 (L777-787; node B.1.14): "Let the initial law have a symmetric density
`R_N` relative to `f_in^{⊗N}` with `‖R_N‖_{L^r(f_in^{⊗N})} ≤ N^c` for some fixed `r > 1`, `c > 0`.
Then Theorems 1 and 3 still hold with constants depending also on `r, c`. Indeed Hölder transfers
any polynomial order of probability by starting with a higher order. For the new likelihood one
adds `log R_N` at the initial point, whose two tails beyond `u > 0` under the new law are bounded
by `e^{-u}` and `N^{cr} e^{-(r-1)u}`. The same conditioning argument gives `eq:tv`." Theorem 4 is
not claimed.

Lean form:
* `densityLaw fin N R = R · f_in^{⊗N}` (`initialLaw` with density `R`); `IsSymmetricDensity`:
  `R ≥ 0` measurable, invariant under permutations of the labels, `∫ R d f_in^{⊗N} = 1` (a
  probability law), `‖R‖_{L^r(f_in^{⊗N})} ≤ N^c` (`eLpNorm`);
* `Remark8Statement`: with `ℙ` replaced by `densityLaw` (for all `N ≥ 2` and `R = R_N` as above,
  the constants depending on `r, c`): (1) `eq:max` and `eq:likelihood` hold with probability
  `≥ 1 - C N^{-D}`, the likelihood being `log(F_N^R/f_t^{⊗N})(Z(t)) = log R_N(Z_0) + logRatio`, since
  `F_N^R(t, Z) = R_N(Φ_{-t} Z) F_N(t, Z)`; (2) `eq:tv` for the marginals of the law of `Z(t)` under
  the new initial law; (3) `eq:visitlaw` with probability `≥ 1 - C N^{-D}`, with `h₀` depending only on
  `‖∇E‖_∞` as in `VisitsStatement` (chosen first, before `r, c` and everything else).

Reading: `r` is the Hölder exponent of the hypothesis (not the Sobolev `r`); the clause
`0 < R_N(Z₀)` is part of the good event (junk value of `log 0`); `C` depends on `r, c` and the
dependencies of Theorem 1, chosen before `f`, `N`, `R_N`, `K_ε`, `Φ`.

Main declarations: `densityLaw`, `IsSymmetricDensity`, `Remark8Statement`, `remark8_holds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The initial law with density `R` relative to `f_in^{⊗N}` (rev3 Remark 8; B.1.14). -/
noncomputable def densityLaw (fin : Phase → ℝ) (N : ℕ) (R : Config N → ℝ) : Measure (Config N) :=
  (initialLaw fin N).withDensity (fun Z => ENNReal.ofReal (R Z))

/-- `R` is a symmetric probability density relative to `f_in^{⊗N}` with
`‖R‖_{L^r(f_in^{⊗N})} ≤ N^c` (rev3 L777-780; B.1.14). -/
def IsSymmetricDensity (fin : Phase → ℝ) (N : ℕ) (r c : ℝ) (R : Config N → ℝ) : Prop :=
  Measurable R ∧ (∀ Z, 0 ≤ R Z) ∧ (∀ σ : Equiv.Perm (Fin N), ∀ Z, R (fun i => Z (σ i)) = R Z) ∧
    ∫ Z, R Z ∂(initialLaw fin N) = 1 ∧
    eLpNorm R (ENNReal.ofReal r) (initialLaw fin N) ≤ ENNReal.ofReal ((N : ℝ) ^ c)

/-- **Remark 8** (rev3 L777-787; B.1.14): Theorems 1 (`eq:max`, `eq:likelihood`, `eq:tv`) and 3
under a symmetric initial law with an `L^r` density. -/
def Remark8Statement : Prop :=
  ∀ G : ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
  ∀ r c : ℝ, 1 < r → 0 < c →
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c' : ℝ, 0 < c' →
  ∀ C₀ D ν : ℝ, 0 < D → 0 < ν →
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
  ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c') →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ R : Config N → ℝ, IsSymmetricDensity fin N r c R →
        densityLaw fin N R {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
              phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ C * etaScale β N) ∧
            0 < R Z₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
              0 < ∏ i, f t (Φ t Z₀ i) ∧
              |logRatio Φ f fin t Z₀ + Real.log (R Z₀)| ≤ C * (N : ℝ) ^ (alphaBeta β + ν))} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) ∧
        (∀ k : ℕ, ∀ hk : k ≤ N, 1 ≤ k → ∀ t ∈ Set.Icc (0 : ℝ) T,
          tvDist (((densityLaw fin N R).map (Φ t)).map (fun Z i => Z (Fin.castLE hk i)))
              (productLaw f t k) ≤
            C * Real.sqrt k * (N : ℝ) ^ (-bBeta β + ν)) ∧
        ((∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G) →
          densityLaw fin N R {Z₀ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ b - a ≤ h₀ ∧
              C * (N : ℝ) ^ (-deltaBeta β + ν) <
                |(pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ : ℝ) /
                    ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) - collisionRate f (Set.Icc a b)|} ≤
            ENNReal.ofReal (C * (N : ℝ) ^ (-D)))


/-- Hoelder for the outer measure (rev3 Remark 8 step 2): for every set `S`,
`P_R(S) = ∫⁻_S R dP ≤ ‖R‖_{L^r(P)} P(S)^{1-1/r}`. No measurability of `S` is needed. -/
theorem densityLaw_le_holder {fin : Phase → ℝ} {N : ℕ} {r c : ℝ} {R : Config N → ℝ}
    (hR : IsSymmetricDensity fin N r c R) (hr : 1 < r) (S : Set (Config N)) :
    densityLaw fin N R S ≤
      ENNReal.ofReal ((N : ℝ) ^ c) * (initialLaw fin N S) ^ (1 - 1 / r) := by
  obtain ⟨hm, hnn, -, -, hnorm⟩ := hR
  set μ := initialLaw fin N with hμ
  have hp : ENNReal.ofReal r ≠ 0 := by simp [ENNReal.ofReal_eq_zero]; linarith
  have hle1 : (1 : ENNReal) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.le
  unfold densityLaw
  have hsf1 : SigmaFinite (initialMeasure fin) := by unfold initialMeasure; infer_instance
  have : SigmaFinite μ := by
    rw [hμ]; unfold initialLaw; infer_instance
  rw [withDensity_apply' ]
  set ν := μ.restrict S with hν
  have h1 : ∫⁻ a in S, ENNReal.ofReal (R a) ∂μ = eLpNorm R 1 ν := by
    rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
    refine lintegral_congr fun a => ?_
    rw [Real.eNorm_eq_ofReal (hnn a)]
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle1 (μ := ν) (f := R)
    hm.aestronglyMeasurable
  have h3 : eLpNorm R (ENNReal.ofReal r) ν ≤ eLpNorm R (ENNReal.ofReal r) μ :=
    eLpNorm_mono_measure R (Measure.restrict_le_self)
  have hu : ν Set.univ = μ S := by rw [hν, Measure.restrict_apply_univ]
  rw [h1]
  calc eLpNorm R 1 ν ≤ eLpNorm R (ENNReal.ofReal r) ν * ν Set.univ ^
        (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal r).toReal) := h2
    _ = eLpNorm R (ENNReal.ofReal r) ν * μ S ^ (1 - 1 / r) := by
        rw [hu, ENNReal.toReal_ofReal (by linarith)]; simp
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ c) * μ S ^ (1 - 1 / r) := by
        gcongr
        exact h3.trans hnorm


/-- Hoelder bound in the form used below: if `P(S) ≤ x` then `P_R(S) ≤ N^c x^{1-1/r}`. -/
theorem densityLaw_le_of_initial_le {fin : Phase → ℝ} {N : ℕ} {r c : ℝ} {R : Config N → ℝ}
    (hR : IsSymmetricDensity fin N r c R) (hr : 1 < r) {S : Set (Config N)} {x : ℝ}
    (hx : 0 ≤ x) (h : initialLaw fin N S ≤ ENNReal.ofReal x) :
    densityLaw fin N R S ≤ ENNReal.ofReal ((N : ℝ) ^ c * x ^ (1 - 1 / r)) := by
  refine (densityLaw_le_holder hR hr S).trans ?_
  have hθ : (0 : ℝ) ≤ 1 - 1 / r := by
    have : 1 / r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  calc ENNReal.ofReal ((N : ℝ) ^ c) * initialLaw fin N S ^ (1 - 1 / r)
      ≤ ENNReal.ofReal ((N : ℝ) ^ c) * (ENNReal.ofReal x) ^ (1 - 1 / r) :=
        by gcongr
    _ = ENNReal.ofReal ((N : ℝ) ^ c * x ^ (1 - 1 / r)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hx hθ, ENNReal.ofReal_mul (by positivity)]

/-- Division form of a bound: `e·x ≤ g` with `e > 0` gives `x ≤ g/e` (outer measure valued). -/
theorem ennreal_le_ofReal_div_of_mul_le {x : ENNReal} {e g : ℝ} (he : 0 < e)
    (h : ENNReal.ofReal e * x ≤ ENNReal.ofReal g) : x ≤ ENNReal.ofReal (g / e) := by
  calc x = ENNReal.ofReal (1 / e) * (ENNReal.ofReal e * x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div,
          inv_mul_cancel₀ he.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (1 / e) * ENNReal.ofReal g := by gcongr
    _ = ENNReal.ofReal (g / e) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Upper tail of the density (rev3 Remark 8 step 3): `μ{N^L < R} ≤ (N^c)^r / (N^L)^r` by
Chebyshev with the `L^r` norm of `R` (`mul_meas_ge_le_pow_eLpNorm`). -/
theorem initial_upper_tail {fin : Phase → ℝ} {N : ℕ} {r c : ℝ} {R : Config N → ℝ}
    (hR : IsSymmetricDensity fin N r c R) (hr : 1 < r) {a : ℝ} (ha : 0 < a) :
    initialLaw fin N {Z | a < R Z} ≤
      ENNReal.ofReal (((N : ℝ) ^ c) ^ r / a ^ r) := by
  obtain ⟨hm, hnn, -, -, hnorm⟩ := hR
  have hp0 : ENNReal.ofReal r ≠ 0 := by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  have hpt : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrt : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal (by linarith)
  have hch := mul_meas_ge_le_pow_eLpNorm (μ := initialLaw fin N) (f := R) hp0 hpt
    (ENNReal.ofReal (a ^ r))
  rw [hrt] at hch
  have hsub : {Z | a < R Z} ⊆ {x | ENNReal.ofReal (a ^ r) ≤ ‖R x‖ₑ ^ r} := by
    intro Z hZ
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    rw [Real.eNorm_eq_ofReal (hnn Z), ENNReal.ofReal_rpow_of_nonneg (hnn Z) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ha.le hZ.le (by linarith))
  have hmono := measure_mono (μ := initialLaw fin N) hsub
  have hpow : eLpNorm R (ENNReal.ofReal r) (initialLaw fin N) ^ r ≤
      ENNReal.ofReal (((N : ℝ) ^ c) ^ r) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    exact ENNReal.rpow_le_rpow hnorm (by linarith)
  have key : ENNReal.ofReal (a ^ r) * initialLaw fin N {Z | a < R Z} ≤
      ENNReal.ofReal (((N : ℝ) ^ c) ^ r) := by
    calc ENNReal.ofReal (a ^ r) * initialLaw fin N {Z | a < R Z}
        ≤ ENNReal.ofReal (a ^ r) * initialLaw fin N
            {x | ENNReal.ofReal (a ^ r) ≤ ‖R x‖ₑ ^ r} := by gcongr
      _ ≤ _ := hch.trans hpow
  exact ennreal_le_ofReal_div_of_mul_le (by positivity) key

/-- Lower tail of the density (rev3 Remark 8 step 3): `P_R{R < a} ≤ a` for a probability `P`. -/
theorem densityLaw_lower_tail (fin : Phase → ℝ) {N : ℕ} (R : Config N → ℝ)
    (hm : Measurable R) [IsProbabilityMeasure (initialLaw fin N)] (a : ℝ) :
    densityLaw fin N R {Z | R Z < a} ≤ ENNReal.ofReal a := by
  unfold densityLaw
  rw [withDensity_apply' _ ]
  calc ∫⁻ Z in {Z | R Z < a}, ENNReal.ofReal (R Z) ∂initialLaw fin N
      ≤ ∫⁻ Z in {Z | R Z < a}, ENNReal.ofReal a ∂initialLaw fin N := by
        refine setLIntegral_mono' (measurableSet_lt hm measurable_const) fun Z hZ => ?_
        exact ENNReal.ofReal_le_ofReal hZ.le
    _ = ENNReal.ofReal a * initialLaw fin N {Z | R Z < a} := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ENNReal.ofReal a * 1 := by
        gcongr; exact prob_le_one
    _ = ENNReal.ofReal a := mul_one _


/-- Exponent identity for the Hoelder bound (rev3 Remark 8 step 2): with `Dp · θ = Dstar + c`,
`N^c (a N^{-Dp})^θ = a^θ N^{-Dstar}`. -/
theorem holder_exponent_identity {N a c Dp Dstar θ : ℝ} (hN : 0 < N) (ha : 0 ≤ a)
    (hθ : Dp * θ = Dstar + c) :
    N ^ c * (a * N ^ (-Dp)) ^ θ = a ^ θ * N ^ (-Dstar) := by
  rw [Real.mul_rpow ha (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
  have h1 : -Dp * θ = -(Dstar + c) := by rw [← hθ]; ring
  rw [h1]
  have h2 : N ^ c * N ^ (-(Dstar + c)) = N ^ (-Dstar) := by
    rw [← Real.rpow_add hN]; congr 1; ring
  calc N ^ c * (a ^ θ * N ^ (-(Dstar + c))) = a ^ θ * (N ^ c * N ^ (-(Dstar + c))) := by ring
    _ = a ^ θ * N ^ (-Dstar) := by rw [h2]

/-- Upper-tail exponent (rev3 Remark 8 step 3): if `L (r-1) ≥ c r + Dstar` and `N ≥ 1` then
`N^c ((N^c)^r / (N^L)^r)^{θ} ≤ N^{-Dstar}` with `θ = 1 - 1/r`. -/
theorem upper_tail_exponent {N c r L Dstar : ℝ} (hN : 1 ≤ N) (hr : 1 < r)
    (hL : c * r + Dstar ≤ L * (r - 1)) :
    N ^ c * (((N ^ c) ^ r) / ((N ^ L) ^ r)) ^ (1 - 1 / r) ≤ N ^ (-Dstar) := by
  have hN0 : 0 < N := by linarith
  have hr0 : r ≠ 0 := by intro h; linarith
  rw [← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le, ← Real.rpow_sub hN0]
  rw [← Real.rpow_mul hN0.le]
  have h1 : N ^ c * N ^ ((c * r - L * r) * (1 - 1 / r)) = N ^ (c * r - L * (r - 1)) := by
    rw [← Real.rpow_add hN0]; congr 1; field_simp; ring
  rw [h1]
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- Logarithm bound at the tails: `N^{-L} ≤ x ≤ N^L` forces `|log x| ≤ L log N`. -/
theorem abs_log_le_of_tail {N L x : ℝ} (hN : 1 ≤ N)
    (h1 : N ^ (-L) ≤ x) (h2 : x ≤ N ^ L) : |Real.log x| ≤ L * Real.log N := by
  have hN0 : 0 < N := by linarith
  have hx : 0 < x := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) h1
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hu : Real.log x ≤ L * Real.log N := by
    have := Real.log_le_log hx h2
    rwa [Real.log_rpow hN0] at this
  have hl : -(L * Real.log N) ≤ Real.log x := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) h1
    rw [Real.log_rpow hN0] at this
    linarith
  rw [abs_le]; constructor <;> linarith

/-- `log N ≤ N^s / s` gives `L log N ≤ (L/s) N^s` for `s > 0`, `L ≥ 0`, `N ≥ 1`. -/
theorem log_mul_le_rpow {N L s : ℝ} (hN : 1 ≤ N) (hL : 0 ≤ L) (hs : 0 < s) :
    L * Real.log N ≤ (L / s) * N ^ s := by
  have hN0 : 0 ≤ N := by linarith
  have h := Real.log_le_rpow_div hN0 hs
  calc L * Real.log N ≤ L * (N ^ s / s) := mul_le_mul_of_nonneg_left h hL
    _ = (L / s) * N ^ s := by ring

/-- Pointwise density bound on the conditioned set (rev3 Remark 8 step 8): if `F, r0 > 0`,
`R' ≥ 0` and `log F - log r0 + log R' ≤ M` then `F R' ≤ e^M r0`. -/
theorem mul_le_exp_mul_of_log_le {F r0 R' M : ℝ} (hF : 0 < F) (hr0 : 0 < r0) (hR' : 0 ≤ R')
    (h : Real.log F - Real.log r0 + Real.log R' ≤ M) : F * R' ≤ Real.exp M * r0 := by
  rcases hR'.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact (mul_pos (Real.exp_pos M) hr0).le
  · have h1 : Real.log (F * R') ≤ Real.log (Real.exp M * r0) := by
      rw [Real.log_mul hF.ne' hpos.ne', Real.log_mul (Real.exp_pos M).ne' hr0.ne', Real.log_exp]
      linarith
    exact (Real.log_le_log_iff (mul_pos hF hpos) (mul_pos (Real.exp_pos M) hr0)).1 h1

/-- The law `densityLaw` is a probability measure when `R` is a symmetric density
(rev3 Remark 8). -/
theorem densityLaw_isProb {fin : Phase → ℝ} {N : ℕ} {r c : ℝ} {R : Config N → ℝ}
    (hR : IsSymmetricDensity fin N r c R) : IsProbabilityMeasure (densityLaw fin N R) := by
  obtain ⟨hm, hnn, -, hint, -⟩ := hR
  have hint1 : Integrable R (initialLaw fin N) := by
    by_contra h
    rw [integral_undef h] at hint
    exact zero_ne_one hint
  constructor
  unfold densityLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have := ofReal_integral_eq_lintegral_ofReal hint1 (Filter.Eventually.of_forall hnn)
  rw [hint, ENNReal.ofReal_one] at this
  exact this.symm


/-- The initial law is sigma-finite (a product of sigma-finite measures). -/
theorem initialLaw_sigmaFinite (fin : Phase → ℝ) (N : ℕ) : SigmaFinite (initialLaw fin N) := by
  have h1 : SigmaFinite (initialMeasure fin) := by unfold initialMeasure; infer_instance
  unfold initialLaw; infer_instance

/-- Inverse of a particle flow: `Φ_{-t}(Φ_t Z) = Z` (rev3 Remark 8 step 6; the proof of
`law_eq_withDensity_jointDensity`). -/
theorem particleFlow_neg_comp {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (t : ℝ) (Z : Config N) : Φ (-t) (Φ t Z) = Z := by
  have hL : LipschitzWith (Real.toNNReal (1 + 2 * C₀ * (ε ^ 3)⁻¹)) (particleField (N := N) Kε) :=
    LipschitzWith.of_dist_le_mul fun Z Z' => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact particleField_sub_le hε hC₀ hK Z Z'
  exact flow_neg_comp hL ((isParticleFlow_iff_isFlow _ Φ).1 hΦ) t Z

/-- The time-`t` map of a particle flow is measurable (rev3 Remark 8). -/
theorem particleFlow_measurable {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (t : ℝ) : Measurable (Φ t) :=
  ((continuous_flow (hK.particleField_lipschitz N) ((isParticleFlow_iff_isFlow _ Φ).1 hΦ)).comp
    (Continuous.prodMk_right t)).measurable

/-- Push-forward of `densityLaw` by the flow (rev3 Remark 8 step 6): the law of `Z(t)` under the
density `R` has density `F_N(t, Z) R(Φ_{-t} Z)` (change of variables through
`law_eq_withDensity_jointDensity`). -/
theorem densityLaw_map_flow {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε) (hC₀ : 0 ≤ C₀)
    (hK : IsCutoffKernel ω ε C₀ Kε) {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) {fin : Phase → ℝ} (hfin : Measurable fin)
    (hnn : ∀ z, 0 ≤ fin z) {r c : ℝ} {R : Config N → ℝ} (hR : IsSymmetricDensity fin N r c R)
    (t : ℝ) :
    (densityLaw fin N R).map (Φ t) = volume.withDensity (fun Z =>
      ENNReal.ofReal (jointDensity Φ fin t Z) * ENNReal.ofReal (R (Φ (-t) Z))) := by
  have hΦm : Measurable (Φ t) := particleFlow_measurable hK hΦ t
  have hΦm' : Measurable (Φ (-t)) := particleFlow_measurable hK hΦ (-t)
  have hRm : Measurable (fun Z => ENNReal.ofReal (R (Φ (-t) Z))) :=
    ENNReal.measurable_ofReal.comp (hR.1.comp hΦm')
  have hFm : Measurable (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z)) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ (fun i _ => hfin.comp ((measurable_pi_apply i).comp hΦm')))
  have hsig : SigmaFinite (initialLaw fin N) := initialLaw_sigmaFinite fin N
  have hlaw := law_eq_withDensity_jointDensity hε hC₀ hK hΦ hfin hnn t
  ext S hS
  rw [Measure.map_apply hΦm hS, densityLaw, withDensity_apply _ (hΦm hS), withDensity_apply _ hS]
  set g : Config N → ENNReal := fun Z => ENNReal.ofReal (R (Φ (-t) Z)) with hg
  have hgm : Measurable g := hRm
  calc ∫⁻ a in Φ t ⁻¹' S, ENNReal.ofReal (R a) ∂initialLaw fin N
      = ∫⁻ a, (Φ t ⁻¹' S).indicator (fun a => ENNReal.ofReal (R a)) a ∂initialLaw fin N :=
        (lintegral_indicator (hΦm hS) _).symm
    _ = ∫⁻ a, S.indicator g (Φ t a) ∂initialLaw fin N := by
        refine lintegral_congr fun a => ?_
        by_cases h : Φ t a ∈ S
        · have h1 : a ∈ Φ t ⁻¹' S := h
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h, hg]
          simp only
          rw [particleFlow_neg_comp hε hC₀ hK hΦ t a]
        · have h1 : a ∉ Φ t ⁻¹' S := h
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h]
    _ = ∫⁻ Z, S.indicator g Z ∂((initialLaw fin N).map (Φ t)) :=
        (lintegral_map (hgm.indicator hS) hΦm).symm
    _ = ∫⁻ Z, (ENNReal.ofReal (jointDensity Φ fin t Z) * S.indicator g Z) ∂volume := by
        rw [hlaw, lintegral_withDensity_eq_lintegral_mul _ hFm (hgm.indicator hS)]
        rfl
    _ = ∫⁻ Z in S, ENNReal.ofReal (jointDensity Φ fin t Z) * ENNReal.ofReal (R (Φ (-t) Z))
          ∂volume := by
        rw [← lintegral_indicator hS]
        refine lintegral_congr fun Z => ?_
        by_cases h : Z ∈ S
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

/-- A symmetric density gives a permutation-invariant law (rev3 Remark 8 step 7). -/
theorem densityLaw_map_perm {fin : Phase → ℝ} {N : ℕ} {r c : ℝ} {R : Config N → ℝ}
    (hR : IsSymmetricDensity fin N r c R) (σ : Equiv.Perm (Fin N)) :
    (densityLaw fin N R).map (fun Z i => Z (σ i)) = densityLaw fin N R := by
  have hσm : Measurable (fun (Z : Config N) i => Z (σ i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hsig : SigmaFinite (initialLaw fin N) := initialLaw_sigmaFinite fin N
  have h1 : SigmaFinite (initialMeasure fin) := by unfold initialMeasure; infer_instance
  have hP0 : (initialLaw fin N).map (fun (Z : Config N) i => Z (σ i)) = initialLaw fin N :=
    pi_map_perm (initialMeasure fin) σ
  ext S hS
  rw [Measure.map_apply hσm hS, densityLaw, withDensity_apply _ (hσm hS),
    withDensity_apply _ hS, ← lintegral_indicator (hσm hS), ← lintegral_indicator hS]
  have hfm : Measurable (fun a => ENNReal.ofReal (R a)) := ENNReal.measurable_ofReal.comp hR.1
  have hS' : Measurable (S.indicator fun a => ENNReal.ofReal (R a)) := hfm.indicator hS
  have key : ∫⁻ a, ((fun (Z : Config N) i => Z (σ i)) ⁻¹' S).indicator
      (fun a => ENNReal.ofReal (R a)) a ∂initialLaw fin N
      = ∫⁻ a, S.indicator (fun a => ENNReal.ofReal (R a))
        ((fun (Z : Config N) i => Z (σ i)) a) ∂initialLaw fin N := by
    refine lintegral_congr fun a => ?_
    by_cases h : (fun (Z : Config N) i => Z (σ i)) a ∈ S
    · have h1 : a ∈ (fun (Z : Config N) i => Z (σ i)) ⁻¹' S := h
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h]
      congr 1
      exact (hR.2.2.1 σ a).symm
    · have h1 : a ∉ (fun (Z : Config N) i => Z (σ i)) ⁻¹' S := h
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h]
  rw [key, ← lintegral_map hS' hσm, hP0]


/-- **`eq:tv` for a symmetric density** (rev3 Remark 8, the conditioning argument of
`tv_of_likelihood` with `F_N(t)` replaced by `F_N(t) R(Φ_{-t} ·)`). Let `P = (P_R).map (Φ t)`:
`P` is an exchangeable probability with density `F_N(t) R(Φ_{-t}·)`; the set
`A = {0 < F, 0 < ∏ f_t, log F - log ∏ f_t + log R(Φ_{-t}·) ≤ M}` is symmetric and `P|_A ≤ e^M π`;
`P(Aᶜ) ≤ δ` is the hypothesis `hbad` (in `Z₀`-coordinates). Then `tv_of_conditioned` gives the bound
with the absolute constant `C₁` of `tv_of_conditioned`. -/
theorem densityLaw_tv_bound : ∃ C₁ : ℝ, ∀ {ω ε C₀ : ℝ} {Kε : Pos → Pos} (_hε : 0 < ε)
    (_hK : IsCutoffKernel ω ε C₀ Kε) {N : ℕ} {Φ : ℝ → Config N → Config N}
    (_hΦ : IsParticleFlow Kε Φ) {fin : Phase → ℝ} (_hfin : Measurable fin)
    (_hnn : ∀ z, 0 ≤ fin z) {r c : ℝ} {R : Config N → ℝ} (_hR : IsSymmetricDensity fin N r c R)
    (f : ℝ → Phase → ℝ) (t : ℝ) (_hfm : Measurable (f t)) (_hfnn : ∀ z, 0 ≤ f t z)
    [IsProbabilityMeasure (vlasovMeasure f t)] (M δ : ℝ), 0 ≤ M → 0 ≤ δ →
    densityLaw fin N R {Z₀ | ¬ (0 < jointDensity Φ fin t (Φ t Z₀) ∧
        0 < ∏ i, f t (Φ t Z₀ i) ∧
        Real.log (jointDensity Φ fin t (Φ t Z₀)) - Real.log (∏ i, f t (Φ t Z₀ i)) +
          Real.log (R Z₀) ≤ M)} ≤ ENNReal.ofReal δ →
    ∀ k : ℕ, ∀ hk : k ≤ N, 1 ≤ k →
      tvDist (((densityLaw fin N R).map (Φ t)).map (fun Z (i : Fin k) => Z (Fin.castLE hk i)))
          (productLaw f t k) ≤
        C₁ * (δ + Real.sqrt (k * (M + 2 * δ) / N)) := by
  obtain ⟨C₁, hC₁⟩ := tv_of_conditioned
  refine ⟨C₁, ?_⟩
  intro ω ε C₀ Kε hε hK N Φ hΦ fin hfin hnn r c R hR f t hfm hfnn _ M δ hM hδ hbad k hk hk1
  have hC₀ : 0 ≤ C₀ := hK.nonneg_const hε
  have hΦm : Measurable (Φ t) := particleFlow_measurable hK hΦ t
  have hΦm' : Measurable (Φ (-t)) := particleFlow_measurable hK hΦ (-t)
  have hσm' : ∀ σ : Equiv.Perm (Fin N), Measurable (fun (Z : Config N) i => Z (σ i)) :=
    fun σ => Measurable.of_eval fun i => measurable_pi_apply _
  have hprob : IsProbabilityMeasure (densityLaw fin N R) := densityLaw_isProb hR
  set F : Config N → ℝ := jointDensity Φ fin t with hF
  set rr : Config N → ℝ := fun Z => ∏ i, f t (Z i) with hrr
  have hFm : Measurable F :=
    Finset.measurable_prod _ (fun i _ => hfin.comp ((measurable_pi_apply i).comp hΦm'))
  have hrm : Measurable rr :=
    Finset.measurable_prod _ (fun i _ => hfm.comp (measurable_pi_apply i))
  have hRm : Measurable (fun Z => R (Φ (-t) Z)) := hR.1.comp hΦm'
  set P : Measure (Config N) := (densityLaw fin N R).map (Φ t) with hPdef
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).2 hprob
  have hdens : P = volume.withDensity (fun Z =>
      ENNReal.ofReal (F Z) * ENNReal.ofReal (R (Φ (-t) Z))) :=
    densityLaw_map_flow hε hC₀ hK hΦ hfin hnn hR t
  -- exchangeability of `P`
  have hsym : ∀ σ : Equiv.Perm (Fin N), P.map (fun Z i => Z (σ i)) = P := by
    intro σ
    rw [hPdef, Measure.map_map (hσm' σ) hΦm]
    have hcomp : ((fun (Z : Config N) i => Z (σ i)) ∘ Φ t) =
        Φ t ∘ (fun (Z : Config N) i => Z (σ i)) := by
      funext Z
      exact (isParticleFlow_comp_perm hK hΦ σ t Z).symm
    rw [hcomp, ← Measure.map_map hΦm (hσm' σ), densityLaw_map_perm hR σ]
  -- the conditioned set
  set A : Set (Config N) := {Z | 0 < F Z ∧ 0 < rr Z ∧
    Real.log (F Z) - Real.log (rr Z) + Real.log (R (Φ (-t) Z)) ≤ M} with hA
  have hAm : MeasurableSet A := by
    refine (measurableSet_lt measurable_const hFm).inter
      ((measurableSet_lt measurable_const hrm).inter
        (measurableSet_le (((Real.measurable_log.comp hFm).sub
          (Real.measurable_log.comp hrm)).add (Real.measurable_log.comp hRm)) measurable_const))
  have hAsymm : ∀ σ : Equiv.Perm (Fin N), (fun (Z : Config N) i => Z (σ i)) ⁻¹' A = A := by
    intro σ
    have h1 : ∀ Z : Config N, F (fun i => Z (σ i)) = F Z :=
      fun Z => jointDensity_exchangeable hK hΦ fin σ t Z
    have h2 : ∀ Z : Config N, rr (fun i => Z (σ i)) = rr Z :=
      fun Z => Equiv.prod_comp σ (fun i => f t (Z i))
    have h3 : ∀ Z : Config N, R (Φ (-t) (fun i => Z (σ i))) = R (Φ (-t) Z) := by
      intro Z
      rw [isParticleFlow_comp_perm hK hΦ σ (-t) Z]
      exact hR.2.2.1 σ (Φ (-t) Z)
    ext Z
    simp only [Set.mem_preimage, hA, Set.mem_ofPred_eq, h1, h2, h3]
  -- density bound on `A`
  have hπ : productLaw f t N = Measure.pi (fun _ : Fin N => vlasovMeasure f t) := rfl
  have hrρ : productLaw f t N =
      volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (f t (Z i))) :=
    initialLaw_eq_withDensity hfm
  have hdom : P.restrict A ≤
      ENNReal.ofReal (Real.exp M) • Measure.pi (fun _ : Fin N => vlasovMeasure f t) := by
    rw [← hπ, hrρ, hdens]
    rw [Measure.le_iff]
    intro S hS
    have hρm : Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (f t (Z i))) :=
      Finset.measurable_prod _ (fun i _ =>
        (ENNReal.measurable_ofReal.comp hfm).comp (measurable_pi_apply i))
    have hGm : Measurable (fun Z => ENNReal.ofReal (F Z) * ENNReal.ofReal (R (Φ (-t) Z))) :=
      (ENNReal.measurable_ofReal.comp hFm).mul (ENNReal.measurable_ofReal.comp hRm)
    rw [Measure.restrict_apply hS, smul_apply, smul_eq_mul, withDensity_apply _ (hS.inter hAm),
      withDensity_apply _ hS]
    calc ∫⁻ Z in S ∩ A, ENNReal.ofReal (F Z) * ENNReal.ofReal (R (Φ (-t) Z))
        ≤ ∫⁻ Z in S ∩ A, ENNReal.ofReal (Real.exp M) * ∏ i, ENNReal.ofReal (f t (Z i)) := by
          refine setLIntegral_mono ((hρm.const_mul _)) fun Z hZ => ?_
          obtain ⟨h1, h2, h3⟩ := hZ.2
          rw [← ENNReal.ofReal_mul (le_of_lt h1), ← ENNReal.ofReal_prod_of_nonneg
            (fun i _ => hfnn _), ← ENNReal.ofReal_mul (Real.exp_pos M).le]
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_exp_mul_of_log_le h1 h2 (hR.2.1 _) h3
      _ = ENNReal.ofReal (Real.exp M) * ∫⁻ Z in S ∩ A, ∏ i, ENNReal.ofReal (f t (Z i)) :=
          lintegral_const_mul _ hρm
      _ ≤ ENNReal.ofReal (Real.exp M) * ∫⁻ Z in S, ∏ i, ENNReal.ofReal (f t (Z i)) := by
          gcongr
          exact Set.inter_subset_left
  -- the complement
  have hbad' : P Aᶜ ≤ ENNReal.ofReal δ := by
    rw [hPdef, Measure.map_apply hΦm hAm.compl]
    refine le_trans (measure_mono ?_) hbad
    intro Z₀ hZ₀ hX
    obtain ⟨h1, h2, h3⟩ := hX
    refine hZ₀ ⟨h1, h2, ?_⟩
    rw [particleFlow_neg_comp hε hC₀ hK hΦ t Z₀]
    exact h3
  exact hC₁ (vlasovMeasure f t) N P hsym A hAm hAsymm M δ hM hδ hdom hbad' k hk hk1


/-- `η = etaScale β N ≥ 0`. -/
theorem etaScale_nonneg' (β : ℝ) (N : ℕ) : 0 ≤ etaScale β N := by
  unfold etaScale cutoffScale; positivity

/-- `alphaBeta β > 0` for `β ∈ [1/2, 14/25]`. -/
theorem alphaBeta_pos' {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) : 0 < alphaBeta β :=
  lt_of_lt_of_le (div_pos (by linarith [hβ.1]) (by norm_num)) (le_max_left _ _)

/-- The good event of Remark 8 at constant `C` (the complement of the bad set of
`Remark8Statement`, written once). -/
noncomputable def r8Good (fin : Phase → ℝ) (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (Φ : ℝ → Config N → Config N) (R : Config N → ℝ) (T β ν C : ℝ) : Set (Config N) :=
  {Z₀ | (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
      phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ C * etaScale β N) ∧
    0 < R Z₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
      0 < ∏ i, f t (Φ t Z₀ i) ∧
      |logRatio Φ f fin t Z₀ + Real.log (R Z₀)| ≤ C * (N : ℝ) ^ (alphaBeta β + ν)}

/-- The good event of Theorem 1 (`LongMainStatement`) at constant `C`, under the initial law. -/
noncomputable def t1Good (fin : Phase → ℝ) (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (Φ : ℝ → Config N → Config N) (T β ν C : ℝ) : Set (Config N) :=
  {Z₀ | (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
      phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ C * etaScale β N) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
      0 < ∏ i, f t (Φ t Z₀ i) ∧ |logRatio Φ f fin t Z₀| ≤ C * (N : ℝ) ^ (alphaBeta β + ν)}

/-- The good Remark 8 event is monotone in the constant. -/
theorem r8Good_mono {fin : Phase → ℝ} {N : ℕ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    {Φ : ℝ → Config N → Config N} {R : Config N → ℝ} {T β ν C C' : ℝ} (hCC : C ≤ C')
    (hs : 0 ≤ (N : ℝ) ^ (alphaBeta β + ν)) :
    r8Good fin N f φ Φ R T β ν C ⊆ r8Good fin N f φ Φ R T β ν C' := by
  rintro Z₀ ⟨h1, h2, h3⟩
  refine ⟨fun i t ht => (h1 i t ht).trans (mul_le_mul_of_nonneg_right hCC (etaScale_nonneg' β N)),
    h2, fun t ht => ?_⟩
  obtain ⟨a, b, c⟩ := h3 t ht
  exact ⟨a, b, c.trans (mul_le_mul_of_nonneg_right hCC hs)⟩

/-- The key inclusion of Remark 8 step 4: outside Theorem 1's bad event and outside the two tails
of `log R` (`N^{-L} ≤ R ≤ N^L`), the Remark 8 good event holds at `CM ≥ C₁ + L/s`. -/
theorem r8_bad_subset {fin : Phase → ℝ} {N : ℕ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    {Φ : ℝ → Config N → Config N} {R : Config N → ℝ} {T β ν C₁ CM L : ℝ}
    (hN : 1 ≤ (N : ℝ)) (hL : 0 ≤ L) (hs : 0 < alphaBeta β + ν)
    (hCM : C₁ + L / (alphaBeta β + ν) ≤ CM) :
    (r8Good fin N f φ Φ R T β ν CM)ᶜ ⊆
      (t1Good fin N f φ Φ T β ν C₁)ᶜ ∪ {Z | (N : ℝ) ^ L < R Z} ∪ {Z | R Z < (N : ℝ) ^ (-L)} := by
  intro Z₀ hZ₀
  by_cases hU : (N : ℝ) ^ L < R Z₀
  · exact Or.inl (Or.inr hU)
  by_cases hW : R Z₀ < (N : ℝ) ^ (-L)
  · exact Or.inr hW
  by_cases hG1 : Z₀ ∈ t1Good fin N f φ Φ T β ν C₁
  · exfalso
    apply hZ₀
    obtain ⟨g1, g2⟩ := hG1
    rw [not_lt] at hU hW
    have hN0 : 0 < (N : ℝ) := by linarith
    have hpow : 0 ≤ (N : ℝ) ^ (alphaBeta β + ν) := Real.rpow_nonneg hN0.le _
    have hs' : 0 ≤ L / (alphaBeta β + ν) := div_nonneg hL hs.le
    have hC1 : C₁ ≤ CM := by linarith
    have hRpos : 0 < R Z₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hW
    have hlogR := abs_log_le_of_tail hN hW hU
    have hmain := log_mul_le_rpow hN hL hs
    refine ⟨fun i t ht => (g1 i t ht).trans (mul_le_mul_of_nonneg_right hC1
      (etaScale_nonneg' β N)), hRpos, fun t ht => ?_⟩
    obtain ⟨q1, q2, q3⟩ := g2 t ht
    refine ⟨q1, q2, ?_⟩
    have htri := abs_add_le (logRatio Φ f fin t Z₀) (Real.log (R Z₀))
    have hexp1 : (C₁ + L / (alphaBeta β + ν)) * (N : ℝ) ^ (alphaBeta β + ν) ≤
        CM * (N : ℝ) ^ (alphaBeta β + ν) := mul_le_mul_of_nonneg_right hCM hpow
    have hexp2 : (C₁ + L / (alphaBeta β + ν)) * (N : ℝ) ^ (alphaBeta β + ν) =
        C₁ * (N : ℝ) ^ (alphaBeta β + ν) + L / (alphaBeta β + ν) * (N : ℝ) ^ (alphaBeta β + ν) := by
      ring
    linarith
  · exact Or.inl (Or.inl hG1)


/-- The pair-encounter event of Theorem 3 (`VisitsStatement`) at constant `X`, written once. -/
noncomputable def r8Visits (fin : Phase → ℝ) (N : ℕ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → Config N → Config N) (T h₀ β ν X : ℝ) : Set (Config N) :=
  {Z₀ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ b - a ≤ h₀ ∧
    X * (N : ℝ) ^ (-deltaBeta β + ν) <
      |(pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ : ℝ) /
          ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) - collisionRate f (Set.Icc a b)|}

/-- The visits event is antitone in its constant. -/
theorem r8Visits_mono {fin : Phase → ℝ} {N : ℕ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → Config N → Config N} {T h₀ β ν X X' : ℝ} (hXX : X ≤ X')
    (hx : 0 ≤ (N : ℝ) ^ (-deltaBeta β + ν)) :
    r8Visits fin N f Φ T h₀ β ν X' ⊆ r8Visits fin N f Φ T h₀ β ν X := by
  rintro Z ⟨a, b, h1, h2, h3, h4, h5⟩
  exact ⟨a, b, h1, h2, h3, h4, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hXX hx) h5⟩

/-- The `log`-ratio of the set in `TV` is contained in the Remark 8 bad event (`t ∈ [0,T]`). -/
theorem tv_set_subset {fin : Phase → ℝ} {N : ℕ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    {Φ : ℝ → Config N → Config N} {R : Config N → ℝ} {T β ν C : ℝ} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    {Z₀ | ¬ (0 < jointDensity Φ fin t (Φ t Z₀) ∧ 0 < ∏ i, f t (Φ t Z₀ i) ∧
        Real.log (jointDensity Φ fin t (Φ t Z₀)) - Real.log (∏ i, f t (Φ t Z₀ i)) +
          Real.log (R Z₀) ≤ C * (N : ℝ) ^ (alphaBeta β + ν))} ⊆
      (r8Good fin N f φ Φ R T β ν C)ᶜ := by
  intro Z₀ hZ₀ hgood
  apply hZ₀
  obtain ⟨_, _, hg⟩ := hgood
  obtain ⟨p1, p2, p3⟩ := hg t ht
  refine ⟨p1, p2, ?_⟩
  have hle := (abs_le.1 p3).2
  unfold logRatio at hle
  linarith

/-- **Remark 8** (rev3 L777-787; B.1.14). Constants: `D* = max D 1`, `D' = (D* + c) r/(r-1)` for
Theorems 1 and 3 (`long_main_holds`, `visits_holds`), tails of `log R` at `N^L`, threshold `CM`
for the Remark 8 likelihood, conditioning for `eq:tv` (`densityLaw_tv_bound`). -/
theorem remark8_holds : Remark8Statement := by
  obtain ⟨C₂, hC₂⟩ := densityLaw_tv_bound
  intro G
  obtain ⟨h₀, hh₀, hV⟩ := visits_holds G
  refine ⟨h₀, hh₀, ?_⟩
  intro r c hr hc ω hω T hT β hβ c' hc' C₀ D ν hD hν W n fin hfin
  have hr1 : 0 < r - 1 := by linarith
  have hθ : 0 < 1 - 1 / r := by
    have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  obtain ⟨Dstar, hDstar⟩ : ∃ x : ℝ, x = max D 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ Dstar := by rw [hDstar]; exact le_max_right _ _
  have hDD : D ≤ Dstar := by rw [hDstar]; exact le_max_left _ _
  obtain ⟨Dp, hDp⟩ : ∃ x : ℝ, x = (Dstar + c) / (1 - 1 / r) := ⟨_, rfl⟩
  have hDp0 : 0 < Dp := by rw [hDp]; apply div_pos <;> linarith
  have hDpθ : Dp * (1 - 1 / r) = Dstar + c := by
    rw [hDp]; exact div_mul_cancel₀ _ hθ.ne'
  obtain ⟨L, hL⟩ : ∃ x : ℝ, x = (c * r + Dstar) / (r - 1) + Dstar := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]; have : 0 ≤ (c * r + Dstar) / (r - 1) := div_nonneg (by nlinarith) hr1.le
    linarith
  have hLr : c * r + Dstar ≤ L * (r - 1) := by
    rw [hL, add_mul, div_mul_cancel₀ _ hr1.ne']
    nlinarith
  have hLD : Dstar ≤ L := by
    rw [hL]; have : 0 ≤ (c * r + Dstar) / (r - 1) := div_nonneg (by nlinarith) hr1.le
    linarith
  have hs0 : 0 < alphaBeta β + ν := by linarith [alphaBeta_pos' hβ]
  -- Theorem 1 and Theorem 3 at the exponent `Dp`
  obtain ⟨C1, hC1⟩ := long_main_holds ω hω T hT β hβ c' hc' C₀ Dp ν hDp0 hν W n fin hfin
  obtain ⟨CV, hCV⟩ := hV ω hω T hT β hβ c' hc' C₀ Dp ν hDp0 hν W n fin hfin
  obtain ⟨C1', hC1'⟩ : ∃ x : ℝ, x = max C1 1 := ⟨_, rfl⟩
  obtain ⟨CV', hCV'⟩ : ∃ x : ℝ, x = max CV 1 := ⟨_, rfl⟩
  obtain ⟨CM, hCM⟩ : ∃ x : ℝ, x = C1' + L / (alphaBeta β + ν) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = C1' ^ (1 - 1 / r) + 2 := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ x : ℝ, x = max CM K := ⟨_, rfl⟩
  obtain ⟨Ctv, hCtv⟩ : ∃ x : ℝ, x = max C₂ 0 * (A0 + Real.sqrt (3 * A0)) := ⟨_, rfl⟩
  obtain ⟨KV, hKV⟩ : ∃ x : ℝ, x = CV' ^ (1 - 1 / r) := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ x : ℝ, x = max (max CM CV') (max KV (max Ctv K)) := ⟨_, rfl⟩
  have hC1'0 : 0 ≤ C1' := by rw [hC1']; exact le_trans zero_le_one (le_max_right _ _)
  have hCV'0 : 0 ≤ CV' := by rw [hCV']; exact le_trans zero_le_one (le_max_right _ _)
  have hC1'ge : C1 ≤ C1' := by rw [hC1']; exact le_max_left _ _
  have hCVge : CV ≤ CV' := by rw [hCV']; exact le_max_left _ _
  have hKnn : 0 ≤ K := by rw [hK]; have := Real.rpow_nonneg hC1'0 (1 - 1 / r); linarith
  have hCMnn : 0 ≤ CM := by
    rw [hCM]; have : 0 ≤ L / (alphaBeta β + ν) := div_nonneg hL0 hs0.le
    linarith
  have hCMge : C1 + L / (alphaBeta β + ν) ≤ CM := by rw [hCM]; linarith
  have hA0nn : 0 ≤ A0 := by
    rw [hA0]; exact le_trans hCMnn (le_max_left _ _)
  have hCMc : CM ≤ Cc := by rw [hCc]; exact le_max_of_le_left (le_max_left _ _)
  have hCV'c : CV' ≤ Cc := by rw [hCc]; exact le_max_of_le_left (le_max_right _ _)
  have hKVc : KV ≤ Cc := by rw [hCc]; exact le_max_of_le_right (le_max_left _ _)
  have hCtvc : Ctv ≤ Cc := by
    rw [hCc]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hKc : K ≤ Cc := by rw [hCc]; exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hCMA : CM ≤ A0 := by rw [hA0]; exact le_max_left _ _
  have hKA : K ≤ A0 := by rw [hA0]; exact le_max_right _ _
  refine ⟨Cc, ?_⟩
  intro f hf hf0 hdisp φ hφ N hN Kε hK' Φ hΦ R hR
  have hNnat : 2 ≤ N := hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  haveI := initialLaw_isProb_of_isLongDatum hfin N
  have hmeasR : Measurable R := hR.1
  have hfinm : Measurable fin := hfin.continuous_fin.measurable
  have hbad1' : initialLaw fin N (t1Good fin N f φ Φ T β ν C1)ᶜ ≤
      ENNReal.ofReal (C1 * (N : ℝ) ^ (-Dp)) :=
    (hC1 f hf hf0 hdisp φ hφ N hNnat Kε hK' Φ hΦ).2.1
  -- Theorem 1 part: Hoelder transfer of the bad event
  have hP1 : densityLaw fin N R (t1Good fin N f φ Φ T β ν C1)ᶜ ≤
      ENNReal.ofReal (C1' ^ (1 - 1 / r) * (N : ℝ) ^ (-Dstar)) := by
    have hx : initialLaw fin N (t1Good fin N f φ Φ T β ν C1)ᶜ ≤
        ENNReal.ofReal (C1' * (N : ℝ) ^ (-Dp)) :=
      hbad1'.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hC1'ge (Real.rpow_nonneg hN0.le _)))
    have h := densityLaw_le_of_initial_le hR hr
      (mul_nonneg hC1'0 (Real.rpow_nonneg hN0.le _)) hx
    rwa [holder_exponent_identity hN0 hC1'0 hDpθ] at h
  -- upper tail of `R`
  have hU : densityLaw fin N R {Z | (N : ℝ) ^ L < R Z} ≤ ENNReal.ofReal ((N : ℝ) ^ (-Dstar)) := by
    refine (densityLaw_le_of_initial_le hR hr (by positivity)
      (initial_upper_tail hR hr (Real.rpow_pos_of_pos hN0 L))).trans ?_
    exact ENNReal.ofReal_le_ofReal (upper_tail_exponent hN1 hr hLr)
  -- lower tail of `R`
  have hW : densityLaw fin N R {Z | R Z < (N : ℝ) ^ (-L)} ≤ ENNReal.ofReal ((N : ℝ) ^ (-Dstar)) :=
    (densityLaw_lower_tail fin R hmeasR ((N : ℝ) ^ (-L))).trans
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)))
  have hpowD : ∀ X : ℝ, X ≤ Dstar → (N : ℝ) ^ (-Dstar) ≤ (N : ℝ) ^ (-X) := fun X hX =>
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsN : 0 ≤ (N : ℝ) ^ (alphaBeta β + ν) := Real.rpow_nonneg hN0.le _
  -- bad event at the threshold `CM`
  have hBadCM : densityLaw fin N R (r8Good fin N f φ Φ R T β ν CM)ᶜ ≤
      ENNReal.ofReal (K * (N : ℝ) ^ (-Dstar)) := by
    have hsub2 : (r8Good fin N f φ Φ R T β ν CM)ᶜ ⊆
        (t1Good fin N f φ Φ T β ν C1)ᶜ ∪ {Z | (N : ℝ) ^ L < R Z} ∪
          {Z | R Z < (N : ℝ) ^ (-L)} :=
      r8_bad_subset hN1 hL0 hs0 hCMge
    have hp1 : 0 ≤ C1' ^ (1 - 1 / r) * (N : ℝ) ^ (-Dstar) :=
      mul_nonneg (Real.rpow_nonneg hC1'0 _) (Real.rpow_nonneg hN0.le _)
    have hp2 : 0 ≤ (N : ℝ) ^ (-Dstar) := Real.rpow_nonneg hN0.le _
    calc densityLaw fin N R (r8Good fin N f φ Φ R T β ν CM)ᶜ
        ≤ densityLaw fin N R ((t1Good fin N f φ Φ T β ν C1)ᶜ ∪ {Z | (N : ℝ) ^ L < R Z} ∪
            {Z | R Z < (N : ℝ) ^ (-L)}) := measure_mono hsub2
      _ ≤ densityLaw fin N R ((t1Good fin N f φ Φ T β ν C1)ᶜ ∪ {Z | (N : ℝ) ^ L < R Z}) +
            densityLaw fin N R {Z | R Z < (N : ℝ) ^ (-L)} := measure_union_le _ _
      _ ≤ (densityLaw fin N R (t1Good fin N f φ Φ T β ν C1)ᶜ +
            densityLaw fin N R {Z | (N : ℝ) ^ L < R Z}) +
            densityLaw fin N R {Z | R Z < (N : ℝ) ^ (-L)} :=
          add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal (C1' ^ (1 - 1 / r) * (N : ℝ) ^ (-Dstar)) +
            ENNReal.ofReal ((N : ℝ) ^ (-Dstar)) + ENNReal.ofReal ((N : ℝ) ^ (-Dstar)) :=
          add_le_add (add_le_add hP1 hU) hW
      _ = ENNReal.ofReal (K * (N : ℝ) ^ (-Dstar)) := by
          rw [← ENNReal.ofReal_add hp1 hp2, ← ENNReal.ofReal_add (add_nonneg hp1 hp2) hp2]
          congr 1
          rw [hK]; ring
  refine ⟨?_, ?_, ?_⟩
  · -- eq:max and eq:likelihood
    show densityLaw fin N R (r8Good fin N f φ Φ R T β ν Cc)ᶜ ≤ ENNReal.ofReal (Cc * (N : ℝ) ^ (-D))
    have hpowD' : (N : ℝ) ^ (-Dstar) ≤ (N : ℝ) ^ (-D) := hpowD D hDD
    calc densityLaw fin N R (r8Good fin N f φ Φ R T β ν Cc)ᶜ
        ≤ densityLaw fin N R (r8Good fin N f φ Φ R T β ν CM)ᶜ :=
          measure_mono (Set.compl_subset_compl.2 (r8Good_mono hCMc hsN))
      _ ≤ ENNReal.ofReal (K * (N : ℝ) ^ (-Dstar)) := hBadCM
      _ ≤ ENNReal.ofReal (Cc * (N : ℝ) ^ (-D)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul hKc hpowD' (Real.rpow_nonneg hN0.le _)
            (le_trans hKnn hKc))
  · -- eq:tv
    intro k hk hk1 t ht
    have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
    have hmass := vp_mass_eq_one_of_isLongDatum hω' hfin hf hf0 t
    haveI : IsProbabilityMeasure (vlasovMeasure f t) :=
      isProbabilityMeasure_vlasovMeasure_of_nonneg (hf.nonneg t) (hf.integrable t) hmass
    have hfm : Measurable (f t) :=
      (hf.contDiff.continuous.comp (Continuous.prodMk_right t)).measurable
    have hεpos : 0 < cutoffScale β N := by
      unfold cutoffScale; exact Real.rpow_pos_of_pos hN0 _
    obtain ⟨M, hMdef⟩ : ∃ x : ℝ, x = CM * (N : ℝ) ^ (alphaBeta β + ν) := ⟨_, rfl⟩
    obtain ⟨δ, hδdef⟩ : ∃ x : ℝ, x = K * (N : ℝ) ^ (-1 : ℝ) := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by rw [hMdef]; exact mul_nonneg hCMnn hsN
    have hδ0 : 0 ≤ δ := by rw [hδdef]; exact mul_nonneg hKnn (Real.rpow_nonneg hN0.le _)
    have hbadT : densityLaw fin N R {Z₀ | ¬ (0 < jointDensity Φ fin t (Φ t Z₀) ∧
        0 < ∏ i, f t (Φ t Z₀ i) ∧
        Real.log (jointDensity Φ fin t (Φ t Z₀)) - Real.log (∏ i, f t (Φ t Z₀ i)) +
          Real.log (R Z₀) ≤ M)} ≤ ENNReal.ofReal δ := by
      have hsubT := tv_set_subset (fin := fin) (f := f) (φ := φ) (Φ := Φ) (R := R) (T := T)
        (β := β) (ν := ν) (C := CM) ht
      rw [← hMdef] at hsubT
      refine le_trans (measure_mono hsubT) (le_trans hBadCM ?_)
      rw [hδdef]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hKnn)
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have htv := hC₂ hεpos hK' hΦ hfinm hfin.nonneg hR f t hfm (hf.nonneg t) M δ hM0 hδ0 hbadT
      k hk hk1
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have harith := long_main_tv_arith hNnat hβ hν hA0nn hk1R
    have hX : δ + Real.sqrt (k * (M + 2 * δ) / N) ≤
        (A0 + Real.sqrt (3 * A0)) * Real.sqrt k * (N : ℝ) ^ (-bBeta β + ν) := by
      refine le_trans ?_ harith
      have h1 : δ ≤ A0 * (N : ℝ) ^ (-1 : ℝ) := by
        rw [hδdef]; exact mul_le_mul_of_nonneg_right hKA (Real.rpow_nonneg hN0.le _)
      have h2 : M + 2 * δ ≤ A0 * (N : ℝ) ^ (alphaBeta β + ν) + 2 * (A0 * (N : ℝ) ^ (-1 : ℝ)) := by
        rw [hMdef]
        have := mul_le_mul_of_nonneg_right hCMA hsN
        linarith
      have h4 : k * (M + 2 * δ) ≤
          k * (A0 * (N : ℝ) ^ (alphaBeta β + ν) + 2 * (A0 * (N : ℝ) ^ (-1 : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
      have h5 : Real.sqrt (k * (M + 2 * δ) / N) ≤
          Real.sqrt (k * (A0 * (N : ℝ) ^ (alphaBeta β + ν) + 2 * (A0 * (N : ℝ) ^ (-1 : ℝ))) / N) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h4 hN0.le)
      linarith
    have hXnn : 0 ≤ δ + Real.sqrt (k * (M + 2 * δ) / N) := add_nonneg hδ0 (Real.sqrt_nonneg _)
    calc tvDist (((densityLaw fin N R).map (Φ t)).map (fun Z (i : Fin k) => Z (Fin.castLE hk i)))
          (productLaw f t k)
        ≤ C₂ * (δ + Real.sqrt (k * (M + 2 * δ) / N)) := htv
      _ ≤ max C₂ 0 * (δ + Real.sqrt (k * (M + 2 * δ) / N)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hXnn
      _ ≤ max C₂ 0 * ((A0 + Real.sqrt (3 * A0)) * Real.sqrt k * (N : ℝ) ^ (-bBeta β + ν)) :=
          mul_le_mul_of_nonneg_left hX (le_max_right _ _)
      _ = Ctv * Real.sqrt k * (N : ℝ) ^ (-bBeta β + ν) := by rw [hCtv]; ring
      _ ≤ Cc * Real.sqrt k * (N : ℝ) ^ (-bBeta β + ν) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtvc (Real.sqrt_nonneg _))
            (Real.rpow_nonneg hN0.le _)
  · -- eq:visits
    intro hG
    have hvis := hCV f hf hf0 hdisp hG N hNnat Kε hK' Φ hΦ
    have hvis' : initialLaw fin N (r8Visits fin N f Φ T h₀ β ν CV') ≤
        ENNReal.ofReal (CV' * (N : ℝ) ^ (-Dp)) :=
      (measure_mono (r8Visits_mono hCVge (Real.rpow_nonneg hN0.le _))).trans
        (hvis.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hCVge (Real.rpow_nonneg hN0.le _))))
    have hVbound : densityLaw fin N R (r8Visits fin N f Φ T h₀ β ν CV') ≤
        ENNReal.ofReal (CV' ^ (1 - 1 / r) * (N : ℝ) ^ (-Dstar)) := by
      have h := densityLaw_le_of_initial_le hR hr
        (mul_nonneg hCV'0 (Real.rpow_nonneg hN0.le _)) hvis'
      rwa [holder_exponent_identity hN0 hCV'0 hDpθ] at h
    show densityLaw fin N R (r8Visits fin N f Φ T h₀ β ν Cc) ≤ ENNReal.ofReal (Cc * (N : ℝ) ^ (-D))
    have hKVθ : CV' ^ (1 - 1 / r) ≤ Cc := by rw [← hKV]; exact hKVc
    calc densityLaw fin N R (r8Visits fin N f Φ T h₀ β ν Cc)
        ≤ densityLaw fin N R (r8Visits fin N f Φ T h₀ β ν CV') :=
          measure_mono (r8Visits_mono hCV'c (Real.rpow_nonneg hN0.le _))
      _ ≤ ENNReal.ofReal (CV' ^ (1 - 1 / r) * (N : ℝ) ^ (-Dstar)) := hVbound
      _ ≤ ENNReal.ofReal (Cc * (N : ℝ) ^ (-D)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul hKVθ (hpowD D hDD) (Real.rpow_nonneg hN0.le _)
            (le_trans (Real.rpow_nonneg hCV'0 _) hKVθ))

end CoulombCutoff
