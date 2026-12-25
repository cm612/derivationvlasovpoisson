module

public import ChaosF.Final.Proofs.FluxTra
public import ChaosF.Final.Proofs.FluxHes
public import ChaosF.Final.Proofs.FinDens
public import ChaosF.Final.Proofs.FluxDefs

/-! # Part F, flux correction (F5, step C): the local bound from the translation inequality.

With the second-difference bound `flx_HessStmt` (step A, a hypothesis here), the product density `F_0 = prod f_0(z_i)` satisfies
`F_0(W) <= exp(C N |y|^2 / 2) (F_0(W+y) + F_0(W-y)) / 2` (AM-GM on the log-sum). Transported by the flow (step B) this gives
the inequality for the density of `F_N(t)` at all configurations, and averaging over `|y| <= N^(-1/2)` gives `flx_F5Stmt`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Metric
open scoped ENNReal

/-- AM-GM on products: `prod f_0(W_i) <= exp(C N |y|^2/2) (prod f_0(W_i+y) + prod f_0(W_i-y))/2`. -/
theorem flx_prod_ineq {N : ℕ} (f : ℝ → Phase → ℝ) (C : ℝ) (hpos : ∀ z, 0 < f 0 z)
    (hH : ∀ (z : Phase) (y : Pos),
      |Real.log (f 0 (z.1 + y, z.2)) + Real.log (f 0 (z.1 - y, z.2)) - 2 * Real.log (f 0 z)| ≤ C * ‖y‖ ^ 2)
    (W : Config N) (y : Pos) :
    ∏ i, f 0 (W i) ≤
      Real.exp (C * N * ‖y‖ ^ 2 / 2) *
        ((∏ i, f 0 ((W i).1 + y, (W i).2)) + ∏ i, f 0 ((W i).1 - y, (W i).2)) / 2 := by
  set k : ℝ := C * N * ‖y‖ ^ 2 / 2 with hk
  have hP : 0 < ∏ i, f 0 (W i) := Finset.prod_pos fun i _ => hpos _
  have ha : 0 < ∏ i, f 0 ((W i).1 + y, (W i).2) := Finset.prod_pos fun i _ => hpos _
  have hb : 0 < ∏ i, f 0 ((W i).1 - y, (W i).2) := Finset.prod_pos fun i _ => hpos _
  set P := ∏ i, f 0 (W i) with hPdef
  set a := ∏ i, f 0 ((W i).1 + y, (W i).2) with hadef
  set b := ∏ i, f 0 ((W i).1 - y, (W i).2) with hbdef
  have hlog : 2 * Real.log P - 2 * k ≤ Real.log a + Real.log b := by
    have hl : ∀ g : Fin N → ℝ, (∀ i, 0 < g i) → Real.log (∏ i, g i) = ∑ i, Real.log (g i) := by
      intro g hg
      rw [Real.log_prod]
      intro i _
      exact (hg i).ne'
    rw [hadef, hbdef, hPdef, hl _ (fun i => hpos _), hl _ (fun i => hpos _), hl _ (fun i => hpos _)]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        -(C * ‖y‖ ^ 2) ≤ Real.log (f 0 ((W i).1 + y, (W i).2)) + Real.log (f 0 ((W i).1 - y, (W i).2))
          - 2 * Real.log (f 0 (W i)) := fun i _ => (abs_le.mp (hH (W i) y)).1
    have h2 := Finset.sum_le_sum h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum] at h2 ⊢
    rw [hk]
    nlinarith [h2]
  set m := P * Real.exp (-k) with hm
  have hm0 : 0 ≤ m := by positivity
  have hs0 : 0 ≤ (a + b) / 2 := by positivity
  have hmsq : m ^ 2 ≤ ((a + b) / 2) ^ 2 := by
    have e1 : m ^ 2 = Real.exp (2 * Real.log P - 2 * k) := by
      rw [show 2 * Real.log P - 2 * k = Real.log P + Real.log P + (-k) + (-k) by ring]
      simp only [Real.exp_add, Real.exp_log hP, hm]
      ring
    have e2 : Real.exp (Real.log a + Real.log b) = a * b := by
      rw [Real.exp_add, Real.exp_log ha, Real.exp_log hb]
    have e3 : Real.exp (2 * Real.log P - 2 * k) ≤ Real.exp (Real.log a + Real.log b) :=
      Real.exp_le_exp.mpr hlog
    nlinarith [sq_nonneg (a - b), e1, e2, e3]
  have hms : m ≤ (a + b) / 2 := by nlinarith [hmsq, hm0, hs0]
  have hPm : P = m * Real.exp k := by
    rw [hm, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hPm]
  have hek : 0 ≤ Real.exp k := (Real.exp_pos k).le
  nlinarith [hms, hek]

/-- The cylinder `{Z : (Z_0)_x in A}` of the first position. -/
def flx_cyl {N : ℕ} (hN : 0 < N) (A : Set Pos) : Set (Config N) := {Z | (Z ⟨0, hN⟩).1 ∈ A}

/-- `{x : x + y in A}`. -/
def flx_sh (y : Pos) (A : Set Pos) : Set Pos := {x | x + y ∈ A}

theorem flx_cyl_meas {N : ℕ} (hN : 0 < N) {A : Set Pos} (hA : MeasurableSet A) :
    MeasurableSet (flx_cyl hN A) :=
  hA.preimage (measurable_fst.comp (measurable_pi_apply _))

theorem flx_sh_meas (y : Pos) {A : Set Pos} (hA : MeasurableSet A) : MeasurableSet (flx_sh y A) :=
  hA.preimage (measurable_id.add_const y)

/-- Translation of all positions by `y` preserves the Lebesgue measure on configurations. -/
theorem flx_mp {N : ℕ} (y : Pos) : MeasurePreserving (flx_transl (N := N) y) volume volume := by
  have h1 : MeasurePreserving (fun p : Phase => (p.1 + y, p.2)) volume volume :=
    (measurePreserving_add_right (volume : Measure Pos) y).prod
      (MeasurePreserving.id (volume : Measure Pos))
  exact measurePreserving_pi (fun _ => volume) (fun _ => volume) (fun _ => h1)

/-- Change of variables: translating the configuration by `y` moves the cylinder `A` to `A - y`. -/
theorem flx_lint_transl {N : ℕ} (hN : 0 < N) (y : Pos) {A : Set Pos} (hA : MeasurableSet A)
    {g : Config N → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ Z in flx_cyl hN A, g (flx_transl y Z) = ∫⁻ Z in flx_cyl hN (flx_sh (-y) A), g Z := by
  rw [← lintegral_indicator (flx_cyl_meas hN hA),
    ← lintegral_indicator (flx_cyl_meas hN (flx_sh_meas _ hA))]
  have key : ∀ Z : Config N, (flx_cyl hN A).indicator (fun Z => g (flx_transl y Z)) Z =
      (flx_cyl hN (flx_sh (-y) A)).indicator g (flx_transl y Z) := by
    intro Z
    by_cases h : (Z ⟨0, hN⟩).1 ∈ A
    · have h' : ((flx_transl y Z ⟨0, hN⟩).1 + -y) ∈ A := by
        simpa [flx_transl] using h
      rw [Set.indicator_of_mem (show Z ∈ flx_cyl hN A from h),
        Set.indicator_of_mem (show flx_transl y Z ∈ flx_cyl hN (flx_sh (-y) A) from h')]
    · have h' : ¬ ((flx_transl y Z ⟨0, hN⟩).1 + -y) ∈ A := by
        simpa [flx_transl] using h
      rw [Set.indicator_of_notMem (show Z ∉ flx_cyl hN A from h),
        Set.indicator_of_notMem (show flx_transl y Z ∉ flx_cyl hN (flx_sh (-y) A) from h')]
  rw [lintegral_congr key]
  exact (flx_mp y).lintegral_comp (hg.indicator (flx_cyl_meas hN (flx_sh_meas _ hA)))

/-- Good configurations are carried to good configurations by translation. -/
theorem flx_good_transl' (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (y : Pos)
    {Z : Config N} (hZ : Z ∈ goodInitial ζ β) : flx_transl y Z ∈ goodInitial ζ β := by
  have hr : 0 < coreRadius β N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  exact flx_good_transl (K := coreForce ζ (coreRadius β N)) y hZ

/-- The density on the good set. -/
theorem flx_pd_good {ζ : ℝ → ℝ} {β : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} {N : ℕ} {Z : Config N}
    (hZ : Z ∈ goodInitial ζ β) :
    particleDensity ζ β f t Z = ∏ i, f 0 (particleFlow ζ β (-t) Z i) := by
  simp only [particleDensity, if_pos hZ]

/-- The Hessian bound transported to the density: a.e. `Z`, `2 pd(Z) <= e^k (pd(Z+y) + pd(Z-y))` (in `ENNReal`). -/
theorem flx_dens_ae (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ C : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f)
    (hH : ∀ (z : Phase) (y : Pos),
      |Real.log (f 0 (z.1 + y, z.2)) + Real.log (f 0 (z.1 - y, z.2)) - 2 * Real.log (f 0 z)| ≤ C * ‖y‖ ^ 2)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (y : Pos) :
    ∀ᵐ Z ∂(volume : Measure (Config N)),
      2 * ENNReal.ofReal (particleDensity ζ β f t Z) ≤
        ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) *
          (ENNReal.ofReal (particleDensity ζ β f t (flx_transl y Z)) +
            ENNReal.ofReal (particleDensity ζ β f t (flx_transl (-y) Z))) := by
  have hr : 0 < coreRadius β N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hnull : volume (General.goodInitial (N := N) (coreForce ζ (coreRadius β N)))ᶜ = 0 :=
    (ChaosF.BarrierProofs.bf_flow_general _ (tag_flowKernel ζ hζ hr) N hN).2.1
  have h0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  have hpos : ∀ z, 0 < f 0 z := fun z => hf.positive 0 h0 z
  filter_upwards [ae_iff.mpr hnull] with Z hZ
  have hZ' : Z ∈ goodInitial ζ β := hZ
  have hy1 : flx_transl y Z ∈ goodInitial ζ β := flx_good_transl' ζ hζ β hN y hZ'
  have hy2 : flx_transl (-y) Z ∈ goodInitial ζ β := flx_good_transl' ζ hζ β hN (-y) hZ'
  set W := particleFlow ζ β (-t) Z with hW
  have hp1 : particleDensity ζ β f t (flx_transl y Z) =
      ∏ i, f 0 ((W i).1 + y, (W i).2) := by
    rw [flx_pd_good hy1, flx_particleFlow_transl ζ hζ β hN y (-t) Z]
    rfl
  have hp2 : particleDensity ζ β f t (flx_transl (-y) Z) =
      ∏ i, f 0 ((W i).1 - y, (W i).2) := by
    rw [flx_pd_good hy2, flx_particleFlow_transl ζ hζ β hN (-y) (-t) Z]
    simp only [flx_transl, sub_eq_add_neg]
    rfl
  have hp0 : particleDensity ζ β f t Z = ∏ i, f 0 (W i) := flx_pd_good hZ'
  have hreal := flx_prod_ineq f C hpos hH W y
  rw [hp0, hp1, hp2]
  set E := Real.exp (C * N * ‖y‖ ^ 2 / 2)
  set a := ∏ i, f 0 ((W i).1 + y, (W i).2)
  set b := ∏ i, f 0 ((W i).1 - y, (W i).2)
  have ha : 0 ≤ a := Finset.prod_nonneg fun i _ => (hpos _).le
  have hb : 0 ≤ b := Finset.prod_nonneg fun i _ => (hpos _).le
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hP : 0 ≤ ∏ i, f 0 (W i) := Finset.prod_nonneg fun i _ => (hpos _).le
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_mul hE]
  apply ENNReal.ofReal_le_ofReal
  linarith [hreal]

section Avg

/-- The law of the first position `Z_1(t)` on `Pos` (the measure whose density is `flx_rhoN`). -/
noncomputable def flx_M (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 0 < N) : Measure Pos :=
  ((particleLaw (N := N) ζ β f t).map (fun Z : Config N => Z ⟨0, hN⟩)).map Prod.fst

theorem flx_M_apply (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 0 < N)
    {A : Set Pos} (hA : MeasurableSet A) :
    flx_M ζ β f t hN A = particleLaw (N := N) ζ β f t (flx_cyl hN A) := by
  unfold flx_M
  rw [Measure.map_apply measurable_fst hA,
    Measure.map_apply (measurable_pi_apply (⟨0, hN⟩ : Fin N)) (hA.preimage measurable_fst)]
  rfl

theorem flx_mu_eq (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    particleLaw (N := N) ζ β f t = volume.withDensity (fun Z => ENNReal.ofReal (particleDensity ζ β f t Z)) := by
  have hr : 0 < coreRadius β N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have h0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  exact (fin_density (tag_flowKernel ζ hζ hr) (fin_dens_chaos hf h0) hN).2.2.1 t

theorem flx_pd_meas (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Measurable (fun Z : Config N => particleDensity ζ β f t Z) := by
  have hr : 0 < coreRadius β N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have h0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  exact (fin_density (tag_flowKernel ζ hζ hr) (fin_dens_chaos hf h0) hN).1.comp
    (measurable_const.prodMk measurable_id)

/-- The two-sided inequality for the cylinder measures (Tonelli-free part of step C). -/
theorem flx_cyl_ineq (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ C : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f)
    (hH : ∀ (z : Phase) (y : Pos),
      |Real.log (f 0 (z.1 + y, z.2)) + Real.log (f 0 (z.1 - y, z.2)) - 2 * Real.log (f 0 z)| ≤ C * ‖y‖ ^ 2)
    {N : ℕ} (hN : 0 < N) (t : ℝ) {A : Set Pos} (hA : MeasurableSet A) (y : Pos) :
    2 * particleLaw (N := N) ζ β f t (flx_cyl hN A) ≤
      ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) *
        (particleLaw (N := N) ζ β f t (flx_cyl hN (flx_sh (-y) A)) +
          particleLaw (N := N) ζ β f t (flx_cyl hN (flx_sh y A))) := by
  have hN1 : 1 ≤ N := hN
  rw [flx_mu_eq ζ hζ β hf hN1 t]
  set D : Config N → ℝ≥0∞ := fun Z => ENNReal.ofReal (particleDensity ζ β f t Z) with hD
  have hDm : Measurable D := ENNReal.measurable_ofReal.comp (flx_pd_meas ζ hζ β hf hN1 t)
  rw [withDensity_apply _ (flx_cyl_meas hN hA), withDensity_apply _ (flx_cyl_meas hN (flx_sh_meas _ hA)),
    withDensity_apply _ (flx_cyl_meas hN (flx_sh_meas _ hA))]
  have h1 : ∫⁻ Z in flx_cyl hN A, D (flx_transl y Z) = ∫⁻ Z in flx_cyl hN (flx_sh (-y) A), D Z :=
    flx_lint_transl hN y hA hDm
  have h2 : ∫⁻ Z in flx_cyl hN A, D (flx_transl (-y) Z) = ∫⁻ Z in flx_cyl hN (flx_sh y A), D Z := by
    have := flx_lint_transl hN (-y) hA hDm
    rw [neg_neg] at this
    exact this
  have hpt := flx_dens_ae ζ hζ β hf hH hN1 t y
  calc 2 * ∫⁻ Z in flx_cyl hN A, D Z
      = ∫⁻ Z in flx_cyl hN A, 2 * D Z := by
        rw [lintegral_const_mul _ hDm]
    _ ≤ ∫⁻ Z in flx_cyl hN A, ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) *
          (D (flx_transl y Z) + D (flx_transl (-y) Z)) :=
        lintegral_mono_ae (ae_restrict_of_ae hpt)
    _ = ∫⁻ Z in flx_cyl hN A, (ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) * D (flx_transl y Z) +
          ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) * D (flx_transl (-y) Z)) := by
        congr 1
        funext Z
        ring
    _ = (∫⁻ Z in flx_cyl hN A, ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) * D (flx_transl y Z)) +
          (∫⁻ Z in flx_cyl hN A, ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) * D (flx_transl (-y) Z)) :=
        lintegral_add_left ((hDm.comp (flx_mp y).measurable).const_mul _) _
    _ = (ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) * (∫⁻ Z in flx_cyl hN A, D (flx_transl y Z))) +
          (ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) * (∫⁻ Z in flx_cyl hN A, D (flx_transl (-y) Z))) := by
        rw [lintegral_const_mul' _ (fun Z => D (flx_transl y Z)) ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ (fun Z => D (flx_transl (-y) Z)) ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) *
          ((∫⁻ Z in flx_cyl hN A, D (flx_transl y Z)) + (∫⁻ Z in flx_cyl hN A, D (flx_transl (-y) Z))) :=
        (mul_add _ _ _).symm
    _ = _ := by rw [h1, h2]

end Avg

section Avg2

theorem flx_M_sh_eq (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 0 < N)
    {A : Set Pos} (hA : MeasurableSet A) (y : Pos) :
    flx_M ζ β f t hN (flx_sh y A) = ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) (x + y) ∂(flx_M ζ β f t hN) := by
  rw [← lintegral_indicator_one (flx_sh_meas y hA)]
  rfl

theorem flx_M_sh_meas (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 0 < N)
    [IsFiniteMeasure (flx_M ζ β f t hN)] {A : Set Pos} (hA : MeasurableSet A) :
    Measurable (fun y : Pos => flx_M ζ β f t hN (flx_sh y A)) := by
  have h : (fun y : Pos => flx_M ζ β f t hN (flx_sh y A)) =
      fun y => ∫⁻ x, (fun p : Pos × Pos => A.indicator (fun _ => (1 : ℝ≥0∞)) (p.2 + p.1)) (y, x)
        ∂(flx_M ζ β f t hN) := by
    funext y
    exact flx_M_sh_eq ζ β f t hN hA y
  rw [h]
  exact Measurable.lintegral_prod_right'
    (f := fun p : Pos × Pos => A.indicator (fun _ => (1 : ℝ≥0∞)) (p.2 + p.1))
    ((measurable_const.indicator hA).comp (measurable_snd.add measurable_fst))

/-- Tonelli: integrating the shifted first-marginal masses over the ball gives the ball-average of the marginal. -/
theorem flx_int_ball (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 0 < N)
    [IsFiniteMeasure (flx_M ζ β f t hN)] {A : Set Pos} (hA : MeasurableSet A) (r : ℝ) :
    ∫⁻ y in closedBall (0 : Pos) r, flx_M ζ β f t hN (flx_sh y A) =
      ∫⁻ a in A, flx_M ζ β f t hN (closedBall a r) := by
  set M := flx_M ζ β f t hN with hMdef
  haveI : IsFiniteMeasure M := inferInstance
  have hB : MeasurableSet (closedBall (0 : Pos) r) := measurableSet_closedBall
  set K : Pos → Pos → ℝ≥0∞ := fun x y =>
    (closedBall (0 : Pos) r).indicator (fun y => A.indicator (fun _ => (1 : ℝ≥0∞)) (x + y)) y with hK
  have hKm : Measurable (fun p : Pos × Pos => K p.1 p.2) := by
    have hG : Measurable (fun q : Pos × Pos => A.indicator (fun _ => (1 : ℝ≥0∞)) (q.1 + q.2)) :=
      (measurable_const.indicator hA).comp (measurable_fst.add measurable_snd)
    have h : (fun p : Pos × Pos => K p.1 p.2) = fun p =>
        ({q : Pos × Pos | q.2 ∈ closedBall (0 : Pos) r}).indicator
          (fun q => A.indicator (fun _ => (1 : ℝ≥0∞)) (q.1 + q.2)) p := by
      funext p
      simp only [hK]
      by_cases hp : p.2 ∈ closedBall (0 : Pos) r
      · rw [Set.indicator_of_mem hp,
          Set.indicator_of_mem (show p ∈ {q : Pos × Pos | q.2 ∈ closedBall (0 : Pos) r} from hp)]
      · rw [Set.indicator_of_notMem hp,
          Set.indicator_of_notMem (show p ∉ {q : Pos × Pos | q.2 ∈ closedBall (0 : Pos) r} from hp)]
    rw [h]
    exact hG.indicator (hB.preimage measurable_snd)
  have step1 : ∀ y, (closedBall (0 : Pos) r).indicator (fun y => M (flx_sh y A)) y = ∫⁻ x, K x y ∂M := by
    intro y
    by_cases hy : y ∈ closedBall (0 : Pos) r
    · simp only [hK, Set.indicator_of_mem hy]
      exact flx_M_sh_eq ζ β f t hN hA y
    · simp [hK, Set.indicator_of_notMem hy]
  have hL : ∫⁻ y in closedBall (0 : Pos) r, M (flx_sh y A) = ∫⁻ y, ∫⁻ x, K x y ∂M := by
    rw [← lintegral_indicator hB]
    exact lintegral_congr step1
  rw [hL, ← lintegral_lintegral_swap hKm.aemeasurable]
  have inner : ∀ x : Pos, ∫⁻ y, K x y =
      ∫⁻ a, A.indicator (fun _ => (1 : ℝ≥0∞)) a * (closedBall (0 : Pos) r).indicator (fun _ => (1 : ℝ≥0∞)) (a - x) := by
    intro x
    have hpt : ∀ y, K x y = (fun a => A.indicator (fun _ => (1 : ℝ≥0∞)) a *
        (closedBall (0 : Pos) r).indicator (fun _ => (1 : ℝ≥0∞)) (a - x)) (x + y) := by
      intro y
      have e : x + y - x = y := add_sub_cancel_left x y
      by_cases hy : y ∈ closedBall (0 : Pos) r
      · simp [hK, Set.indicator_of_mem hy, e]
      · simp [hK, Set.indicator_of_notMem hy, e, hy]
    rw [lintegral_congr hpt]
    exact lintegral_add_left_eq_self (fun a => A.indicator (fun _ => (1 : ℝ≥0∞)) a *
      (closedBall (0 : Pos) r).indicator (fun _ => (1 : ℝ≥0∞)) (a - x)) x
  rw [lintegral_congr inner]
  have hF : Measurable (fun p : Pos × Pos => A.indicator (fun _ => (1 : ℝ≥0∞)) p.2 *
      (closedBall (0 : Pos) r).indicator (fun _ => (1 : ℝ≥0∞)) (p.2 - p.1)) := by
    refine Measurable.mul ((measurable_const.indicator hA).comp measurable_snd) ?_
    exact (measurable_const.indicator hB).comp (measurable_snd.sub measurable_fst)
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have inner2 : ∀ a : Pos, ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) a *
      (closedBall (0 : Pos) r).indicator (fun _ => (1 : ℝ≥0∞)) (a - x) ∂M = A.indicator (fun a => M (closedBall a r)) a := by
    intro a
    have hpt : ∀ x, (closedBall (0 : Pos) r).indicator (fun _ => (1 : ℝ≥0∞)) (a - x) =
        (closedBall a r).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      intro x
      have hmem : (a - x) ∈ closedBall (0 : Pos) r ↔ x ∈ closedBall a r := by
        rw [mem_closedBall_zero_iff, mem_closedBall, dist_eq_norm, norm_sub_rev]
      by_cases h : x ∈ closedBall a r
      · simp [Set.indicator_of_mem h, hmem.mpr h]
      · have h' : (a - x) ∉ closedBall (0 : Pos) r := fun hh => h (hmem.mp hh)
        simp [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ (by by_cases h : a ∈ A <;> simp [h]),
      lintegral_indicator_const measurableSet_closedBall, one_mul]
    by_cases h : a ∈ A <;> simp [h]
  rw [lintegral_congr inner2, ← lintegral_indicator hA]

end Avg2

section Final

/-- Cancellation of a finite nonzero factor in `ℝ≥0∞`. -/
theorem flx_cancel {a b c : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤) (h : a * b ≤ a * c) : b ≤ c := by
  have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ≥0∞) ≤ a⁻¹ from zero_le)
  rwa [← mul_assoc, ENNReal.inv_mul_cancel ha0 ha, one_mul, ← mul_assoc, ENNReal.inv_mul_cancel ha0 ha,
    one_mul] at h'

theorem flx_symm_int (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 0 < N)
    [IsFiniteMeasure (flx_M ζ β f t hN)] {A : Set Pos} (r : ℝ) :
    ∫⁻ y in closedBall (0 : Pos) r, flx_M ζ β f t hN (flx_sh (-y) A) =
      ∫⁻ y in closedBall (0 : Pos) r, flx_M ζ β f t hN (flx_sh y A) := by
  rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_indicator measurableSet_closedBall]
  have hsym : ∀ y : Pos, (closedBall (0 : Pos) r).indicator (fun y => flx_M ζ β f t hN (flx_sh (-y) A)) y =
      (closedBall (0 : Pos) r).indicator (fun y => flx_M ζ β f t hN (flx_sh y A)) (-y) := by
    intro y
    by_cases h : y ∈ closedBall (0 : Pos) r
    · have h' : -y ∈ closedBall (0 : Pos) r := by simpa [mem_closedBall_zero_iff] using h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : -y ∉ closedBall (0 : Pos) r := by simpa [mem_closedBall_zero_iff] using h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [lintegral_congr hsym]
  exact lintegral_neg_eq_self _

/-- The averaged inequality: `vol(B) M(A) <= e^{C/2} ∫_A M(B(a, r)) da` for `|y| <= r`, `N r^2 = 1`. -/
theorem flx_avg (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ C : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f)
    (hH : ∀ (z : Phase) (y : Pos),
      |Real.log (f 0 (z.1 + y, z.2)) + Real.log (f 0 (z.1 - y, z.2)) - 2 * Real.log (f 0 z)| ≤ C * ‖y‖ ^ 2)
    (hC : 0 ≤ C) {N : ℕ} (hN : 0 < N) (t : ℝ) [IsFiniteMeasure (flx_M ζ β f t hN)]
    {A : Set Pos} (hA : MeasurableSet A) (r : ℝ) (hr : 0 ≤ r) (hNr : (N : ℝ) * r ^ 2 = 1) :
    volume (closedBall (0 : Pos) r) * flx_M ζ β f t hN A ≤
      ENNReal.ofReal (Real.exp (C / 2)) * ∫⁻ a in A, flx_M ζ β f t hN (closedBall a r) := by
  have hy : ∀ y ∈ closedBall (0 : Pos) r,
      2 * flx_M ζ β f t hN A ≤
        ENNReal.ofReal (Real.exp (C / 2)) *
          (flx_M ζ β f t hN (flx_sh (-y) A) + flx_M ζ β f t hN (flx_sh y A)) := by
    intro y hy
    have hyn : ‖y‖ ≤ r := by simpa using hy
    have hsq : ‖y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyn 2
    have hNy : (N : ℝ) * ‖y‖ ^ 2 ≤ 1 := by
      rw [← hNr]
      exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg N)
    have hk : C * N * ‖y‖ ^ 2 / 2 ≤ C / 2 := by
      have e : C * N * ‖y‖ ^ 2 = C * ((N : ℝ) * ‖y‖ ^ 2) := by ring
      rw [e]
      nlinarith [hNy, hC]
    have hexp : ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) ≤ ENNReal.ofReal (Real.exp (C / 2)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hk)
    have hc := flx_cyl_ineq ζ hζ β hf hH hN t hA y
    rw [← flx_M_apply ζ β f t hN hA, ← flx_M_apply ζ β f t hN (flx_sh_meas (-y) hA),
      ← flx_M_apply ζ β f t hN (flx_sh_meas y hA)] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right hexp zero_le)
  have hint : ∫⁻ y in closedBall (0 : Pos) r, 2 * flx_M ζ β f t hN A ≤
      ∫⁻ y in closedBall (0 : Pos) r, ENNReal.ofReal (Real.exp (C / 2)) *
        (flx_M ζ β f t hN (flx_sh (-y) A) + flx_M ζ β f t hN (flx_sh y A)) :=
    setLIntegral_mono' measurableSet_closedBall hy
  have hm1 : Measurable (fun y : Pos => flx_M ζ β f t hN (flx_sh (-y) A)) :=
    (flx_M_sh_meas ζ β f t hN hA).comp measurable_neg
  have hm2 : Measurable (fun y : Pos => flx_M ζ β f t hN (flx_sh y A)) :=
    flx_M_sh_meas ζ β f t hN hA
  rw [setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left hm1 (fun y : Pos => flx_M ζ β f t hN (flx_sh y A)),
    flx_symm_int ζ β f t hN r, flx_int_ball ζ β f t hN hA r, ← two_mul] at hint
  have h2 : (2 : ℝ≥0∞) * (volume (closedBall (0 : Pos) r) * flx_M ζ β f t hN A) ≤
      2 * (ENNReal.ofReal (Real.exp (C / 2)) * ∫⁻ a in A, flx_M ζ β f t hN (closedBall a r)) := by
    calc (2 : ℝ≥0∞) * (volume (closedBall (0 : Pos) r) * flx_M ζ β f t hN A)
        = 2 * flx_M ζ β f t hN A * volume (closedBall (0 : Pos) r) := by ring
      _ ≤ ENNReal.ofReal (Real.exp (C / 2)) * (2 * ∫⁻ a in A, flx_M ζ β f t hN (closedBall a r)) := hint
      _ = 2 * (ENNReal.ofReal (Real.exp (C / 2)) * ∫⁻ a in A, flx_M ζ β f t hN (closedBall a r)) := by ring
  exact flx_cancel two_ne_zero ENNReal.ofNat_ne_top h2

end Final

section Last

theorem flx_M_finite (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    IsFiniteMeasure (flx_M ζ β f t hN) := by
  have hr : 0 < coreRadius β N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have h0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  have hprob : IsProbabilityMeasure (particleLaw (N := N) ζ β f t) :=
    (fin_density (tag_flowKernel ζ hζ hr) (fin_dens_chaos hf h0) hN).2.1 t
  have hu : flx_cyl hN (Set.univ : Set Pos) = Set.univ := by
    ext Z
    simp [flx_cyl]
  exact ⟨by rw [flx_M_apply ζ β f t hN MeasurableSet.univ, hu]; exact measure_lt_top _ _⟩

/-- The first marginal is absolutely continuous (its cylinders over null sets are null). -/
theorem flx_M_ac (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 0 < N) (t : ℝ) :
    flx_M ζ β f t hN ≪ volume := by
  intro s hs
  have hT : volume (toMeasurable volume s) = 0 := by
    rw [measure_toMeasurable]; exact hs
  refine measure_mono_null (subset_toMeasurable volume s) ?_
  rw [flx_M_apply ζ β f t hN (measurableSet_toMeasurable _ _), flx_mu_eq ζ hζ β hf hN t]
  have hcyl : volume (flx_cyl hN (toMeasurable volume s)) = 0 := by
    have h0 : volume (toMeasurable volume s ×ˢ (Set.univ : Set Pos)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hT, zero_mul]
    have he : flx_cyl hN (toMeasurable volume s) =
        (fun Z : Config N => Z ⟨0, hN⟩) ⁻¹' (toMeasurable volume s ×ˢ (Set.univ : Set Pos)) := by
      ext Z
      simp [flx_cyl]
    rw [he]
    exact Measure.pi_eval_preimage_null (fun _ : Fin N => (volume : Measure Phase)) h0
  exact withDensity_absolutelyContinuous _ _ hcyl

/-- **F5 (conditional on the Hessian bound `flx_HessStmt`)**: the local bound for the spatial density of `F_N(t)`. -/
theorem flx_F5_ofG (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) (hζ : Cutoff ζ) (Cls : (ℝ → Phase → ℝ) → Prop)
    (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f) (hH : flx_HessG T Cls) :
    flx_F5StmtG ζ β T Cls := by
  obtain ⟨CH, hCH, hHf⟩ := hH
  have hκfin : volume (ball (0 : Pos) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hκ0 : volume (ball (0 : Pos) 1) ≠ 0 := (measure_ball_pos volume (0 : Pos) one_pos).ne'
  have hκ'pos : 0 < (volume (ball (0 : Pos) 1)).toReal := ENNReal.toReal_pos hκ0 hκfin
  refine ⟨Real.exp (CH / 2) / (volume (ball (0 : Pos) 1)).toReal, by positivity, ?_⟩
  intro f hfC N hN t _ht
  have hf := hCls f hfC
  have hN0 : 0 < N := by omega
  haveI := flx_M_finite ζ hζ β hf hN0 t
  set κ' := (volume (ball (0 : Pos) 1)).toReal with hκ'
  set r : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hNr : (N : ℝ) * r ^ 2 = 1 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    exact mul_inv_cancel₀ (by exact_mod_cast hN0.ne')
  have hXr : (N : ℝ) ^ (3 / 2 : ℝ) * r ^ 3 = 1 := by
    rw [hr, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 2 : ℝ))) 3, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by exact_mod_cast hN0)]
    norm_num
  have hV : volume (closedBall (0 : Pos) r) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : Pos) 1) := by
    rw [Measure.addHaar_closedBall volume (0 : Pos) hr0, finrank_euclideanSpace_fin]
  have hκeq : volume (ball (0 : Pos) 1) = ENNReal.ofReal κ' := (ENNReal.ofReal_toReal hκfin).symm
  have hXV : ENNReal.ofReal (Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ)) * volume (closedBall (0 : Pos) r) =
      ENNReal.ofReal (Real.exp (CH / 2)) := by
    rw [hV, hκeq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e : Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ) * r ^ 3 * κ' =
        Real.exp (CH / 2) * ((N : ℝ) ^ (3 / 2 : ℝ) * r ^ 3) := by
      field_simp
    rw [e, hXr, mul_one]
  have hE0 : ENNReal.ofReal (Real.exp (CH / 2)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hEtop : ENNReal.ofReal (Real.exp (CH / 2)) ≠ ⊤ := ENNReal.ofReal_ne_top
  set ρ := (flx_M ζ β f t hN0).rnDeriv volume with hρdef
  have hρM : ∀ A : Set Pos, MeasurableSet A → flx_M ζ β f t hN0 A = ∫⁻ x in A, ρ x := by
    intro A hA
    rw [← withDensity_apply _ hA, Measure.withDensity_rnDeriv_eq _ _ (flx_M_ac ζ hζ β hf hN0 t)]
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  have hgm : Measurable (fun a : Pos => flx_M ζ β f t hN0 (closedBall a r)) := by
    have hset : (fun a : Pos => flx_M ζ β f t hN0 (closedBall a r)) =
        fun a => flx_M ζ β f t hN0 (Prod.mk a ⁻¹' {p : Pos × Pos | dist p.2 p.1 ≤ r}) := by
      funext a
      congr 1
    rw [hset]
    exact measurable_measure_prodMk_left (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  have hint : ∀ A : Set Pos, MeasurableSet A →
      ∫⁻ x in A, volume (closedBall (0 : Pos) r) * ρ x ≤
        ∫⁻ x in A, ENNReal.ofReal (Real.exp (CH / 2)) * flx_M ζ β f t hN0 (closedBall x r) := by
    intro A hA
    rw [lintegral_const_mul (volume (closedBall (0 : Pos) r)) hρm,
      lintegral_const_mul' (ENNReal.ofReal (Real.exp (CH / 2)))
        (fun x => flx_M ζ β f t hN0 (closedBall x r)) ENNReal.ofReal_ne_top, ← hρM A hA]
    exact flx_avg ζ hζ β hf (hHf f hfC) hCH.le hN0 t hA r hr0 hNr
  have hae := ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_const.mul hρm)
    (fun A hA _ => hint A hA)
  filter_upwards [hae] with x hx
  have hx' : volume (closedBall (0 : Pos) r) * ρ x ≤
      ENNReal.ofReal (Real.exp (CH / 2)) * flx_M ζ β f t hN0 (closedBall x r) := hx
  show ρ x ≤ ENNReal.ofReal (Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ)) * ∫⁻ z in closedBall x r, ρ z
  rw [← hρM _ measurableSet_closedBall]
  have h3 : ENNReal.ofReal (Real.exp (CH / 2)) * ρ x ≤
      ENNReal.ofReal (Real.exp (CH / 2)) *
        (ENNReal.ofReal (Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ)) * flx_M ζ β f t hN0 (closedBall x r)) := by
    calc ENNReal.ofReal (Real.exp (CH / 2)) * ρ x
        = ENNReal.ofReal (Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ)) * volume (closedBall (0 : Pos) r) * ρ x := by
          rw [hXV]
      _ = ENNReal.ofReal (Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ)) * (volume (closedBall (0 : Pos) r) * ρ x) := by
          ring
      _ ≤ ENNReal.ofReal (Real.exp (CH / 2) / κ' * (N : ℝ) ^ (3 / 2 : ℝ)) *
            (ENNReal.ofReal (Real.exp (CH / 2)) * flx_M ζ β f t hN0 (closedBall x r)) :=
          mul_le_mul_of_nonneg_left hx' zero_le
      _ = _ := by ring
  exact flx_cancel hE0 hEtop h3

/-- The local bound F5 for a class `Cls` with the Hessian bound `flx_HessG` as input: corollary of `flx_F5_ofG`. -/
theorem flx_F5_of (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) (hζ : Cutoff ζ) (hH : flx_HessStmt T pad C₀ c₀) :
    flx_F5Stmt ζ β T pad C₀ c₀ :=
  (flx_F5Stmt_iff ζ β T pad C₀ c₀).2
    (flx_F5_ofG ζ β T pad C₀ c₀ hζ (ChaosData T pad C₀ c₀) (fun _ h => h.toBaseData)
      ((flx_HessStmt_iff T pad C₀ c₀).1 hH))

end Last

/-- **F5** (`flx_F5Stmt`): the local bound for `rho_N(t,·)`. It is `flx_F5_of` applied to the Hessian bound `flx_hessian`
(step A, still `sorry` in `FluxHes.lean`); the translation step (B) and the density argument (C) are complete. -/
theorem flx_F5_proof (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) (hζ : Cutoff ζ) : flx_F5Stmt ζ β T pad C₀ c₀ :=
  flx_F5_of ζ β T pad C₀ c₀ hζ (flx_hessian T pad C₀ c₀)

end ChaosF.Proofs
