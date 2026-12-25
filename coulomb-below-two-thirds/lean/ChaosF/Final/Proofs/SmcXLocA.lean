module

public import ChaosF.Final.Proofs.FluxTra
public import ChaosF.Final.Proofs.FluxHes
public import ChaosF.Final.Proofs.FinDens
public import ChaosF.Final.Proofs.SmcXDefs

/-! # Part F, flux correction (F5, step C): the local bound from the translation inequality.

With the second-difference bound `flx_HessStmt` (step A, a hypothesis here), the product density `F_0 = prod f_0(z_i)` satisfies
`F_0(W) <= exp(C N |y|^2 / 2) (F_0(W+y) + F_0(W-y)) / 2` (AM-GM on the log-sum). Transported by the flow (step B) this gives
the inequality for the density of `F_N(t)` at all configurations, and averaging over `|y| <= N^(-1/2)` gives `smx_F5Stmt`. -/

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory Set Filter Metric
open scoped ENNReal

/-- AM-GM on products: `prod f_0(W_i) <= exp(C N |y|^2/2) (prod f_0(W_i+y) + prod f_0(W_i-y))/2`. -/
theorem smx_prod_ineq {N : ℕ} (f : ℝ → Phase → ℝ) (C : ℝ) (hpos : ∀ z, 0 < f 0 z)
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
def smx_cyl {N : ℕ} (hN : 0 < N) (A : Set Pos) : Set (Config N) := {Z | (Z ⟨0, hN⟩).1 ∈ A}

/-- `{x : x + y in A}`. -/
def smx_sh (y : Pos) (A : Set Pos) : Set Pos := {x | x + y ∈ A}

theorem smx_cyl_meas {N : ℕ} (hN : 0 < N) {A : Set Pos} (hA : MeasurableSet A) :
    MeasurableSet (smx_cyl hN A) :=
  hA.preimage (measurable_fst.comp (measurable_pi_apply _))

theorem smx_sh_meas (y : Pos) {A : Set Pos} (hA : MeasurableSet A) : MeasurableSet (smx_sh y A) :=
  hA.preimage (measurable_id.add_const y)

/-- Translation of all positions by `y` preserves the Lebesgue measure on configurations. -/
theorem smx_mp {N : ℕ} (y : Pos) : MeasurePreserving (flx_transl (N := N) y) volume volume := by
  have h1 : MeasurePreserving (fun p : Phase => (p.1 + y, p.2)) volume volume :=
    (measurePreserving_add_right (volume : Measure Pos) y).prod
      (MeasurePreserving.id (volume : Measure Pos))
  exact measurePreserving_pi (fun _ => volume) (fun _ => volume) (fun _ => h1)

/-- Change of variables: translating the configuration by `y` moves the cylinder `A` to `A - y`. -/
theorem smx_lint_transl {N : ℕ} (hN : 0 < N) (y : Pos) {A : Set Pos} (hA : MeasurableSet A)
    {g : Config N → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ Z in smx_cyl hN A, g (flx_transl y Z) = ∫⁻ Z in smx_cyl hN (smx_sh (-y) A), g Z := by
  rw [← lintegral_indicator (smx_cyl_meas hN hA),
    ← lintegral_indicator (smx_cyl_meas hN (smx_sh_meas _ hA))]
  have key : ∀ Z : Config N, (smx_cyl hN A).indicator (fun Z => g (flx_transl y Z)) Z =
      (smx_cyl hN (smx_sh (-y) A)).indicator g (flx_transl y Z) := by
    intro Z
    by_cases h : (Z ⟨0, hN⟩).1 ∈ A
    · have h' : ((flx_transl y Z ⟨0, hN⟩).1 + -y) ∈ A := by
        simpa [flx_transl] using h
      rw [Set.indicator_of_mem (show Z ∈ smx_cyl hN A from h),
        Set.indicator_of_mem (show flx_transl y Z ∈ smx_cyl hN (smx_sh (-y) A) from h')]
    · have h' : ¬ ((flx_transl y Z ⟨0, hN⟩).1 + -y) ∈ A := by
        simpa [flx_transl] using h
      rw [Set.indicator_of_notMem (show Z ∉ smx_cyl hN A from h),
        Set.indicator_of_notMem (show flx_transl y Z ∉ smx_cyl hN (smx_sh (-y) A) from h')]
  rw [lintegral_congr key]
  exact (smx_mp y).lintegral_comp (hg.indicator (smx_cyl_meas hN (smx_sh_meas _ hA)))

/-- Good configurations are carried to good configurations by translation. -/
theorem smx_good_transl' (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {N : ℕ} (hN : 1 ≤ N) (y : Pos)
    {Z : Config N} (hZ : Z ∈ General.goodInitial K) : flx_transl y Z ∈ General.goodInitial K := by
  have hr : 0 < coreRadius β N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  exact flx_good_transl (K := K) y hZ

/-- The density on the good set. -/
theorem smx_pd_good {K : Pos → Pos} {f : ℝ → Phase → ℝ} {t : ℝ} {N : ℕ} {Z : Config N}
    (hZ : Z ∈ General.goodInitial K) :
    General.particleDensity K f t Z = ∏ i, f 0 (General.flow K (-t) Z i) := by
  simp only [General.particleDensity, if_pos hZ]

/-- The Hessian bound transported to the density: a.e. `Z`, `2 pd(Z) <= e^k (pd(Z+y) + pd(Z-y))` (in `ENNReal`). -/
theorem smx_dens_ae (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ C : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f)
    (hH : ∀ (z : Phase) (y : Pos),
      |Real.log (f 0 (z.1 + y, z.2)) + Real.log (f 0 (z.1 - y, z.2)) - 2 * Real.log (f 0 z)| ≤ C * ‖y‖ ^ 2)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (y : Pos) :
    ∀ᵐ Z ∂(volume : Measure (Config N)),
      2 * ENNReal.ofReal (General.particleDensity K f t Z) ≤
        ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) *
          (ENNReal.ofReal (General.particleDensity K f t (flx_transl y Z)) +
            ENNReal.ofReal (General.particleDensity K f t (flx_transl (-y) Z))) := by
  have hr : 0 < coreRadius β N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hnull : volume (General.goodInitial (N := N) (K))ᶜ = 0 :=
    (ChaosF.BarrierProofs.bf_flow_general _ (hK.flow) N hN).2.1
  have h0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  have hpos : ∀ z, 0 < f 0 z := fun z => hf.positive 0 h0 z
  filter_upwards [ae_iff.mpr hnull] with Z hZ
  have hZ' : Z ∈ General.goodInitial K := hZ
  have hy1 : flx_transl y Z ∈ General.goodInitial K := smx_good_transl' β hK hN y hZ'
  have hy2 : flx_transl (-y) Z ∈ General.goodInitial K := smx_good_transl' β hK hN (-y) hZ'
  set W := General.flow K (-t) Z with hW
  have hp1 : General.particleDensity K f t (flx_transl y Z) =
      ∏ i, f 0 ((W i).1 + y, (W i).2) := by
    rw [smx_pd_good hy1, flx_flow_transl hK.flow hN y (-t) Z]
    rfl
  have hp2 : General.particleDensity K f t (flx_transl (-y) Z) =
      ∏ i, f 0 ((W i).1 - y, (W i).2) := by
    rw [smx_pd_good hy2, flx_flow_transl hK.flow hN (-y) (-t) Z]
    simp only [flx_transl, sub_eq_add_neg]
    rfl
  have hp0 : General.particleDensity K f t Z = ∏ i, f 0 (W i) := smx_pd_good hZ'
  have hreal := smx_prod_ineq f C hpos hH W y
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

/-- The law of the first position `Z_1(t)` on `Pos` (the measure whose density is `smx_rhoN`). -/
noncomputable def smx_M (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 0 < N) : Measure Pos :=
  ((General.particleLaw (N := N) K f t).map (fun Z : Config N => Z ⟨0, hN⟩)).map Prod.fst

theorem smx_M_apply (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 0 < N)
    {A : Set Pos} (hA : MeasurableSet A) :
    smx_M K f t hN A = General.particleLaw (N := N) K f t (smx_cyl hN A) := by
  unfold smx_M
  rw [Measure.map_apply measurable_fst hA,
    Measure.map_apply (measurable_pi_apply (⟨0, hN⟩ : Fin N)) (hA.preimage measurable_fst)]
  rfl

theorem smx_mu_eq {K : Pos → Pos} {f : ℝ → Phase → ℝ} {N : ℕ} (hD : General.DensityVersion K f N) (t : ℝ) :
    General.particleLaw (N := N) K f t = volume.withDensity (fun Z => ENNReal.ofReal (General.particleDensity K f t Z)) :=
  hD.2.2.1 t

theorem smx_pd_meas {K : Pos → Pos} {f : ℝ → Phase → ℝ} {N : ℕ} (hD : General.DensityVersion K f N) (t : ℝ) :
    Measurable (fun Z : Config N => General.particleDensity K f t Z) :=
  hD.1.comp (measurable_const.prodMk measurable_id)

/-- The two-sided inequality for the cylinder measures (Tonelli-free part of step C). -/
theorem smx_cyl_ineq (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ C : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hD : General.DensityVersion K f N)
    (hH : ∀ (z : Phase) (y : Pos),
      |Real.log (f 0 (z.1 + y, z.2)) + Real.log (f 0 (z.1 - y, z.2)) - 2 * Real.log (f 0 z)| ≤ C * ‖y‖ ^ 2)
    (hN : 0 < N) (t : ℝ) {A : Set Pos} (hA : MeasurableSet A) (y : Pos) :
    2 * General.particleLaw (N := N) K f t (smx_cyl hN A) ≤
      ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) *
        (General.particleLaw (N := N) K f t (smx_cyl hN (smx_sh (-y) A)) +
          General.particleLaw (N := N) K f t (smx_cyl hN (smx_sh y A))) := by
  have hN1 : 1 ≤ N := hN
  rw [smx_mu_eq hD t]
  set D : Config N → ℝ≥0∞ := fun Z => ENNReal.ofReal (General.particleDensity K f t Z) with hDdef
  have hDm : Measurable D := ENNReal.measurable_ofReal.comp (smx_pd_meas hD t)
  rw [withDensity_apply _ (smx_cyl_meas hN hA), withDensity_apply _ (smx_cyl_meas hN (smx_sh_meas _ hA)),
    withDensity_apply _ (smx_cyl_meas hN (smx_sh_meas _ hA))]
  have h1 : ∫⁻ Z in smx_cyl hN A, D (flx_transl y Z) = ∫⁻ Z in smx_cyl hN (smx_sh (-y) A), D Z :=
    smx_lint_transl hN y hA hDm
  have h2 : ∫⁻ Z in smx_cyl hN A, D (flx_transl (-y) Z) = ∫⁻ Z in smx_cyl hN (smx_sh y A), D Z := by
    have := smx_lint_transl hN (-y) hA hDm
    rw [neg_neg] at this
    exact this
  have hpt := smx_dens_ae β hK hf hH hN1 t y
  calc 2 * ∫⁻ Z in smx_cyl hN A, D Z
      = ∫⁻ Z in smx_cyl hN A, 2 * D Z := by
        rw [lintegral_const_mul _ hDm]
    _ ≤ ∫⁻ Z in smx_cyl hN A, ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) *
          (D (flx_transl y Z) + D (flx_transl (-y) Z)) :=
        lintegral_mono_ae (ae_restrict_of_ae hpt)
    _ = ∫⁻ Z in smx_cyl hN A, (ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) * D (flx_transl y Z) +
          ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) * D (flx_transl (-y) Z)) := by
        congr 1
        funext Z
        ring
    _ = (∫⁻ Z in smx_cyl hN A, ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) * D (flx_transl y Z)) +
          (∫⁻ Z in smx_cyl hN A, ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) * D (flx_transl (-y) Z)) :=
        lintegral_add_left ((hDm.comp (smx_mp y).measurable).const_mul _) _
    _ = (ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) * (∫⁻ Z in smx_cyl hN A, D (flx_transl y Z))) +
          (ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) * (∫⁻ Z in smx_cyl hN A, D (flx_transl (-y) Z))) := by
        rw [lintegral_const_mul' _ (fun Z => D (flx_transl y Z)) ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ (fun Z => D (flx_transl (-y) Z)) ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (Real.exp (C * N * ‖y‖ ^ 2 / 2)) *
          ((∫⁻ Z in smx_cyl hN A, D (flx_transl y Z)) + (∫⁻ Z in smx_cyl hN A, D (flx_transl (-y) Z))) :=
        (mul_add _ _ _).symm
    _ = _ := by rw [h1, h2]

end Avg

end ChaosF.Proofs.SmcX
