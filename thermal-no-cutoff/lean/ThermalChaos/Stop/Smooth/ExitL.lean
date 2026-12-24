module
public import ThermalChaos.Stop.Smooth.Tail
public import ThermalChaos.Stop.Smooth.Jump
public import ThermalChaos.Stop.Smooth.Variation
public import ThermalChaos.Stop.Smooth.Moments
public import ThermalChaos.Stop.Shared.ExitMarkov
public import ThermalChaos.Stop.Shared.PairMeasurable
public import ThermalChaos.Stop.Definition
public import ThermalChaos.Infra.Flow.Assembly

/-! Gate E2b, block A.  Exit through the smooth energy `L` (TeX L691-701): `L_exit_proof` (frozen statement
`L_exit` in `Stop/SmoothEnergy.lean`).  Assembly: `L_exit_variation_proof`, `exit_markov_of` (Markov with
`M ≥ 1`, Tonelli), and the split of `|L̇| 1_{|L̇| > AK}` on `{J = 0}` (`Ldot_tail_noJump_proof`, time integral
`∫_0^∞ e^{-2Me^{At}} dt ≤ e^{-M}`) and on `{J > 0}` (`Ldot_jump_proof`, `e^{β(M+K(t))} ≤ e^{3βMe^{AT}}` on `[0,T]`). -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Time integral of the `{J = 0}` tail: `∫_{[0,T]} C e^{-K(t)} dt ≤ C e^{-M}` for `M ≥ 1`, `A ≥ 1`. -/
theorem lx_tail_int (M A T C1 : ℝ) (hM : 1 ≤ M) (hA : 1 ≤ A) (hT : 0 ≤ T) (hC1 : 0 < C1) :
    ∫⁻ t in Icc 0 T, ENNReal.ofReal (C1 * Real.exp (-Kfun M A t)) ≤ ENNReal.ofReal (C1 * Real.exp (-M)) := by
  have hc : 0 < 2 * M * A := by nlinarith
  have hpt : ∀ t : ℝ, 0 ≤ t → C1 * Real.exp (-Kfun M A t) ≤
      C1 * Real.exp (-2 * M) * Real.exp (-(2 * M * A) * t) := by
    intro t ht
    have h1 : A * t + 1 ≤ Real.exp (A * t) := by
      have := Real.add_one_le_exp (A * t); linarith
    have h2 : -Kfun M A t ≤ -2 * M - (2 * M * A) * t := by
      unfold Kfun
      have : 2 * M * (A * t + 1) ≤ 2 * M * Real.exp (A * t) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      nlinarith
    have h4 : Real.exp (-Kfun M A t) ≤ Real.exp (-2 * M) * Real.exp (-(2 * M * A) * t) := by
      have h3 := Real.exp_le_exp.2 h2
      have h5 : Real.exp (-2 * M - (2 * M * A) * t) = Real.exp (-2 * M) * Real.exp (-(2 * M * A) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    calc C1 * Real.exp (-Kfun M A t) ≤ C1 * (Real.exp (-2 * M) * Real.exp (-(2 * M * A) * t)) :=
          mul_le_mul_of_nonneg_left h4 hC1.le
      _ = _ := by ring
  have hint : Integrable (fun t : ℝ => C1 * Real.exp (-2 * M) * Real.exp (-(2 * M * A) * t)) (volume.restrict (Ioi 0)) :=
    ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t : ℝ => C1 * Real.exp (-2 * M) * Real.exp (-(2 * M * A) * t)) :=
    ae_of_all _ fun t => by positivity
  have hI : ∫⁻ t in Icc 0 T, ENNReal.ofReal (C1 * Real.exp (-2 * M) * Real.exp (-(2 * M * A) * t)) ≤
      ENNReal.ofReal (C1 * Real.exp (-2 * M) * (1 / (2 * M * A))) := by
    calc ∫⁻ t in Icc 0 T, ENNReal.ofReal (C1 * Real.exp (-2 * M) * Real.exp (-(2 * M * A) * t))
        ≤ ∫⁻ t in Ici 0, ENNReal.ofReal (C1 * Real.exp (-2 * M) * Real.exp (-(2 * M * A) * t)) :=
          lintegral_mono' (Measure.restrict_mono Icc_subset_Ici_self le_rfl) le_rfl
      _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (C1 * Real.exp (-2 * M) * Real.exp (-(2 * M * A) * t)) :=
          (setLIntegral_congr Ioi_ae_eq_Ici).symm
      _ = ENNReal.ofReal (∫ t in Ioi 0, C1 * Real.exp (-2 * M) * Real.exp (-(2 * M * A) * t)) :=
          (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
      _ = ENNReal.ofReal (C1 * Real.exp (-2 * M) * (1 / (2 * M * A))) := by
          congr 1
          rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
          simp only [mul_zero, Real.exp_zero]
          field_simp
  have hfin : C1 * Real.exp (-2 * M) * (1 / (2 * M * A)) ≤ C1 * Real.exp (-M) := by
    have h1 : Real.exp (-2 * M) ≤ Real.exp (-M) := Real.exp_le_exp.2 (by linarith)
    have h2 : 1 / (2 * M * A) ≤ 1 := by
      rw [div_le_one hc]; nlinarith
    have hE : 0 ≤ C1 * Real.exp (-2 * M) := by positivity
    calc C1 * Real.exp (-2 * M) * (1 / (2 * M * A)) ≤ C1 * Real.exp (-2 * M) * 1 :=
          mul_le_mul_of_nonneg_left h2 hE
      _ = C1 * Real.exp (-2 * M) := mul_one _
      _ ≤ C1 * Real.exp (-M) := mul_le_mul_of_nonneg_left h1 hC1.le
  calc ∫⁻ t in Icc 0 T, ENNReal.ofReal (C1 * Real.exp (-Kfun M A t))
      ≤ ∫⁻ t in Icc 0 T, ENNReal.ofReal (C1 * Real.exp (-2 * M) * Real.exp (-(2 * M * A) * t)) := by
        refine setLIntegral_mono (ENNReal.measurable_ofReal.comp
          (show Measurable (fun t : ℝ => C1 * Real.exp (-2 * M) * Real.exp (-(2 * M * A) * t)) by fun_prop)) fun t ht =>
          ENNReal.ofReal_le_ofReal (hpt t ht.1)
    _ ≤ _ := hI.trans (ENNReal.ofReal_le_ofReal hfin)

theorem lx_Jval_nonneg (g : Geometry) (N : ℕ) (X : Fin N → Position g) : 0 ≤ Jval g X := by
  unfold Jval
  refine mul_nonneg (by unfold q; positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  unfold jKernel
  exact le_max_right _ _

theorem lx_Jlive_nonneg (g : Geometry) (N : ℕ) (Y : Config g N) : 0 ≤ Jlive g Y :=
  lx_Jval_nonneg g N (configPos Y)

/-- Pointwise split of the integrand on `{J = 0}` and `{J > 0}`. -/
theorem lx_psi_le (g : Geometry) (N : ℕ) (a : ℝ) (ρ : Position g → ℝ) (M A u : ℝ) (Y : Config g N) :
    Set.indicator {Y : Config g N | A * Kfun M A u < |Ldot g a ρ Y|}
        (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y ≤
      Set.indicator {Y : Config g N | Jlive g Y = 0 ∧ A * Kfun M A u < |Ldot g a ρ Y|}
        (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y +
      Set.indicator {Y : Config g N | 0 < Jlive g Y} (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y := by
  by_cases hc : A * Kfun M A u < |Ldot g a ρ Y|
  · by_cases hJ0 : Jlive g Y = 0
    · rw [Set.indicator_of_mem (show Y ∈ {Y : Config g N | A * Kfun M A u < |Ldot g a ρ Y|} from hc),
        Set.indicator_of_mem (show Y ∈ {Y : Config g N | Jlive g Y = 0 ∧ A * Kfun M A u < |Ldot g a ρ Y|} from ⟨hJ0, hc⟩),
        Set.indicator_of_notMem (show Y ∉ {Y : Config g N | 0 < Jlive g Y} from fun h => by
          have h' : (0:ℝ) < Jlive g Y := h
          rw [hJ0] at h'
          exact lt_irrefl _ h')]
      simp
    · have hpos : 0 < Jlive g Y := lt_of_le_of_ne (lx_Jlive_nonneg g N Y) (Ne.symm hJ0)
      rw [Set.indicator_of_notMem (show Y ∉ {Y : Config g N | Jlive g Y = 0 ∧ A * Kfun M A u < |Ldot g a ρ Y|}
          from fun h => hJ0 h.1),
        Set.indicator_of_mem (show Y ∈ {Y : Config g N | 0 < Jlive g Y} from hpos),
        Set.indicator_of_mem (show Y ∈ {Y : Config g N | A * Kfun M A u < |Ldot g a ρ Y|} from hc)]
      simp
  · rw [Set.indicator_of_notMem (show Y ∉ {Y : Config g N | A * Kfun M A u < |Ldot g a ρ Y|} from hc)]
    exact zero_le

/-- Additivity bound of the stopped expectation at a fixed time. -/
theorem lx_se_split (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) (M A t : ℝ) (N : ℕ)
    (hτ : Measurable (stopTime g s a ρ M A (N := N)))
    (hLF : Measurable (fun Z : Config g N => liveFlow g s t Z))
    (ψ Φ1 Φ2 : Config g N → ℝ≥0∞) (hΦ1 : Measurable Φ1) (hΦ2 : Measurable Φ2)
    (h : ∀ Y, ψ Y ≤ Φ1 Y + Φ2 Y) :
    stoppedExpect g s β a ρ M A N t ψ ≤
      stoppedExpect g s β a ρ M A N t Φ1 + stoppedExpect g s β a ρ M A N t Φ2 := by
  unfold stoppedExpect
  have hset : MeasurableSet {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} :=
    measurableSet_lt measurable_const hτ
  have hm1 : Measurable (fun Z : Config g N => Set.indicator {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z}
      (fun Z => Φ1 (liveFlow g s t Z)) Z) := (hΦ1.comp hLF).indicator hset
  calc ∫⁻ Z, Set.indicator {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z}
        (fun Z => ψ (liveFlow g s t Z)) Z ∂initialLaw g β ρ N
      ≤ ∫⁻ Z, (Set.indicator {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z}
          (fun Z => Φ1 (liveFlow g s t Z)) Z + Set.indicator {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z}
          (fun Z => Φ2 (liveFlow g s t Z)) Z) ∂initialLaw g β ρ N := by
        refine lintegral_mono fun Z => ?_
        by_cases hZ : ENNReal.ofReal t < stopTime g s a ρ M A Z
        · rw [Set.indicator_of_mem (show Z ∈ {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} from hZ),
            Set.indicator_of_mem (show Z ∈ {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} from hZ),
            Set.indicator_of_mem (show Z ∈ {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} from hZ)]
          exact h _
        · rw [Set.indicator_of_notMem (show Z ∉ {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} from hZ),
            Set.indicator_of_notMem (show Z ∉ {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} from hZ),
            Set.indicator_of_notMem (show Z ∉ {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} from hZ)]
          simp
    _ = _ := lintegral_add_left hm1 _

/-- Real inequality closing `L_exit` (with `C = C₁ + C₂ + 3β + 1`, `c = 1`). -/
theorem lx_final_real (β C1 C2 M A T N : ℝ) (hβ : 0 < β) (hC1 : 0 < C1) (hC2 : 0 < C2)
    (hM0 : 0 ≤ M) (hT0 : 0 ≤ T) (hN : 0 < N) :
    C1 * Real.exp (-M) + C2 * Real.exp (3 * β * M * Real.exp (A * T)) / N * T ≤
      (C1 + C2 + 3 * β + 1) * Real.exp (-1 * M) +
        timeWeight (C1 + C2 + 3 * β + 1) M A T / N := by
  have hexp1 : Real.exp (-1 * M) = Real.exp (-M) := by congr 1; ring
  have hE1 := Real.exp_pos (3 * β * M * Real.exp (A * T))
  have hE2 := Real.exp_pos ((C1 + C2 + 3 * β + 1) * M * Real.exp (A * T))
  have hE12 : Real.exp (3 * β * M * Real.exp (A * T)) ≤ Real.exp ((C1 + C2 + 3 * β + 1) * M * Real.exp (A * T)) := by
    apply Real.exp_le_exp.2
    have hpos := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ C1 + C2 + 1) hM0) (Real.exp_pos (A * T)).le
    nlinarith
  have h1 : C1 * Real.exp (-M) ≤ (C1 + C2 + 3 * β + 1) * Real.exp (-M) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have k1 : C2 * Real.exp (3 * β * M * Real.exp (A * T)) * T ≤
      (C1 + C2 + 3 * β + 1) * (1 + T) * Real.exp ((C1 + C2 + 3 * β + 1) * M * Real.exp (A * T)) := by
    have a1 : C2 * Real.exp (3 * β * M * Real.exp (A * T)) ≤
        (C1 + C2 + 3 * β + 1) * Real.exp ((C1 + C2 + 3 * β + 1) * M * Real.exp (A * T)) :=
      mul_le_mul (by linarith) hE12 hE1.le (by linarith)
    have a2 := mul_le_mul_of_nonneg_right a1 hT0
    have a3 : 0 ≤ (C1 + C2 + 3 * β + 1) * Real.exp ((C1 + C2 + 3 * β + 1) * M * Real.exp (A * T)) :=
      mul_nonneg (by linarith) hE2.le
    nlinarith
  have h2 : C2 * Real.exp (3 * β * M * Real.exp (A * T)) / N * T ≤
      timeWeight (C1 + C2 + 3 * β + 1) M A T / N := by
    have e1 : C2 * Real.exp (3 * β * M * Real.exp (A * T)) / N * T
        = C2 * Real.exp (3 * β * M * Real.exp (A * T)) * T / N := by ring
    have e2 : timeWeight (C1 + C2 + 3 * β + 1) M A T / N
        = (C1 + C2 + 3 * β + 1) * (1 + T) * Real.exp ((C1 + C2 + 3 * β + 1) * M * Real.exp (A * T)) / N := by
      unfold timeWeight; ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right k1 hN.le
  rw [hexp1]
  linarith

theorem L_exit_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ A₀ c : ℝ, 0 ≤ A₀ ∧ 0 < c ∧ ∀ A : ℝ, A₀ ≤ A →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
        Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
          initialLaw g β ρ N (exitEvent g s a ρ M A T N
              (fun t Y => Kfun M A t ≤ |Lval g a ρ (configPos Y)|)) ≤
            ENNReal.ofReal (C * Real.exp (-c * M) + timeWeight C M A T / N) := by
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  obtain ⟨A₀t, C1, hA₀t, hC1, N₁, hT⟩ := Ldot_tail_noJump_proof g hg s β Cρ a hβ hCρ hrow
  obtain ⟨C2, hC2, N₂, hJ⟩ := Ldot_jump_proof g hg s β Cρ a hβ hCρ hrow
  refine ⟨max A₀t 1, 1, le_trans zero_le_one (le_max_right _ _), one_pos, fun A hA => ?_⟩
  have hA1 : 1 ≤ A := le_trans (le_max_right _ _) hA
  have hAt : A₀t ≤ A := le_trans (le_max_left _ _) hA
  have hA0 : 0 ≤ A := by linarith
  refine ⟨C1 + C2 + 3 * β + 1, by linarith, max N₁ N₂, fun T hT0 ρ heq N hN hN2 M hM => ?_⟩
  have hρ := heq.density
  have hM0 : 0 ≤ M := by linarith
  have hNa : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNb : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hτ := (stopTime_facts g hg s Cρ a hCρ ha ha' ρ hρ N hN2 A hA0).2.2.2.1 M
  have hf2 := (FlowProofs.flow_measurable_proof g hg s N hN2).2.1
  have hLd : Measurable (Ldot g a ρ : Config g N → ℝ) :=
    StopSmoothProofs.ldot_measurable g hg Cρ a hCρ ha ρ hρ N
  have hKm : Measurable (fun u : ℝ => A * Kfun M A u) := by unfold Kfun; fun_prop
  have hAbs : Measurable (fun Y : Config g N => |Ldot g a ρ Y|) := continuous_abs.measurable.comp hLd
  set ψ : ℝ → Config g N → ℝ≥0∞ := fun u Y =>
    Set.indicator {Y : Config g N | A * Kfun M A u < |Ldot g a ρ Y|}
      (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y with hψdef
  have hψjoint : Measurable (fun p : ℝ × Config g N => ψ p.1 p.2) := by
    have : (fun p : ℝ × Config g N => ψ p.1 p.2) = Set.indicator
        {p : ℝ × Config g N | A * Kfun M A p.1 < |Ldot g a ρ p.2|}
        (fun p => ENNReal.ofReal |Ldot g a ρ p.2|) := by
      funext p; simp [hψdef, Set.indicator]
    rw [this]
    exact (ENNReal.measurable_ofReal.comp (hAbs.comp measurable_snd)).indicator
      (measurableSet_lt (hKm.comp measurable_fst) (hAbs.comp measurable_snd))
  have hE : ∀ Z ∈ exitEvent g s a ρ M A T N (fun t Y => Kfun M A t ≤ |Lval g a ρ (configPos Y)|),
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t ≤ stopTime g s a ρ M A Z ∧
        ENNReal.ofReal M ≤ ∫⁻ u in Icc 0 t, ψ u (liveFlow g s u Z) := by
    intro Z hZ
    obtain ⟨t, ht0, htT, hst, hv⟩ :=
      StopSmoothProofs.L_exit_variation_proof g hg s Cρ a hCρ ha ha' ρ hρ N hN2 M A T hM0 hA0 Z hZ
    refine ⟨t, ht0, htT, le_of_eq hst.symm, hv.trans (le_of_eq ?_)⟩
    rfl
  have hmark := exit_markov_of g hg s β Cρ a hCρ hβ ha ha' ρ heq N hN2 M A T hA0 ψ hψjoint
    (exitEvent g s a ρ M A T N (fun t Y => Kfun M A t ≤ |Lval g a ρ (configPos Y)|))
    (ENNReal.ofReal M) hτ hE
  have hK2 : ∀ t : ℝ, 0 ≤ t → t ≤ T → β * (M + Kfun M A t) ≤ 3 * β * M * Real.exp (A * T) := by
    intro t ht0 htT
    have hW1 : 1 ≤ Real.exp (A * T) := Real.one_le_exp (mul_nonneg hA0 hT0)
    have hexpAt : Real.exp (A * t) ≤ Real.exp (A * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT hA0)
    have hKt : Kfun M A t ≤ 2 * M * Real.exp (A * T) := by
      unfold Kfun
      have := mul_le_mul_of_nonneg_left hexpAt (by linarith : (0:ℝ) ≤ 2 * M)
      linarith
    have hMW : M ≤ M * Real.exp (A * T) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hMW hβ.le, mul_le_mul_of_nonneg_left hKt hβ.le]
  set D : ℝ := C2 * Real.exp (3 * β * M * Real.exp (A * T)) / N with hD
  have hD0 : 0 ≤ D := by
    rw [hD]
    have := Real.exp_pos (3 * β * M * Real.exp (A * T))
    have hNn : (0:ℝ) ≤ N := by positivity
    exact div_nonneg (mul_nonneg hC2.le this.le) hNn
  have hpt : ∀ t ∈ Icc (0:ℝ) T, stoppedExpect g s β a ρ M A N t (ψ t) ≤
      ENNReal.ofReal (C1 * Real.exp (-Kfun M A t)) + ENNReal.ofReal D := by
    intro t ht
    have hLF : Measurable (fun Z : Config g N => liveFlow g s t Z) :=
      hf2.comp (measurable_const.prodMk measurable_id)
    have hp1 : Measurable (fun Y : Config g N => Set.indicator
        {Y : Config g N | Jlive g Y = 0 ∧ A * Kfun M A t < |Ldot g a ρ Y|}
        (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y) :=
      (ENNReal.measurable_ofReal.comp hAbs).indicator
        (((pmz_Jlive g N) (measurableSet_singleton 0)).inter (measurableSet_lt measurable_const hAbs))
    have hp2 : Measurable (fun Y : Config g N => Set.indicator {Y : Config g N | 0 < Jlive g Y}
        (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y) :=
      (ENNReal.measurable_ofReal.comp hAbs).indicator (measurableSet_lt measurable_const (pmz_Jlive g N))
    have hsplit := lx_se_split g s β a ρ M A t N hτ hLF (ψ t)
      (fun Y => Set.indicator {Y : Config g N | Jlive g Y = 0 ∧ A * Kfun M A t < |Ldot g a ρ Y|}
        (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y)
      (fun Y => Set.indicator {Y : Config g N | 0 < Jlive g Y} (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y)
      hp1 hp2 (fun Y => lx_psi_le g N a ρ M A t Y)
    have hb1 := hT A hAt ρ heq N hNa hN2 M hM t ht.1
    have hb2 := hJ A hA0 ρ heq N hNb hN2 M hM t ht.1
    have hexp : Real.exp (β * (M + Kfun M A t)) ≤ Real.exp (3 * β * M * Real.exp (A * T)) :=
      Real.exp_le_exp.2 (hK2 t ht.1 ht.2)
    have hb2' : stoppedExpect g s β a ρ M A N t (fun Y => Set.indicator {Y : Config g N | 0 < Jlive g Y}
        (fun Y => ENNReal.ofReal |Ldot g a ρ Y|) Y) ≤ ENNReal.ofReal D := by
      refine hb2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hD]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC2.le) (by positivity)
    exact hsplit.trans (add_le_add hb1 hb2')
  have hRm : Measurable (fun t : ℝ => ENNReal.ofReal (C1 * Real.exp (-Kfun M A t)) + ENNReal.ofReal D) :=
    (ENNReal.measurable_ofReal.comp
      (show Measurable (fun t : ℝ => C1 * Real.exp (-Kfun M A t)) by unfold Kfun; fun_prop)).add measurable_const
  have hint1 : ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (ψ t) ≤
      ∫⁻ t in Icc 0 T, (ENNReal.ofReal (C1 * Real.exp (-Kfun M A t)) + ENNReal.ofReal D) :=
    setLIntegral_mono hRm hpt
  have hint2 : ∫⁻ t in Icc 0 T, (ENNReal.ofReal (C1 * Real.exp (-Kfun M A t)) + ENNReal.ofReal D)
      = (∫⁻ t in Icc 0 T, ENNReal.ofReal (C1 * Real.exp (-Kfun M A t))) + ENNReal.ofReal D * ENNReal.ofReal T := by
    have hm0 : Measurable (fun t : ℝ => ENNReal.ofReal (C1 * Real.exp (-Kfun M A t))) :=
      ENNReal.measurable_ofReal.comp (show Measurable (fun t : ℝ => C1 * Real.exp (-Kfun M A t)) by unfold Kfun; fun_prop)
    rw [lintegral_add_left hm0, setLIntegral_const, Real.volume_Icc, sub_zero]
  have hint3 := lx_tail_int M A T C1 hM hA1 hT0 hC1
  have hmain : ENNReal.ofReal M * initialLaw g β ρ N (exitEvent g s a ρ M A T N
      (fun t Y => Kfun M A t ≤ |Lval g a ρ (configPos Y)|)) ≤
      ENNReal.ofReal (C1 * Real.exp (-M)) + ENNReal.ofReal D * ENNReal.ofReal T := by
    calc _ ≤ _ := hmark
      _ ≤ _ := hint1
      _ = _ := hint2
      _ ≤ _ := add_le_add hint3 le_rfl
  have hP := (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 hM)).trans hmain
  rw [← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_add (mul_nonneg hC1.le (Real.exp_pos _).le)
    (mul_nonneg hD0 hT0)] at hP
  refine hP.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hD]
  exact lx_final_real β C1 C2 M A T N hβ hC1 hC2 hM0 hT0 (by positivity)

end ThermalChaos.StopProofs
