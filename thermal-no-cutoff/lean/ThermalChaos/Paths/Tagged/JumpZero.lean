module

public import ThermalChaos.Stop.Transfer
public import ThermalChaos.Stop.Flux.TwoPairsPoint
public import ThermalChaos.Stop.Moments
public import ThermalChaos.Stop.Shared.PairMeasurable
public import ThermalChaos.Stop.Smooth.ExitL
public import ThermalChaos.Partition.Repulsion.Laws
public import ThermalChaos.Infra.Flow.Probability
public import ThermalChaos.Paths.Encounters.Moments
public import ThermalChaos.Paths.Transfer.Assembly
public import ThermalChaos.Paths.Transfer.Fluct

/-! Step (a) of `tagged_transfer`: the `J = 0` part.  On `{J = 0}` the transfer estimate is
applied to `|Y - E Y|`, then Cauchy-Schwarz under `initialLaw`, with the first factor from
`l2_bound` (through `pm_positions`) and the second from `encounter_moments` (variance clause).
Helpers `tj_`. -/

@[expose] public section

namespace ThermalChaos.PathsProofs
open ThermalChaos StopProofs MeasureTheory Set
open scoped ENNReal

theorem tj_pd_meas (g : Geometry) (N : ℕ) (i j : Fin N) :
    Measurable (fun X : Fin N → Position g => pairDist g X i j) := by
  have he : (fun X : Fin N → Position g => pairDist g X i j) =
      fun X => distance g ((X i).val - (X j).val) 0 := by
    funext X; cases g <;> simp [pairDist, distance]
  rw [he]
  exact (ballDistance_meas g).comp ((measurable_subtype_coe.comp (measurable_pi_apply i)).sub
    (measurable_subtype_coe.comp (measurable_pi_apply j)))

theorem tj_speed_meas (g : Geometry) (N : ℕ) (b : ℝ) :
    Measurable (fun Z : Config g N => encounterSpeed g b Z) := by
  unfold encounterSpeed
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)
  have hd : Measurable (fun Z : Config g N => pairDist g (configPos Z) i j) :=
    (tj_pd_meas g N i j).comp (pmz_configPos g N)
  have hn : Measurable (fun Z : Config g N => ‖(Z i).2 - (Z j).2‖) :=
    ((pmz_cfg_vel g i).sub (pmz_cfg_vel g j)).norm
  exact Measurable.ite (measurableSet_le hd measurable_const) hn measurable_const

theorem tj_speed_nonneg (g : Geometry) (N : ℕ) (b : ℝ) (hb : 0 < b) (Z : Config g N) :
    0 ≤ encounterSpeed g b Z := by
  unfold encounterSpeed
  refine mul_nonneg (inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg N) hb.le))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

theorem tj_Jlive_nonneg (g : Geometry) (N : ℕ) (W : Config g N) : 0 ≤ Jlive g W := by
  unfold Jlive
  exact lx_Jval_nonneg g N _

theorem tj_enorm_abs (x : ℝ) : ‖x‖ₑ = ENNReal.ofReal |x| := by
  rw [← Real.norm_eq_abs, ← ofReal_norm]

/-- Elementary bound `b + N b^4 ≤ 2 N^{-1/2}` for `0 < b ≤ N^{-1/2}`. -/
theorem tj_small (N : ℕ) (hN : 1 ≤ N) (b : ℝ) (hb : 0 < b)
    (hbu : b ≤ (N:ℝ)^(-(1/2:ℝ))) :
    b + (N:ℝ) * b ^ 4 ≤ 2 * (N:ℝ)^(-(1/2:ℝ)) := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hu0 : 0 < (N:ℝ)^(-(1/2:ℝ)) := Real.rpow_pos_of_pos hNpos _
  have hu1 : (N:ℝ)^(-(1/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hu2 : ((N:ℝ)^(-(1/2:ℝ)))^2 = (N:ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num [Real.rpow_neg_one]
  have hb2 : b^2 ≤ ((N:ℝ)^(-(1/2:ℝ)))^2 := pow_le_pow_left₀ hb.le hbu 2
  have hb4 : b^4 ≤ ((N:ℝ)⁻¹)^2 := by
    have h := pow_le_pow_left₀ (sq_nonneg b) hb2 2
    rw [hu2] at h
    calc b^4 = (b^2)^2 := by ring
      _ ≤ ((N:ℝ)⁻¹)^2 := h
  have hNb4 : (N:ℝ) * b^4 ≤ (N:ℝ)⁻¹ := by
    calc (N:ℝ) * b^4 ≤ (N:ℝ) * ((N:ℝ)⁻¹)^2 := mul_le_mul_of_nonneg_left hb4 hNpos.le
      _ = (N:ℝ)⁻¹ := by field_simp
  have hu_le : ((N:ℝ)^(-(1/2:ℝ)))^2 ≤ (N:ℝ)^(-(1/2:ℝ)) := by nlinarith
  linarith

theorem tj_zero_part (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
      ∀ b : ℝ, 0 < b → b ≤ (N:ℝ)^(-(1/2:ℝ)) →
        stoppedExpect g s β a ρ M A N t
          (fun W => if Jlive g W = 0 then
            ENNReal.ofReal |encounterSpeed g b W - ∫ Z, encounterSpeed g b Z ∂initialLaw g β ρ N|
            else 0)
        ≤ ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^(-(1/4:ℝ))) := by
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  obtain ⟨Ct, hCt, ht⟩ := ThermalChaos.transfer_estimate g hg s β Cρ hβ hCρ
  obtain ⟨Cm, hCm, hmom⟩ := encounter_moments_proof g hg β Cρ hβ hCρ
  obtain ⟨C2, hC2, N2, hl2⟩ := ThermalChaos.l2_bound g hg s β Cρ a hβ hCρ hrow
  refine ⟨Ct * (C2:ℝ)^(1/2:ℝ) * (2*Cm)^(1/2:ℝ), by positivity, N2, ?_⟩
  intro ρ heq N hN hN2 M A hM hA t ht0 b hb hbu
  classical
  have hρd := heq.density
  have hNpos : (0:ℝ) < N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  set m : ℝ := ∫ Z, encounterSpeed g b Z ∂initialLaw g β ρ N with hm
  set Φ : Config g N → ℝ≥0∞ := fun W => if Jlive g W = 0 then
    ENNReal.ofReal |encounterSpeed g b W - m| else 0 with hΦdef
  have hJ0 : MeasurableSet {W : Config g N | Jlive g W = 0} :=
    measurableSet_eq_fun (pmz_Jlive g N) measurable_const
  have hΦm : Measurable Φ :=
    Measurable.ite hJ0
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((tj_speed_meas g N b).sub_const m)))
      measurable_const
  have h1 := ht a ha ha' ρ heq N hN2 M A hM hA t ht0 Φ hΦm
  have hK := (hKernel_meas_even g hg a ha ha' N).1
  have hPm : Measurable (fun X : Fin N → Position g => Pfun g s β a ρ X) :=
    Pfun_meas_of g s β Cρ a ρ hρd N hK
  set f : Config g N → ℝ≥0∞ := fun Z =>
    ENNReal.ofReal (Pfun g s β a ρ (configPos Z) * Sfun g (configPos Z)) with hfdef
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp
      (((hPm.comp (pmz_configPos g N)).mul ((pmz_Sfun g N).comp (pmz_configPos g N))))
  -- pointwise domination of the transfer integrand
  have hpt : ∀ Z : Config g N,
      Set.indicator {Y : Config g N | InstRestr g s Y}
        (fun Y => ENNReal.ofReal (Pfun g s β a ρ (configPos Y) *
          Real.exp (s.val * β * Jlive g Y)) * Φ Y) Z ≤ f Z * Φ Z := by
    intro Z
    by_cases hJ : Jlive g Z = 0
    · have hΦZ : Φ Z = ENNReal.ofReal |encounterSpeed g b Z - m| := if_pos hJ
      rw [hΦZ, Set.indicator_apply]
      split_ifs
      · rw [hJ, mul_zero, Real.exp_zero, mul_one]
        refine mul_le_mul' ?_ hΦZ.le
        refine ENNReal.ofReal_le_ofReal ?_
        have hPnn : 0 ≤ Pfun g s β a ρ (configPos Z) := tpp_Pfun_nonneg g s β a ρ _
        exact le_mul_of_one_le_right hPnn (transfer_S_ge_one g _)
      · exact zero_le
    · have hΦZ : Φ Z = 0 := if_neg hJ
      rw [hΦZ, mul_zero, Set.indicator_apply]
      split_ifs
      · simp [hΦZ]
      · exact zero_le
  -- the first Cauchy-Schwarz factor, via `pm_positions` and `l2_bound`
  have hA2 : ∫⁻ Z, f Z ^ (2:ℝ) ∂initialLaw g β ρ N ≤ ENNReal.ofReal C2 := by
    have hF : Measurable (fun X : Fin N → Position g =>
        ENNReal.ofReal ((Pfun g s β a ρ X * Sfun g X) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hPm.mul (pmz_Sfun g N)).pow_const 2)
    have hcfg : Measurable (fun Z : Config g N => fun i => (Z i).1) := pmz_configPos g N
    calc ∫⁻ Z, f Z ^ (2:ℝ) ∂initialLaw g β ρ N
        = ∫⁻ Z, (fun X : Fin N → Position g =>
            ENNReal.ofReal ((Pfun g s β a ρ X * Sfun g X) ^ 2)) (fun i => (Z i).1)
            ∂initialLaw g β ρ N := by
          refine lintegral_congr fun Z => ?_
          simp only [hfdef, configPos]
          rw [ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg (tpp_Pfun_nonneg g s β a ρ _) (zero_le_one.trans (transfer_S_ge_one g _)))
            (by norm_num), Real.rpow_two]
          rfl
      _ = ∫⁻ X, ENNReal.ofReal ((Pfun g s β a ρ X * Sfun g X) ^ 2)
            ∂(initialLaw g β ρ N).map (fun Z : Config g N => fun i => (Z i).1) :=
          (lintegral_map hF hcfg).symm
      _ = ∫⁻ X, ENNReal.ofReal ((Pfun g s β a ρ X * Sfun g X) ^ 2)
            ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
          rw [PartitionProofs.pm_positions g hg Cρ hCρ β hβ ρ hρd N]
      _ ≤ ENNReal.ofReal C2 := hl2 ρ hρd N hN hN2
  -- the second factor, via the variance clause of `encounter_moments`
  have hB2 : ∫⁻ Z, Φ Z ^ (2:ℝ) ∂initialLaw g β ρ N ≤ ENNReal.ofReal (2 * Cm * (N:ℝ)^(-(1/2:ℝ))) := by
    have hpt2 : ∀ Z : Config g N, Φ Z ^ (2:ℝ) ≤ ‖encounterSpeed g b Z - m‖ₑ ^ 2 := by
      intro Z
      by_cases hJ : Jlive g Z = 0
      · have hΦZ : Φ Z = ENNReal.ofReal |encounterSpeed g b Z - m| := if_pos hJ
        rw [hΦZ, ENNReal.rpow_two, tj_enorm_abs]
      · have hΦZ : Φ Z = 0 := if_neg hJ
        rw [hΦZ]
        simp
    have hvar := (hmom ρ hρd N hN2 b hb hbu).2.2.1
    calc ∫⁻ Z, Φ Z ^ (2:ℝ) ∂initialLaw g β ρ N
        ≤ ∫⁻ Z, ‖encounterSpeed g b Z - m‖ₑ ^ 2 ∂initialLaw g β ρ N := lintegral_mono hpt2
      _ = ProbabilityTheory.evariance (fun Z : Config g N => encounterSpeed g b Z) (initialLaw g β ρ N) := rfl
      _ ≤ ENNReal.ofReal (Cm * (b + (N:ℝ) * b ^ 4)) := hvar
      _ ≤ ENNReal.ofReal (2 * Cm * (N:ℝ)^(-(1/2:ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsm := tj_small N (by omega) b hb hbu
          have := mul_le_mul_of_nonneg_left hsm hCm.le
          linarith
  -- Cauchy-Schwarz under `initialLaw`
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (initialLaw g β ρ N)
    (p := 2) (q := 2) Real.HolderConjugate.two_two hfm.aemeasurable hΦm.aemeasurable
  have hstep : ∫⁻ Z, Set.indicator {Y : Config g N | InstRestr g s Y}
        (fun Y => ENNReal.ofReal (Pfun g s β a ρ (configPos Y) *
          Real.exp (s.val * β * Jlive g Y)) * Φ Y) Z ∂initialLaw g β ρ N
      ≤ (∫⁻ Z, f Z ^ (2:ℝ) ∂initialLaw g β ρ N) ^ (1/(2:ℝ)) *
        (∫⁻ Z, Φ Z ^ (2:ℝ) ∂initialLaw g β ρ N) ^ (1/(2:ℝ)) :=
    (lintegral_mono hpt).trans hCS
  have hCte : 0 ≤ Ct * Real.exp (β * (M + Kfun M A t)) := by positivity
  have hC2' : 0 ≤ (C2:ℝ)^(1/2:ℝ) := by positivity
  have h2Cmu : 0 ≤ 2 * Cm * (N:ℝ)^(-(1/2:ℝ)) := by positivity
  have hu : (2 * Cm * (N:ℝ)^(-(1/2:ℝ)))^(1/2:ℝ) = (2*Cm)^(1/2:ℝ) * (N:ℝ)^(-(1/4:ℝ)) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le _),
      ← Real.rpow_mul hNpos.le]
    norm_num
  calc stoppedExpect g s β a ρ M A N t Φ
      ≤ ENNReal.ofReal (Ct * Real.exp (β * (M + Kfun M A t))) *
          ∫⁻ Z, Set.indicator {Y : Config g N | InstRestr g s Y}
            (fun Y => ENNReal.ofReal (Pfun g s β a ρ (configPos Y) *
              Real.exp (s.val * β * Jlive g Y)) * Φ Y) Z ∂initialLaw g β ρ N := h1
    _ ≤ ENNReal.ofReal (Ct * Real.exp (β * (M + Kfun M A t))) *
          ((∫⁻ Z, f Z ^ (2:ℝ) ∂initialLaw g β ρ N) ^ (1/(2:ℝ)) *
            (∫⁻ Z, Φ Z ^ (2:ℝ) ∂initialLaw g β ρ N) ^ (1/(2:ℝ))) :=
        mul_le_mul_of_nonneg_left hstep zero_le
    _ ≤ ENNReal.ofReal (Ct * Real.exp (β * (M + Kfun M A t))) *
          ((ENNReal.ofReal C2) ^ (1/(2:ℝ)) *
            (ENNReal.ofReal (2 * Cm * (N:ℝ)^(-(1/2:ℝ)))) ^ (1/(2:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul' (ENNReal.rpow_le_rpow hA2 (by norm_num))
          (ENNReal.rpow_le_rpow hB2 (by norm_num))) zero_le
    _ = ENNReal.ofReal ((Ct * (C2:ℝ)^(1/2:ℝ) * (2*Cm)^(1/2:ℝ)) *
          Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^(-(1/4:ℝ))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hC2.le (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg h2Cmu (by norm_num), ← ENNReal.ofReal_mul hC2',
          ← ENNReal.ofReal_mul hCte]
        congr 1
        rw [hu]
        ring


end ThermalChaos.PathsProofs
