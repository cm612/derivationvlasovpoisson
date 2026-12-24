module
public import ThermalChaos.Stop.Moments
public import ThermalChaos.Stop.Maxwell
public import ThermalChaos.Stop.Shared.ExitMarkov
public import ThermalChaos.Stop.Shared.SpeedBig
public import ThermalChaos.Stop.Shared.MarkPair
public import ThermalChaos.Stop.LossEst.RExitDet
public import ThermalChaos.Stop.Defs

/-! Gate E2b, block A.  Proof of `R_exit` (A11b, TeX L703-709, frozen in `Stop/Loss.lean`).
Plan lemma `R_exit_pointwise` (spatial part): `‖V_i‖ ≤ Σ_k |e_k·V_i|`, `velocity_integration` (2) with
`d = e_k` at particle `i` (`3N` terms), Cauchy-Schwarz with `l2_bound` and `RowEstimate (2)`.
Assembly `R_exit_proof`: `R_exit_det_proof` (deterministic crossing) and `exit_markov_of`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- The coordinate vector `e_k` of `Pos = ℝ³`. -/
noncomputable def rexitE (k : Fin 3) : Pos := EuclideanSpace.single k (1:ℝ)

/-- The direction field `d_i = e_k` at particle `i` and `0` elsewhere. -/
noncomputable def rexitD {N : ℕ} (i : Fin N) (k : Fin 3) : Fin N → Pos :=
  fun j => if j = i then rexitE k else 0

/-- Indicator of `{R > 50}` as a function of positions. -/
noncomputable def rexitY (g : Geometry) (a : ℝ) {N : ℕ} (X : Fin N → Position g) : ℝ≥0∞ :=
  Set.indicator {X : Fin N → Position g | 50 < Rval g a X} (fun _ => (1:ℝ≥0∞)) X

theorem rexit_norm_le (v : Pos) : ‖v‖ ≤ ∑ k : Fin 3, |inner ℝ (rexitE k) v| := by
  have he : ∀ k : Fin 3, inner ℝ (rexitE k) v = v k := fun k => by
    simp [rexitE, EuclideanSpace.inner_single_left]
  simp only [he]
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2), sq_abs (v 0), sq_abs (v 1), sq_abs (v 2),
    mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)),
    mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]

theorem rexit_inner_sum {N : ℕ} (i : Fin N) (k : Fin 3) (w : Fin N → Pos) :
    ∑ j, inner ℝ (rexitD i k j) (w j) = inner ℝ (rexitE k) (w i) := by
  unfold rexitD
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem rexit_D_norm {N : ℕ} (i : Fin N) (k : Fin 3) : ∑ j, ‖rexitD i k j‖ ^ 2 = 1 := by
  unfold rexitD
  rw [Finset.sum_eq_single i]
  · simp [rexitE]
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Pointwise: the speed sum on `{R > 50}` is bounded by the sum over `(i,k)` of the components. -/
theorem rexit_speed_le (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ} (Z : Config g N) :
    speedOnBigR g a ρ Z ≤ ∑ i : Fin N, ∑ k : Fin 3,
      ENNReal.ofReal |∑ j, inner ℝ (rexitD i k j) (Z j).2| * rexitY g a (configPos Z) := by
  have hsum : ∀ i k, |∑ j, inner ℝ (rexitD i k j) (Z j).2| = |inner ℝ (rexitE k) (Z i).2| :=
    fun i k => by rw [rexit_inner_sum]
  simp only [hsum]
  unfold speedOnBigR rexitY
  by_cases h : 50 < Rval g a (configPos Z)
  · rw [if_pos h, Set.indicator_of_mem (show configPos Z ∈ {X : Fin N → Position g | 50 < Rval g a X} from h)]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (rexit_norm_le _)
  · rw [if_neg h]
    exact zero_le

theorem rexit_Y_meas (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (N : ℕ) : Measurable (rexitY g a (N := N)) := by
  unfold rexitY
  exact measurable_const.indicator (measurableSet_lt measurable_const (Rval_meas g hg a ha ha' N))

/-- Measurability of the speed on `{R > 50}` on configurations. -/
theorem rexit_speed_meas (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (ρ : Position g → ℝ) (N : ℕ) : Measurable (speedOnBigR g a ρ (N := N)) := by
  have hX : Measurable (configPos : Config g N → Fin N → Position g) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).fst
  have hR : Measurable (fun Z : Config g N => Rval g a (configPos Z)) :=
    (Rval_meas g hg a ha ha' N).comp hX
  have hV (i : Fin N) : Measurable (fun Z : Config g N => (Z i).2) :=
    measurable_snd.comp (measurable_pi_apply i)
  unfold speedOnBigR
  exact Measurable.ite (measurableSet_lt measurable_const hR)
    (Finset.measurable_sum _ fun i _ => ENNReal.measurable_ofReal.comp (hV i).norm) measurable_const

/-- Linearity of `stoppedExpect` over a finite sum of measurable integrands. -/
theorem rexit_se_sum (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ)
    (M A : ℝ) (N : ℕ) (hN : 2 ≤ N) (t : ℝ)
    (hτ : Measurable (stopTime g s a ρ M A (N := N)))
    {ι : Type*} (S : Finset ι) (Φ : ι → Config g N → ℝ≥0∞) (hΦ : ∀ α, Measurable (Φ α)) :
    stoppedExpect g s β a ρ M A N t (fun Z => ∑ α ∈ S, Φ α Z) =
      ∑ α ∈ S, stoppedExpect g s β a ρ M A N t (Φ α) := by
  have hflow : Measurable (fun Z : Config g N => liveFlow g s t Z) :=
    ((FlowProofs.flow_measurable_proof g hg s N hN).2.1).comp (measurable_const.prodMk measurable_id)
  have hS : MeasurableSet {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} :=
    measurableSet_lt measurable_const hτ
  unfold stoppedExpect
  have key : ∀ Z : Config g N,
      Set.indicator {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z}
        (fun Z => ∑ α ∈ S, Φ α (liveFlow g s t Z)) Z =
      ∑ α ∈ S, Set.indicator {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z}
        (fun Z => Φ α (liveFlow g s t Z)) Z := by
    intro Z
    by_cases h : ENNReal.ofReal t < stopTime g s a ρ M A Z
    · simp [h]
    · simp [h]
  simp_rw [key]
  rw [lintegral_finsetSum]
  intro α _
  exact ((hΦ α).comp hflow).indicator hS

/-- Monotonicity of `stoppedExpect` in the integrand. -/
theorem rexit_se_mono (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) (M A : ℝ) (N : ℕ)
    (t : ℝ) (Φ Ψ : Config g N → ℝ≥0∞) (h : ∀ Z, Φ Z ≤ Ψ Z) :
    stoppedExpect g s β a ρ M A N t Φ ≤ stoppedExpect g s β a ρ M A N t Ψ := by
  unfold stoppedExpect
  refine lintegral_mono fun Z => ?_
  by_cases hZ : ENNReal.ofReal t < stopTime g s a ρ M A Z
  · simp only [Set.indicator_of_mem (show Z ∈ {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} from hZ)]
    exact h _
  · simp only [Set.indicator_of_notMem (show Z ∉ {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} from hZ)]
    exact le_rfl

theorem rexit_cs {α : Type*} [MeasurableSpace α] (μ : Measure α) (f g : α → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, f x * g x ∂μ ≤ (∫⁻ x, f x ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ)) * (∫⁻ x, g x ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ)) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable hg.aemeasurable

theorem rexit_dist_pos_meas (g : Geometry) : Measurable (fun p : Pos × Pos => distance g p.1 p.2) := by
  have h := (GreenProofs.geometry_facts_proof).2.2.2.2.2.2.2.2.1
  exact (h g).measurable

theorem rexit_Sfun_meas (g : Geometry) (N : ℕ) : Measurable (Sfun g : (Fin N → Position g) → ℝ) := by
  have hd (i j : Fin N) : Measurable (fun X : Fin N → Position g => distance g (X i).val (X j).val) := by
    have hc (k : Fin N) : Measurable (fun X : Fin N → Position g => (X k).val) :=
      measurable_subtypeVal.comp (measurable_pi_apply k)
    have hpair : Measurable (fun X : Fin N → Position g => ((X i).val, (X j).val)) :=
      (hc i).prodMk (hc j)
    exact Measurable.comp (g := fun p : Pos × Pos => distance g p.1 p.2)
      (f := fun X : Fin N → Position g => ((X i).val, (X j).val)) (rexit_dist_pos_meas g) hpair
  unfold Sfun
  refine measurable_const.max (Measurable.iSup fun i => Measurable.iSup fun j => ?_)
  by_cases hij : i < j
  · simp only [hij, if_true]
    exact measurable_const.div (hd i j)
  · simp only [hij, if_false]
    exact measurable_const

theorem rexit_PS_nonneg (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) : 0 ≤ Pfun g s β a ρ X * Sfun g X := by
  refine mul_nonneg ?_ (le_trans zero_le_one (le_max_left _ _))
  unfold Pfun
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem rexit_F_meas (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    {N : ℕ} (i : Fin N) (k : Fin 3) :
    Measurable (fun Z : Config g N => ENNReal.ofReal |∑ j, inner ℝ (rexitD i k j) (Z j).2| *
      rexitY g a (N := N) (configPos Z)) := by
  have hX : Measurable (configPos : Config g N → Fin N → Position g) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).fst
  have hterm (j : Fin N) : Measurable (fun Z : Config g N => inner ℝ (rexitD i k j) (Z j).2) := by
    have hv : Measurable (fun Z : Config g N => (Z j).2) := measurable_snd.comp (measurable_pi_apply j)
    exact Measurable.const_inner hv
  have hin : Measurable (fun Z : Config g N => ∑ j, inner ℝ (rexitD i k j) (Z j).2) :=
    Finset.measurable_sum _ fun j _ => hterm j
  have habs : Measurable (fun Z : Config g N => ENNReal.ofReal |∑ j, inner ℝ (rexitD i k j) (Z j).2|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hin)
  have hYc : Measurable (fun Z : Config g N => rexitY g a (N := N) (configPos Z)) :=
    (rexit_Y_meas g hg a ha ha' N).comp hX
  exact habs.mul hYc

/-- The `L²`-bound of `R_exit`: `∫ (P S) 1_{R>50} ≤ C N^{-15}` (Cauchy-Schwarz, `l2_bound`, `RowEstimate (2)`). -/
theorem rexit_term (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X) * rexitY g a (N := N) X
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C * (N:ℝ)^(-15 : ℝ)) := by
  obtain ⟨C2, hC2, N2, hl2⟩ := l2_bound g hg s β Cρ a hβ hCρ hrow
  obtain ⟨Cr, hCr, N3, hr2⟩ := hrow.2.2.2.1
  refine ⟨C2 ^ (1/2 : ℝ) * Cr ^ (1/2 : ℝ), by positivity, max N2 N3, fun ρ hρ N hN hN2 => ?_⟩
  have hN2' : N2 ≤ N := le_trans (le_max_left _ _) hN
  have hN3' : N3 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  set μ := Measure.pi fun _ : Fin N => mu g ρ with hμ
  have hK : Measurable (hKernel g a N) := (hKernel_meas_even g hg a ha ha' N).1
  have hPS : Measurable (fun X : Fin N → Position g => Pfun g s β a ρ X * Sfun g X) :=
    (Pfun_meas_of g s β Cρ a ρ hρ N hK).mul (rexit_Sfun_meas g N)
  have hY := rexit_Y_meas g hg a ha ha' N
  have hcs := rexit_cs μ (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X)) (rexitY g a (N := N))
    (ENNReal.measurable_ofReal.comp hPS) hY
  have h1 : ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X) ^ (2:ℝ) ∂μ ≤ ENNReal.ofReal C2 := by
    calc ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X) ^ (2:ℝ) ∂μ
        = ∫⁻ X, ENNReal.ofReal ((Pfun g s β a ρ X * Sfun g X) ^ 2) ∂μ := by
          refine lintegral_congr fun X => ?_
          rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast,
            ENNReal.ofReal_pow (rexit_PS_nonneg g s β a ρ X)]
      _ ≤ ENNReal.ofReal C2 := hl2 ρ hρ N hN2' hN2
  have hY2 : ∀ X, rexitY g a (N := N) X ^ (2:ℝ) = rexitY g a (N := N) X := by
    intro X
    simp only [rexitY, Set.indicator_apply]
    split_ifs <;> norm_num
  have hYint : ∫⁻ X, rexitY g a (N := N) X ∂μ = μ {X : Fin N → Position g | 50 < Rval g a X} := by
    unfold rexitY
    rw [lintegral_indicator_const (measurableSet_lt measurable_const (Rval_meas g hg a ha ha' N)), one_mul]
  have h2 : ∫⁻ X, rexitY g a (N := N) X ^ (2:ℝ) ∂μ ≤ ENNReal.ofReal (Cr * (N:ℝ)^(-30 : ℝ)) := by
    rw [lintegral_congr hY2, hYint]
    exact hr2 ρ hρ N hN3' hN2
  calc ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X) * rexitY g a (N := N) X ∂μ
      ≤ (∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X) ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ)) *
          (∫⁻ X, rexitY g a (N := N) X ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ)) := hcs
    _ ≤ (ENNReal.ofReal C2) ^ (1 / (2:ℝ)) * (ENNReal.ofReal (Cr * (N:ℝ)^(-30 : ℝ))) ^ (1 / (2:ℝ)) :=
        mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num)) (ENNReal.rpow_le_rpow h2 (by norm_num))
    _ = ENNReal.ofReal (C2 ^ (1/2 : ℝ) * (Cr * (N:ℝ)^(-30 : ℝ)) ^ (1/2 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hC2.le (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (C2 ^ (1/2 : ℝ) * Cr ^ (1/2 : ℝ) * (N:ℝ)^(-15 : ℝ)) := by
        congr 1
        rw [Real.mul_rpow hCr.le (by positivity), ← Real.rpow_mul hNpos.le]
        norm_num
        ring

theorem rexit_sum_const (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∑ _i : Fin N, ∑ _k : Fin 3, ENNReal.ofReal x = ENNReal.ofReal ((N:ℝ) * (3 * x)) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The `(i,k)` summand of the speed bound: `|e_k·V_i| 1_{R>50}`, written as a function of the configuration. -/
noncomputable def rexitF (g : Geometry) (a : ℝ) {N : ℕ} (i : Fin N) (k : Fin 3) (Z : Config g N) : ℝ≥0∞ :=
  ENNReal.ofReal |∑ j, inner ℝ (rexitD i k j) (Z j).2| * rexitY g a (N := N) (configPos Z)

theorem rexit_F_meas' (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    {N : ℕ} (i : Fin N) (k : Fin 3) : Measurable (rexitF g a i k) :=
  rexit_F_meas g hg a ha ha' i k

/-- Spatial part of `R_exit` (plan lemma `R_exit_pointwise`): `E_{M,t}(1_{R>50} Σ‖V_i‖) ≤ C e^{β(M+K)} N^{-14}`.
`‖V_i‖ ≤ Σ_k |e_k·V_i|`; each `(i,k)` term is `velocity_integration` (2) with `d = e_k` at `i`
(`|d| = 1`), bounded by `rexit_term`; `3N` terms. -/
theorem R_exit_pointwise (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t (speedOnBigR g a ρ) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^(-14 : ℝ)) := by
  obtain ⟨Cv, hCv, hvi⟩ := velocity_integration g hg s β Cρ hβ hCρ
  obtain ⟨N1, hv⟩ := hvi a hrow.1 hrow.2.1
  obtain ⟨C3, hC3, N4, hc3⟩ := rexit_term g hg s β Cρ a hβ hCρ hrow
  refine ⟨3 * Cv * C3, by positivity, max N1 N4, fun ρ heq N hN hN2 M A hM hA t ht => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN4 : N4 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  have hτ := (stopTime_facts g hg s Cρ a hCρ ha ha' ρ heq.density N hN2 A hA).2.2.2.1 M
  have hterm : ∀ (i : Fin N) (k : Fin 3),
      stoppedExpect g s β a ρ M A N t (rexitF g a i k) ≤
        ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t)) * (C3 * (N:ℝ)^(-15 : ℝ))) := by
    intro i k
    have hvk := (hv ρ heq N hN1 hN2 M A hM hA t ht).2 (rexitY g a (N := N)) (fun _ => rexitD i k)
      (rexit_Y_meas g hg a ha ha' N) measurable_const
    refine hvk.trans ?_
    have hsq : Real.sqrt (∑ j, ‖rexitD i k j‖^2) = 1 := by
      simp only [rexit_D_norm, Real.sqrt_one]
    have hint : ∫⁻ X, Set.indicator {X : Fin N → Position g | ¬ TwoClosePairs g X}
        (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
          Real.sqrt (∑ j, ‖(fun _ : (Fin N → Position g) => rexitD i k) X j‖^2)) * rexitY g a (N := N) X)
        X ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
        ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X) * rexitY g a (N := N) X
          ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
      refine lintegral_mono fun X => ?_
      simp only [hsq, mul_one]
      unfold Set.indicator
      split_ifs <;> simp
    calc ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) *
          ∫⁻ X, Set.indicator {X : Fin N → Position g | ¬ TwoClosePairs g X}
            (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
              Real.sqrt (∑ j, ‖(fun _ : (Fin N → Position g) => rexitD i k) X j‖^2)) * rexitY g a (N := N) X)
            X ∂(Measure.pi fun _ : Fin N => mu g ρ)
        ≤ ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) *
          ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X) * rexitY g a (N := N) X
            ∂(Measure.pi fun _ : Fin N => mu g ρ) := by gcongr
      _ ≤ ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) *
          ENNReal.ofReal (C3 * (N:ℝ)^(-15 : ℝ)) :=
          by gcongr; exact hc3 ρ heq.density N hN4 hN2
      _ = ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t)) * (C3 * (N:ℝ)^(-15 : ℝ))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  have hmeasF (i : Fin N) (k : Fin 3) : Measurable (rexitF g a i k) := rexit_F_meas' g hg a ha ha' i k
  have hsum1 : stoppedExpect g s β a ρ M A N t (fun Z => ∑ i : Fin N, ∑ k : Fin 3, rexitF g a i k Z) =
      ∑ i : Fin N, stoppedExpect g s β a ρ M A N t (fun Z => ∑ k : Fin 3, rexitF g a i k Z) :=
    rexit_se_sum g hg s β a ρ M A N hN2 t hτ Finset.univ (fun i Z => ∑ k : Fin 3, rexitF g a i k Z)
      (fun i => Finset.measurable_sum _ fun k _ => hmeasF i k)
  have hsum2 (i : Fin N) : stoppedExpect g s β a ρ M A N t (fun Z => ∑ k : Fin 3, rexitF g a i k Z) =
      ∑ k : Fin 3, stoppedExpect g s β a ρ M A N t (rexitF g a i k) :=
    rexit_se_sum g hg s β a ρ M A N hN2 t hτ Finset.univ (fun k Z => rexitF g a i k Z)
      (fun k => hmeasF i k)
  have hmono : stoppedExpect g s β a ρ M A N t (speedOnBigR g a ρ) ≤
      stoppedExpect g s β a ρ M A N t (fun Z => ∑ i : Fin N, ∑ k : Fin 3, rexitF g a i k Z) :=
    rexit_se_mono g s β a ρ M A N t _ _ (fun Z => rexit_speed_le g a ρ Z)
  refine hmono.trans ?_
  rw [hsum1]
  have hbound : ∀ i : Fin N, stoppedExpect g s β a ρ M A N t (fun Z => ∑ k : Fin 3, rexitF g a i k Z) ≤
      ∑ _k : Fin 3, ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t)) * (C3 * (N:ℝ)^(-15 : ℝ))) := by
    intro i
    rw [hsum2 i]
    exact Finset.sum_le_sum fun k _ => hterm i k
  refine (Finset.sum_le_sum fun i _ => hbound i).trans ?_
  have hpow : (N:ℝ) * (N:ℝ)^(-15 : ℝ) = (N:ℝ)^(-14 : ℝ) := by
    rw [show (-14:ℝ) = 1 + (-15) by norm_num, Real.rpow_add hNpos, Real.rpow_one]
  have hX : 0 ≤ Cv * Real.exp (β * (M + Kfun M A t)) * (C3 * (N:ℝ)^(-15 : ℝ)) := by positivity
  rw [rexit_sum_const N _ hX]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hre : (N:ℝ) * (3 * (Cv * Real.exp (β * (M + Kfun M A t)) * (C3 * (N:ℝ)^(-15 : ℝ)))) =
      3 * Cv * C3 * Real.exp (β * (M + Kfun M A t)) * ((N:ℝ) * (N:ℝ)^(-15 : ℝ)) := by ring
  rw [hre, hpow]

theorem rexit_rpow_bound (N : ℕ) (hN : 2 ≤ N) : (N:ℝ)^2 * (N:ℝ)^(-14 : ℝ) ≤ 1 / N := by
  have hpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  calc (N:ℝ)^2 * (N:ℝ)^(-14 : ℝ) = (N:ℝ)^(-12 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
        norm_num
    _ ≤ (N:ℝ)^(-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = 1 / N := by rw [Real.rpow_neg_one, one_div]

/-- `R_exit` (A11b, frozen statement in `Stop/Loss.lean`): exit through `R ≥ 100` costs `≤ C(1+T)e^{CMe^{AT}}/N`.
Assembly: `exit_markov_of` with `ψ = speedOnBigR`, `c = 50/(C N²)` (`R_exit_det_proof`), then the time integral of
`R_exit_pointwise` over `[0,T]` with `β(M + K(t)) ≤ 3βM e^{AT}`, and `N² N^{-14} = N^{-12} ≤ 1/N`. -/
theorem R_exit_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N (exitEvent g s a ρ M A T N
            (fun _ Y => 100 ≤ Rval g a (configPos Y))) ≤
          ENNReal.ofReal (timeWeight C M A T / N) := by
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  obtain ⟨Cd, hCd, hdet⟩ := R_exit_det_proof g hg s
  obtain ⟨N2, hd⟩ := hdet a ha ha'
  obtain ⟨Cp, hCp, N1, hp⟩ := R_exit_pointwise g hg s β Cρ a hβ hCρ hrow
  set C : ℝ := Cp * Cd / 50 + 3 * β with hCdef
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, max N1 N2, fun T hT ρ heq N hN hN2 M hM => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hM0 : 0 ≤ M := by linarith
  have hτ := (stopTime_facts g hg s Cρ a hCρ ha ha' ρ heq.density N hN2 A hA).2.2.2.1 M
  have hψ : Measurable (fun p : ℝ × Config g N => (fun _ : ℝ => speedOnBigR g a ρ (N := N)) p.1 p.2) :=
    (rexit_speed_meas g hg a ha ha' ρ N).comp measurable_snd
  have h1 := exit_markov_of g hg s β Cρ a hCρ hβ ha ha' ρ heq N hN2 M A T hA
    (fun _ => speedOnBigR g a ρ (N := N)) hψ
    (exitEvent g s a ρ M A T N (fun _ Y => 100 ≤ Rval g a (configPos Y)))
    (ENNReal.ofReal (50 / (Cd * (N:ℝ)^2))) hτ
    (fun Z hZ => by
      obtain ⟨t, ht0, htT, hτt, hc⟩ := hd N hN2' hN2 ρ M A T Z hZ
      exact ⟨t, ht0, htT, hτt, hc⟩)
  set E3 : ℝ := Real.exp (3 * β * M * Real.exp (A * T)) with hE3def
  set K1 : ℝ := Cp * E3 * (N:ℝ)^(-14 : ℝ) with hK1def
  have hK1 : 0 ≤ K1 := by positivity
  have hKle : ∀ t : ℝ, 0 ≤ t → t ≤ T → β * (M + Kfun M A t) ≤ 3 * β * M * Real.exp (A * T) := by
    intro t ht0 htT
    have hexp : Real.exp (A * t) ≤ Real.exp (A * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT hA)
    have hKt : Kfun M A t ≤ 2 * M * Real.exp (A * T) := by
      unfold Kfun
      have := mul_le_mul_of_nonneg_left hexp (by linarith : (0:ℝ) ≤ 2 * M)
      linarith
    have hMW : M ≤ M * Real.exp (A * T) := by nlinarith [Real.one_le_exp (mul_nonneg hA hT)]
    nlinarith [mul_le_mul_of_nonneg_left hMW hβ.le, mul_le_mul_of_nonneg_left hKt hβ.le]
  have hint : ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (speedOnBigR g a ρ) ≤
      ∫⁻ _t in Icc 0 T, ENNReal.ofReal K1 := by
    refine setLIntegral_mono measurable_const (fun t ht => ?_)
    refine (hp ρ heq N hN1 hN2 M A hM (hA) t ht.1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hex : Real.exp (β * (M + Kfun M A t)) ≤ E3 :=
      Real.exp_le_exp.2 (hKle t ht.1 ht.2)
    have hQ : 0 ≤ (N:ℝ)^(-14 : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex hCp.le) hQ
    simpa [hK1def, mul_assoc] using this
  have hconst : ∫⁻ _t in Icc 0 T, ENNReal.ofReal K1 = ENNReal.ofReal K1 * ENNReal.ofReal T := by
    rw [setLIntegral_const, Real.volume_Icc, sub_zero]
  have hd0 : (0:ℝ) < 50 / (Cd * (N:ℝ)^2) := by positivity
  have hP : initialLaw g β ρ N (exitEvent g s a ρ M A T N (fun _ Y => 100 ≤ Rval g a (configPos Y))) ≤
      ENNReal.ofReal (1 / (50 / (Cd * (N:ℝ)^2)) * (K1 * T)) := by
    calc initialLaw g β ρ N (exitEvent g s a ρ M A T N (fun _ Y => 100 ≤ Rval g a (configPos Y)))
        = ENNReal.ofReal (1 / (50 / (Cd * (N:ℝ)^2))) *
            (ENNReal.ofReal (50 / (Cd * (N:ℝ)^2)) *
              initialLaw g β ρ N (exitEvent g s a ρ M A T N (fun _ Y => 100 ≤ Rval g a (configPos Y)))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hd0.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (1 / (50 / (Cd * (N:ℝ)^2))) *
            (ENNReal.ofReal K1 * ENNReal.ofReal T) := by
          exact mul_le_mul_of_nonneg_left (h1.trans (hint.trans hconst.le)) (by positivity)
      _ = ENNReal.ofReal (1 / (50 / (Cd * (N:ℝ)^2)) * (K1 * T)) := by
          rw [← ENNReal.ofReal_mul hK1, ← ENNReal.ofReal_mul (by positivity)]
  have hE3EC : E3 ≤ Real.exp (C * M * Real.exp (A * T)) := by
    rw [hE3def]
    refine Real.exp_le_exp.2 ?_
    have hMe : 0 ≤ M * Real.exp (A * T) := mul_nonneg hM0 (Real.exp_pos _).le
    have h3 : 3 * β ≤ C := by rw [hCdef]; nlinarith [mul_pos hCp hCd]
    nlinarith [mul_le_mul_of_nonneg_right h3 hMe]
  have hCcoef : Cp * Cd / 50 ≤ C := by rw [hCdef]; nlinarith [mul_pos hβ hβ]
  have hX : Cp * Cd / 50 * E3 * T ≤ C * Real.exp (C * M * Real.exp (A * T)) * (1 + T) := by
    have hE3pos : 0 ≤ E3 := (Real.exp_pos _).le
    have hEC : 0 ≤ C * Real.exp (C * M * Real.exp (A * T)) := by positivity
    have h1' : Cp * Cd / 50 * E3 ≤ C * Real.exp (C * M * Real.exp (A * T)) :=
      mul_le_mul hCcoef hE3EC hE3pos hC0.le
    exact mul_le_mul h1' (by linarith) hT hEC
  have hreal : 1 / (50 / (Cd * (N:ℝ)^2)) * (K1 * T) ≤ timeWeight C M A T / N := by
    have hpos : (0:ℝ) < 1 / N := by positivity
    calc 1 / (50 / (Cd * (N:ℝ)^2)) * (K1 * T)
        = (Cp * Cd / 50 * E3 * T) * ((N:ℝ)^2 * (N:ℝ)^(-14 : ℝ)) := by
          rw [hK1def]
          field_simp
      _ ≤ (Cp * Cd / 50 * E3 * T) * (1 / N) :=
          mul_le_mul_of_nonneg_left (rexit_rpow_bound N hN2) (by positivity)
      _ ≤ (C * Real.exp (C * M * Real.exp (A * T)) * (1 + T)) * (1 / N) :=
          mul_le_mul_of_nonneg_right hX hpos.le
      _ = timeWeight C M A T / N := by
          unfold timeWeight
          ring
  exact hP.trans (ENNReal.ofReal_le_ofReal hreal)

end ThermalChaos.StopProofs
