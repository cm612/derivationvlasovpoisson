module

public import ThermalChaos.Paths.Tagged.JumpPos
public import ThermalChaos.Paths.Tagged.JumpZero
public import ThermalChaos.Paths.Transfer.Assembly
public import ThermalChaos.Paths.Encounters.Moments

/-! Assembly of `tagged_transfer` (TeX L870-886).  Decomposition on the common level:
`E(Y(Z_t)) <= E Y + 1_{J=0}|Y - E Y| + 1_{J>0} Y`, with `E Y <= C N b^2`
(`encounter_moments`), the `J = 0` part `N^{1/12} N^{-1/4}` (`tj_zero_part`) and the `J > 0`
part `N^{1/12} b` (`tj_part_b`), with `b <= N^{-1/2}`.  Helpers `tj_`. -/

@[expose] public section

namespace ThermalChaos.PathsProofs
open ThermalChaos StopProofs MeasureTheory Set
open scoped ENNReal

theorem tagged_transfer_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∀ t ∈ Icc 0 T, ∀ b : ℝ, 0 < b → b ≤ (N:ℝ)^(-(1/2 : ℝ)) →
          ∫⁻ Z in commonLevel g s a ρ A T N (Mstar κ N),
              ENNReal.ofReal (encounterSpeed g b (liveFlow g s t Z)) ∂initialLaw g β ρ N ≤
            ENNReal.ofReal (C * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6 : ℝ)))) := by
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  refine ⟨1/(12*(β*(1+2*Real.exp (A*T)))), by positivity, ?_⟩
  intro κ hκ hκb
  obtain ⟨NM, hNM⟩ := transfer_Mstar_large κ hκ
  obtain ⟨Ca, hCa, Na, hza⟩ := tj_zero_part g hg s β Cρ a hβ hCρ hrow
  obtain ⟨Cb, hCb, Nb, hpb⟩ := tj_part_b g hg s β Cρ a hβ hCρ hrow
  obtain ⟨Cv, hCv, hmom⟩ := encounter_moments_proof g hg β Cρ hβ hCρ
  refine ⟨Cv + Ca + Cb, by positivity, max NM (max Na (max Nb 16)), ?_⟩
  intro ρ heq N hN hN2 t ht b hb hbu
  have hNM' : NM ≤ N := by omega
  have hNa : Na ≤ N := by omega
  have hNb : Nb ≤ N := by omega
  have hN16 : 16 ≤ N := by omega
  have hM : 1 ≤ Mstar κ N := hNM N hNM'
  have hρd := heq.density
  have hNpos : (0:ℝ) < N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hN1 : (1:ℝ) ≤ N := by
    have : (16:ℝ) ≤ N := by exact_mod_cast hN16
    linarith
  -- `b <= 1/4` since `N >= 16`
  have hb4 : b ≤ 1/4 := by
    have h16 : (4:ℝ) ≤ (N:ℝ)^(1/2:ℝ) := by
      calc (4:ℝ) = (16:ℝ)^(1/2:ℝ) := by
            rw [show (16:ℝ) = 4^2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ (N:ℝ)^(1/2:ℝ) := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN16) (by norm_num)
    have hinv : (N:ℝ)^(-(1/2:ℝ)) ≤ 1/4 := by
      rw [Real.rpow_neg hNpos.le]
      calc ((N:ℝ)^(1/2:ℝ))⁻¹ ≤ (4:ℝ)⁻¹ := inv_anti₀ (by norm_num) h16
        _ = 1/4 := by norm_num
    linarith
  set M := Mstar κ N with hMdef
  have hstop := StopProofs.stopTime_facts_proof g hg s Cρ a hCρ ha ha' ρ hρd N hN2 A hA
  have hGm : MeasurableSet (commonLevel g s a ρ A T N M) :=
    measurableSet_lt measurable_const (hstop.2.2.2.1 M)
  have hflow : Measurable (fun Z : Config g N => liveFlow g s t Z) :=
    (FlowProofs.flow_measurable_proof g hg s N hN2).2.1.comp (measurable_const.prodMk measurable_id)
  haveI : IsProbabilityMeasure (initialLaw g β ρ N) :=
    (FlowProofs.laws_probability_proof g hg s β Cρ hβ hCρ ρ heq N hN2).1
  set m : ℝ := ∫ Z, encounterSpeed g b Z ∂initialLaw g β ρ N with hm
  have hm0 : 0 ≤ m := integral_nonneg (fun Z => tj_speed_nonneg g N b hb Z)
  set Φ : Config g N → ℝ≥0∞ := fun W => if Jlive g W = 0 then
    ENNReal.ofReal |encounterSpeed g b W - m| else 0 with hΦdef
  set Ψ : Config g N → ℝ≥0∞ := fun W => if 0 < Jlive g W then
    ENNReal.ofReal (encounterSpeed g b W) else 0 with hΨdef
  have hJ0 : MeasurableSet {W : Config g N | Jlive g W = 0} :=
    measurableSet_eq_fun (pmz_Jlive g N) measurable_const
  have hJp : MeasurableSet {W : Config g N | 0 < Jlive g W} :=
    measurableSet_lt measurable_const (pmz_Jlive g N)
  have hΦm : Measurable Φ :=
    Measurable.ite hJ0
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((tj_speed_meas g N b).sub_const m)))
      measurable_const
  have hΨm : Measurable Ψ :=
    Measurable.ite hJp (ENNReal.measurable_ofReal.comp (tj_speed_meas g N b)) measurable_const
  -- pointwise decomposition
  have hpt : ∀ W : Config g N,
      ENNReal.ofReal (encounterSpeed g b W) ≤ ENNReal.ofReal m + Φ W + Ψ W := by
    intro W
    by_cases hJ : Jlive g W = 0
    · have h1 : Φ W = ENNReal.ofReal |encounterSpeed g b W - m| := if_pos hJ
      have h2 : Ψ W = 0 := if_neg (by rw [hJ]; exact lt_irrefl _)
      rw [h1, h2, add_zero, ← ENNReal.ofReal_add hm0 (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (encounterSpeed g b W - m)])
    · have h1 : Φ W = 0 := if_neg hJ
      have hpos : 0 < Jlive g W := lt_of_le_of_ne (tj_Jlive_nonneg g N W) (Ne.symm hJ)
      have h2 : Ψ W = ENNReal.ofReal (encounterSpeed g b W) := if_pos hpos
      rw [h1, h2, add_zero]
      exact le_add_self
  have hsplit : ∫⁻ Z in commonLevel g s a ρ A T N M,
        (ENNReal.ofReal m + Φ (liveFlow g s t Z) + Ψ (liveFlow g s t Z)) ∂initialLaw g β ρ N
      = (∫⁻ Z in commonLevel g s a ρ A T N M, ENNReal.ofReal m ∂initialLaw g β ρ N)
        + (∫⁻ Z in commonLevel g s a ρ A T N M, Φ (liveFlow g s t Z) ∂initialLaw g β ρ N)
        + ∫⁻ Z in commonLevel g s a ρ A T N M, Ψ (liveFlow g s t Z) ∂initialLaw g β ρ N := by
    have hΨf : Measurable (fun Z : Config g N => Ψ (liveFlow g s t Z)) := hΨm.comp hflow
    have hΦf : Measurable (fun Z : Config g N => Φ (liveFlow g s t Z)) := hΦm.comp hflow
    rw [lintegral_add_right _ hΨf, lintegral_add_left measurable_const]
  -- the constant part
  have hmeanle : ENNReal.ofReal m ≤ ∫⁻ Z, ENNReal.ofReal (encounterSpeed g b Z) ∂initialLaw g β ρ N := by
    by_cases hint : Integrable (fun Z => encounterSpeed g b Z) (initialLaw g β ρ N)
    · rw [hm, ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun Z => tj_speed_nonneg g N b hb Z)]
    · rw [hm, integral_undef hint, ENNReal.ofReal_zero]
      exact zero_le
  have hc1 : ∫⁻ Z in commonLevel g s a ρ A T N M, ENNReal.ofReal m ∂initialLaw g β ρ N
      ≤ ENNReal.ofReal (Cv * N * b^2) := by
    rw [setLIntegral_const]
    refine (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _) |>.trans ?_
    exact hmeanle.trans ((hmom ρ hρd N hN2 b hb hbu).1)
  -- the J = 0 part
  have hc2 : ∫⁻ Z in commonLevel g s a ρ A T N M, Φ (liveFlow g s t Z) ∂initialLaw g β ρ N
      ≤ ENNReal.ofReal (Ca * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^(-(1/4:ℝ))) :=
    (transfer_restrict_le_stopped g s β a ρ A T M N t ht.2 hGm Φ).trans
      (hza ρ heq N hNa hN2 M A hM hA t ht.1 b hb hbu)
  -- the J > 0 part
  have hc3 : ∫⁻ Z in commonLevel g s a ρ A T N M, Ψ (liveFlow g s t Z) ∂initialLaw g β ρ N
      ≤ ENNReal.ofReal (Cb * Real.exp (β * (M + Kfun M A t)) * b) :=
    (transfer_restrict_le_stopped g s β a ρ A T M N t ht.2 hGm Ψ).trans
      (hpb ρ heq N hNb hN2 M A hM hA t ht.1 b hb hb4)
  have hX : 0 ≤ (N:ℝ) * b^2 := by positivity
  have hY : 0 ≤ (N:ℝ)^(-(1/6:ℝ)) := by positivity
  have he : Real.exp (β * (M + Kfun M A t)) ≤ (N:ℝ)^(1/12:ℝ) :=
    transfer_Mstar_bound β A T κ hβ hA hT.le hκ hκb N hN2 t ht.2
  have hu : (N:ℝ)^(1/12:ℝ) * (N:ℝ)^(-(1/4:ℝ)) = (N:ℝ)^(-(1/6:ℝ)) := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hc2' : ENNReal.ofReal (Ca * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^(-(1/4:ℝ)))
      ≤ ENNReal.ofReal (Ca * (N:ℝ)^(-(1/6:ℝ))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : 0 ≤ (N:ℝ)^(-(1/4:ℝ)) := by positivity
    have h1 : Ca * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^(-(1/4:ℝ))
        ≤ Ca * ((N:ℝ)^(1/12:ℝ) * (N:ℝ)^(-(1/4:ℝ))) := by
      calc Ca * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^(-(1/4:ℝ))
          ≤ Ca * (N:ℝ)^(1/12:ℝ) * (N:ℝ)^(-(1/4:ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hCa.le) h0
        _ = Ca * ((N:ℝ)^(1/12:ℝ) * (N:ℝ)^(-(1/4:ℝ))) := by ring
    rw [hu] at h1
    exact h1
  have hc3' : ENNReal.ofReal (Cb * Real.exp (β * (M + Kfun M A t)) * b)
      ≤ ENNReal.ofReal (Cb * (N:ℝ)^(-(1/6:ℝ))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hbN : b ≤ (N:ℝ)^(-(1/2:ℝ)) := hbu
    have hr : (N:ℝ)^(1/12:ℝ) * (N:ℝ)^(-(1/2:ℝ)) = (N:ℝ)^(-(5/12:ℝ)) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hr2 : (N:ℝ)^(-(5/12:ℝ)) ≤ (N:ℝ)^(-(1/6:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    calc Cb * Real.exp (β * (M + Kfun M A t)) * b
        = Cb * (Real.exp (β * (M + Kfun M A t)) * b) := by ring
      _ ≤ Cb * ((N:ℝ)^(1/12:ℝ) * (N:ℝ)^(-(1/2:ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul he hbN hb.le (by positivity)) hCb.le
      _ = Cb * (N:ℝ)^(-(5/12:ℝ)) := by rw [hr]
      _ ≤ Cb * (N:ℝ)^(-(1/6:ℝ)) := mul_le_mul_of_nonneg_left hr2 hCb.le
  have hA1 : 0 ≤ Cv * N * b^2 := by positivity
  have hA2 : 0 ≤ Ca * (N:ℝ)^(-(1/6:ℝ)) := by positivity
  have hA3 : 0 ≤ Cb * (N:ℝ)^(-(1/6:ℝ)) := by positivity
  calc ∫⁻ Z in commonLevel g s a ρ A T N M,
        ENNReal.ofReal (encounterSpeed g b (liveFlow g s t Z)) ∂initialLaw g β ρ N
      ≤ ∫⁻ Z in commonLevel g s a ρ A T N M,
          (ENNReal.ofReal m + Φ (liveFlow g s t Z) + Ψ (liveFlow g s t Z)) ∂initialLaw g β ρ N :=
        lintegral_mono fun Z => hpt (liveFlow g s t Z)
    _ = (∫⁻ Z in commonLevel g s a ρ A T N M, ENNReal.ofReal m ∂initialLaw g β ρ N)
        + (∫⁻ Z in commonLevel g s a ρ A T N M, Φ (liveFlow g s t Z) ∂initialLaw g β ρ N)
        + ∫⁻ Z in commonLevel g s a ρ A T N M, Ψ (liveFlow g s t Z) ∂initialLaw g β ρ N := hsplit
    _ ≤ ENNReal.ofReal (Cv * N * b^2) + ENNReal.ofReal (Ca * (N:ℝ)^(-(1/6:ℝ)))
        + ENNReal.ofReal (Cb * (N:ℝ)^(-(1/6:ℝ))) :=
        add_le_add (add_le_add hc1 (hc2.trans hc2')) (hc3.trans hc3')
    _ = ENNReal.ofReal (Cv * N * b^2 + Ca * (N:ℝ)^(-(1/6:ℝ)) + Cb * (N:ℝ)^(-(1/6:ℝ))) := by
        rw [← ENNReal.ofReal_add hA1 hA2, ← ENNReal.ofReal_add (add_nonneg hA1 hA2) hA3]
    _ ≤ ENNReal.ofReal ((Cv + Ca + Cb) * ((N:ℝ) * b^2 + (N:ℝ)^(-(1/6:ℝ)))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_nonneg hCv.le hY, mul_nonneg hCa.le hX, mul_nonneg hCb.le hX]

end ThermalChaos.PathsProofs
