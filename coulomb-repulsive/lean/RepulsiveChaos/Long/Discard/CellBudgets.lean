module
public import RepulsiveChaos.Long.Discard.Overlap
public import RepulsiveChaos.Fast.Impact.Oscillation

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

/-- Integrated cell Markov inequality, including the factor from the scale range. -/
theorem discard_weighted_cells (H s J0 A : ℝ) (hJ0 : 0 ≤ J0) (hA : 0 ≤ A)
    (Q : ℤ × ℤ → Prop)
    (hQ : ∀ x, Q x → prefixCell H s J0 x ∧ longCellExtended (heightUnit x.1) x.2 ⊆ Icc 0 (H*s))
    (F : ℝ → ℝ) (hF : IntegrableOn F (Icc 0 (H*s))) (hF0 : ∀ u, 0 ≤ F u) (w : ℤ × ℤ → ℝ)
    (hw : ∀ x, Q x → w x ≤ A * ∫ u in longCellExtended (heightUnit x.1) x.2,F u) :
    (∑' x : ℤ × ℤ, if Q x then ENNReal.ofReal (w x) else 0) ≤
      ENNReal.ofReal (A*76802*(J0+1)*∫ u in Icc 0 (H*s),F u) := by
  calc
    _ ≤ ∑' x : ℤ × ℤ, ENNReal.ofReal A * (if Q x then
        ∫⁻ u in longCellExtended (heightUnit x.1) x.2,ENNReal.ofReal (F u) else 0) := by
      apply ENNReal.tsum_le_tsum
      intro x
      by_cases hx : Q x
      · simp only [hx,if_true]
        rw [← ofReal_integral_eq_lintegral_ofReal (hF.mono_set (hQ x hx).2) (ae_of_all _ hF0),
          ← ENNReal.ofReal_mul hA]
        exact ENNReal.ofReal_le_ofReal (hw x hx)
      · simp [hx]
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (76802*(J0+1)) *
          ∫⁻ u in Icc 0 (H*s),ENNReal.ofReal (F u)) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left
        (discard_lintegral_overlap H s J0 hJ0 Q hQ _ hF.aemeasurable.ennreal_ofReal) bot_le
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ hF0),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 76802*(J0+1)),
        ← ENNReal.ofReal_mul hA]
      congr 1
      ring

/-- DB5: bad exterior cells obey a Markov count with a fixed overlap. -/
theorem exterior_cell_count (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ H s (J0 : ℝ), speedScale p H → s ∈ Icc 0 p.T → 0 ≤ J0 →
      (∑ i : Fin n, ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ cellExterior p a H s i x.1 x.2 then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (C * (J0 + 1) * logScale p.N * budgetE a s / H) := by
  refine ⟨76802,by norm_num,?_⟩
  intro n p a ha H s J0 hH hs hJ0
  have hHp := speed_pos hH
  have hL := pressure_logScale_one_le p ha.valid
  let F (i : Fin n) (u : ℝ) := ‖a.f (u/H) i‖/H^2
  have hF (i : Fin n) : IntegrableOn (F i) (Icc 0 (H*s)) :=
    (fast_exterior_norm_integrable p a ha hHp hs i).div_const _
  have hF0 (i : Fin n) (u : ℝ) : 0 ≤ F i u := by dsimp [F]; positivity
  have hrow (i : Fin n) :
      (∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ cellExterior p a H s i x.1 x.2 then (1:ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (logScale p.N*76802*(J0+1)*∫ u in Icc 0 (H*s), F i u) := by
    let Q (x : ℤ × ℤ) := prefixCell H s J0 x ∧ cellExterior p a H s i x.1 x.2
    have hQ (x : ℤ × ℤ) (hx : Q x) : prefixCell H s J0 x ∧ longCellExtended (heightUnit x.1) x.2 ⊆ Icc 0 (H*s) := ⟨hx.1,hx.2.1⟩
    have hw (x : ℤ × ℤ) (hx : Q x) : 1 ≤ logScale p.N * ∫ u in longCellExtended (heightUnit x.1) x.2,F i u := by
      have hh := hx.2.2
      change (logScale p.N)⁻¹ < ∫ u in longCellExtended (heightUnit x.1) x.2, F i u at hh
      have hl := mul_le_mul_of_nonneg_left hh.le (show 0 ≤ logScale p.N by linarith)
      rw [mul_inv_cancel₀ (by linarith : logScale p.N ≠ 0)] at hl
      exact hl
    simpa only [Q,ENNReal.ofReal_one] using discard_weighted_cells H s J0 (logScale p.N) hJ0
      (by linarith) Q hQ (F i) (hF i) (hF0 i) (fun _ => 1) hw
  calc
    _ ≤ ∑ i, ENNReal.ofReal (logScale p.N*76802*(J0+1)*∫ u in Icc 0 (H*s), F i u) :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = ENNReal.ofReal (logScale p.N*76802*(J0+1)*∑ i,∫ u in Icc 0 (H*s), F i u) := by
      rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
      exact fun i _ => mul_nonneg (by positivity) (integral_nonneg (hF0 i))
    _ = _ := by
      congr 1
      rw [← integral_finsetSum _ (fun i _ => hF i)]
      have heq : (∫ u in Icc 0 (H*s),∑ i,F i u) = budgetE a s/H := by
        simp only [F,div_eq_mul_inv,← Finset.sum_mul,integral_mul_const]
        simp_rw [← div_eq_mul_inv]
        rw [pressure_integral_rescale H s hHp hs.1 (fun t => ∑ i, ‖a.f t i‖)]
        unfold budgetE
        field_simp
      rw [heq]
      ring

/-- DB7: weighted count of rapid cells. -/
theorem rapid_cell_weight (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ H s (J0 : ℝ), speedScale p H → s ∈ Icc 0 p.T → 0 ≤ J0 →
      (∑ i : Fin n, ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ cellRapid p a H s i x.1 x.2 then
        ENNReal.ofReal (tentEta p / (heightUnit x.1) ^ 2) else 0) ≤
      ENNReal.ofReal (C * (J0 + 1) * ell p H * ∫ u in Icc 0 (H * s), ∑ i, fastObsM a H u i) := by
  have hkappa : 0 < obsKappa := by unfold obsKappa longTheta; norm_num
  refine ⟨2/obsKappa*76802,by positivity,?_⟩
  intro n p a ha H s J0 hH hs hJ0
  have hHp := speed_pos hH
  have hell := ell_pos ha H hHp
  have hη := tentEta_pos ha
  let F (i : Fin n) (u : ℝ) := fastObsM a H u i
  have hF (i : Fin n) : IntegrableOn (F i) (Icc 0 (H*s)) :=
    norm_fast_integrable ha H s hHp hs i _ measurableSet_Icc (by rfl)
  have hF0 (i : Fin n) (u : ℝ) : 0 ≤ F i u := by
    unfold F fastObsM
    exact Finset.sum_nonneg fun j _ => Real.rpow_nonneg (by linarith [scaledR_nonneg a H u i j]) _
  have hrow (i : Fin n) :
      (∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ cellRapid p a H s i x.1 x.2 then
        ENNReal.ofReal (tentEta p/(heightUnit x.1)^2) else 0) ≤
      ENNReal.ofReal ((2*ell p H/obsKappa)*76802*(J0+1)*∫ u in Icc 0 (H*s),F i u) := by
    let Q (x : ℤ × ℤ) := prefixCell H s J0 x ∧ cellRapid p a H s i x.1 x.2
    have hQ (x : ℤ × ℤ) (hx : Q x) : prefixCell H s J0 x ∧ longCellExtended (heightUnit x.1) x.2 ⊆ Icc 0 (H*s) := ⟨hx.1,hx.2.1⟩
    have hw (x : ℤ × ℤ) (hx : Q x) : tentEta p/(heightUnit x.1)^2 ≤
        (2*ell p H/obsKappa)*∫ u in longCellExtended (heightUnit x.1) x.2,F i u := by
      let U := heightUnit x.1
      let I := ∫ u in longCellExtended U x.2,F i u
      have hU : 1 ≤ U := by
        unfold U heightUnit
        exact one_le_zpow₀ (by norm_num) (by exact le_trans (by decide : (0:ℤ) ≤ 1) hx.1.1)
      have hU0 : 0 < U := by linarith
      have hI : 0 ≤ I := integral_nonneg (hF0 i)
      have hh : obsKappa < 2*ell p H*U/tentEta p*I := hx.2.2
      have hh' := mul_le_mul_of_nonneg_right hh.le hη.le
      have heq : (2*ell p H*U/tentEta p*I)*tentEta p = 2*ell p H*U*I := by field_simp
      rw [heq] at hh'
      change tentEta p/U^2 ≤ (2*ell p H/obsKappa)*I
      rw [div_le_iff₀ (sq_pos_of_pos hU0),
        show (2*ell p H/obsKappa)*I*U^2 = (2*ell p H*U^2*I)/obsKappa by ring,
        le_div_iff₀ hkappa]
      have hUU : U ≤ U^2 := by nlinarith
      have hmono : 2*ell p H*U*I ≤ 2*ell p H*U^2*I :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUU (by positivity)) hI
      exact (by linarith : tentEta p*obsKappa ≤ 2*ell p H*U*I).trans hmono
    refine le_trans (le_of_eq ?_) (discard_weighted_cells H s J0 (2*ell p H/obsKappa) hJ0
      (by positivity) Q hQ (F i) (hF i) (hF0 i) _ hw)
    apply tsum_congr
    intro x
    by_cases hx : Q x
    · have hx' : prefixCell H s J0 x ∧ cellRapid p a H s i x.1 x.2 := hx
      rw [if_pos hx',if_pos hx]
    · have hx' : ¬ (prefixCell H s J0 x ∧ cellRapid p a H s i x.1 x.2) := hx
      rw [if_neg hx',if_neg hx]
  calc
    _ ≤ ∑ i, ENNReal.ofReal ((2*ell p H/obsKappa)*76802*(J0+1)*∫ u in Icc 0 (H*s), F i u) :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = ENNReal.ofReal ((2*ell p H/obsKappa)*76802*(J0+1)*∑ i,∫ u in Icc 0 (H*s), F i u) := by
      rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
      exact fun i _ => mul_nonneg (by positivity) (integral_nonneg (hF0 i))
    _ = _ := by
      congr 1
      rw [← integral_finsetSum _ (fun i _ => hF i)]
      ring

end RepulsiveChaos
