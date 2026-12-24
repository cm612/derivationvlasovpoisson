module
public import RepulsiveChaos.Restart.Repeated.PairLayer
public import RepulsiveChaos.Restart.Shells

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Single-slice bound: for one time `s` in the window and a fixed first mark `z`, the mean of the
singular weight `(ε + |rel|)^{-2}` under the law at time `t` is at most `2 V + 1`, with `V = visitK 1`. -/
lemma slice_inv_sq_bound {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cd cd f) (hφ : TransportsReference T pad f φ)
    {t s : ℝ} (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad) (z : Phase)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ z', (ε + ‖(φ s t z).1 - (φ s t z').1‖)^(-2:ℝ) ∂(markLaw f t) ≤ 2 * visitK Cd cd 1 + 1 := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  set V := visitK Cd cd 1 with hV
  have hV0 : 0 ≤ V := visitK_nonneg Cd cd 1 zero_le_one
  set X : Phase → ℝ := fun z' => ‖(φ s t z).1 - (φ s t z').1‖ with hXdef
  have hcont : Continuous (fun z' : Phase => (φ s t z').1) :=
    continuous_fst.comp (flow_slice_continuous hφ.1 hs ht)
  have hX : Measurable X := ((continuous_const.sub hcont).norm).measurable
  have hX0 : ∀ z', 0 ≤ X z' := fun z' => norm_nonneg _
  -- mass of `{X < y}` at most `V y³`
  have hmass : ∀ y : ℝ, 0 < y → (markLaw f t) {a | X a < y} ≤ ENNReal.ofReal (V * y^3) := by
    intro y hy
    have hsub : {a | X a < y} ⊆ {z' : Phase | ‖(φ s t z).1 - (φ s t z').1‖ ≤ 1 * y} := by
      intro z' hz'
      simp only [mem_setOf_eq, one_mul] at hz' ⊢
      exact hz'.le
    have hreal := visit_set_mass hf hφ ht hs 1 y one_pos hy z
    have hm : (markLaw f t) {a | X a < y} ≤ (markLaw f t) {z' : Phase | ‖(φ s t z).1 - (φ s t z').1‖ ≤ 1 * y} :=
      measure_mono hsub
    have hfin : (markLaw f t) {z' : Phase | ‖(φ s t z).1 - (φ s t z').1‖ ≤ 1 * y} ≠ ⊤ :=
      measure_ne_top _ _
    calc (markLaw f t) {a | X a < y}
        ≤ (markLaw f t) {z' : Phase | ‖(φ s t z).1 - (φ s t z').1‖ ≤ 1 * y} := hm
      _ = ENNReal.ofReal ((markLaw f t).real {z' : Phase | ‖(φ s t z).1 - (φ s t z').1‖ ≤ 1 * y}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal (V * y^3) := ENNReal.ofReal_le_ofReal hreal
  -- layer cake
  have hcl := layer_cake_mass (markLaw f t) X hX hX0 univ MeasurableSet.univ hε
  simp only [Set.indicator_univ, Set.univ_inter] at hcl
  have hnn : 0 ≤ᵐ[markLaw f t] (fun z' => (ε + X z')^(-2:ℝ)) :=
    ae_of_all _ fun z' => Real.rpow_nonneg (by linarith [hX0 z']) _
  have hmeas : AEStronglyMeasurable (fun z' => (ε + X z')^(-2:ℝ)) (markLaw f t) :=
    ((measurable_const.add hX).pow_const _).aestronglyMeasurable
  have hint : ∫ z', (ε + X z')^(-2:ℝ) ∂(markLaw f t) =
      (∫⁻ z', ENNReal.ofReal ((ε + X z')^(-2:ℝ)) ∂(markLaw f t)).toReal :=
    integral_eq_lintegral_of_nonneg_ae hnn hmeas
  -- the lower-tail integrand
  have hlint : ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) * (markLaw f t) {a | X a < y}
      ≤ ENNReal.ofReal (2 * V + 1) := by
    have hsplit : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
      Set.disjoint_left.2 fun y h1 h2 => by
        simp only [mem_Ioc, mem_Ioi] at h1 h2
        linarith [h1.2, h2]
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj, ENNReal.ofReal_add (by positivity) zero_le_one]
    apply add_le_add
    · -- near part: `(ε+y)^{-3} y³ ≤ 1` gives the constant bound `2V`
      have hnear : ∫⁻ y in Ioc (0:ℝ) 1, ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) * (markLaw f t) {a | X a < y}
          ≤ ∫⁻ _y in Ioc (0:ℝ) 1, ENNReal.ofReal (2 * V) := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro y hy
        have hy0 : 0 < y := hy.1
        have hkey : (ε+y)^(-3:ℝ) * y^3 ≤ 1 := by
          rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
          rw [← div_eq_inv_mul, div_le_one (by positivity)]
          exact pow_le_pow_left₀ hy0.le (by linarith) 3
        calc ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) * (markLaw f t) {a | X a < y}
            ≤ ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) * ENNReal.ofReal (V * y^3) :=
              by gcongr; exact hmass y hy0
          _ = ENNReal.ofReal (2*(ε+y)^(-3:ℝ) * (V * y^3)) :=
              (ENNReal.ofReal_mul (by positivity)).symm
          _ ≤ ENNReal.ofReal (2 * V) := ENNReal.ofReal_le_ofReal (by
              have := mul_le_mul_of_nonneg_left hkey (by positivity : (0:ℝ) ≤ 2 * V)
              nlinarith)
      refine hnear.trans (le_of_eq ?_)
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    · -- far part: `(ε+y)^{-3} ≤ y^{-3}` and `∫_1^∞ 2 y^{-3} = 1`
      have hfar : ∫⁻ y in Ioi (1:ℝ), ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) * (markLaw f t) {a | X a < y}
          ≤ ∫⁻ y in Ioi (1:ℝ), ENNReal.ofReal (2 * y^(-3:ℝ)) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro y hy
        have hy1 : (1:ℝ) < y := hy
        have hmono : (ε+y)^(-3:ℝ) ≤ y^(-3:ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
        calc ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) * (markLaw f t) {a | X a < y}
            ≤ ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) * 1 := by gcongr; exact prob_le_one
          _ = ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) := mul_one _
          _ ≤ ENNReal.ofReal (2 * y^(-3:ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
      have hint1 : ∫⁻ y in Ioi (1:ℝ), ENNReal.ofReal (2 * y^(-3:ℝ)) = ENNReal.ofReal 1 := by
        have hI : IntegrableOn (fun y : ℝ => 2 * y^(-3:ℝ)) (Ioi 1) :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul 2
        rw [← ofReal_integral_eq_lintegral_ofReal hI
          ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => by
            have : (1:ℝ) < y := hy
            positivity)]
        congr 1
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
        norm_num
      exact hfar.trans (hint1.le.trans le_rfl)
  rw [hint]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [hcl]
  exact hlint

end RepulsiveChaos
