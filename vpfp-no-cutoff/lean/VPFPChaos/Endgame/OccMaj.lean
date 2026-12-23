module

public import VPFPChaos.Endgame.OccTest
public import VPFPChaos.Limit.DualDuhamel
public import VPFPChaos.Limit.Kernel

/-! # Time spent by a pair at short distances: the test function exists, and its majorants

`isOcc_exists` (from `OccStar`), and the properties of the majorants `valO`, `gradO`, `genO`: measurability, support and reduced norm. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin VPFPChaos.Stops CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Endgame

variable {I : Interaction}

/-- `OccStar` with `r_0 = 1/8` and `4h ≤ 4N^{-3/8} ≤ 1/8` for `N` large. -/
theorem isOcc_exists (hocc : OccStar) (l0 : ℝ) (hl0 : 0 < l0) (h2c : 2 * I.c * l0 ≤ 1) : ∃ (C : ℝ) (N0 : ℕ), 0 ≤ C ∧ 3 ≤ N0 ∧
    ∀ N : ℕ, N0 ≤ N → ∀ h : ℝ, bR N ≤ h → h ≤ Dd N → 2 * h < 1 / 8 ∧ ∃ Ψ : Pos → Pos → ℝ, IsOcc I N l0 (C * h ^ 3) h Ψ := by
  obtain ⟨K0, C1, C, hK0, hC1, hC, N0, hN0, H⟩ := hocc I.ε I.ε_eq I.c I.σ l0 (1 / 8) I.c_pos I.σ_pos hl0 h2c (by norm_num) (by norm_num)
  have hD : Tendsto (fun N : ℕ => Dd N) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hD.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40)))
  refine ⟨C, max N0 N1, hC.le, hN0.trans (le_max_left _ _), fun N hN h hh1 hh2 => ?_⟩
  have hNN : 3 ≤ N := hN0.trans ((le_max_left _ _).trans hN)
  have hs : h < 1 / 40 := hh2.trans_lt (hN1 N ((le_max_right _ _).trans hN))
  have hh0 : 0 < h := by
    refine lt_of_lt_of_le ?_ hh1
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    unfold bR; positivity
  obtain ⟨a1, a2, a3⟩ := H N ((le_max_left _ _).trans hN) h hh1 hh2
  refine ⟨by linarith, _, ⟨a2, a1, fun z u hz => ?_, a3⟩⟩
  have h1 : occCut (‖z‖ / h) = 0 := by
    unfold occCut
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : 4 ≤ ‖z‖ / h := by rw [le_div_iff₀ hh0]; linarith
    linarith
  have h2 : angPhi (2 * I.c / N) (K0 * h) I.σ (1 / 8) z u = 0 := by
    unfold angPhi angPsi
    rw [angChi_eq_zero (by norm_num) hz.le]; ring
  unfold occPsi occV
  rw [h1, h2]; ring

/-- Off a ball, `Ψ` coincides locally with a function which is smooth on the whole space. -/
theorem smooth_ext {N : ℕ} {l0 B h ρ : ℝ} (hρ : 0 < ρ) {Ψ : Pos → Pos → ℝ} (hΨ : IsOcc I N l0 B h Ψ) :
    ∃ F : Phase → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ q : Phase, ρ < ‖q.1‖ → F =ᶠ[𝓝 q] fun q' => Ψ q'.1 q'.2 := by
  refine ⟨fun q => Real.smoothTransition ((4 * ‖q.1‖ ^ 2 / ρ ^ 2 - 1) / 3) * Ψ q.1 q.2, ?_, fun q hq => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q.1 = 0
    · have hopen : IsOpen {q' : Phase | ‖q'.1‖ < ρ / 2} := isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
      have hmem : q ∈ {q' : Phase | ‖q'.1‖ < ρ / 2} := by
        show ‖q.1‖ < ρ / 2
        rw [hq, norm_zero]; linarith
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with q' hq'
      have h3 : ‖q'.1‖ ^ 2 ≤ (ρ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hq') 2
      have h4 : 4 * ‖q'.1‖ ^ 2 / ρ ^ 2 ≤ 1 := by rw [div_le_iff₀ (pow_pos hρ 2)]; nlinarith
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · have hopen : IsOpen {q' : Phase | q'.1 ≠ 0} := isOpen_ne.preimage continuous_fst
      have hz2 : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Phase => ‖q'.1‖ ^ 2) := (contDiff_norm_sq ℝ).comp contDiff_fst
      have hA : ContDiff ℝ (⊤ : ℕ∞) (fun q' : Phase => (4 * ‖q'.1‖ ^ 2 / ρ ^ 2 - 1) / 3) :=
        (((contDiff_const.mul hz2).div_const (ρ ^ 2)).sub contDiff_const).div_const 3
      exact (Real.smoothTransition.contDiff.comp hA).contDiffAt.mul (hΨ.smooth.contDiffAt (hopen.mem_nhds hq))
  · have hopen : IsOpen {q' : Phase | ρ < ‖q'.1‖} := isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    have h3 : ρ ^ 2 ≤ ‖q'.1‖ ^ 2 := pow_le_pow_left₀ hρ.le (le_of_lt hq') 2
    have h4 : 1 ≤ ‖q'.1‖ ^ 2 / ρ ^ 2 := (one_le_div (pow_pos hρ 2)).2 h3
    have e : 4 * ‖q'.1‖ ^ 2 / ρ ^ 2 = 4 * (‖q'.1‖ ^ 2 / ρ ^ 2) := by ring
    rw [Real.smoothTransition.one_of_one_le (by rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; linarith), one_mul]

/-- The slices of two functions which agree near a point. -/
theorem slices_eventuallyEq {F G : Phase → ℝ} {q : Phase} (h : F =ᶠ[𝓝 q] G) :
    ((fun x => F (x, q.2)) =ᶠ[𝓝 q.1] fun x => G (x, q.2)) ∧ ((fun v => F (q.1, v)) =ᶠ[𝓝 q.2] fun v => G (q.1, v)) := by
  constructor
  · exact ((continuous_id.prodMk continuous_const).tendsto' q.1 q rfl).eventually h
  · exact ((continuous_const.prodMk continuous_id).tendsto' q.2 q rfl).eventually h

theorem measurableSet_far (ρ : ℝ) : MeasurableSet {q : Phase | ρ < ‖q.1‖} :=
  (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).measurableSet

theorem measurable_valO {N : ℕ} {l0 B h ρ : ℝ} (hρ : 0 < ρ) {Ψ : Pos → Pos → ℝ} (hΨ : IsOcc I N l0 B h Ψ) : Measurable (valO ρ Ψ) := by
  obtain ⟨F, hF, he⟩ := smooth_ext hρ hΨ
  have : valO ρ Ψ = {q : Phase | ρ < ‖q.1‖}.indicator fun q => ENNReal.ofReal (F q) :=
    indicator_congr fun q hq => by rw [(he q hq).eq_of_nhds]
  rw [this]
  exact hF.continuous.measurable.ennreal_ofReal.indicator (measurableSet_far ρ)

theorem measurable_gradO {N : ℕ} {l0 B h ρ : ℝ} (hρ : 0 < ρ) {Ψ : Pos → Pos → ℝ} (hΨ : IsOcc I N l0 B h Ψ) : Measurable (gradO ρ Ψ) := by
  obtain ⟨F, hF, he⟩ := smooth_ext hρ hΨ
  have : gradO ρ Ψ = {q : Phase | ρ < ‖q.1‖}.indicator fun q => ENNReal.ofReal ‖gradient (fun v => F (q.1, v)) q.2‖ :=
    indicator_congr fun q hq => by rw [(slices_eventuallyEq (he q hq)).2.gradient_eq]
  rw [this]
  exact (dd_grad_v_cont hF).norm.measurable.ennreal_ofReal.indicator (measurableSet_far ρ)

theorem measurable_genO {N : ℕ} {l0 B h ρ : ℝ} (hρ : 0 < ρ) {Ψ : Pos → Pos → ℝ} (hΨ : IsOcc I N l0 B h Ψ) : Measurable (genO I N h ρ Ψ) := by
  obtain ⟨F, hF, he⟩ := smooth_ext hρ hΨ
  have : genO I N h ρ Ψ = {q : Phase | ρ < ‖q.1‖}.indicator fun q => ENNReal.ofReal
      (pairOp I.ε (2 * I.c / N) I.σ (fun z u => F (z, u)) q.1 q.2 + 1 / 2 * jb q.2 * (if ‖q.1‖ ≤ 2 * h then 1 else 0)) :=
    indicator_congr fun q hq => by
      obtain ⟨h1, h2⟩ := slices_eventuallyEq (he q hq)
      unfold pairOp
      rw [h1.gradient_eq, h2.gradient_eq, (InnerProductSpace.laplacian_congr_nhds h2).self_of_nhds]
  rw [this]
  refine Measurable.indicator (Measurable.ennreal_ofReal (Measurable.add ?_ ?_)) (measurableSet_far ρ)
  · unfold pairOp
    refine Measurable.add (Measurable.add ?_ ?_) ?_
    · exact (continuous_snd.inner (dd_grad_x_cont hF)).measurable
    · exact Measurable.mul (by fun_prop) (continuous_fst.inner (dd_grad_v_cont hF)).measurable
    · exact (continuous_const.mul (dd_lap_cont hF)).measurable
  · unfold jb
    refine Measurable.mul (by fun_prop) (Measurable.ite ?_ measurable_const measurable_const)
    exact measurableSet_le (by fun_prop) measurable_const

/-- Comparison with the norm `starIntE`. -/
theorem maj_le_starIntE {ε ρ a lam : ℝ} {H : Phase → ℝ≥0∞} {g : Pos → Pos → ℝ}
    (hH : ∀ q : Phase, ρ < ‖q.1‖ → H q ≤ ENNReal.ofReal |g q.1 q.2|) (h0 : ∀ q : Phase, ¬ ρ < ‖q.1‖ → H q = 0) :
    ∫⁻ q : Phase, H q ^ (256 / 255 : ℝ) * relKerE ε lam a q ≤ starIntE ε ρ a lam g := by
  unfold starIntE
  rw [← lintegral_indicator (measurableSet_le measurable_const (by fun_prop))]
  refine lintegral_mono fun q => ?_
  by_cases hq : ρ < ‖q.1‖
  · rw [indicator_of_mem (show q ∈ {q : Phase | ρ ≤ ‖q.1‖} from hq.le), ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    unfold relKerE
    gcongr
    exact hH q hq
  · simp only
    rw [h0 q hq, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
    exact zero_le

theorem isMajE_all {N : ℕ} {l0 B h : ℝ} (hρ : 0 < rStarE N I.ε) (hh : 2 * h < 1 / 8) {Ψ : Pos → Pos → ℝ} (hΨ : IsOcc I N l0 B h Ψ) :
    IsMajE I N l0 B (valO (rStarE N I.ε) Ψ) ∧ IsMajE I N l0 B (gradO (rStarE N I.ε) Ψ) ∧ IsMajE I N l0 B (genO I N h (rStarE N I.ε) Ψ) := by
  have hz : ∀ q : Phase, 1 / 8 < ‖q.1‖ → (fun q' : Phase => Ψ q'.1 q'.2) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := fun q hq => by
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hq] with q' hq'
    exact hΨ.supp _ _ hq'
  refine ⟨⟨measurable_valO hρ hΨ, fun z u hzu => ?_, fun lam hl => (maj_le_starIntE (fun q hq => ?_) fun q hq => ?_).trans (hΨ.star lam hl).1⟩,
    ⟨measurable_gradO hρ hΨ, fun z u hzu => ?_, fun lam hl => (maj_le_starIntE (fun q hq => ?_) fun q hq => ?_).trans (hΨ.star lam hl).2.1⟩,
    ⟨measurable_genO hρ hΨ, fun z u hzu => ?_, fun lam hl => (maj_le_starIntE (fun q hq => ?_) fun q hq => ?_).trans (hΨ.star lam hl).2.2⟩⟩
  · unfold valO; rw [indicator_apply_eq_zero]; intro _; simp [hΨ.supp z u hzu]
  · rw [valO, indicator_of_mem (by exact hq)]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · exact indicator_of_notMem (by exact hq) _
  · unfold gradO; rw [indicator_apply_eq_zero]; intro _
    have := (slices_eventuallyEq (hz (z, u) hzu)).2.gradient_eq
    simp only at this ⊢
    rw [this]; simp [gradient]
  · rw [gradO, indicator_of_mem (by exact hq), abs_of_nonneg (norm_nonneg _)]
  · exact indicator_of_notMem (by exact hq) _
  · unfold genO; rw [indicator_apply_eq_zero]; intro _
    obtain ⟨h1, h2⟩ := slices_eventuallyEq (hz (z, u) hzu)
    have h3 := (InnerProductSpace.laplacian_congr_nhds h2).self_of_nhds
    have h1' := h1.gradient_eq
    have h2' := h2.gradient_eq
    unfold pairOp
    simp only at h1' h2' h3 hzu ⊢
    rw [h1', h2', h3, ite_eq_right (not_le.2 (hh.trans hzu))]
    simp [gradient, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  · rw [genO, indicator_of_mem (by exact hq)]
    exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_abs_self _))
  · exact indicator_of_notMem (by exact hq) _

theorem measurable_relKerE (ε lam a : ℝ) : Measurable (relKerE ε lam a) := by
  unfold relKerE; fun_prop

/-- `(a+b)^{p'} ≤ 2^{p'}(a^{p'} + b^{p'})` and `B_1^{p'} + B_2^{p'} ≤ (B_1+B_2)^{p'}`. -/
theorem IsMajE.add {N : ℕ} {l0 B1 B2 : ℝ} (h1 : 0 ≤ B1) (h2 : 0 ≤ B2) {H1 H2 : Phase → ℝ≥0∞} (m1 : IsMajE I N l0 B1 H1) (m2 : IsMajE I N l0 B2 H2) :
    IsMajE I N l0 (2 * (B1 + B2)) (H1 + H2) := by
  refine ⟨m1.meas.add m2.meas, fun z u hz => by simp [m1.supp z u hz, m2.supp z u hz], fun lam hl => ?_⟩
  have hpt : ∀ a b : ℝ≥0∞, (a + b) ^ (256 / 255 : ℝ) ≤ 2 ^ (256 / 255 : ℝ) * (a ^ (256 / 255 : ℝ) + b ^ (256 / 255 : ℝ)) := by
    intro a b
    rcases le_total a b with h | h
    · calc (a + b) ^ (256 / 255 : ℝ) ≤ (2 * b) ^ (256 / 255 : ℝ) := ENNReal.rpow_le_rpow (by rw [two_mul]; gcongr) (by norm_num)
        _ = 2 ^ (256 / 255 : ℝ) * b ^ (256 / 255 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ ≤ _ := by gcongr; exact le_add_self
    · calc (a + b) ^ (256 / 255 : ℝ) ≤ (2 * a) ^ (256 / 255 : ℝ) := ENNReal.rpow_le_rpow (by rw [two_mul]; gcongr) (by norm_num)
        _ = 2 ^ (256 / 255 : ℝ) * a ^ (256 / 255 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ ≤ _ := by gcongr; exact le_self_add
  have hk := measurable_relKerE I.ε lam (2 * I.c / N)
  set k : Phase → ℝ≥0∞ := relKerE I.ε lam (2 * I.c / N) with hkdef
  have hsum : ∫⁻ q : Phase, (H1 q ^ (256 / 255 : ℝ) * k q + H2 q ^ (256 / 255 : ℝ) * k q) =
      (∫⁻ q : Phase, H1 q ^ (256 / 255 : ℝ) * k q) + ∫⁻ q : Phase, H2 q ^ (256 / 255 : ℝ) * k q :=
    lintegral_add_left ((m1.meas.pow_const _).mul hk) _
  have hle : ∫⁻ q : Phase, (H1 + H2) q ^ (256 / 255 : ℝ) * k q ≤
      ∫⁻ q : Phase, 2 ^ (256 / 255 : ℝ) * (H1 q ^ (256 / 255 : ℝ) * k q + H2 q ^ (256 / 255 : ℝ) * k q) := by
    refine lintegral_mono fun q => ?_
    simp only
    rw [← add_mul, ← mul_assoc]
    exact mul_le_mul_left (hpt _ _) _
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)), hsum] at hle
  refine hle.trans ((mul_le_mul_right (add_le_add (m1.bound lam hl) (m2.bound lam hl)) _).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow (by norm_num) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.add_rpow_le_rpow_add h1 h2 (by norm_num)

theorem IsMajE.const_mul {N : ℕ} {l0 B C : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) {H : Phase → ℝ≥0∞} (m : IsMajE I N l0 B H) :
    IsMajE I N l0 (C * B) ((fun _ => ENNReal.ofReal C) * H) := by
  refine ⟨measurable_const.mul m.meas, fun z u hz => by simp [m.supp z u hz], fun lam hl => ?_⟩
  have e : ∀ q : Phase, ((fun _ : Phase => ENNReal.ofReal C) * H) q ^ (256 / 255 : ℝ) * relKerE I.ε lam (2 * I.c / N) q =
      ENNReal.ofReal C ^ (256 / 255 : ℝ) * (H q ^ (256 / 255 : ℝ) * relKerE I.ε lam (2 * I.c / N) q) := fun q => by
    rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc]
  simp only [e]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top), Real.mul_rpow hC hB,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hC (by norm_num)]
  exact mul_le_mul_right (m.bound lam hl) _

theorem measurable_perSum (G : Geometry) {H : Phase → ℝ≥0∞} (hH : Measurable H) : Measurable (perSum G H) := by
  have : Countable G.periods := (periods_countable G).to_subtype
  unfold perSum
  exact Measurable.tsum fun n => hH.comp (by fun_prop)

end VPFPChaos.Endgame
