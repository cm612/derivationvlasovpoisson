module

public import VPFPChaos.Endgame.OccTest
public import VPFPChaos.Stops.PairGen

/-! # Time spent by a pair at short distances: pointwise bounds of the test function

On `r > ρ`, `|u| < U` the cut is invisible: the value, the generator and the velocity gradients of `psiRel` are bounded by the periodic
sums of the majorants `valO`, `genO`, `gradO`. The gradient bound holds for all `u`; it contains the factor `2` since `gradV` is the sum over
the two particles. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin VPFPChaos.Stops CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Endgame

variable {I : Interaction}

/-- The test function of the relative variables. -/
noncomputable def Frel (I : Interaction) (ρ U : ℝ) (Ψ : Pos → Pos → ℝ) (q : Phase) : ℝ :=
  perSum I.geom (fun q : Phase => relCut ρ U Ψ q.1 q.2) q

theorem relCut_supp' {N : ℕ} {l0 B h ρ U : ℝ} {Ψ : Pos → Pos → ℝ} (hΨ : IsOcc I N l0 B h Ψ) :
    ∀ z u : Pos, 1 / 8 < ‖z‖ → (fun q : Phase => relCut ρ U Ψ q.1 q.2) (z, u) = 0 := fun z u hz => relCut_supp hΨ z u hz

theorem nearest_period (G : Geometry) (x : Pos) : ∃ n ∈ G.periods, Metric.infDist x G.periods = ‖x - n‖ := by
  obtain ⟨n, hn, h⟩ := (isClosed_periods G).exists_infDist_eq_dist ⟨0, Geometry.zero_mem_periods G⟩ x
  exact ⟨n, hn, by rw [h, dist_eq_norm]⟩

theorem Frel_far {N : ℕ} {l0 B h ρ U : ℝ} {Ψ : Pos → Pos → ℝ} (hΨ : IsOcc I N l0 B h Ψ) {x : Pos}
    (hx : 1 / 8 < Metric.infDist x I.geom.periods) (u : Pos) : Frel I ρ U Ψ (x, u) = 0 :=
  perSum_eq_zero I.geom (relCut_supp' hΨ) hx

theorem Frel_near {N : ℕ} {l0 B h ρ U : ℝ} {Ψ : Pos → Pos → ℝ} (hΨ : IsOcc I N l0 B h Ψ) {n : Pos} (hn : n ∈ I.geom.periods) {x : Pos}
    (hx : ‖x - n‖ < 1 / 2) (u : Pos) : Frel I ρ U Ψ (x, u) = relCut ρ U Ψ (x - n) u :=
  perSum_eq I.geom (relCut_supp' hΨ) hn hx

theorem term_le_perSum (G : Geometry) (H : Phase → ℝ≥0∞) {n : Pos} (hn : n ∈ G.periods) (q : Phase) : H (q.1 - n, q.2) ≤ perSum G H q :=
  le_tsum (f := fun m : G.periods => H (q.1 - (m : Pos), q.2)) (⟨n, hn⟩ : G.periods)

/-- The value: `0 ≤ relCut ≤ Ψ`. -/
theorem val_pointwise {N : ℕ} {l0 B h ρ U : ℝ} {Ψ : Pos → Pos → ℝ} (hΨ : IsOcc I N l0 B h Ψ) (w : Fin 2 → Phase)
    (hr : ρ < rd I.geom (w 0).1 (w 1).1) :
    ENNReal.ofReal (psiRel I ρ U Ψ w) ≤ perSum I.geom (valO ρ Ψ) (relOf w) := by
  obtain ⟨n, hn, hd⟩ := nearest_period I.geom (relOf w).1
  have hrd : rd I.geom (w 0).1 (w 1).1 = ‖(relOf w).1 - n‖ := hd
  show ENNReal.ofReal (Frel I ρ U Ψ ((relOf w).1, (relOf w).2)) ≤ _
  rcases le_or_gt (Metric.infDist (relOf w).1 I.geom.periods) (1 / 8) with h1 | h1
  · rw [Frel_near hΨ hn (by rw [← hd]; linarith)]
    refine le_trans ?_ (term_le_perSum I.geom _ hn _)
    rw [valO, indicator_of_mem (show ((relOf w).1 - n, (relOf w).2) ∈ {q : Phase | ρ < ‖q.1‖} from by rw [mem_ofPred_eq, ← hrd]; exact hr)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold relCut
    refine mul_le_of_le_one_left (hΨ.nonneg _ _) ?_
    refine mul_le_one₀ (Real.smoothTransition.le_one _) ?_ ?_
    · linarith [Real.smoothTransition.le_one (‖(relOf w).2‖ ^ 2 / U ^ 2 - 1)]
    · linarith [Real.smoothTransition.nonneg (‖(relOf w).2‖ ^ 2 / U ^ 2 - 1)]
  · rw [Frel_far hΨ h1, ENNReal.ofReal_zero]; exact zero_le

/-- The difference of the internal forces of a pair. -/
theorem intForce_diff (I : Interaction) (N : ℕ) (w : Fin 2 → Phase) (hx : (relOf w).1 ∉ I.geom.periods) :
    intForce I N w 0 - intForce I N w 1 = (2 / (N : ℝ)) • I.K (relOf w).1 := by
  have e0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  unfold intForce
  rw [e0, e1, Finset.sum_singleton, Finset.sum_singleton]
  have : (w 1).1 - (w 0).1 = -(relOf w).1 := by simp [relOf]
  rw [this, K_neg I hx]
  show _ • I.K (relOf w).1 - _ = _
  rw [smul_neg, sub_neg_eq_add, ← add_smul]
  congr 1; ring

/-- The generator, for `|u| < U`, where the cut is invisible. If `r > 1/8` both `ψ` (near `w`) and the observable vanish (`2h < 1/8`). -/
theorem genO_pointwise (I : Interaction) : ∃ CK : ℝ, 0 ≤ CK ∧ ∀ {N : ℕ} {l0 B h ρ U : ℝ}, 1 ≤ N → 0 < ρ → 1 ≤ U → 2 * h < 1 / 8 →
    ∀ {Ψ : Pos → Pos → ℝ}, IsOcc I N l0 B h Ψ → ∀ w : Fin 2 → Phase, ρ < rd I.geom (w 0).1 (w 1).1 → ‖(w 0).2 - (w 1).2‖ < U →
      ENNReal.ofReal (max (genK I.σ (psiRel I ρ U Ψ) w (intForce I N w) + occObs I.geom h w / 2) 0) ≤
        perSum I.geom (genO I N h ρ Ψ + (fun _ => ENNReal.ofReal CK) * gradO ρ Ψ) (relOf w) := by
  obtain ⟨CK, hCK, hK⟩ := K_near_regular I
  refine ⟨2 * CK, by positivity, ?_⟩
  intro N l0 B h ρ U hN hρ hU hh Ψ hΨ w hr hu
  obtain ⟨n, hn, hd⟩ := nearest_period I.geom (relOf w).1
  have hrd : rd I.geom (w 0).1 (w 1).1 = ‖(relOf w).1 - n‖ := hd
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hgen : genK I.σ (psiRel I ρ U Ψ) w (intForce I N w) =
      inner ℝ (relOf w).2 (gradient (fun x => Frel I ρ U Ψ (x, (relOf w).2)) (relOf w).1)
        + inner ℝ (intForce I N w 0 - intForce I N w 1) (gradient (fun u => Frel I ρ U Ψ ((relOf w).1, u)) (relOf w).2)
        + 2 * I.σ * Laplacian.laplacian (fun u => Frel I ρ U Ψ ((relOf w).1, u)) (relOf w).2 :=
    genK_rel (Frel I ρ U Ψ) I.σ w (intForce I N w)
  rw [hgen]
  rcases le_or_gt (Metric.infDist (relOf w).1 I.geom.periods) (1 / 8) with h1 | h1
  · set z := (relOf w).1 - n with hz
    set u := (relOf w).2 with hudef
    have hzr : ρ < ‖z‖ := by rw [← hrd]; exact hr
    have hz8 : ‖z‖ ≤ 1 / 8 := by rw [hz, ← hd]; exact h1
    have hz0 : 0 < ‖z‖ := hρ.trans hzr
    have hu' : ‖u‖ < U := hu
    have hU0 : 0 < U := by linarith
    have hx : (relOf w).1 ∉ I.geom.periods := fun hx => by
      have : Metric.infDist (relOf w).1 I.geom.periods = 0 := Metric.infDist_zero_of_mem hx
      rw [hd] at this; exact hz0.ne' this
    have hKz : I.K (relOf w).1 = I.K z := by
      have hzn : z ∉ I.geom.periods := fun h' => hx (by
        have h2 := Geometry.sub_mem_periods I.geom h' (Geometry.sub_mem_periods I.geom (Geometry.zero_mem_periods I.geom) hn)
        simpa [hz] using h2)
      have := K_add_period I hn hzn
      rw [← this, hz, sub_add_cancel]
    -- the slices
    have s1 : (fun x => Frel I ρ U Ψ (x, u)) =ᶠ[𝓝 (relOf w).1] fun x => Ψ (x - n) u := by
      have ho : IsOpen {x : Pos | ρ < ‖x - n‖ ∧ ‖x - n‖ < 1 / 2} :=
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
          (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
      filter_upwards [ho.mem_nhds (show (relOf w).1 ∈ {x : Pos | ρ < ‖x - n‖ ∧ ‖x - n‖ < 1 / 2} from ⟨hzr, by linarith⟩)] with x hx'
      rw [Frel_near hΨ hn hx'.2, relCut_eq hρ hU0 hx'.1.le hu'.le]
    have s2 : (fun v => Frel I ρ U Ψ ((relOf w).1, v)) =ᶠ[𝓝 u] fun v => Ψ z v := by
      have ho : IsOpen {v : Pos | ‖v‖ < U} := isOpen_lt continuous_norm continuous_const
      filter_upwards [ho.mem_nhds hu'] with v hv
      rw [Frel_near hΨ hn (by rw [← hz]; linarith), relCut_eq hρ hU0 hzr.le (le_of_lt hv)]
    have hs3 := (InnerProductSpace.laplacian_congr_nhds s2).self_of_nhds
    rw [s1.gradient_eq, s2.gradient_eq, hs3, gradient_sub_const (fun x => Ψ x u) n, ← hz, intForce_diff I N w hx, hKz]
    set G := gradient (fun v => Ψ z v) u with hG
    -- the term of the sum
    refine le_trans ?_ (term_le_perSum I.geom _ hn _)
    rw [Pi.add_apply, Pi.mul_apply, ← hz, ← hudef]
    have hmem : (z, u) ∈ {q : Phase | ρ < ‖q.1‖} := hzr
    rw [genO, gradO, indicator_of_mem hmem, indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((ENNReal.ofReal_add_le (p := max (pairOp I.ε (2 * I.c / N) I.σ Ψ z u +
      1 / 2 * jb u * (if ‖z‖ ≤ 2 * h then 1 else 0)) 0) (q := 2 * CK * ‖G‖)).trans (add_le_add (le_of_eq ?_) le_rfl))
    · have hobs : occObs I.geom h w / 2 = 1 / 2 * jb u * (if ‖z‖ ≤ 2 * h then 1 else 0) := by
        unfold occObs; rw [hrd]; show jb u * _ / 2 = _; ring
      have hforce : inner ℝ ((2 / (N : ℝ)) • I.K z) G ≤ I.ε * (2 * I.c / N) / ‖z‖ ^ 3 * inner ℝ z G + 2 * CK * ‖G‖ := by
        have e : (2 / (N : ℝ)) • I.K z = (I.ε * (2 * I.c / N) / ‖z‖ ^ 3) • z + (2 / (N : ℝ)) • (I.K z - (I.ε * I.c / ‖z‖ ^ 3) • z) := by
          have h2 : I.ε * (2 * I.c / N) / ‖z‖ ^ 3 = 2 / (N : ℝ) * (I.ε * I.c / ‖z‖ ^ 3) := by ring
          rw [h2, mul_smul, ← smul_add, add_sub_cancel]
        rw [e, inner_add_left, real_inner_smul_left]
        refine add_le_add le_rfl ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h2N : 2 / (N : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        exact mul_le_mul h2N (hK z hz0 hz8) (norm_nonneg _) (by norm_num)
      have hp : pairOp I.ε (2 * I.c / N) I.σ Ψ z u = inner ℝ u (gradient (fun x => Ψ x u) z) +
          I.ε * (2 * I.c / N) / ‖z‖ ^ 3 * inner ℝ z G + 2 * I.σ * Laplacian.laplacian (fun v => Ψ z v) u := rfl
      rw [hobs]
      refine max_le ?_ (by positivity)
      have := le_max_left (pairOp I.ε (2 * I.c / N) I.σ Ψ z u + 1 / 2 * jb u * (if ‖z‖ ≤ 2 * h then 1 else 0)) 0
      rw [hp] at this ⊢
      linarith
    · rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  · -- far from the origin everything vanishes
    have s1 : (fun x => Frel I ρ U Ψ (x, (relOf w).2)) =ᶠ[𝓝 (relOf w).1] fun _ => (0 : ℝ) := by
      have ho : IsOpen {x : Pos | 1 / 8 < Metric.infDist x I.geom.periods} := isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
      filter_upwards [ho.mem_nhds h1] with x hx'
      exact Frel_far hΨ hx' _
    have s2 : (fun v => Frel I ρ U Ψ ((relOf w).1, v)) = fun _ => (0 : ℝ) := funext fun v => Frel_far hΨ h1 v
    have hobs : occObs I.geom h w = 0 := by
      unfold occObs
      rw [ite_eq_right (by rw [hrd, ← hd]; linarith), mul_zero]
    rw [s1.gradient_eq, s2, hobs]
    simp [gradient, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]

/-- The velocity cut-off at unit scale. -/
noncomputable def uCut (u : Pos) : ℝ := 1 - Real.smoothTransition (‖u‖ ^ 2 - 1)

theorem uCut_contDiff : ContDiff ℝ (⊤ : ℕ∞) uCut :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const))

theorem uCut_fderiv_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Pos, ‖fderiv ℝ uCut u‖ ≤ C := by
  have hs : HasCompactSupport uCut := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos) 2) fun u hu => ?_
    have h2 : 2 < ‖u‖ := by simpa using hu
    unfold uCut
    rw [Real.smoothTransition.one_of_one_le (by nlinarith), sub_self]
  obtain ⟨C, hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (uCut_contDiff.continuous_fderiv (by simp))
  exact ⟨max C 0, le_max_right _ _, fun u => (hC u).trans (le_max_left _ _)⟩

theorem relCut_factor {ρ U : ℝ} (hρ : 0 < ρ) (hU : 0 < U) (Ψ : Pos → Pos → ℝ) {z : Pos} (hz : ρ ≤ ‖z‖) (u : Pos) :
    relCut ρ U Ψ z u = uCut (U⁻¹ • u) * Ψ z u := by
  have hA : 1 ≤ (4 * ‖z‖ ^ 2 / ρ ^ 2 - 1) / 3 := by
    have h3 : ρ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hρ.le hz 2
    have h4 : 1 ≤ ‖z‖ ^ 2 / ρ ^ 2 := (one_le_div (pow_pos hρ 2)).2 h3
    have e : 4 * ‖z‖ ^ 2 / ρ ^ 2 = 4 * (‖z‖ ^ 2 / ρ ^ 2) := by ring
    rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; linarith
  unfold relCut uCut
  rw [Real.smoothTransition.one_of_one_le hA, one_mul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hU, mul_pow, inv_pow]
  congr 4; field_simp

/-- The velocity gradients, for every `u`. -/
theorem gradO_pointwise (I : Interaction) : ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ {N : ℕ} {l0 B h ρ U : ℝ}, 0 < ρ → 1 ≤ U →
    ∀ {Ψ : Pos → Pos → ℝ}, IsOcc I N l0 B h Ψ → ∀ w : Fin 2 → Phase, ρ < rd I.geom (w 0).1 (w 1).1 →
      ENNReal.ofReal (gradV (psiRel I ρ U Ψ) w) ≤
        perSum I.geom ((fun _ => ENNReal.ofReal 2) * gradO ρ Ψ + (fun _ => ENNReal.ofReal Cχ) * valO ρ Ψ) (relOf w) := by
  obtain ⟨C, hC, hb⟩ := uCut_fderiv_bdd
  refine ⟨2 * C, by positivity, ?_⟩
  intro N l0 B h ρ U hρ hU Ψ hΨ w hr
  obtain ⟨n, hn, hd⟩ := nearest_period I.geom (relOf w).1
  have hrd : rd I.geom (w 0).1 (w 1).1 = ‖(relOf w).1 - n‖ := hd
  have hgV : gradV (psiRel I ρ U Ψ) w = 2 * ‖gradient (fun u => Frel I ρ U Ψ ((relOf w).1, u)) (relOf w).2‖ := by
    unfold gradV
    have e0 : ∀ v, psiRel I ρ U Ψ (Function.update w 0 ((w 0).1, v)) = Frel I ρ U Ψ ((relOf w).1, v - (w 1).2) := fun v => by
      simp [psiRel, Frel, relOf]
    have e1 : ∀ v, psiRel I ρ U Ψ (Function.update w 1 ((w 1).1, v)) = Frel I ρ U Ψ ((relOf w).1, (w 0).2 - v) := fun v => by
      simp [psiRel, Frel, relOf]
    rw [Fin.sum_univ_two]
    simp only [e0, e1]
    rw [gradient_sub_const (fun u => Frel I ρ U Ψ ((relOf w).1, u)), gradient_const_sub (fun u => Frel I ρ U Ψ ((relOf w).1, u)), norm_neg]
    show ‖gradient _ (relOf w).2‖ + ‖gradient _ (relOf w).2‖ = _
    ring
  rw [hgV]
  rcases le_or_gt (Metric.infDist (relOf w).1 I.geom.periods) (1 / 8) with h1 | h1
  · set z := (relOf w).1 - n with hz
    set u := (relOf w).2 with hudef
    have hzr : ρ < ‖z‖ := by rw [← hrd]; exact hr
    have hz8 : ‖z‖ ≤ 1 / 8 := by rw [hz, ← hd]; exact h1
    have hU0 : 0 < U := by linarith
    have s2 : (fun v => Frel I ρ U Ψ ((relOf w).1, v)) = fun v => uCut (U⁻¹ • v) * Ψ z v := funext fun v => by
      rw [Frel_near hΨ hn (by rw [← hz]; linarith), ← hz, relCut_factor hρ hU0 Ψ hzr.le]
    refine le_trans ?_ (term_le_perSum I.geom _ hn _)
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, ← hz, ← hudef]
    have hmem : (z, u) ∈ {q : Phase | ρ < ‖q.1‖} := hzr
    rw [valO, gradO, indicator_of_mem hmem, indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (hΨ.nonneg _ _)), s2]
    refine ENNReal.ofReal_le_ofReal ?_
    have hzne : z ≠ 0 := norm_pos_iff.1 (hρ.trans hzr)
    have hd1 : DifferentiableAt ℝ (fun v => Ψ z v) u := by
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Phase => Ψ q.1 q.2) (z, u) :=
        hΨ.smooth.contDiffAt ((isOpen_ne.preimage continuous_fst).mem_nhds hzne)
      exact (h2.differentiableAt (by simp)).comp u (f := fun v : Pos => ((z, v) : Phase)) (by fun_prop)
    have hd2 : HasFDerivAt (fun v : Pos => uCut (U⁻¹ • v)) ((fderiv ℝ uCut (U⁻¹ • u)).comp (U⁻¹ • ContinuousLinearMap.id ℝ Pos)) u :=
      ((uCut_contDiff.differentiable (by simp)) (U⁻¹ • u)).hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul U⁻¹)
    have hng : ∀ (f : Pos → ℝ) (x : Pos), ‖gradient f x‖ = ‖fderiv ℝ f x‖ := fun f x => by
      unfold gradient; exact LinearIsometryEquiv.norm_map _ _
    have h01 : 0 ≤ uCut (U⁻¹ • u) ∧ uCut (U⁻¹ • u) ≤ 1 := by
      unfold uCut
      constructor
      · linarith [Real.smoothTransition.le_one (‖U⁻¹ • u‖ ^ 2 - 1)]
      · linarith [Real.smoothTransition.nonneg (‖U⁻¹ • u‖ ^ 2 - 1)]
    have hprod := (hd2.mul hd1.hasFDerivAt).fderiv
    have hfd : fderiv ℝ (fun v => uCut (U⁻¹ • v) * Ψ z v) u = uCut (U⁻¹ • u) • fderiv ℝ (fun v => Ψ z v) u +
        Ψ z u • (fderiv ℝ uCut (U⁻¹ • u)).comp (U⁻¹ • ContinuousLinearMap.id ℝ Pos) := hprod
    rw [hng, hng, hfd]
    have b1 : ‖uCut (U⁻¹ • u) • fderiv ℝ (fun v => Ψ z v) u‖ ≤ ‖fderiv ℝ (fun v => Ψ z v) u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h01.1]
      exact mul_le_of_le_one_left (norm_nonneg _) h01.2
    have b2 : ‖Ψ z u • (fderiv ℝ uCut (U⁻¹ • u)).comp (U⁻¹ • ContinuousLinearMap.id ℝ Pos)‖ ≤ C * Ψ z u := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hΨ.nonneg _ _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hΨ.nonneg _ _)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have : ‖U⁻¹ • ContinuousLinearMap.id ℝ Pos‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hU0]
        exact mul_le_one₀ (inv_le_one_of_one_le₀ hU) (norm_nonneg _) ContinuousLinearMap.norm_id_le
      calc _ ≤ C * 1 := mul_le_mul (hb _) this (norm_nonneg _) hC
        _ = C := mul_one C
    have := (norm_add_le _ _).trans (add_le_add b1 b2)
    linarith
  · have s2 : (fun v => Frel I ρ U Ψ ((relOf w).1, v)) = fun _ => (0 : ℝ) := funext fun v => Frel_far hΨ h1 v
    rw [s2]
    simp [gradient]

end VPFPChaos.Endgame
