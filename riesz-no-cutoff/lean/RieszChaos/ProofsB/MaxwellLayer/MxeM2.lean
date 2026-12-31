module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxeB
public import RieszChaos.ProofsB.MaxwellLayer.MxeC
public import RieszChaos.ProofsB.MaxwellLayer.MxeM1
public import RieszChaos.ProofsB.MaxwellLayer.MxkB2
public import RieszChaos.ProofsB.MaxwellLayer.MxkB3
public import RieszChaos.ProofsB.MaxwellLayer.MxkK1
public import RieszChaos.ProofsB.MicGraph
public import RieszChaos.ProofsB.MicGraphNorm

/-! # Step 6, first part: the moments of the energy correction `W`

The centred pair kernel of `Y(x - x')` has row norm `C √τ` and sup norm `4 / r`, so the graph
moment bound gives the `L^{2p}` norm `C_p √τ` for `r = (N √τ)⁻¹`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The pair statistic of a measurable kernel is measurable in the configuration. -/
lemma mxe_m2_pair_measurable {N : ℕ} {Q : Phase → Phase → ℝ}
    (hQ : Measurable (Function.uncurry Q)) :
    Measurable (fun Z : Config N => pairKernelAverage Q Z) := by
  unfold pairKernelAverage
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)
  by_cases hij : i < j
  · simp only [hij, ite_true]
    have h2 : Measurable (fun Z : Config N => ((Z i, Z j) : Phase × Phase)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hQ.comp h2
  · simp only [hij, ite_false]
    exact measurable_const

/-- Symmetry of the separately centred kernel for a symmetric kernel. -/
lemma mxe_m2_sepC_symm {μ : Measure Phase} {P : Phase → Phase → ℝ}
    (hPs : ∀ z z', P z z' = P z' z) : ∀ z z', separatelyCentredKernel μ P z z' =
      separatelyCentredKernel μ P z' z := by
  have hc : ∀ z, mxkCol μ P z = mxkRow μ P z := fun z => by
    unfold mxkCol mxkRow
    exact integral_congr_ae (ae_of_all _ fun w => hPs w z)
  intro z z'
  rw [mxk_sep_eq, mxk_sep_eq, hc z, hc z', hPs z z']
  ring

/-- Bounds of the row and column means of a kernel bounded by `M`, for a probability measure. -/
lemma mxe_m2_mean_abs_le {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    {M : ℝ} (hPb : ∀ z z', |P z z'| ≤ M) :
    (∀ z, |mxkRow μ P z| ≤ M) ∧ (∀ z, |mxkCol μ P z| ≤ M) ∧ |mxkMean μ P| ≤ M := by
  have hrow : ∀ z, |mxkRow μ P z| ≤ M := by
    intro z
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => P z w) (C := M)
      (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hPb z w)
    simpa [Real.norm_eq_abs, mxkRow] using h
  have hcol : ∀ z, |mxkCol μ P z| ≤ M := by
    intro z
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => P w z) (C := M)
      (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hPb w z)
    simpa [Real.norm_eq_abs, mxkCol] using h
  refine ⟨hrow, hcol, ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => mxkRow μ P w) (C := M)
    (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hrow w)
  simpa [Real.norm_eq_abs, mxkMean] using h

/-- The centred kernel is bounded by `4M` when the kernel is bounded by `M`. -/
lemma mxe_m2_sepC_abs_le {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    {M : ℝ} (hPb : ∀ z z', |P z z'| ≤ M) (z z' : Phase) :
    |separatelyCentredKernel μ P z z'| ≤ 4 * M := by
  obtain ⟨hrow, hcol, hmean⟩ := mxe_m2_mean_abs_le (μ := μ) hPb
  rw [mxk_sep_eq]
  have h4 := abs_le.1 (hrow z)
  have h5 := abs_le.1 (hcol z')
  have h6 := abs_le.1 hmean
  have h8 := abs_le.1 (hPb z z')
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h8.1, h8.2]

/-- The square of the centred kernel, row by row, from a row bound `K` on the squares. -/
lemma mxe_m2_sepC_row_sq {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    {M K : ℝ} (hPm : Measurable (Function.uncurry P)) (hPs : ∀ z z', P z z' = P z' z)
    (hPb : ∀ z z', |P z z'| ≤ M) (hK : ∀ z, ∫ w, P z w ^ 2 ∂μ ≤ K) (z : Phase) :
    ∫ z', separatelyCentredKernel μ P z z' ^ 2 ∂μ ≤ 4 * (∫ w, P z w ^ 2 ∂μ) + 12 * K := by
  have hbdrow : ∀ z, Integrable (fun w => P z w) μ := fun z => by
    refine Integrable.of_bound
      ((hPm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) M
      (ae_of_all _ fun w => ?_)
    simpa [Real.norm_eq_abs] using hPb z w
  have hsq : ∀ z, Integrable (fun w => P z w ^ 2) μ := fun z => by
    refine Integrable.of_bound
      (((hPm.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable) (M ^ 2)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hPb z w) 2
  have hrowInt : Integrable (mxkRow μ P) μ := by
    refine Integrable.of_bound (mxk_measurable_row hPm).aestronglyMeasurable M
      (ae_of_all _ fun w => ?_)
    simpa [Real.norm_eq_abs] using (mxe_m2_mean_abs_le (μ := μ) hPb).1 w
  have hK0 : 0 ≤ K := (integral_nonneg fun w => sq_nonneg (P z w)).trans (hK z)
  have hrowK : ∀ z, mxkRow μ P z ^ 2 ≤ K := fun z => by
    have := mxk_sq_integral_le (μ := μ) (hbdrow z) (hsq z)
    unfold mxkRow
    exact this.trans (hK z)
  have hcolK : ∀ z, mxkCol μ P z ^ 2 ≤ K := fun z => by
    have e : mxkCol μ P z = mxkRow μ P z := by
      unfold mxkCol mxkRow
      exact integral_congr_ae (ae_of_all _ fun w => hPs w z)
    rw [e]
    exact hrowK z
  have hrowSq : Integrable (fun w => mxkRow μ P w ^ 2) μ :=
    Integrable.of_bound (hrowInt.aestronglyMeasurable.pow 2) K
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hrowK w)
  have hmeanK : mxkMean μ P ^ 2 ≤ K := by
    have h1 := mxk_sq_integral_le (μ := μ) hrowInt hrowSq
    unfold mxkMean
    refine h1.trans ?_
    have hint : ∫ w, mxkRow μ P w ^ 2 ∂μ ≤ ∫ _w : Phase, K ∂μ :=
      integral_mono hrowSq (integrable_const K) (fun w => hrowK w)
    simpa using hint
  have hpt : ∀ z', separatelyCentredKernel μ P z z' ^ 2 ≤
      4 * P z z' ^ 2 + 12 * K := by
    intro z'
    rw [mxk_sep_eq]
    have key : ∀ a b c d : ℝ, (a - b - c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      intro a b c d
      nlinarith [sq_nonneg (a + b), sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a - c),
        sq_nonneg (a + d), sq_nonneg (a - d), sq_nonneg (b + c), sq_nonneg (b - c),
        sq_nonneg (b + d), sq_nonneg (b - d), sq_nonneg (c + d), sq_nonneg (c - d),
        sq_nonneg (a - b + c - d), sq_nonneg (a - b - c + d)]
    have := key (P z z') (mxkRow μ P z) (mxkCol μ P z') (mxkMean μ P)
    have h2 := hrowK z
    have h3 := hcolK z'
    linarith
  have hsepm : Measurable (fun z' => separatelyCentredKernel μ P z z') :=
    (mxk_sep_measurable hPm).comp (measurable_const.prodMk measurable_id)
  have hI1 : Integrable (fun z' => separatelyCentredKernel μ P z z' ^ 2) μ :=
    Integrable.of_bound (hsepm.pow_const 2).aestronglyMeasurable ((4 * M) ^ 2)
      (ae_of_all _ fun z' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (mxe_m2_sepC_abs_le hPb z z') 2)
  have hI2 : Integrable (fun z' => 4 * P z z' ^ 2 + 12 * K) μ :=
    ((hsq z).const_mul 4).add (integrable_const _)
  have hmono := integral_mono hI1 hI2 hpt
  rw [integral_add ((hsq z).const_mul 4) (integrable_const _), integral_const_mul] at hmono
  simpa using hmono

/-- The row norm of a centred kernel with squares bounded by `16 K` is at most `4 √K`. -/
lemma mxe_m2_rowNorm_le {μ : Measure Phase} [IsProbabilityMeasure μ] {Q : Phase → Phase → ℝ}
    (hQm : Measurable (Function.uncurry Q)) {K : ℝ} (hK0 : 0 ≤ K)
    (hQint : ∀ z, Integrable (fun z' => Q z z' ^ 2) μ)
    (hQ2 : ∀ z, ∫ z', Q z z' ^ 2 ∂μ ≤ 16 * K) :
    CoulombCutoff.rowNorm μ Q ≤ ENNReal.ofReal (4 * Real.sqrt K) := by
  unfold CoulombCutoff.rowNorm
  refine iSup_le fun z => ?_
  have hm2 : AEStronglyMeasurable (fun z' => Q z z') μ :=
    (hQm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hsq := mic_eLpNorm_two_sq μ (fun z' => Q z z') hm2
  have hfun : (fun z' => ‖Q z z'‖ₑ ^ 2) = fun z' => ENNReal.ofReal (Q z z' ^ 2) := by
    funext z'
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hI : ∫⁻ z', ‖Q z z'‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ z', Q z z' ^ 2 ∂μ) := by
    rw [hfun, ofReal_integral_eq_lintegral_ofReal (hQint z) (ae_of_all _ fun z' => sq_nonneg _)]
  have hb : ENNReal.ofReal (4 * Real.sqrt K) ^ 2 = ENNReal.ofReal (16 * K) := by
    rw [← ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [mul_pow, Real.sq_sqrt hK0]
    ring
  refine mic_le_of_sq_le ?_
  rw [hsq, hI, hb]
  exact ENNReal.ofReal_le_ofReal (hQ2 z)

/-- The supremum norm of a kernel bounded by `B`. -/
lemma mxe_m2_supNorm_le {Q : Phase → Phase → ℝ} {B : ℝ} (hQb : ∀ z z', |Q z z'| ≤ B) :
    CoulombCutoff.supNorm Q ≤ ENNReal.ofReal B := by
  unfold CoulombCutoff.supNorm
  refine iSup₂_le fun z z' => ?_
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hQb z z')

/-- The `L^q` norm of a function with `eLpNorm` bounded by `c` has `∫ |g|^q ≤ c^q`. -/
lemma mxe_m2_lp {X : Type*} [MeasurableSpace X] {ν : Measure X} {g : X → ℝ} {q : ℝ} (hq : 0 < q)
    (hgm : AEStronglyMeasurable g ν) {c : ℝ} (hc : 0 ≤ c)
    (h : eLpNorm g (ENNReal.ofReal q) ν ≤ ENNReal.ofReal c) :
    Integrable (fun x => ‖g x‖ ^ q) ν ∧ ∫ x, ‖g x‖ ^ q ∂ν ≤ c ^ q := by
  have hp1 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hp2 : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmem : MemLp g (ENNReal.ofReal q) ν :=
    (memLp_iff_eLpNorm_of_ne_zero hp1).2 (lt_of_le_of_lt h ENNReal.ofReal_lt_top)
  have hI := hmem.integrable_norm_rpow hp1 hp2
  rw [ENNReal.toReal_ofReal hq.le] at hI
  refine ⟨hI, ?_⟩
  have e := hmem.eLpNorm_eq_integral_rpow_norm hp1 hp2
  rw [ENNReal.toReal_ofReal hq.le] at e
  rw [e] at h
  have hS : 0 ≤ ∫ x, ‖g x‖ ^ q ∂ν := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have h2 : (∫ x, ‖g x‖ ^ q ∂ν) ^ q⁻¹ ≤ c := (ENNReal.ofReal_le_ofReal_iff hc).1 h
  calc ∫ x, ‖g x‖ ^ q ∂ν = ((∫ x, ‖g x‖ ^ q ∂ν) ^ q⁻¹) ^ q := (Real.rpow_inv_rpow hS hq.ne').symm
    _ ≤ c ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hS _) h2 hq.le

/-- The row second moment of `Y(x - x')` is bounded uniformly in the time, the position and the
scales: `∫ Y(x - x')² dμ_s(z') ≤ C₁ τ`. -/
lemma mxe_m2_row {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ s ∈ profileTimeInterval T, ∀ τ r : ℝ, 0 < τ →
      0 < r → r ≤ τ → ∀ z : Phase,
        ∫ z', Y χ τ r (position z - position z') ^ 2 ∂(vlasovMeasure f s) ≤ C₁ * τ := by
  obtain ⟨A, hA, hmaj⟩ := mxe_m1_major h
  have hJt := mxeW4_lintegral_lt_top
  set J := ∫⁻ v : Pos, ENNReal.ofReal (mxeW4 v) with hJ
  refine ⟨A * J.toReal * (8 * Real.pi), by positivity, ?_⟩
  intro s hs τ r hτ hr hrτ z
  have hfm : Measurable (f s) := mxk_meas_of_cont h hs
  have hY : Measurable (fun y : Pos => Y χ τ r y) :=
    (mxe_Y_contDiff hχ hτ hr hrτ).continuous.measurable
  have hF : Measurable (fun z' : Phase => ENNReal.ofReal (Y χ τ r (position z - position z') ^ 2)) :=
    ((hY.comp (measurable_const.sub measurable_fst)).pow_const 2).ennreal_ofReal
  have hFr : Measurable (fun z' : Phase => Y χ τ r (position z - position z') ^ 2) :=
    (hY.comp (measurable_const.sub measurable_fst)).pow_const 2
  have hnn : 0 ≤ᵐ[vlasovMeasure f s] fun z' => Y χ τ r (position z - position z') ^ 2 :=
    ae_of_all _ fun z' => sq_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hnn hFr.aestronglyMeasurable]
  have hlin : ∫⁻ z', ENNReal.ofReal (Y χ τ r (position z - position z') ^ 2)
      ∂(vlasovMeasure f s) ≤
        ENNReal.ofReal A * J * ENNReal.ofReal (4 * Real.pi * (2 * τ)) := by
    rw [mxk_vlasov_lintegral hfm _ hF]
    have hh : Measurable (fun x' : Pos => ENNReal.ofReal (Y χ τ r (position z - x') ^ 2)) :=
      ((hY.comp (measurable_const.sub measurable_id)).pow_const 2).ennreal_ofReal
    have key := mxe_m1_tonelli (t := s) (hmaj s hs) hA (fun _ => 1)
      (fun x' : Pos => ENNReal.ofReal (Y χ τ r (position z - x') ^ 2)) measurable_const hh
    refine le_trans (le_of_eq (lintegral_congr fun z' => by simp [position])) (key.trans ?_)
    simp only [mul_one]
    refine mul_le_mul' le_rfl ?_
    calc ∫⁻ x : Pos, ENNReal.ofReal (mxeW4 x) * ENNReal.ofReal (Y χ τ r (position z - x) ^ 2)
        ≤ ∫⁻ x : Pos, ENNReal.ofReal (Y χ τ r (position z - x) ^ 2) :=
          lintegral_mono fun x => mul_le_of_le_one_left (by positivity)
            (ENNReal.ofReal_le_one.2 (mxeW4_le_one x))
      _ ≤ ENNReal.ofReal (4 * Real.pi * (2 * τ)) := mxe_m1_Y_lintegral hχ hτ hr hrτ z.1
  calc (∫⁻ z', ENNReal.ofReal (Y χ τ r (position z - position z') ^ 2) ∂(vlasovMeasure f s)).toReal
      ≤ (ENNReal.ofReal A * J * ENNReal.ofReal (4 * Real.pi * (2 * τ))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJt.ne)
          ENNReal.ofReal_ne_top) hlin
    _ = A * J.toReal * (8 * Real.pi) * τ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA,
          ENNReal.toReal_ofReal (by positivity)]
        ring

/-- Moment of the energy correction, the first part of `StepMoments`: for every `p ≥ 1` the
`2p`-th moment of `W` under the product law is at most `C τ^p`, uniformly in `N`, `s` and `τ`. -/
lemma mxe_m2_moment {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ τ : ℝ, 0 < τ → τ ≤ T + 1 →
      rad N τ ≤ τ →
        Integrable (fun Z => W f χ τ (rad N τ) N s Z ^ (2 * p)) (productLaw f s N) ∧
        ∫ Z, W f χ τ (rad N τ) N s Z ^ (2 * p) ∂productLaw f s N ≤ C * τ ^ p := by
  obtain ⟨C₁, hC₁, hrow⟩ := mxe_m2_row h hχ
  obtain ⟨Cl, hCl, hG⟩ := mic_graph_moment_pairKernel p hp
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Cl * (4 * Real.sqrt C₁ + 4) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact mul_nonneg hCl.le (by positivity)
  refine ⟨D ^ (2 * p), pow_nonneg hD0 _, ?_⟩
  intro N hN s hs τ hτ hτT hrad
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, h.hT]⟩
  obtain ⟨Φ, hΦ⟩ := mxe_frame h
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := mxe_prob h hΦ hsT
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : 0 < rad N τ := by
    unfold rad
    have := Real.sqrt_pos.2 hτ
    positivity
  have hrinv : (rad N τ)⁻¹ = N * Real.sqrt τ := by
    unfold rad
    rw [inv_inv]
  obtain ⟨P, hP⟩ : ∃ P : Phase → Phase → ℝ,
      P = fun z z' => Y χ τ (rad N τ) (position z - position z') := ⟨_, rfl⟩
  have hPapp : ∀ z z' : Phase, P z z' = Y χ τ (rad N τ) (position z - position z') :=
    fun z z' => by rw [hP]
  have hYc : Continuous (Y χ τ (rad N τ)) := (mxe_Y_contDiff hχ hτ hr hrad).continuous
  have hPm : Measurable (Function.uncurry P) := by
    have e : Function.uncurry P = fun p : Phase × Phase =>
        Y χ τ (rad N τ) (p.1.1 - p.2.1) := by
      funext p
      exact hPapp p.1 p.2
    rw [e]
    exact hYc.measurable.comp ((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd))
  have hPs : ∀ z z' : Phase, P z z' = P z' z := by
    intro z z'
    rw [hPapp, hPapp, show position z' - position z = -(position z - position z') from
      (neg_sub _ _).symm, mxe_Y_even]
  have hPb : ∀ z z' : Phase, |P z z'| ≤ (rad N τ)⁻¹ := fun z z' => by
    rw [hPapp]
    exact mxe_Y_abs_le hχ hτ hr hrad _
  have hrowZ : ∀ z : Phase, ∫ w, P z w ^ 2 ∂(vlasovMeasure f s) ≤ C₁ * τ := fun z => by
    have := hrow s hsT τ (rad N τ) hτ hr hrad z
    simpa only [hPapp] using this
  have hPint : Integrable (Function.uncurry P) ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    Integrable.of_bound hPm.aestronglyMeasurable _
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hPb p.1 p.2)
  have hrowInt : ∀ z : Phase, Integrable (fun w => P z w) (vlasovMeasure f s) := fun z =>
    Integrable.of_bound (hPm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hPb z w)
  obtain ⟨Q, hQdef⟩ : ∃ Q : Phase → Phase → ℝ,
      Q = separatelyCentredKernel (vlasovMeasure f s) P := ⟨_, rfl⟩
  have hQm : Measurable (Function.uncurry Q) := by
    rw [hQdef]; exact mxk_sep_measurable hPm
  have hQs : ∀ z z' : Phase, Q z z' = Q z' z := by
    rw [hQdef]; exact mxe_m2_sepC_symm hPs
  have hQ0 : ∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure f s) = 0 := by
    rw [hQdef]; exact fun z => mxk_sep_row_zero hPint hrowInt z
  have hQb : ∀ z z' : Phase, |Q z z'| ≤ 4 * (rad N τ)⁻¹ := by
    rw [hQdef]; exact mxe_m2_sepC_abs_le hPb
  have hQ2 : ∀ z : Phase, ∫ z', Q z z' ^ 2 ∂(vlasovMeasure f s) ≤ 16 * (C₁ * τ) := fun z => by
    rw [hQdef]
    have h := mxe_m2_sepC_row_sq (μ := vlasovMeasure f s) hPm hPs hPb hrowZ z
    have h2 := hrowZ z
    linarith
  have hQint : ∀ z : Phase, Integrable (fun z' => Q z z' ^ 2) (vlasovMeasure f s) := fun z => by
    have hsepm : Measurable (fun z' => Q z z') := by
      rw [hQdef]
      exact (mxk_sep_measurable hPm).comp (measurable_const.prodMk measurable_id)
    refine Integrable.of_bound (hsepm.pow_const 2).aestronglyMeasurable ((4 * (rad N τ)⁻¹) ^ 2)
      (ae_of_all _ fun z' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQb z z') 2
  have hrowN := mxe_m2_rowNorm_le hQm (K := C₁ * τ) (mul_nonneg hC₁ hτ.le) hQint hQ2
  have hsupN := mxe_m2_supNorm_le (B := 4 * (rad N τ)⁻¹) hQb
  have hmic := hG f s N hN Q hQm hQs hQ0
  have hcomb : ENNReal.ofReal Cl * (CoulombCutoff.rowNorm (vlasovMeasure f s) Q +
      ENNReal.ofReal (N : ℝ)⁻¹ * CoulombCutoff.supNorm Q) ≤
      ENNReal.ofReal (D * Real.sqrt τ) := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hNpos.le
    have e1 : (N : ℝ)⁻¹ * (4 * (rad N τ)⁻¹) = 4 * Real.sqrt τ := by
      rw [hrinv]
      field_simp
    calc ENNReal.ofReal Cl * (CoulombCutoff.rowNorm (vlasovMeasure f s) Q +
          ENNReal.ofReal (N : ℝ)⁻¹ * CoulombCutoff.supNorm Q)
        ≤ ENNReal.ofReal Cl * (ENNReal.ofReal (4 * Real.sqrt (C₁ * τ)) +
            ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (4 * (rad N τ)⁻¹)) :=
          mul_le_mul' le_rfl (add_le_add hrowN (mul_le_mul' le_rfl hsupN))
      _ = ENNReal.ofReal (Cl * (4 * Real.sqrt (C₁ * τ) + (N : ℝ)⁻¹ * (4 * (rad N τ)⁻¹))) := by
          rw [← ENNReal.ofReal_mul hN0, ← ENNReal.ofReal_add (by positivity)
            (mul_nonneg hN0 (by positivity)), ← ENNReal.ofReal_mul hCl.le]
      _ ≤ ENNReal.ofReal (D * Real.sqrt τ) := by
          apply ENNReal.ofReal_le_ofReal
          rw [e1, Real.sqrt_mul hC₁ τ, hD]
          have hs1 := Real.sqrt_nonneg τ
          have hs2 := Real.sqrt_nonneg C₁
          have key : Cl * (4 * (Real.sqrt C₁ * Real.sqrt τ) + 4 * Real.sqrt τ) =
              Cl * (4 * Real.sqrt C₁ + 4) * Real.sqrt τ := by ring
          rw [key]
  have hq : ((2 * p : ℕ) : ℝ) = 2 * (p : ℝ) := by push_cast; ring
  have hbound : eLpNorm (fun Z : Config N => pairKernelAverage Q Z)
      (ENNReal.ofReal ((2 * p : ℕ) : ℝ)) (productLaw f s N) ≤ ENNReal.ofReal (D * Real.sqrt τ) := by
    rw [hq]
    exact hmic.trans hcomb
  have hgm : AEStronglyMeasurable (fun Z : Config N => pairKernelAverage Q Z) (productLaw f s N) :=
    (mxe_m2_pair_measurable hQm).aestronglyMeasurable
  have hqpos : (0 : ℝ) < ((2 * p : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨hI, hint⟩ := mxe_m2_lp hqpos hgm (mul_nonneg hD0 (Real.sqrt_nonneg τ)) hbound
  have hconv : ∀ Z : Config N, ‖pairKernelAverage Q Z‖ ^ ((2 * p : ℕ) : ℝ) =
      pairKernelAverage Q Z ^ (2 * p) := by
    intro Z
    rw [Real.rpow_natCast, Real.norm_eq_abs, (even_two_mul p).pow_abs]
  show Integrable (fun Z => W f χ τ (rad N τ) N s Z ^ (2 * p)) (productLaw f s N) ∧
    ∫ Z, W f χ τ (rad N τ) N s Z ^ (2 * p) ∂(productLaw f s N) ≤ D ^ (2 * p) * τ ^ p
  unfold W
  rw [← hP, ← hQdef]
  refine ⟨hI.congr (ae_of_all _ fun Z => hconv Z), ?_⟩
  have e : ∫ Z, pairKernelAverage Q Z ^ (2 * p) ∂(productLaw f s N) =
      ∫ Z, ‖pairKernelAverage Q Z‖ ^ ((2 * p : ℕ) : ℝ) ∂(productLaw f s N) :=
    integral_congr_ae (ae_of_all _ fun Z => (hconv Z).symm)
  rw [e]
  refine hint.trans (le_of_eq ?_)
  rw [Real.rpow_natCast, mul_pow, pow_mul (Real.sqrt τ) 2 p, Real.sq_sqrt hτ.le]

end RieszChaos.ProofsB.Mxw
