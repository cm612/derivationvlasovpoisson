module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpDatumDeriv
public import RieszChaos.ProofsB.StrongProfile.SFStatements
public import RieszChaos.ProofsB.StrongProfile.SFTransportBounds

/-!
# Transport of the non-Gaussian datum by a given field

For a bounded `C¹` spatial field `E`, the characteristic flow of
`(v, E_t(x))` transports `spExpDatum` to a positive classical solution of
the transport equation with given field.  On a short time interval the
transported density has exponential decay inherited from `exp(-⟨z⟩)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos

/-- The density obtained by transporting `spExpDatum` along the field `E`. -/
noncomputable def spExpTransDens (E : ℝ → Pos → Pos) (t : ℝ) (z : Phase) : ℝ :=
  spExpDatum (spFlow E 0 t z)

lemma spExpDatum_contDiff_one : ContDiff ℝ 1 spExpDatum :=
  spExpDatum_contDiff.of_le (by simp)

/-- Given-field transport for the non-Gaussian datum: the transported density
solves the Vlasov equation with the prescribed field `E`, is positive, has
unit mass and initial value `spExpDatum`. -/
theorem spExp_transDens_transport {E : ℝ → Pos → Pos}
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hEd : ∀ t, Differentiable ℝ (E t))
    (hDEc : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2))
    {K : ℝ} (hK : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ K) :
    ContDiff ℝ 1 (fun p : ℝ × Phase => spExpTransDens E p.1 p.2) ∧
      spExpTransDens E 0 = spExpDatum ∧
      (∀ (t : ℝ) (z : Phase), 0 < spExpTransDens E t z) ∧
      (∀ t : ℝ, Integrable (spExpTransDens E t)) ∧
      (∀ t : ℝ, (∫ z : Phase, spExpTransDens E t z) = 1) ∧
      (∀ (t : ℝ) (z : Phase),
        fderiv ℝ (fun p : ℝ × Phase => spExpTransDens E p.1 p.2) (t, z)
          (1, spVF E t z) = 0) := by
  obtain ⟨φ, hflow, -, -, -, -, -, hfcont, hf0, hfpos, hfint, hfmass, heq⟩ :=
    sp_exists_field_transport (E := E) (K := K) hEc hEd hDEc hK
      spExpDatum_contDiff_one spExpDatum_pos spExpDatum_integrable spExpDatum_integral
  let f : ℝ → Phase → ℝ := fun t z => spExpDatum (φ 0 t z)
  have hflowsp : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) := by
    -- existence of a flow of the same field, hence `spFlow E` is a flow
    have hL0 : 0 ≤ max 1 K := le_trans zero_le_one (le_max_left _ _)
    have hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ max 1 K * ‖x - y‖ := by
      intro t x y
      have hdiff : Differentiable ℝ (E t) := hEd t
      have hconv : Convex ℝ (Set.univ : Set Pos) := convex_univ
      have hderiv : ∀ w ∈ (Set.univ : Set Pos), DifferentiableAt ℝ (E t) w :=
        fun w _ => hdiff w
      have hbd : ∀ w ∈ (Set.univ : Set Pos), ‖fderiv ℝ (E t) w‖ ≤ max 1 K :=
        fun w _ => (hK t w).trans (le_max_right _ _)
      have h := hconv.norm_image_sub_le_of_norm_fderiv_le (f := E t)
        (s := Set.univ) (C := max 1 K) hderiv hbd (Set.mem_univ x) (Set.mem_univ y)
      simpa [norm_sub_rev] using h
    exact spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  have hφeq : φ = spFlow E :=
    CoulombCutoff.timedepFlow_unique (fun t => spVF_lipschitzWith (le_trans zero_le_one (le_max_left 1 K)) (by
      intro r x y
      have hdiff : Differentiable ℝ (E r) := hEd r
      have hconv : Convex ℝ (Set.univ : Set Pos) := convex_univ
      have hderiv : ∀ w ∈ (Set.univ : Set Pos), DifferentiableAt ℝ (E r) w :=
        fun w _ => hdiff w
      have hbd : ∀ w ∈ (Set.univ : Set Pos), ‖fderiv ℝ (E r) w‖ ≤ max 1 K :=
        fun w _ => (hK r w).trans (le_max_right _ _)
      have h := hconv.norm_image_sub_le_of_norm_fderiv_le (f := E r)
        (s := Set.univ) (C := max 1 K) hderiv hbd (Set.mem_univ x) (Set.mem_univ y)
      simpa [norm_sub_rev] using h) t) hflow hflowsp
  have hfeq : (fun t z => spExpTransDens E t z) = f := by
    funext t z
    unfold spExpTransDens f
    rw [hφeq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (fun p : ℝ × Phase => spExpTransDens E p.1 p.2) =
        (fun p : ℝ × Phase => f p.1 p.2) from by funext p; exact congrFun (congrFun hfeq p.1) p.2]
    exact hfcont
  · funext z
    have h : spExpTransDens E 0 z = f 0 z := congrFun (congrFun hfeq 0) z
    rw [h]
    simpa [f] using congrFun hf0 z
  · intro t z
    have ht : spExpTransDens E t = f t := congrFun hfeq t
    rw [ht]
    exact hfpos t z
  · intro t
    have ht : spExpTransDens E t = f t := congrFun hfeq t
    rw [ht]
    exact hfint t
  · intro t
    have ht : spExpTransDens E t = f t := congrFun hfeq t
    rw [ht]
    exact hfmass t
  · intro t z
    have hfun : (fun p : ℝ × Phase => spExpTransDens E p.1 p.2) =
        (fun p : ℝ × Phase => f p.1 p.2) := by
      funext p; exact congrFun (congrFun hfeq p.1) p.2
    rw [hfun]
    exact heq t z

/-! ## Short-time lower bound for the Japanese bracket along `spFlow` -/

/-- Short-time lower bound `⟨Φ_{0,t} z⟩ ≥ (1/3)⟨z⟩` (copy of
`SPFirstOrder.sp_flow_jb_ge`, with reference). -/
lemma spExp_flow_jb_ge {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (z : Phase) :
    (1 / 3 : ℝ) * japaneseBracket z ≤ japaneseBracket (spFlow E 0 t z) := by
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  have ht1 : t ≤ 1 := le_trans htτ (le_trans hτ1 (by norm_num))
  have hdisp := sp_flow_backward_displacement (E := E) (M := M) (L := L)
    (φ := spFlow E) hL0 hEc hLip hφ hM ht0 ht1 z
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hdisp' : ‖spFlow E 0 t z - z‖ ≤ (1 / 4) * ‖z‖ + 1 / 16 := by
    have h1 : t * ‖z‖ ≤ (1 / 4) * ‖z‖ := by gcongr; exact le_trans htτ hτ1
    have h2 : 2 * M * t ≤ 1 / 16 := by
      have : M * t ≤ M * τ := mul_le_mul_of_nonneg_left htτ hM0
      nlinarith
    linarith
  by_cases hz : (1 / 4 : ℝ) ≤ ‖z‖
  · have htri : ‖z‖ ≤ ‖spFlow E 0 t z‖ + ‖spFlow E 0 t z - z‖ := by
      have h := norm_add_le (z - spFlow E 0 t z) (spFlow E 0 t z)
      have e : (z - spFlow E 0 t z) + spFlow E 0 t z = z := by abel
      rw [e, norm_sub_rev] at h
      linarith
    have hΦge : (1 / 2 : ℝ) * ‖z‖ ≤ ‖spFlow E 0 t z‖ := by
      have h16 : (1 / 16 : ℝ) ≤ (1 / 4) * ‖z‖ := by nlinarith
      linarith
    have hQΦ : (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤ phaseNormSq (spFlow E 0 t z) := by
      have hsq1 : ((1 / 2 : ℝ) * ‖z‖) ^ 2 ≤ ‖spFlow E 0 t z‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hΦge 2
      have hsq2 : ‖spFlow E 0 t z‖ ^ 2 ≤ phaseNormSq (spFlow E 0 t z) :=
        norm_sq_le_phaseNormSq _
      nlinarith
    have hQz : phaseNormSq z ≤ 2 * ‖z‖ ^ 2 := phaseNormSq_le_two_norm_sq z
    have hsq : (1 / 9 : ℝ) * japaneseBracket z ^ 2 ≤
        japaneseBracket (spFlow E 0 t z) ^ 2 := by
      rw [japaneseBracket_sq, japaneseBracket_sq]
      have hQ0 : 0 ≤ phaseNormSq z := phaseNormSq_nonneg z
      nlinarith [hQΦ, hQz, hQ0]
    have hjb0 : 0 ≤ japaneseBracket z := (japaneseBracket_pos z).le
    have hjb1 : 0 ≤ japaneseBracket (spFlow E 0 t z) :=
      (japaneseBracket_pos _).le
    calc (1 / 3 : ℝ) * japaneseBracket z
        = Real.sqrt (((1 / 3 : ℝ) * japaneseBracket z) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (japaneseBracket (spFlow E 0 t z) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = japaneseBracket (spFlow E 0 t z) := Real.sqrt_sq hjb1
  · push Not at hz
    have hQz : phaseNormSq z ≤ 1 / 8 := by
      have hsqle : phaseNormSq z ≤ 2 * ‖z‖ ^ 2 := phaseNormSq_le_two_norm_sq z
      have hsq0 : ‖z‖ ^ 2 ≤ (1 / 4) ^ 2 := by
        nlinarith [norm_nonneg z]
      nlinarith
    have hjbz : japaneseBracket z ≤ 2 := by
      have hsq : japaneseBracket z ^ 2 = 1 + phaseNormSq z := japaneseBracket_sq z
      have hpos := (japaneseBracket_pos z).le
      nlinarith
    have hjbΦ : 1 ≤ japaneseBracket (spFlow E 0 t z) :=
      one_le_japaneseBracket _
    nlinarith

/-- Polynomial weight of the flow image (copy of
`SPFirstOrder.sp_flow_jb_weight_le`, with reference). -/
lemma spExp_flow_jb_weight_le {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase,
      japaneseBracket (spFlow E 0 t z) ^ (-q) ≤ A * japaneseBracket z ^ (-q) := by
  refine ⟨(1 / 3 : ℝ) ^ (-q), Real.rpow_nonneg (by norm_num) _, fun t ht z => ?_⟩
  have hge := spExp_flow_jb_ge (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ1 hMτ ht.1 ht.2 z
  have hpos1 : 0 < japaneseBracket (spFlow E 0 t z) := japaneseBracket_pos _
  have hpos2 : 0 < (1 / 3 : ℝ) * japaneseBracket z := by
    have := japaneseBracket_pos z
    positivity
  have hle := Real.rpow_le_rpow_of_nonpos hpos2 hge (by linarith : -q ≤ 0)
  calc japaneseBracket (spFlow E 0 t z) ^ (-q)
      ≤ ((1 / 3 : ℝ) * japaneseBracket z) ^ (-q) := hle
    _ = (1 / 3 : ℝ) ^ (-q) * japaneseBracket z ^ (-q) := by
        rw [Real.mul_rpow (by norm_num) (japaneseBracket_pos z).le]

/-! ## Exponential decay of the transported density -/

lemma spExp_transDens_point_bound {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (z : Phase) :
    spExpTransDens E t z ≤
      (∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(1 / 3 : ℝ) * japaneseBracket z) := by
  have hge := spExp_flow_jb_ge (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ1 hMτ ht0 htτ z
  have hZinv : 0 ≤ (∫ w : Phase, spExpRaw w)⁻¹ :=
    (inv_pos.mpr spExpRaw_integral_pos).le
  unfold spExpTransDens spExpDatum spExpRaw
  have hexp : Real.exp (-japaneseBracket (spFlow E 0 t z)) ≤
      Real.exp (-(1 / 3 : ℝ) * japaneseBracket z) := by
    apply Real.exp_le_exp.mpr
    linarith
  exact mul_le_mul_of_nonneg_left hexp hZinv

/-- Exponential decay of the spatial marginal of the transported density on a
short interval, uniformly in time and space. -/
theorem spExp_density_bound {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t' ∈ Set.Icc 0 τ, ∀ y : Pos,
      ‖spatialDensity (spExpTransDens E) t' y‖ ≤
        C * Real.exp (-(1 / (3 * Real.sqrt 2)) * ‖y‖) := by
  let a : ℝ := 1 / (3 * Real.sqrt 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hint := spExp_integrable_exp_neg_norm ha
  let V : ℝ := ∫ v : Pos, Real.exp (-(a * ‖v‖))
  have hV0 : 0 ≤ V := integral_nonneg fun v => (Real.exp_pos _).le
  refine ⟨(∫ w : Phase, spExpRaw w)⁻¹ * V, mul_nonneg (inv_pos.mpr spExpRaw_integral_pos).le hV0,
    fun t' ht' y => ?_⟩
  have ht'0 : 0 ≤ t' := ht'.1
  have ht'τ : t' ≤ τ := ht'.2
  have hpt : ∀ v : Pos,
      spExpTransDens E t' (y, v) ≤
        (∫ w : Phase, spExpRaw w)⁻¹ *
          (Real.exp (-(a * ‖y‖)) * Real.exp (-(a * ‖v‖))) := by
    intro v
    have h := spExp_transDens_point_bound (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ ht'0 ht'τ (y, v)
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr spExpRaw_integral_pos).le
    have hjb : (‖y‖ + ‖v‖) / Real.sqrt 2 ≤ japaneseBracket (y, v) :=
      japaneseBracket_ge_sum (y, v)
    have hle : -(1 / 3 : ℝ) * japaneseBracket (y, v) ≤
        -(a * ‖y‖) + -(a * ‖v‖) := by
      have : (1 / 3 : ℝ) * japaneseBracket (y, v) ≥
          (1 / 3) * ((‖y‖ + ‖v‖) / Real.sqrt 2) := by
        gcongr
      have h2 : (1 / 3 : ℝ) * ((‖y‖ + ‖v‖) / Real.sqrt 2) = a * ‖y‖ + a * ‖v‖ := by
        simp only [a]; ring
      nlinarith
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hle
  have hslice_cont : Continuous (fun v : Pos => spExpTransDens E t' (y, v)) := by
    -- the flow is continuous in z and `spExpDatum` is continuous
    have hflow : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
      spFlow_isFlow (spFlow_exists hL0 hEc hLip)
    have hF_lip : ∀ r : ℝ, LipschitzWith (Real.toNNReal (max 1 L)) (spVF E r) :=
      fun r => spVF_lipschitzWith hL0 hLip r
    have hcont_flow : Continuous (fun z : Phase => spFlow E 0 t' z) := by
      have h := CoulombCutoff.timedepFlow_lipschitz_in_initial hF_lip hflow 0 t'
      exact LipschitzWith.continuous (K := Real.toNNReal (Real.exp ((max 1 L) * |0 - t'|)))
        (by
          refine LipschitzWith.of_dist_le_mul fun x y => ?_
          rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
          simpa [dist_eq_norm] using h x y)
    exact spExpDatum_contDiff.continuous.comp
      (hcont_flow.comp (continuous_const.prodMk continuous_id))
  have hslice_int : Integrable (fun v : Pos => spExpTransDens E t' (y, v)) := by
    refine (hint.const_mul ((∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(a * ‖y‖)))).mono'
      hslice_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    have h := hpt v
    have hnn : 0 ≤ spExpTransDens E t' (y, v) := by
      unfold spExpTransDens spExpDatum
      exact mul_nonneg (inv_pos.mpr spExpRaw_integral_pos).le (spExpRaw_pos _).le
    rw [Real.norm_of_nonneg hnn]
    calc spExpTransDens E t' (y, v)
        ≤ (∫ w : Phase, spExpRaw w)⁻¹ *
            (Real.exp (-(a * ‖y‖)) * Real.exp (-(a * ‖v‖))) := h
      _ = ((∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(a * ‖y‖))) *
            Real.exp (-(a * ‖v‖)) := by ring
  have hmajor : Integrable (fun v : Pos =>
      ((∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(a * ‖y‖))) *
        Real.exp (-(a * ‖v‖))) :=
    hint.const_mul _
  unfold spatialDensity
  calc ‖∫ v : Pos, spExpTransDens E t' (y, v)‖
      ≤ ∫ v : Pos, ‖spExpTransDens E t' (y, v)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos, ((∫ w : Phase, spExpRaw w)⁻¹ *
          Real.exp (-(a * ‖y‖))) * Real.exp (-(a * ‖v‖)) := by
        refine integral_mono hslice_int.norm hmajor (fun v => ?_)
        have hnn : 0 ≤ spExpTransDens E t' (y, v) := by
          unfold spExpTransDens spExpDatum
          exact mul_nonneg (inv_pos.mpr spExpRaw_integral_pos).le (spExpRaw_pos _).le
        rw [Real.norm_of_nonneg hnn]
        calc spExpTransDens E t' (y, v)
            ≤ (∫ w : Phase, spExpRaw w)⁻¹ *
                (Real.exp (-(a * ‖y‖)) * Real.exp (-(a * ‖v‖))) := hpt v
          _ = ((∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(a * ‖y‖))) *
                Real.exp (-(a * ‖v‖)) := by ring
    _ = ((∫ w : Phase, spExpRaw w)⁻¹ * V) * Real.exp (-(a * ‖y‖)) := by
        rw [integral_const_mul]
        simp only [V, a]
        ring
    _ = (∫ w : Phase, spExpRaw w)⁻¹ * V * Real.exp (-(1 / (3 * Real.sqrt 2)) * ‖y‖) := by
        simp only [a]
        ring

/-- Joint continuity of the spatial marginal of the transported non-Gaussian
density on `[0, τ] × ℝ³`. -/
lemma spExp_density_continuousOn {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hEd : ∀ t, Differentiable ℝ (E t))
    (hDEc : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2))
    {K : ℝ} (hK : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ K)
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32) :
    ContinuousOn (fun p : ℝ × Pos => spatialDensity (spExpTransDens E) p.1 p.2)
      (Set.Icc 0 τ ×ˢ (Set.univ : Set Pos)) := by
  obtain ⟨hTransC1, -, -, -, -, -⟩ :=
    spExp_transDens_transport hEc hEd hDEc hK
  let F : (ℝ × Pos) → Pos → ℝ := fun p v => spExpTransDens E p.1 (p.2, v)
  let bound : Pos → ℝ := fun v =>
    (∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(1 / 3 : ℝ) * ‖v‖)
  have hbound_int : Integrable bound volume := by
    have h := (spExp_integrable_exp_neg_norm (a := 1 / 3) (by norm_num)).const_mul
      (∫ w : Phase, spExpRaw w)⁻¹
    simpa [bound] using h
  have hcont := continuousOn_of_dominated (μ := (volume : Measure Pos))
    (X := ℝ × Pos) (α := Pos) (G := ℝ)
    (s := Set.Icc 0 τ ×ˢ (Set.univ : Set Pos))
    (F := F) (bound := bound) ?_ ?_ hbound_int ?_
  · simpa [F, spatialDensity] using hcont
  · intro p hp
    have hvc : Continuous (fun v : Pos => F p v) := by
      have hjoint : Continuous (fun q : ℝ × Phase => spExpTransDens E q.1 q.2) :=
        hTransC1.continuous
      have hmap : Continuous (fun v : Pos => ((p.1, (p.2, v)) : ℝ × Phase)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      simpa [F, Function.comp_def] using hjoint.comp hmap
    exact hvc.aestronglyMeasurable
  · intro p hp
    filter_upwards with v
    have ht0 : 0 ≤ p.1 := hp.1.1
    have htτ : p.1 ≤ τ := hp.1.2
    have h := spExp_transDens_point_bound (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ ht0 htτ (p.2, v)
    have hnn : 0 ≤ spExpTransDens E p.1 (p.2, v) := by
      unfold spExpTransDens spExpDatum
      exact mul_nonneg (inv_pos.mpr spExpRaw_integral_pos).le (spExpRaw_pos _).le
    rw [Real.norm_of_nonneg hnn]
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr spExpRaw_integral_pos).le
    apply Real.exp_le_exp.mpr
    have hjbs : ‖v‖ ≤ japaneseBracket (p.2, v) := le_japaneseBracket_snd (p.2, v)
    nlinarith
  · apply Filter.Eventually.of_forall
    intro v
    have hjoint : Continuous (fun q : ℝ × Phase => spExpTransDens E q.1 q.2) :=
      hTransC1.continuous
    have hpath : ContinuousOn (fun p : ℝ × Pos => (((p.1, (p.2, v)) : ℝ × Phase)))
        (Set.Icc 0 τ ×ˢ (Set.univ : Set Pos)) := by
      exact (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
    simpa [F, Function.comp_def] using hjoint.comp_continuousOn hpath

end RieszChaos.I1
