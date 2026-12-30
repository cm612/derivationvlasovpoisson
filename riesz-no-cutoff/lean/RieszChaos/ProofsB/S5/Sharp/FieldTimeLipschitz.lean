module

public import RieszChaos.Proofs.Mass
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.ProofsB.S5.Regularity.S5FieldJets

/-!
# Uniform time-Lipschitz continuity of the Riesz field

Using the Vlasov equation (`pr_hasDerivAt_time`) and dominated convergence in
velocity, the spatial density and hence the Riesz field of a `C2Profile`
are Lipschitz in time, uniformly in the spatial variable.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S10

open RieszChaos
open RieszChaos.Proofs
open RieszChaos.ProofsB

/-- Product-form decay of the Japanese bracket at exponent `16`. -/
lemma japaneseBracket_neg16_le_product (x v : Pos) :
    japaneseBracket ((x, v) : Phase) ^ (-(16 : ℝ)) ≤
      (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
  set a : ℝ := ‖x‖ ^ 2
  set b : ℝ := ‖v‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hA : 0 < 1 + (a + b) := by positivity
  have hB : 0 < (1 + a) * (1 + b) := by positivity
  have hBle : (1 + a) * (1 + b) ≤ (1 + (a + b)) ^ (2 : ℕ) := by
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
  have hjb_eq : japaneseBracket ((x, v) : Phase) ^ (-(16 : ℝ)) =
      (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) := by
    have hpos : 0 < japaneseBracket ((x, v) : Phase) := japaneseBracket_pos _
    have hjb2 : japaneseBracket ((x, v) : Phase) ^ (2 : ℝ) =
        1 + phaseNormSq ((x, v) : Phase) := by
      rw [Real.rpow_two]
      exact japaneseBracket_sq _
    rw [show (-(16 : ℝ)) = (2 : ℝ) * (-(8 : ℝ)) by norm_num, Real.rpow_mul hpos.le, hjb2]
  have hpow : (1 + phaseNormSq ((x, v) : Phase)) ^ (-(8 : ℝ)) =
      ((1 + (a + b)) ^ (2 : ℕ)) ^ (-(4 : ℝ)) := by
    simp only [phaseNormSq, a, b]
    rw [show (-(8 : ℝ)) = (2 : ℝ) * (-(4 : ℝ)) by norm_num,
      Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + (‖x‖ ^ 2 + ‖v‖ ^ 2))]
    rw [Real.rpow_two]
  have hcmp : ((1 + (a + b)) ^ (2 : ℕ)) ^ (-(4 : ℝ)) ≤
      ((1 + a) * (1 + b)) ^ (-(4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hB (by simpa [a, b] using hBle) (by norm_num)
  have hmul : ((1 + a) * (1 + b)) ^ (-(4 : ℝ)) =
      (1 + a) ^ (-(4 : ℝ)) * (1 + b) ^ (-(4 : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
  rw [hjb_eq, hpow]
  exact hcmp.trans_eq (by simpa [a, b] using hmul)

/-- The Vlasov drift is bounded by `K <z>^{-16}` uniformly on `[0,T+1]`. -/
lemma drift_bound_16 {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (f s) z (velocity z, rieszField α f s (position z))‖ ≤
        K * japaneseBracket z ^ (-(16 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay_two 1 (by norm_num) 19
  obtain ⟨CE, hCE0, hCE⟩ := h.field_boundedLipschitz.bounded
  refine ⟨C * (2 + CE), mul_nonneg hC0 (by positivity), fun s hs z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hb : 0 < japaneseBracket z := by linarith
  have hDdecay : ‖fderiv ℝ (f s) z‖ ≤ C * japaneseBracket z ^ (-(18 : ℝ)) := by
    have hk := hC s hs z
    rw [norm_iteratedFDeriv_one] at hk
    rw [show -(18 : ℝ) = -((18 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 18,
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb 18)]
    have hD : 0 ≤ ‖fderiv ℝ (f s) z‖ := norm_nonneg _
    have hmono : ‖fderiv ℝ (f s) z‖ * japaneseBracket z ^ 18 ≤
        ‖fderiv ℝ (f s) z‖ * japaneseBracket z ^ 19 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
    nlinarith [hmono, hk]
  have hzv : ‖velocity z‖ ≤ 2 * japaneseBracket z := by
    have hge := pr_jb_ge z
    have h1 : ‖velocity z‖ ≤ ‖z‖ := by
      rw [Prod.norm_def]; exact le_max_right _ _
    linarith [norm_nonneg z]
  have hpair : ‖(velocity z, rieszField α f s (position z))‖ ≤
      (2 + CE) * japaneseBracket z := by
    rw [Prod.norm_def]
    apply max_le
    · calc ‖velocity z‖ ≤ 2 * japaneseBracket z := hzv
        _ ≤ (2 + CE) * japaneseBracket z := by
            have : (2 : ℝ) ≤ 2 + CE := by linarith
            exact mul_le_mul_of_nonneg_right this hb.le
    · have hE := hCE s hs z
      calc ‖rieszField α f s (position z)‖ ≤ CE := hE
        _ ≤ CE * japaneseBracket z := by
            nlinarith [hCE0, hb1]
        _ ≤ (2 + CE) * japaneseBracket z := by
            have : CE ≤ 2 + CE := by linarith
            exact mul_le_mul_of_nonneg_right this hb.le
  have hL : ‖fderiv ℝ (f s) z (velocity z, rieszField α f s (position z))‖ ≤
      ‖fderiv ℝ (f s) z‖ * ‖(velocity z, rieszField α f s (position z))‖ :=
    (fderiv ℝ (f s) z).le_opNorm _
  have h1 : ‖fderiv ℝ (f s) z (velocity z, rieszField α f s (position z))‖ ≤
      (C * japaneseBracket z ^ (-(18 : ℝ))) *
        ((2 + CE) * japaneseBracket z) :=
    hL.trans (mul_le_mul hDdecay hpair (norm_nonneg _) (by positivity))
  have h2 : (C * japaneseBracket z ^ (-(18 : ℝ))) *
        ((2 + CE) * japaneseBracket z) =
      C * (2 + CE) * (japaneseBracket z ^ (-(18 : ℝ)) * japaneseBracket z) := by ring
  have h3 : japaneseBracket z ^ (-(18 : ℝ)) * japaneseBracket z =
      japaneseBracket z ^ (-(17 : ℝ)) := by
    have h := Real.rpow_add hb (-(18 : ℝ)) (1 : ℝ)
    rw [show (-(18 : ℝ) + 1) = -(17 : ℝ) by norm_num, Real.rpow_one] at h
    exact h.symm
  have h4 : japaneseBracket z ^ (-(17 : ℝ)) ≤ japaneseBracket z ^ (-(16 : ℝ)) := by
    exact Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
  calc ‖fderiv ℝ (f s) z (velocity z, rieszField α f s (position z))‖
      ≤ (C * japaneseBracket z ^ (-(18 : ℝ))) *
          ((2 + CE) * japaneseBracket z) := h1
    _ = C * (2 + CE) * japaneseBracket z ^ (-(17 : ℝ)) := by rw [h2, h3]
    _ ≤ C * (2 + CE) * japaneseBracket z ^ (-(16 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left h4 (mul_nonneg hC0 (by positivity))

/-- The drift integrand at fixed spatial position is continuous in velocity. -/
lemma continuous_drift_fixed_x {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Continuous fun v : Pos => fderiv ℝ (f t) ((x, v) : Phase)
      (velocity ((x, v) : Phase),
        rieszField α f t (position ((x, v) : Phase))) := by
  have hfder : Continuous fun z : Phase => fderiv ℝ (f t) z :=
    (h.contDiff_two t ht).continuous_fderiv (by simp)
  have hz : Continuous fun v : Pos => ((x, v) : Phase) :=
    continuous_const.prodMk continuous_id
  have hfield_v : Continuous fun v : Pos =>
      rieszField α f t (position ((x, v) : Phase)) :=
    (pr_field_continuous h ht).comp hz
  have hvel_v : Continuous fun v : Pos => velocity ((x, v) : Phase) := by
    change Continuous fun v : Pos => v
    exact continuous_id
  have hpair : Continuous fun v : Pos =>
      (velocity ((x, v) : Phase),
        rieszField α f t (position ((x, v) : Phase))) :=
    hvel_v.prodMk hfield_v
  exact (hfder.comp hz).clm_apply hpair

/-- Differentiability in time of the spatial density at fixed `x`, with the
explicit Vlasov drift integral as derivative. -/
lemma hasDerivAt_spatialDensity_time {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) {t : ℝ} (ht : t ∈ Set.Ioo 0 (T + 1)) (x : Pos) :
    HasDerivAt (fun s : ℝ => spatialDensity f s x)
      (∫ v : Pos, -(fderiv ℝ (f t) ((x, v) : Phase)
        (velocity ((x, v) : Phase),
          rieszField α f t (position ((x, v) : Phase))))) t := by
  obtain ⟨K, hK0, hK⟩ := drift_bound_16 h
  let g : Pos → ℝ := fun v =>
    K * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))
  have hgint : Integrable g :=
    (integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)).const_mul _
  have htIcc : t ∈ profileTimeInterval T := Set.Ioo_subset_Icc_self ht
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Pos)) (𝕜 := ℝ)
    (F := fun s v => f s ((x, v) : Phase))
    (F' := fun s v => -(fderiv ℝ (f s) ((x, v) : Phase)
      (velocity ((x, v) : Phase),
        rieszField α f s (position ((x, v) : Phase)))))
    (x₀ := t) (s := Set.Ioo 0 (T + 1)) (bound := g)
    (Ioo_mem_nhds ht.1 ht.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => by
      have hsIcc : s ∈ profileTimeInterval T := Set.Ioo_subset_Icc_self hs
      have hpath : Continuous fun v : Pos => ((x, v) : Phase) :=
        (continuous_const : Continuous fun _ : Pos => x).prodMk
          (continuous_id : Continuous fun v : Pos => v)
      have hcont := (h.contDiff_two s hsIcc).continuous.comp hpath
      exact hcont.aestronglyMeasurable)
    (h.classical.spatialDensity_integrable t htIcc x)
    ((continuous_drift_fixed_x h htIcc x).neg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v s hs => by
      have hsIcc : s ∈ profileTimeInterval T := Set.Ioo_subset_Icc_self hs
      have hd := hK s hsIcc ((x, v) : Phase)
      have hb := japaneseBracket_neg16_le_product x v
      have hle := mul_le_mul_of_nonneg_left hb hK0
      calc ‖-(fderiv ℝ (f s) ((x, v) : Phase)
            (velocity ((x, v) : Phase),
              rieszField α f s (position ((x, v) : Phase))))‖
          = ‖fderiv ℝ (f s) ((x, v) : Phase)
              (velocity ((x, v) : Phase),
                rieszField α f s (position ((x, v) : Phase)))‖ := norm_neg _
        _ ≤ K * japaneseBracket ((x, v) : Phase) ^ (-(16 : ℝ)) := hd
        _ ≤ K * ((1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) := hle
        _ = g v := by dsimp [g]; ring)
    hgint
    (Filter.Eventually.of_forall fun v s hs => by
      simpa [velocity, position] using pr_hasDerivAt_time h hs ((x, v) : Phase))
  have hfun : (fun s : ℝ => spatialDensity f s x) =
      fun s : ℝ => ∫ v : Pos, f s ((x, v) : Phase) := by
    funext s
    rfl
  rw [hfun]
  exact hmain.2

/-- Uniform-in-`x` time-Lipschitz continuity of the spatial density. -/
lemma spatialDensity_time_lipschitz {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      ∀ x : Pos,
        |spatialDensity f t x - spatialDensity f s x| ≤
          M * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * |t - s| := by
  obtain ⟨K, hK0, hK⟩ := drift_bound_16 h
  let I4 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))
  have hI4int : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)
  have hI4nn : 0 ≤ I4 := integral_nonneg fun v => by positivity
  refine ⟨K * I4, mul_nonneg hK0 hI4nn, fun s hs t ht x => ?_⟩
  have hcont : ContinuousOn (fun τ : ℝ => spatialDensity f τ x)
      (profileTimeInterval T) := by
    have hc := spatialDensity_continuousOn h
    have hmap : Continuous fun τ : ℝ => (τ, x) :=
      continuous_id.prodMk continuous_const
    exact hc.comp hmap.continuousOn (fun τ hτ => ⟨hτ, mem_univ x⟩)
  have hderiv : ∀ τ ∈ Set.Ioo 0 (T + 1),
      HasDerivAt (fun q : ℝ => spatialDensity f q x)
        (∫ v : Pos, -(fderiv ℝ (f τ) ((x, v) : Phase)
          (velocity ((x, v) : Phase),
            rieszField α f τ (position ((x, v) : Phase))))) τ :=
    fun τ hτ => hasDerivAt_spatialDensity_time h hτ x
  have hbound : ∀ τ ∈ Set.Ioo 0 (T + 1),
      |∫ v : Pos, -(fderiv ℝ (f τ) ((x, v) : Phase)
          (velocity ((x, v) : Phase),
            rieszField α f τ (position ((x, v) : Phase))))| ≤
        K * I4 * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) := by
    intro τ hτ
    have hdirect : ‖∫ v : Pos, -(fderiv ℝ (f τ) ((x, v) : Phase)
        (velocity ((x, v) : Phase),
          rieszField α f τ (position ((x, v) : Phase))))‖ ≤
        K * I4 * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) := by
      have hcontF : Continuous fun v : Pos => fderiv ℝ (f τ) ((x, v) : Phase)
          (velocity ((x, v) : Phase),
            rieszField α f τ (position ((x, v) : Phase))) :=
        continuous_drift_fixed_x h (Set.Ioo_subset_Icc_self hτ) x
      have hFint : Integrable (fun v : Pos => -(fderiv ℝ (f τ) ((x, v) : Phase)
          (velocity ((x, v) : Phase),
            rieszField α f τ (position ((x, v) : Phase))))) := by
        let g : Pos → ℝ := fun v =>
          K * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))
        have hgint : Integrable g := hI4int.const_mul _
        refine hgint.mono' (hcontF.neg.aestronglyMeasurable) ?_
        refine Filter.Eventually.of_forall fun v => ?_
        have hd := hK τ (Set.Ioo_subset_Icc_self hτ) ((x, v) : Phase)
        have hb := japaneseBracket_neg16_le_product x v
        have hle := mul_le_mul_of_nonneg_left hb hK0
        calc ‖-(fderiv ℝ (f τ) ((x, v) : Phase)
              (velocity ((x, v) : Phase),
                rieszField α f τ (position ((x, v) : Phase))))‖
            = ‖fderiv ℝ (f τ) ((x, v) : Phase)
                (velocity ((x, v) : Phase),
                  rieszField α f τ (position ((x, v) : Phase)))‖ := norm_neg _
          _ ≤ K * japaneseBracket ((x, v) : Phase) ^ (-(16 : ℝ)) := hd
          _ ≤ K * ((1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) := hle
          _ = g v := by dsimp [g]; ring
      have h1 := norm_integral_le_integral_norm (μ := (volume : Measure Pos))
        (fun v : Pos => -(fderiv ℝ (f τ) ((x, v) : Phase)
          (velocity ((x, v) : Phase),
            rieszField α f τ (position ((x, v) : Phase)))))
      have h2 : ∫ v : Pos, ‖-(fderiv ℝ (f τ) ((x, v) : Phase)
            (velocity ((x, v) : Phase),
              rieszField α f τ (position ((x, v) : Phase))))‖ ≤
          ∫ v : Pos, K * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) *
            (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
        refine integral_mono hFint.norm ?_ (fun v => ?_)
        · exact hI4int.const_mul _
        · have hd := hK τ (Set.Ioo_subset_Icc_self hτ) ((x, v) : Phase)
          have hb := japaneseBracket_neg16_le_product x v
          have hle := mul_le_mul_of_nonneg_left hb hK0
          calc ‖-(fderiv ℝ (f τ) ((x, v) : Phase)
                (velocity ((x, v) : Phase),
                  rieszField α f τ (position ((x, v) : Phase))))‖
              = ‖fderiv ℝ (f τ) ((x, v) : Phase)
                  (velocity ((x, v) : Phase),
                    rieszField α f τ (position ((x, v) : Phase)))‖ := norm_neg _
            _ ≤ K * japaneseBracket ((x, v) : Phase) ^ (-(16 : ℝ)) := hd
            _ ≤ K * ((1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) := hle
            _ = K * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by ring
      have h3 : ∫ v : Pos, K * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) *
            (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) = K * I4 * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) := by
        dsimp [I4]
        rw [integral_const_mul]
        ring
      exact (h1.trans h2).trans_eq h3
    rw [Real.norm_eq_abs] at hdirect
    exact hdirect
  by_cases hts : t = s
  · subst t
    simp
  · rcases lt_or_gt_of_ne hts with hlt | hgt
    · -- `t < s`
      have hslope := exists_hasDerivAt_eq_slope
        (f := fun τ : ℝ => spatialDensity f τ x)
        (f' := fun τ : ℝ => ∫ v : Pos, -(fderiv ℝ (f τ) ((x, v) : Phase)
          (velocity ((x, v) : Phase),
            rieszField α f τ (position ((x, v) : Phase)))))
        hlt (hcont.mono (Set.Icc_subset_Icc ht.1 hs.2))
        (fun τ hτ => hderiv τ ⟨lt_of_le_of_lt ht.1 hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩)
      obtain ⟨c, hc, hceq⟩ := hslope
      have hcder := hbound c ⟨lt_of_le_of_lt ht.1 hc.1, lt_of_lt_of_le hc.2 hs.2⟩
      have hdiff_eq : spatialDensity f s x - spatialDensity f t x =
          (∫ v : Pos, -(fderiv ℝ (f c) ((x, v) : Phase)
            (velocity ((x, v) : Phase),
              rieszField α f c (position ((x, v) : Phase))))) * (s - t) := by
        rw [hceq]
        field_simp [(sub_pos.mpr hlt).ne']
      have htsabs : |t - s| = s - t := by
        rw [abs_of_neg (sub_neg.mpr hlt)]
        ring
      rw [show |spatialDensity f t x - spatialDensity f s x| =
          |spatialDensity f s x - spatialDensity f t x| from abs_sub_comm _ _,
        hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt), htsabs]
      have hmul := mul_le_mul_of_nonneg_right hcder (le_of_lt (sub_pos.mpr hlt))
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    · -- `s < t`
      have hslope := exists_hasDerivAt_eq_slope
        (f := fun τ : ℝ => spatialDensity f τ x)
        (f' := fun τ : ℝ => ∫ v : Pos, -(fderiv ℝ (f τ) ((x, v) : Phase)
          (velocity ((x, v) : Phase),
            rieszField α f τ (position ((x, v) : Phase)))))
        hgt (hcont.mono (Set.Icc_subset_Icc hs.1 ht.2))
        (fun τ hτ => hderiv τ ⟨lt_of_le_of_lt hs.1 hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩)
      obtain ⟨c, hc, hceq⟩ := hslope
      have hcder := hbound c ⟨lt_of_le_of_lt hs.1 hc.1, lt_of_lt_of_le hc.2 ht.2⟩
      have hdiff_eq : spatialDensity f t x - spatialDensity f s x =
          (∫ v : Pos, -(fderiv ℝ (f c) ((x, v) : Phase)
            (velocity ((x, v) : Phase),
              rieszField α f c (position ((x, v) : Phase))))) * (t - s) := by
        rw [hceq]
        field_simp [(sub_pos.mpr hgt).ne']
      rw [hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hgt)]
      have hmul := mul_le_mul_of_nonneg_right hcder (le_of_lt (sub_pos.mpr hgt))
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul

/-- Uniform time-Lipschitz continuity of the Riesz field. -/
lemma rieszField_time_lipschitz {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (h : C2Profile α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      ∀ x : Pos, ‖rieszField α f t x - rieszField α f s x‖ ≤ M * |t - s| := by
  obtain ⟨M, hM0, hM⟩ := spatialDensity_time_lipschitz h
  let Ck : ℝ := (∫ z in Metric.ball (0 : Pos) 1, ‖z‖ ^ (-α)) +
    ∫ w : Pos, (1 + ‖w‖ ^ 2) ^ (-(4 : ℝ))
  have hCk0 : 0 ≤ Ck := by
    dsimp [Ck]
    refine add_nonneg ?_ (integral_nonneg fun w => by positivity)
    exact integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg z) _
  refine ⟨M * Ck, mul_nonneg hM0 hCk0, fun s hs t ht x => ?_⟩
  have hsub_int : rieszField α f t x - rieszField α f s x =
      ∫ y : Pos, (spatialDensity f t y - spatialDensity f s y) •
        rieszKernel α (x - y) := by
    unfold rieszField
    rw [← integral_sub (h.classical.field_integrable t ht x)
      (h.classical.field_integrable s hs x)]
    apply integral_congr_ae
    filter_upwards with y
    rw [sub_smul]
  rw [hsub_int]
  let H : Pos → ℝ := fun y =>
    (1 + ‖y‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α (x - y)‖
  have hH_int : Integrable H := by
    let G : Pos → ℝ := fun z =>
      (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖
    have hG : Integrable G := RieszChaos.integrable_kernel_decay hα x
    have hmp : MeasurePreserving (fun y : Pos => x - y) (volume : Measure Pos)
        (volume : Measure Pos) :=
      Measure.measurePreserving_sub_left (volume : Measure Pos) x
    have hcomp := (hmp.integrable_comp hG.aestronglyMeasurable).mpr hG
    have hfun : G ∘ (fun y : Pos => x - y) = H := by
      funext y
      dsimp [G, H]
      have : x - (x - y) = y := by abel
      rw [this]
    rwa [hfun] at hcomp
  have hdiff_int : Integrable (fun y : Pos =>
      (spatialDensity f t y - spatialDensity f s y) • rieszKernel α (x - y)) := by
    have h := (h.classical.field_integrable t ht x).sub
      (h.classical.field_integrable s hs x)
    have hEq : ((fun y : Pos => spatialDensity f t y • rieszKernel α (x - y)) -
        (fun y : Pos => spatialDensity f s y • rieszKernel α (x - y))) =
        fun y : Pos => (spatialDensity f t y - spatialDensity f s y) •
          rieszKernel α (x - y) := by
      funext y
      simp [sub_smul]
    rw [← hEq]
    exact h
  have h1 := norm_integral_le_integral_norm (μ := (volume : Measure Pos))
    (fun y : Pos => (spatialDensity f t y - spatialDensity f s y) •
      rieszKernel α (x - y))
  have h2 : ∫ y : Pos, ‖(spatialDensity f t y - spatialDensity f s y) •
        rieszKernel α (x - y)‖ ≤ ∫ y : Pos, M * |t - s| * H y := by
    refine integral_mono hdiff_int.norm (hH_int.const_mul _) (fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hρ := hM s hs t ht y
    have hKnn : 0 ≤ ‖rieszKernel α (x - y)‖ := norm_nonneg _
    calc |spatialDensity f t y - spatialDensity f s y| *
          ‖rieszKernel α (x - y)‖
        ≤ (M * (1 + ‖y‖ ^ 2) ^ (-(4 : ℝ)) * |t - s|) *
            ‖rieszKernel α (x - y)‖ :=
          mul_le_mul_of_nonneg_right hρ hKnn
      _ = M * |t - s| * H y := by dsimp [H]; ring
  have h3 : ∫ y : Pos, M * |t - s| * H y =
      M * |t - s| * ∫ y : Pos, H y := by
    rw [integral_const_mul]
  have h4 : ∫ y : Pos, H y ≤ Ck := by
    let G : Pos → ℝ := fun z =>
      (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖
    have hH_eq : H = G ∘ (fun y : Pos => x - y) := by
      funext y
      dsimp [G, H]
      have : x - (x - y) = y := by abel
      rw [this]
    have hsubst : ∫ y : Pos, H y = ∫ z : Pos, G z := by
      rw [hH_eq]
      exact integral_sub_left_eq_self G (volume : Measure Pos) x
    rw [hsubst]
    exact RieszChaos.integral_kernel_decay_le hα x
  calc ‖∫ y : Pos, (spatialDensity f t y - spatialDensity f s y) •
        rieszKernel α (x - y)‖
      ≤ ∫ y : Pos, ‖(spatialDensity f t y - spatialDensity f s y) •
          rieszKernel α (x - y)‖ := h1
    _ ≤ ∫ y : Pos, M * |t - s| * H y := h2
    _ = M * |t - s| * ∫ y : Pos, H y := h3
    _ ≤ M * |t - s| * Ck := by
        have hMabs : 0 ≤ M * |t - s| := mul_nonneg hM0 (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left h4 hMabs
    _ = M * Ck * |t - s| := by ring

end RieszChaos.ProofsB.S10
