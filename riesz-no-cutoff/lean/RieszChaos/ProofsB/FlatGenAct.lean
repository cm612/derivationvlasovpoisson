module

public import RieszChaos.ProofsB.GenAct
public import RieszChaos.ProofsB.FlatCentring
public import RieszChaos.ProofsB.FlatOperatorBounds
public import RieszChaos.ProofsB.FlatPulledBack
public import RieszChaos.ProofsB.FlatRieszFlowPotential
public import RieszChaos.ProofsB.FlatPullbackAux

/-!
# Flat-profile transposed generator estimates

Flat-profile analogues of the `GenAct` estimates: the velocity gradient
identity, joint continuity, decay, the physical-variable representation of
`physAct`, and uniform boundedness/joint continuity of `genAct` for flat
profiles (using `f_t ψ_t = ∇_v f_t` and the uniform first-variable L¹ bound
`fc_linearisedKernel_lintegral_bound`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.I1

open RieszChaos
open RieszChaos.Proofs
open RieszChaos.ProofsB
open RieszChaos.FlatM4

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma flat_velGrad_eq_smul_score (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (z : Phase) :
    velGrad f t z = f t z • velocityScore f t z := by
  apply ext_inner_right ℝ
  intro w
  rw [velGrad_inner, inner_smul_left]
  simp only [conj_trivial]
  exact (fc_score_inner hf ht z w).symm

lemma flat_velGrad_joint_continuousOn (hf : FlatProfile α T f) :
    ContinuousOn (fun p : ℝ × Phase => velGrad f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  have hfderiv : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    RieszChaos.FlatM4.continuousOn_fderiv_slice hf.classical hf.hT
  have hto : Continuous fun L : Phase →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ Pos).symm
        (L.comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    fun_prop
  exact hto.comp_continuousOn hfderiv

lemma flat_velGrad_continuous_fixed (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Continuous (fun y : Phase => velGrad f t y) := by
  have hc := flat_velGrad_joint_continuousOn hf
  have hcomp : ContinuousOn (fun y : Phase => velGrad f t y) (Set.univ : Set Phase) :=
    hc.comp (f := fun y : Phase => (t, y))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨ht, Set.mem_univ y⟩)
  simpa using continuousOn_univ.mp hcomp

lemma flat_velGrad_decay (hf : FlatProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velGrad f t z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := fc_schwartz_decay_fderiv hf.schwartz
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hnorm : ‖velGrad f t z‖ ≤ ‖fderiv ℝ (f t) z‖ := by
    unfold velGrad
    rw [LinearIsometryEquiv.norm_map]
    have h_inr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [one_mul]
      simp [ContinuousLinearMap.inr, Prod.norm_def]
    calc ‖(fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
        ≤ ‖fderiv ℝ (f t) z‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (f t) z‖ * 1 :=
          mul_le_mul_of_nonneg_left h_inr (norm_nonneg _)
      _ = ‖fderiv ℝ (f t) z‖ := mul_one _
  exact hnorm.trans (hC t ht z)

lemma flat_physAct_eq_conv_sub (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (_hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {U : Phase → ℝ} (hUc : Continuous U) {A : ℝ} (hA0 : 0 ≤ A)
    (hUb : ∀ y : Phase, |U y| ≤ A) (z : Phase) :
    physAct α f Φ t U z =
      convRiesz α (fun _ y => U y • velGrad f t y) t (position (Φ t 0 z))
        - fieldPhys α f t U := by
  unfold physAct convRiesz fieldPhys
  rw [flat_vlasov_integral hf ht (fun y : Phase =>
    linearisedKernel α f t y (Φ t 0 z) * U y)]
  have hpoint : ∀ y : Phase,
      f t y • (linearisedKernel α f t y (Φ t 0 z) * U y) =
        inner ℝ (U y • velGrad f t y)
          (rieszKernel α (position y - position (Φ t 0 z)) -
            rieszField α f t (position y)) := by
    intro y
    unfold linearisedKernel linearisedForceKernel
    rw [flat_velGrad_eq_smul_score hf ht y, smul_smul, real_inner_smul_left]
    simp only [smul_eq_mul]
    ring
  have hEq : (∫ y : Phase, f t y •
        (linearisedKernel α f t y (Φ t 0 z) * U y) ∂(volume : Measure Phase)) =
      ∫ y : Phase, inner ℝ (U y • velGrad f t y)
        (rieszKernel α (position y - position (Φ t 0 z)) -
          rieszField α f t (position y)) ∂(volume : Measure Phase) :=
    integral_congr_ae (Filter.Eventually.of_forall hpoint)
  rw [hEq]
  obtain ⟨Cg, hCg0, hCg⟩ := flat_velGrad_decay hf
  set W : Phase → Pos := fun y => U y • velGrad f t y with hWdef
  set Cw : ℝ := A * Cg with hCwdef
  have hCw0 : 0 ≤ Cw := mul_nonneg hA0 hCg0
  have hWdec : ∀ y : Phase, ‖W y‖ ≤ Cw * japaneseBracket y ^ (-(8 : ℝ)) := by
    intro y
    rw [norm_smul]
    have hu : ‖U y‖ ≤ A := by simpa [Real.norm_eq_abs] using hUb y
    calc ‖U y‖ * ‖velGrad f t y‖
        ≤ A * (Cg * japaneseBracket y ^ (-(8 : ℝ))) :=
          mul_le_mul hu (hCg t ht y) (norm_nonneg _) hA0
      _ = Cw * japaneseBracket y ^ (-(8 : ℝ)) := by rw [hCwdef]; ring
  have hWmeas : Measurable W :=
    hUc.measurable.smul (flat_velGrad_continuous_fixed hf ht).measurable
  have hKmeas : Measurable (fun y : Phase =>
      rieszKernel α (position y - position (Φ t 0 z))) :=
    (pr_rieszKernel_measurable α).comp
      ((measurable_fst : Measurable fun y : Phase => y.1).sub_const _)
  have hintK : Integrable (fun y : Phase => inner ℝ (W y)
      (rieszKernel α (position y - position (Φ t 0 z)))) (volume : Measure Phase) := by
    have hbound := integrable_jb_kernel_phase_shift (α := α) hα Cw hCw0
      (position (Φ t 0 z))
    refine hbound.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (continuous_inner.measurable.comp (hWmeas.prodMk hKmeas)).aestronglyMeasurable
    · calc ‖inner ℝ (W y) (rieszKernel α (position y - position (Φ t 0 z)))‖
          ≤ ‖W y‖ * ‖rieszKernel α (position y - position (Φ t 0 z))‖ :=
            norm_inner_le_norm _ _
        _ ≤ (Cw * japaneseBracket y ^ (-(8 : ℝ))) *
              ‖rieszKernel α (position y - position (Φ t 0 z))‖ :=
            mul_le_mul_of_nonneg_right (hWdec y) (norm_nonneg _)
        _ = Cw * japaneseBracket y ^ (-(8 : ℝ)) *
              ‖rieszKernel α (position y - position (Φ t 0 z))‖ := by ring
  obtain ⟨CE, hCE0, hCE⟩ := flat_field_bounded hf hα
  have hintE : Integrable (fun y : Phase => inner ℝ (W y)
      (rieszField α f t (position y))) (volume : Measure Phase) := by
    have hjb : Integrable (fun y : Phase => japaneseBracket y ^ (-(8 : ℝ)))
        (volume : Measure Phase) := pr_jb_rpow_integrable (r := 8) (by norm_num)
    have hint := hjb.const_mul (Cw * CE)
    refine hint.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have hEmeas : Measurable (fun y : Phase => rieszField α f t (position y)) := by
        have hfixed : Continuous (fun x : Pos => rieszField α f t x) := by
          have hc := RieszChaos.FlatM4.rieszField_continuousOn hα hf
          have hcomp : ContinuousOn (fun x : Pos => rieszField α f t x) (Set.univ : Set Pos) :=
            hc.comp (f := fun x : Pos => (t, x))
              (continuous_const.prodMk continuous_id).continuousOn
              (fun x _ => ⟨ht, Set.mem_univ x⟩)
          simpa using continuousOn_univ.mp hcomp
        exact (hfixed.comp (continuous_fst : Continuous fun y : Phase => y.1)).measurable
      exact (continuous_inner.measurable.comp (hWmeas.prodMk hEmeas)).aestronglyMeasurable
    · calc ‖inner ℝ (W y) (rieszField α f t (position y))‖
          ≤ ‖W y‖ * ‖rieszField α f t (position y)‖ := norm_inner_le_norm _ _
        _ ≤ (Cw * japaneseBracket y ^ (-(8 : ℝ))) * CE :=
            mul_le_mul (hWdec y) (hCE t ht (position y)) (norm_nonneg _)
              (mul_nonneg hCw0 (Real.rpow_nonneg (japaneseBracket_pos y).le _))
        _ = Cw * CE * japaneseBracket y ^ (-(8 : ℝ)) := by ring
  have hsplit : (∫ y : Phase, inner ℝ (U y • velGrad f t y)
      (rieszKernel α (position y - position (Φ t 0 z)) -
        rieszField α f t (position y)) ∂(volume : Measure Phase)) =
      (∫ y : Phase, inner ℝ (U y • velGrad f t y)
          (rieszKernel α (position y - position (Φ t 0 z))) ∂(volume : Measure Phase))
        - ∫ y : Phase, inner ℝ (U y • velGrad f t y)
          (rieszField α f t (position y)) ∂(volume : Measure Phase) := by
    rw [← integral_sub hintK hintE]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => inner_sub_right _ _ _)
  rw [hsplit]

lemma flat_rieszField_continuous_fixed (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun x : Pos => rieszField α f t x) := by
  have hc := RieszChaos.FlatM4.rieszField_continuousOn hα hf
  have hcomp : ContinuousOn (fun x : Pos => rieszField α f t x) (Set.univ : Set Pos) :=
    hc.comp (f := fun x : Pos => (t, x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨ht, Set.mem_univ x⟩)
  simpa using continuousOn_univ.mp hcomp

lemma flat_fieldPhys_param_continuous
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    {S : Set P} {U : P → ℝ → Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hUcont : ContinuousOn (fun q : P × ℝ × Phase => U q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))))
    (hUbd : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ y : Phase, |U p t y| ≤ A) :
    ContinuousOn (fun q : P × ℝ => fieldPhys α f q.2 (U q.1 q.2))
      (S ×ˢ (profileTimeInterval T)) := by
  set S' : Set (P × ℝ) := S ×ˢ profileTimeInterval T with hS'
  obtain ⟨CE, hCE0, hCE⟩ := flat_field_bounded hf hα
  obtain ⟨Cg, hCg0, hCg⟩ := flat_velGrad_decay hf
  let C : ℝ := A * Cg * CE
  have hC0 : 0 ≤ C := by positivity
  have hjb : Integrable (fun y : Phase => japaneseBracket y ^ (-(8 : ℝ)))
      (volume : Measure Phase) := pr_jb_rpow_integrable (r := 8) (by norm_num)
  have hint : Integrable (fun y : Phase => C * japaneseBracket y ^ (-(8 : ℝ)))
      (volume : Measure Phase) := hjb.const_mul C
  let G : P × ℝ → Phase → ℝ := fun q y =>
    inner ℝ (U q.1 q.2 (y) • velGrad f q.2 y) (rieszField α f q.2 (position y))
  have hcont : ContinuousOn (fun q : P × ℝ => ∫ y : Phase, G q y) S' := by
    intro q₀ hq₀
    have hq₀mem : q₀ ∈ S' := hq₀
    obtain ⟨hp₀, ht₀⟩ := hq₀
    refine continuousWithinAt_of_dominated (μ := (volume : Measure Phase))
      (F := G)
      (bound := fun y : Phase => C * japaneseBracket y ^ (-(8 : ℝ)))
      (s := S') (x₀ := q₀) ?_ ?_ hint ?_
    · have hmem : ∀ᶠ q in 𝓝[S'] q₀, q ∈ S' := self_mem_nhdsWithin
      filter_upwards [hmem] with q hqS
      obtain ⟨hpS, htS⟩ := hqS
      have hUc : Continuous fun y : Phase => U q.1 q.2 y := by
        have hmap : Continuous fun y : Phase => (q.1, q.2, y) := by fun_prop
        exact hUcont.comp_continuous hmap (fun y => ⟨hpS, htS, Set.mem_univ _⟩)
      have hVc : Continuous fun y : Phase => velGrad f q.2 y :=
        flat_velGrad_continuous_fixed hf htS
      have hEc : Continuous fun y : Phase => rieszField α f q.2 (position y) :=
        (flat_rieszField_continuous_fixed hf hα htS).comp
          (continuous_fst : Continuous fun y : Phase => y.1)
      exact (continuous_inner.measurable.comp
        ((hUc.smul hVc).measurable.prodMk hEc.measurable)).aestronglyMeasurable
    · have hmem : ∀ᶠ q in 𝓝[S'] q₀, q ∈ S' := self_mem_nhdsWithin
      filter_upwards [hmem] with q hqS
      obtain ⟨hpS, htS⟩ := hqS
      refine Filter.Eventually.of_forall fun y => ?_
      have hUle : ‖U q.1 q.2 y‖ ≤ A := by
        simpa [Real.norm_eq_abs] using hUbd q.1 hpS q.2 htS y
      have hV := hCg q.2 htS y
      have hE := hCE q.2 htS (position y)
      have hjb0 : 0 ≤ japaneseBracket y ^ (-(8 : ℝ)) :=
        Real.rpow_nonneg (japaneseBracket_pos y).le _
      calc ‖G q y‖
          ≤ ‖U q.1 q.2 y • velGrad f q.2 y‖ * ‖rieszField α f q.2 (position y)‖ :=
            norm_inner_le_norm _ _
        _ = ‖U q.1 q.2 y‖ * ‖velGrad f q.2 y‖ * ‖rieszField α f q.2 (position y)‖ := by
            rw [norm_smul]
        _ ≤ A * (Cg * japaneseBracket y ^ (-(8 : ℝ))) * CE := by
            refine mul_le_mul ?_ hE (norm_nonneg _) (by positivity)
            exact mul_le_mul hUle hV (norm_nonneg _) hA0
        _ = C * japaneseBracket y ^ (-(8 : ℝ)) := by
            dsimp [C]; ring
    · refine Filter.Eventually.of_forall fun y => ?_
      have hmap : Continuous fun q : P × ℝ => (q.1, q.2, y) := by fun_prop
      have hUc : ContinuousOn (fun q : P × ℝ => U q.1 q.2 y) S' :=
        hUcont.comp hmap.continuousOn (fun q hq => ⟨hq.1, hq.2, Set.mem_univ _⟩)
      have hVc : ContinuousOn (fun q : P × ℝ => velGrad f q.2 y) S' :=
        (flat_velGrad_joint_continuousOn hf).comp
          (f := fun q : P × ℝ => (q.2, y))
          ((continuous_snd.prodMk continuous_const).continuousOn)
          (fun q hq => ⟨hq.2, Set.mem_univ _⟩)
      have hEc : ContinuousOn (fun q : P × ℝ => rieszField α f q.2 (position y)) S' :=
        (RieszChaos.FlatM4.rieszField_continuousOn hα hf).comp
          (f := fun q : P × ℝ => (q.2, position y))
          ((continuous_snd.prodMk continuous_const).continuousOn)
          (fun q hq => ⟨hq.2, Set.mem_univ _⟩)
      exact (continuous_inner.comp_continuousOn ((hUc.smul hVc).prodMk hEc)).continuousWithinAt
        (x := q₀) hq₀mem
  refine hcont.congr fun q hq => ?_
  unfold fieldPhys
  rfl

lemma flat_conv_component_continuous
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ)
    {S : Set P} {U : P → ℝ → Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hUcont : ContinuousOn (fun q : P × ℝ × Phase => U q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))))
    (hUbd : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ y : Phase, |U p t y| ≤ A) :
    ContinuousOn (fun q : P × ℝ × Phase =>
      convRiesz α (fun _ y => U q.1 q.2.1 y • velGrad f q.2.1 y) q.2.1
        (position (Φ q.2.1 0 q.2.2)))
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
  obtain ⟨Cg, hCg0, hCg⟩ := flat_velGrad_decay hf
  let W : P → ℝ → Phase → Pos := fun p t y => U p t y • velGrad f t y
  have hVel : ContinuousOn (fun q : P × ℝ × Phase => velGrad f q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
    (flat_velGrad_joint_continuousOn hf).comp
      (f := fun q : P × ℝ × Phase => (q.2.1, q.2.2))
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.2.1, Set.mem_univ _⟩)
  have hWcont : ContinuousOn (fun q : P × ℝ × Phase => W q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
    hUcont.smul hVel
  have hCw0 : 0 ≤ A * Cg := mul_nonneg hA0 hCg0
  have hWdec : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ y : Phase,
      ‖W p t y‖ ≤ (A * Cg) * japaneseBracket y ^ (-(8 : ℝ)) := by
    intro p hp t ht y
    change ‖U p t y • velGrad f t y‖ ≤ (A * Cg) * japaneseBracket y ^ (-(8 : ℝ))
    rw [norm_smul]
    have hu : ‖U p t y‖ ≤ A := by simpa [Real.norm_eq_abs] using hUbd p hp t ht y
    calc ‖U p t y‖ * ‖velGrad f t y‖
        ≤ A * (Cg * japaneseBracket y ^ (-(8 : ℝ))) :=
          mul_le_mul hu (hCg t ht y) (norm_nonneg _) hA0
      _ = (A * Cg) * japaneseBracket y ^ (-(8 : ℝ)) := by ring
  have hconv : ContinuousOn (fun q : P × ℝ × Pos =>
      convRiesz α (W q.1) q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Pos))) :=
    convRiesz_joint_continuousOn (α := α) (T := T) (f := f) (Φ := Φ)
      (P := P) hα hframe (S := S) (W := W) hCw0 hWcont hWdec
  have hmap : ContinuousOn (fun q : P × ℝ × Phase =>
      (q.1, q.2.1, position (Φ q.2.1 0 q.2.2)))
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
    have h1 : ContinuousOn (fun q : P × ℝ × Phase => q.1)
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
      continuous_fst.continuousOn
    have h2 : ContinuousOn (fun q : P × ℝ × Phase => q.2.1)
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
      (continuous_fst.comp continuous_snd).continuousOn
    have hΦcont : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
        (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
      hframe.characteristics.contDiffOn.continuousOn
    have hΦ' : ContinuousOn (fun q : P × ℝ × Phase => Φ q.2.1 0 q.2.2)
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
      hΦcont.comp (f := fun q : P × ℝ × Phase => (q.2.1, q.2.2))
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)).continuousOn
        (fun q hq => ⟨hq.2.1, Set.mem_univ _⟩)
    have h3 : ContinuousOn (fun q : P × ℝ × Phase => position (Φ q.2.1 0 q.2.2))
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
      (continuous_fst : Continuous fun x : Phase => x.1).comp_continuousOn hΦ'
    exact h1.prodMk (h2.prodMk h3)
  exact ContinuousOn.comp
    (f := fun q : P × ℝ × Phase => (q.1, q.2.1, position (Φ q.2.1 0 q.2.2)))
    (s := S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase)))
    (t := S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
    (g := fun r : P × ℝ × Pos => convRiesz α (W r.1) r.2.1 r.2.2)
    hconv hmap (fun q hq => ⟨hq.1, hq.2.1, Set.mem_univ _⟩)

lemma flat_field_component_continuous
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    {S : Set P} {U : P → ℝ → Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hUcont : ContinuousOn (fun q : P × ℝ × Phase => U q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))))
    (hUbd : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ y : Phase, |U p t y| ≤ A) :
    ContinuousOn (fun q : P × ℝ × Phase => fieldPhys α f q.2.1 (U q.1 q.2.1))
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
  have hfield := flat_fieldPhys_param_continuous (α := α) (T := T) (f := f)
    hf hα (S := S) (U := U) hA0 hUcont hUbd
  have hmapf : ContinuousOn (fun q : P × ℝ × Phase => (q.1, q.2.1))
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
    continuous_fst.continuousOn.prodMk (continuous_fst.comp continuous_snd).continuousOn
  exact ContinuousOn.comp
    (f := fun q : P × ℝ × Phase => (q.1, q.2.1))
    (s := S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase)))
    (t := S ×ˢ (profileTimeInterval T))
    (g := fun r : P × ℝ => fieldPhys α f r.2 (U r.1 r.2))
    hfield hmapf (fun q hq => ⟨hq.1, hq.2.1⟩)

lemma flat_physAct_param_continuous
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ)
    {S : Set P} {U : P → ℝ → Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hUcont : ContinuousOn (fun q : P × ℝ × Phase => U q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))))
    (hUbd : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ y : Phase, |U p t y| ≤ A) :
    ContinuousOn (fun q : P × ℝ × Phase => physAct α f Φ q.2.1 (U q.1 q.2.1) q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
  have hconv := flat_conv_component_continuous (α := α) (T := T) (f := f) (Φ := Φ)
    (P := P) hf hα hframe (S := S) (U := U) hA0 hUcont hUbd
  have hfield := flat_field_component_continuous (α := α) (T := T) (f := f)
    (P := P) hf hα (S := S) (U := U) hA0 hUcont hUbd
  refine (hconv.sub hfield).congr fun q hq => ?_
  obtain ⟨hpS, htS, hxS⟩ := hq
  have hUc : Continuous fun y : Phase => U q.1 q.2.1 y := by
    have hmap : Continuous fun y : Phase => (q.1, q.2.1, y) := by fun_prop
    exact hUcont.comp_continuous hmap (fun y => ⟨hpS, htS, Set.mem_univ _⟩)
  exact flat_physAct_eq_conv_sub hf hα hframe htS hUc hA0 (hUbd q.1 hpS q.2.1 htS) q.2.2

lemma flat_pulledBackKernel_measurable (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (pulledBackKernel α f Φ t)) := by
  have hL := RieszChaos.FlatM4.flat_linearisedKernel_measurable hf hα ht
  have hΦ : Measurable (Φ t 0) := (hframe.pushes_measure t ht).measurable
  have hmap : Measurable (fun p : Phase × Phase => (Φ t 0 p.1, Φ t 0 p.2)) :=
    (hΦ.comp measurable_fst).prodMk (hΦ.comp measurable_snd)
  have hEq : Function.uncurry (pulledBackKernel α f Φ t) =
      (Function.uncurry (linearisedKernel α f t)) ∘
        (fun p : Phase × Phase => (Φ t 0 p.1, Φ t 0 p.2)) := by
    funext p
    rfl
  rw [hEq]
  exact hL.comp hmap

lemma flat_pulledBackKernel_lintegral_first_le (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ∫⁻ z' : Phase, ‖pulledBackKernel α f Φ t z' z‖ₑ ∂(vlasovMeasure f 0)
        ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC0, hC⟩ := fc_linearisedKernel_lintegral_bound hf hα hframe
  refine ⟨C, hC0, fun t ht z => ?_⟩
  let y' : Phase := Φ t 0 z
  have hphys_meas : Measurable (fun y : Phase => ‖linearisedKernel α f t y y'‖ₑ) :=
    ((RieszChaos.FlatM4.flat_linearisedKernel_measurable hf hα ht).comp
      (measurable_id.prodMk measurable_const)).eNorm
  have hpush2 := (hframe.pushes_measure t ht).lintegral_comp hphys_meas
  have hEq : (∫⁻ z' : Phase, ‖pulledBackKernel α f Φ t z' z‖ₑ
      ∂(vlasovMeasure f 0)) =
      ∫⁻ z' : Phase, ‖linearisedKernel α f t (Φ t 0 z') y'‖ₑ
        ∂(vlasovMeasure f 0) := by
    refine lintegral_congr fun z' => ?_
    simp only [y', pulledBackKernel]
  rw [hEq, hpush2]
  exact hC t ht y'

lemma flat_genAct_bound_uniform (hf : FlatProfile α T f)
    (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (g : Phase → ℝ) (A : ℝ), 0 ≤ A →
      (∀ z : Phase, |g z| ≤ A) → ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
        ‖genAct α f Φ t g z‖ ≤ M * A := by
  obtain ⟨C, hC0, hcol⟩ := flat_pulledBackKernel_lintegral_first_le hf hα hframe
  refine ⟨C, hC0, fun g A hA0 hg t ht z => ?_⟩
  rw [genAct_eq_transposed hframe ht g z]
  let K : Phase → Phase → ℝ := transposedKernel (pulledBackKernel α f Φ t)
  have hKcol : ∫⁻ z' : Phase, ‖K z z'‖ₑ ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal C := by
    simpa [K, transposedKernel] using hcol t ht z
  have hlin : ∫⁻ z' : Phase, ENNReal.ofReal ‖K z z' * g z'‖ ∂(vlasovMeasure f 0) ≤
      ENNReal.ofReal C * ENNReal.ofReal A := by
    calc ∫⁻ z' : Phase, ENNReal.ofReal ‖K z z' * g z'‖ ∂(vlasovMeasure f 0)
        ≤ ∫⁻ z' : Phase, ‖K z z'‖ₑ * ENNReal.ofReal A ∂(vlasovMeasure f 0) := by
          refine lintegral_mono fun z' => ?_
          rw [Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
            Real.eNorm_eq_ofReal_abs]
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hg z')) (by positivity)
      _ = (∫⁻ z' : Phase, ‖K z z'‖ₑ ∂(vlasovMeasure f 0)) * ENNReal.ofReal A := by
          rw [lintegral_mul_const' (μ := vlasovMeasure f 0) (ENNReal.ofReal A)
            (fun z' => ‖K z z'‖ₑ) ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal A := by
          exact mul_le_mul_of_nonneg_right hKcol (by positivity)
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hlin
  refine (norm_integral_le_lintegral_norm (fun z' => K z z' * g z')).trans ?_
  refine hto.trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0, ENNReal.toReal_ofReal hA0]

lemma flat_genAct_param_continuous
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ)
    {S : Set P} {g : P → ℝ → Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hgcont : ContinuousOn (fun q : P × ℝ × Phase => g q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))))
    (hgbd : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      |g p t z| ≤ A) :
    ContinuousOn (fun q : P × ℝ × Phase =>
      genAct α f Φ q.2.1 (g q.1 q.2.1) q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
  let U : P → ℝ → Phase → ℝ := fun p t y => g p t (Φ 0 t y)
  have hUcont : ContinuousOn (fun q : P × ℝ × Phase => U q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
    have hΦ : ContinuousOn (fun q : P × ℝ × Phase => Φ 0 q.2.1 q.2.2)
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
      have hb : ContinuousOn (fun p : ℝ × Phase => Φ 0 p.1 p.2)
          (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
        hframe.characteristics.contDiffOn_backward.continuousOn
      exact hb.comp
        (f := fun q : P × ℝ × Phase => (q.2.1, q.2.2))
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)).continuousOn
        (fun q hq => ⟨hq.2.1, Set.mem_univ _⟩)
    have hmap : ContinuousOn (fun q : P × ℝ × Phase => (q.1, q.2.1, Φ 0 q.2.1 q.2.2))
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
      exact continuousOn_fst.prodMk
        ((continuous_fst.comp continuous_snd).continuousOn.prodMk hΦ)
    exact hgcont.comp hmap (fun q hq => ⟨hq.1, hq.2.1, Set.mem_univ _⟩)
  have hUbd : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ y : Phase, |U p t y| ≤ A :=
    fun p hp t ht y => hgbd p hp t ht (Φ 0 t y)
  have hres := flat_physAct_param_continuous (α := α) (T := T) (f := f) (Φ := Φ)
    (P := P) hf hα hframe (S := S) (U := U) hA0 hUcont hUbd
  refine hres.congr fun q hq => ?_
  rfl

lemma flat_genAct_param_continuous_Icc
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) (hT0 : 0 ≤ T)
    {S : Set P} {g : P → ℝ → Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hgcont : ContinuousOn (fun q : P × ℝ × Phase => g q.1 q.2.1 q.2.2)
      (S ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))))
    (hgbd : ∀ p ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      |g p t z| ≤ A) :
    ContinuousOn (fun q : P × ℝ × Phase =>
      genAct α f Φ q.2.1 (g q.1 q.2.1) q.2.2)
      (S ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
  let proj : ℝ → ℝ := fun s => (Set.projIcc (0 : ℝ) T hT0 s : ℝ)
  have hproj_cont : Continuous proj :=
    continuous_subtypeVal.comp (continuous_projIcc (h := hT0))
  have hproj_mem : ∀ s : ℝ, proj s ∈ Set.Icc (0 : ℝ) T :=
    fun s => (Set.projIcc (0 : ℝ) T hT0 s).2
  have hproj_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, proj s = s := by
    intro s hs
    change (Set.projIcc (0 : ℝ) T hT0 s : ℝ) = s
    rw [Set.projIcc_of_mem hT0 hs]
  let gext : P → ℝ → Phase → ℝ := fun p t z => g p (proj t) z
  have hgext_cont : ContinuousOn (fun q : P × ℝ × Phase => gext q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
    have hmap : ContinuousOn (fun q : P × ℝ × Phase => (q.1, proj q.2.1, q.2.2))
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
      have h1 : ContinuousOn (fun q : P × ℝ × Phase => q.1)
          (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
        continuous_fst.continuousOn
      have h2 : ContinuousOn (fun q : P × ℝ × Phase => proj q.2.1)
          (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
        (hproj_cont.comp (continuous_fst.comp continuous_snd)).continuousOn
      have h3 : ContinuousOn (fun q : P × ℝ × Phase => q.2.2)
          (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
        (continuous_snd.comp continuous_snd).continuousOn
      exact h1.prodMk (h2.prodMk h3)
    exact ContinuousOn.comp
      (f := fun q : P × ℝ × Phase => (q.1, proj q.2.1, q.2.2))
      (s := S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase)))
      (t := S ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)))
      (g := fun r : P × ℝ × Phase => g r.1 r.2.1 r.2.2)
      hgcont hmap (fun q hq => ⟨hq.1, hproj_mem q.2.1, Set.mem_univ _⟩)
  have hgbd_ext : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      |gext p t z| ≤ A := fun p hp t ht z => hgbd p hp (proj t) (hproj_mem t) z
  have hres := flat_genAct_param_continuous (α := α) (T := T) (f := f) (Φ := Φ)
    (P := P) hf hα hframe (S := S) (g := gext) hA0 hgext_cont hgbd_ext
  have hresQ : ContinuousOn (fun q : P × ℝ × Phase =>
      genAct α f Φ q.2.1 (gext q.1 q.2.1) q.2.2)
      (S ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) :=
    hres.mono (by
      intro q hq
      exact ⟨hq.1, mem_profileTimeInterval_of_mem_processTimeInterval hq.2.1, Set.mem_univ _⟩)
  refine hresQ.congr fun q hq => ?_
  simp only [gext, hproj_eq q.2.1 hq.2.1]

end RieszChaos.I1
