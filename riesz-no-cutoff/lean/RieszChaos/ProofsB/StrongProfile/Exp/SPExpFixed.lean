module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpKernel
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpTransport

/-!
# From a non-Gaussian fixed field to a classical Riesz–Vlasov solution

If `E` is a bounded Lipschitz `C¹` spatial field whose self-field on `[0, τ]`
equals `rieszField α (spExpTransDens E)`, then `spExpTransDens E` is a
positive classical solution of the Riesz–Vlasov equation on `[0, τ]` with
unit mass, exponential decay and bounded Lipschitz self-field.  This isolates
the remaining fixed-field existence step for the non-Gaussian datum.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos

lemma spExp_transDens_slice_integrable {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hEd : ∀ t, Differentiable ℝ (E t))
    (hDEc : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2))
    {K : ℝ} (hK : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ K)
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (x : Pos) :
    Integrable (fun v : Pos => spExpTransDens E t (x, v)) := by
  obtain ⟨hTransC1, -, -, -, -, -⟩ := spExp_transDens_transport hEc hEd hDEc hK
  have hcont : Continuous (fun v : Pos => spExpTransDens E t (x, v)) := by
    have hjoint : Continuous (fun q : ℝ × Phase => spExpTransDens E q.1 q.2) :=
      hTransC1.continuous
    have hmap : Continuous (fun v : Pos => ((t, (x, v)) : ℝ × Phase)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    simpa [Function.comp_def] using hjoint.comp hmap
  have hint := spExp_integrable_exp_neg_norm (a := 1 / 3) (by norm_num)
  refine (hint.const_mul (∫ w : Phase, spExpRaw w)⁻¹).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  have h := spExp_transDens_point_bound (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ1 hMτ ht0 htτ (x, v)
  have hnn : 0 ≤ spExpTransDens E t (x, v) := by
    unfold spExpTransDens spExpDatum
    exact mul_nonneg (inv_pos.mpr spExpRaw_integral_pos).le (spExpRaw_pos _).le
  rw [Real.norm_of_nonneg hnn]
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr spExpRaw_integral_pos).le
  apply Real.exp_le_exp.mpr
  have hjbs : ‖v‖ ≤ japaneseBracket (x, v) := le_japaneseBracket_snd (x, v)
  nlinarith

/-- A self-consistent bounded Lipschitz field for the non-Gaussian datum gives a
classical solution on `[0, τ]` with bounded Lipschitz self-field. -/
theorem spExp_classicalVlasov_of_fixedField
    (α : ℝ) (hα : 1 < α) (hα2 : α < 2)
    {τ M L K : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 4) (hL0 : 0 ≤ L)
    {E : ℝ → Pos → Pos}
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hEd : ∀ t, Differentiable ℝ (E t))
    (hDEc : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2))
    (hK : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ K)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hMτ : M * τ ≤ 1 / 32)
    (hfixed : ∀ t ∈ Set.Icc 0 τ, ∀ x : Pos,
      E t x = rieszField α (spExpTransDens E) t x) :
    IsClassicalVlasovOnInterval α (τ - 1) (spExpTransDens E) ∧
      (∀ t ∈ profileTimeInterval (τ - 1), ∀ z : Phase, 0 < spExpTransDens E t z) ∧
      (∫ z : Phase, spExpTransDens E 0 z = 1) ∧
      UniformBoundedLipschitzField α (τ - 1) (spExpTransDens E) := by
  obtain ⟨hTransC1, hf0, hfpos, hfint, hfmass, heq⟩ :=
    spExp_transDens_transport hEc hEd hDEc hK
  have hT : profileTimeInterval (τ - 1) = Set.Icc 0 τ := by
    unfold profileTimeInterval
    congr 2
    ring
  obtain ⟨Cρ, hCρ0, hρbound⟩ :=
    spExp_density_bound (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ
  have hρcontOn := spExp_density_continuousOn (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hEd hDEc hK hLip hM hτ0.le hτ1 hMτ
  let a : ℝ := 1 / (3 * Real.sqrt 2)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨CK, hCK0, hKint, hKbd⟩ := spExp_kernel_exp_bound hα hα2 ha
  have hslice : ∀ t ∈ Set.Icc 0 τ, ∀ x : Pos,
      Integrable (fun v : Pos => spExpTransDens E t (x, v)) :=
    fun t ht x => spExp_transDens_slice_integrable hL0 hEc hEd hDEc hK hLip hM
      hτ1 hMτ ht.1 ht.2 x
  have hρcont : ∀ t ∈ Set.Icc 0 τ,
      Continuous (fun y : Pos => spatialDensity (spExpTransDens E) t y) := by
    intro t ht
    have hpath : ContinuousOn (fun y : Pos => ((t, y) : ℝ × Pos)) (Set.univ : Set Pos) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hmaps : Set.MapsTo (fun y : Pos => ((t, y) : ℝ × Pos)) (Set.univ : Set Pos)
        (Set.Icc 0 τ ×ˢ (Set.univ : Set Pos)) := fun y _ => ⟨ht, Set.mem_univ y⟩
    have hcomp : ContinuousOn (fun y : Pos => spatialDensity (spExpTransDens E) t y)
        (Set.univ : Set Pos) := by
      have h := hρcontOn.comp hpath hmaps
      simpa [Function.comp_def] using h
    exact continuousOn_univ.mp hcomp
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hT]
      exact hTransC1.contDiffOn
    · intro t ht
      exact hfint t
    · intro t ht x
      rw [hT] at ht
      exact hslice t ht x
    · intro t ht x
      rw [hT] at ht
      have hmeas : AEStronglyMeasurable (fun y : Pos =>
          spatialDensity (spExpTransDens E) t y • rieszKernel α (x - y)) volume := by
        have hk : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
          (RieszChaos.ProofsB.measurable_rieszKernel α).comp
            (measurable_const.sub measurable_id)
        exact (hρcont t ht).aestronglyMeasurable.smul hk.aestronglyMeasurable
      have hmajor : Integrable (fun y : Pos =>
          Cρ * (‖rieszKernel α (x - y)‖ * Real.exp (-a * ‖y‖))) volume :=
        (hKint x).const_mul Cρ
      refine hmajor.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_smul]
      have h1 := hρbound t ht y
      have h2 : 0 ≤ ‖rieszKernel α (x - y)‖ := norm_nonneg _
      calc ‖spatialDensity (spExpTransDens E) t y‖ * ‖rieszKernel α (x - y)‖
          ≤ (Cρ * Real.exp (-a * ‖y‖)) * ‖rieszKernel α (x - y)‖ :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = Cρ * (‖rieszKernel α (x - y)‖ * Real.exp (-a * ‖y‖)) := by ring
    · intro t ht z
      rw [hT] at ht
      have hUD : UniqueDiffWithinAt ℝ ((profileTimeInterval (τ - 1)) ×ˢ
          (Set.univ : Set Phase)) (t, z) := by
        rw [hT]
        exact ((uniqueDiffOn_Icc (a := 0) (b := τ) hτ0).prod
          (uniqueDiffOn_univ (E := Phase))) (t, z) ⟨ht, Set.mem_univ z⟩
      have hfd : fderivWithin ℝ (fun p : ℝ × Phase => spExpTransDens E p.1 p.2)
          ((profileTimeInterval (τ - 1)) ×ˢ (Set.univ : Set Phase)) (t, z) =
          fderiv ℝ (fun p : ℝ × Phase => spExpTransDens E p.1 p.2) (t, z) :=
        (hTransC1.differentiable one_ne_zero (t, z)).hasFDerivAt.hasFDerivWithinAt.fderivWithin hUD
      rw [hfd]
      have hself' : E t (position z) = rieszField α (spExpTransDens E) t (position z) :=
        hfixed t ht (position z)
      have h := heq t z
      simpa [spVF_apply, hself'] using h
  · intro t ht z
    exact hfpos t z
  · have h0 : (0 : ℝ) ∈ profileTimeInterval (τ - 1) := by
      rw [hT]
      exact ⟨le_rfl, hτ0.le⟩
    exact hfmass 0
  · constructor
    · refine ⟨M, le_trans (norm_nonneg _) (hM 0 0), fun t ht z => ?_⟩
      rw [profileTimeInterval_sub_one] at ht
      rw [← hfixed t ht (position z)]
      exact hM t (position z)
    · refine ⟨L, hL0, fun t ht z z' => ?_⟩
      rw [profileTimeInterval_sub_one] at ht
      rw [← hfixed t ht (position z), ← hfixed t ht (position z')]
      calc ‖E t (position z) - E t (position z')‖
          ≤ L * ‖position z - position z'‖ := hLip t (position z) (position z')
        _ ≤ L * phaseDist z z' := by
            gcongr
            have h := prod_norm_le_phaseDist z z'
            have h1 : ‖position z - position z'‖ ≤ ‖z - z'‖ := by
              rw [Prod.norm_def]; exact le_max_left _ _
            exact h1.trans h

end RieszChaos.I1
