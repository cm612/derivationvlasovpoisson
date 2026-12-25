module

public import RieszChaos.ProofsB.IndDResid
public import RieszChaos.ProofsB.MshKernelFub

@[expose] public section

/-!
# Centring of the averaged shell kernel `shlHint` (`IndDCentre`, bound (0))

`shlHint = ∫_0^h β_{s+u}(Φ z)(Φ z') du` (the weight-one triangular average) is centred in each
variable under `μ_s = vlasovMeasure f s`. The proof is that of `mic_tri_centre_first` with the
weight `1 - u/h` replaced by `1`; the Fubini integrability is obtained from the continuity of
the integrand for the weights `1 - u/h` and `1 - u/(2h)` (whose linear combination is `1`).
-/

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- The weight-one Fubini integrability of the shell integrand, from the continuity lemma for
the weights `1 - u/h` and `1 - u/(2h)`, which combine to `1`. -/
lemma indd_fub_weight_one {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {β : ℝ → Phase → Phase → ℝ} {s : ℝ} [IsFiniteMeasure (vlasovMeasure f s)]
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) (_hh : 0 < h)
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    {Cβ : ℝ} (hβb : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase, |β t z z'| ≤ Cβ)
    (hs : s ∈ profileTimeInterval T) (z : Phase) :
    Integrable (fun q : Phase × ℝ =>
      β (micClamp T (s + q.2)) (Φ (micClamp T (s + q.2)) s z) (Φ (micClamp T (s + q.2)) s q.1))
      ((vlasovMeasure f s).prod (volume.restrict (Set.Ioc (0 : ℝ) h))) := by
  have hc1 := msh_fubini_integrand_continuous (h := h) hT hframe hβc hs z
  have hc2 := msh_fubini_integrand_continuous (h := 2 * h) hT hframe hβc hs z
  have hid : (fun q : Phase × ℝ =>
      β (micClamp T (s + q.2)) (Φ (micClamp T (s + q.2)) s z) (Φ (micClamp T (s + q.2)) s q.1)) =
      fun q : Phase × ℝ => -((1 - q.2 / h) *
          β (micClamp T (s + q.2)) (Φ (micClamp T (s + q.2)) s z) (Φ (micClamp T (s + q.2)) s q.1))
        + 2 * ((1 - q.2 / (2 * h)) *
          β (micClamp T (s + q.2)) (Φ (micClamp T (s + q.2)) s z) (Φ (micClamp T (s + q.2)) s q.1)) := by
    funext q
    ring
  have hcont : Continuous (fun q : Phase × ℝ =>
      β (micClamp T (s + q.2)) (Φ (micClamp T (s + q.2)) s z) (Φ (micClamp T (s + q.2)) s q.1)) := by
    rw [hid]
    exact (hc1.neg).add (continuous_const.mul hc2)
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine Integrable.of_bound hcont.aestronglyMeasurable Cβ (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs]
  exact hβb _ (micClamp_mem hT _) _ _

/-- Push-forward invariance and separate centring give the centring of the time-`t` average
of a kernel along the two-time flow `Φ t s`. -/
lemma indd_key_centre {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {β : ℝ → Phase → Phase → ℝ}
    (hcent : ∀ t ∈ profileTimeInterval T, IsSeparatelyCentredKernel (vlasovMeasure f t) (β t))
    (hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => β t q.1 q.2) w)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (t : ℝ) (ht : t ∈ profileTimeInterval T)
    (w : Phase) :
    ∫ x, β t w (Φ t s x) ∂(vlasovMeasure f s) = 0 := by
  have hmem0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2, hT]⟩
  have hpres : MeasurePreserving (Φ t s) (vlasovMeasure f s) (vlasovMeasure f t) := by
    have h1 := hframe.pushes_measure_backward s hs
    have h2 := hframe.pushes_measure t ht
    have h3 := h2.comp h1
    have hfun : (Φ t 0) ∘ (Φ 0 s) = Φ t s :=
      funext fun x => hframe.characteristics.composition t ht 0 hmem0 s hs x
    rwa [hfun] at h3
  have hcont : Continuous (fun y : Phase => β t w y) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact ContinuousAt.comp (g := fun q : Phase × Phase => β t q.1 q.2)
      (hβd t ht (w, y)).continuousAt (continuousAt_const.prodMk continuousAt_id)
  have hmap : ∫ x, β t w (Φ t s x) ∂(vlasovMeasure f s) =
      ∫ y, β t w y ∂(vlasovMeasure f t) := by
    rw [← hpres.map_eq]
    exact (integral_map hpres.measurable.aemeasurable hcont.aestronglyMeasurable).symm
  rw [hmap]
  exact (hcent t ht).1 w

/-- **Centring of `shlHint` in the second variable** under `vlasovMeasure f s`. -/
theorem indd_shlHint_centre_second {α T h r : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {s : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) (hr : 0 < r) (hh : 0 < h) (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) :
    ∫ z', shlHint T h α χ r f Φ s z z' ∂(vlasovMeasure f s) = 0 := by
  have hT : 0 < T := hbase.hT
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  obtain ⟨C, hC0, hC⟩ := msh_shell_bounded hα hbase hχ hr
  have hβb : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      |shellSymmetrisedKernel α χ r f t z z'| ≤ C := by
    intro t ht z z'
    exact hC t ht z z'
  have hfub := indd_fub_weight_one hT hframe hh (msh_shell_continuousOn hα hbase hχ hr) hβb hs' z
  have hsw := integral_integral_swap (f := fun (x : Phase) (u : ℝ) =>
      shellSymmetrisedKernel α χ r f (micClamp T (s + u)) (Φ (micClamp T (s + u)) s z)
        (Φ (micClamp T (s + u)) s x)) hfub
  have hcent : ∀ t ∈ profileTimeInterval T,
      IsSeparatelyCentredKernel (vlasovMeasure f t) (shellSymmetrisedKernel α χ r f t) :=
    fun t ht => msh_shell_separatelyCentred hα hbase hχ hr ht
  have hz : ∀ u : ℝ, ∫ x, shellSymmetrisedKernel α χ r f (micClamp T (s + u))
      (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s x) ∂(vlasovMeasure f s) = 0 :=
    fun u => indd_key_centre hT hframe hcent
      (fun t ht w => msh_shell_differentiableAt hα hbase hχ hr ht w) hs' (micClamp T (s + u))
      (micClamp_mem hT _) (Φ (micClamp T (s + u)) s z)
  unfold shlHint
  simp only [intervalIntegral.integral_of_le hh.le]
  rw [hsw]
  simp only [hz, integral_zero]

/-- **Centring of `shlHint` in the first variable**, by the symmetry of the shell kernel. -/
theorem indd_shlHint_centre_first {α T h r : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {s : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) (hr : 0 < r) (hh : 0 < h) (hs : s ∈ Set.Icc (0 : ℝ) T) (z' : Phase) :
    ∫ z, shlHint T h α χ r f Φ s z z' ∂(vlasovMeasure f s) = 0 := by
  have hsymH : ∀ z z' : Phase, shlHint T h α χ r f Φ s z z' = shlHint T h α χ r f Φ s z' z := by
    intro z z'
    unfold shlHint
    congr 1
    funext u
    exact mic_shell_symmetric α χ r f _ _ _
  have hfn : (fun z => shlHint T h α χ r f Φ s z z') =
      fun z => shlHint T h α χ r f Φ s z' z := funext fun z => hsymH z z'
  simp only [hfn]
  exact indd_shlHint_centre_second hα hbase hframe hχ hr hh hs z'

end RieszChaos.ProofsB
