module

public import RieszChaos.ProofsB.MshKernel

/-!
# The Fubini input for the shell kernel (M-task 1, `MshKernelFub`)

Integrability of the triangular-averaged integrand of `mic_shell_lag_kernel` (its `hfub`
hypothesis) for the symmetrised shell kernel, from joint continuity and boundedness of
the kernel, which `MshKernel` proves.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-! ## The Fubini input -/

/-- Joint continuity of the characteristic flow `(t,x) ↦ Φ_{t,r}(x)` on `[0,T+1] × Phase`. -/
lemma msh_Phi_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {r : ℝ} (hr : r ∈ profileTimeInterval T) :
    ContinuousOn (fun p : ℝ × Phase => Φ p.1 r p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hA : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := hframe.characteristics.contDiffOn.continuousOn
  have h0 : ContinuousOn (fun x : Phase => Φ 0 r x) univ :=
    hframe.characteristics.contDiffOn_backward.continuousOn.comp
      (f := fun x : Phase => ((r, x) : ℝ × Phase)) (s := univ)
      (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨hr, mem_univ _⟩)
  have h0c : Continuous (fun x : Phase => Φ 0 r x) := continuousOn_univ.mp h0
  have hM : Continuous (fun p : ℝ × Phase => ((p.1, Φ 0 r p.2) : ℝ × Phase)) :=
    continuous_fst.prodMk (h0c.comp continuous_snd)
  have hcomp := hA.comp
    (hM.continuousOn (s := profileTimeInterval T ×ˢ (univ : Set Phase)))
    (fun p hp => ⟨hp.1, mem_univ _⟩)
  refine hcomp.congr fun p hp => ?_
  exact (hframe.characteristics.composition p.1 hp.1 0 h0mem r hr p.2).symm

/-- The integrand of the Fubini input is jointly continuous in the time shift and the
two phase variables. -/
lemma msh_fubini_integrand_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {β : ℝ → Phase → Phase → ℝ} (hT : 0 < T)
    (hframe : IsVlasovFrame α T f Φ) {h : ℝ}
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    {r : ℝ} (hr : r ∈ profileTimeInterval T) (z : Phase) :
    Continuous (fun q : Phase × ℝ => (1 - q.2 / h) *
      β (micClamp T (r + q.2)) (Φ (micClamp T (r + q.2)) r z) (Φ (micClamp T (r + q.2)) r q.1)) := by
  have hu : Continuous (fun q : Phase × ℝ => micClamp T (r + q.2)) :=
    (micClamp_continuous T).comp (continuous_const.add continuous_snd)
  have hΦ := msh_Phi_continuousOn hframe hr
  have hmemu : ∀ q : Phase × ℝ, micClamp T (r + q.2) ∈ profileTimeInterval T :=
    fun q => micClamp_mem hT _
  have hP1 : ContinuousOn (fun q : Phase × ℝ => Φ (micClamp T (r + q.2)) r z) univ :=
    hΦ.comp (hu.prodMk continuous_const).continuousOn (fun q _ => ⟨hmemu q, mem_univ _⟩)
  have hP2 : ContinuousOn (fun q : Phase × ℝ => Φ (micClamp T (r + q.2)) r q.1) univ :=
    hΦ.comp (hu.prodMk continuous_fst).continuousOn (fun q _ => ⟨hmemu q, mem_univ _⟩)
  have hM1 : ContinuousOn (fun q : Phase × ℝ =>
      ((micClamp T (r + q.2), (Φ (micClamp T (r + q.2)) r z, Φ (micClamp T (r + q.2)) r q.1)) :
        ℝ × Phase × Phase)) univ :=
    hu.continuousOn.prodMk (hP1.prodMk hP2)
  have hG := hβc.comp hM1 (fun q _ => ⟨hmemu q, mem_univ _⟩)
  have hfac : Continuous (fun q : Phase × ℝ => 1 - q.2 / h) :=
    continuous_const.sub (continuous_snd.div_const h)
  exact continuousOn_univ.mp (hfac.continuousOn.mul hG)

/-- Integrability of the Fubini integrand of `eq:lag` for a bounded jointly continuous
kernel, on the product of a finite density measure with Lebesgue measure on `(0,h]`. -/
lemma msh_fubini_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {β : ℝ → Phase → Phase → ℝ} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {h : ℝ}
    (hh : 0 < h)
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    {Cβ : ℝ} (hβb : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase, |β t z z'| ≤ Cβ)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) [IsFiniteMeasure (vlasovMeasure f r)] (z : Phase) :
    Integrable (fun q : Phase × ℝ => (1 - q.2 / h) *
      β (micClamp T (r + q.2)) (Φ (micClamp T (r + q.2)) r z) (Φ (micClamp T (r + q.2)) r q.1))
      ((vlasovMeasure f r).prod (volume.restrict (Set.Ioc (0 : ℝ) h))) := by
  have hsplit : (vlasovMeasure f r).prod (volume.restrict (Set.Ioc (0 : ℝ) h)) =
      ((vlasovMeasure f r).prod volume).restrict (univ ×ˢ Set.Ioc (0 : ℝ) h) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hsplit]
  refine Measure.integrableOn_of_bounded (M := Cβ) ?_
    (msh_fubini_integrand_continuous hT hframe hβc hr z).aestronglyMeasurable ?_
  · rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) measure_Ioc_lt_top.ne
  · refine ae_restrict_of_forall_mem (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioc)
      fun q hq => ?_
    have hq2 : q.2 ∈ Set.Ioc (0 : ℝ) h := hq.2
    have hx0 : 0 ≤ q.2 / h := (div_pos hq2.1 hh).le
    have hx1 : q.2 / h ≤ 1 := (div_le_one hh).2 hq2.2
    have hA : |1 - q.2 / h| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have hB := hβb (micClamp T (r + q.2)) (micClamp_mem hT _)
      (Φ (micClamp T (r + q.2)) r z) (Φ (micClamp T (r + q.2)) r q.1)
    rw [Real.norm_eq_abs, abs_mul]
    calc |1 - q.2 / h| * |β (micClamp T (r + q.2)) (Φ (micClamp T (r + q.2)) r z)
          (Φ (micClamp T (r + q.2)) r q.1)|
        ≤ 1 * Cβ := mul_le_mul hA hB (abs_nonneg _) zero_le_one
      _ = Cβ := one_mul _

/-- The Fubini input of `mic_shell_lag_kernel` for the symmetrised shell kernel: integrability
of the averaged integrand, from its joint continuity and boundedness. -/
lemma msh_shell_hfub {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {rr : ℝ} (hrr : 0 < rr) {h : ℝ} (hh : 0 < h)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) (z : Phase) :
    Integrable (fun q : Phase × ℝ => (1 - q.2 / h) *
      shellSymmetrisedKernel α χ rr f (micClamp T (r + q.2))
        (Φ (micClamp T (r + q.2)) r z) (Φ (micClamp T (r + q.2)) r q.1))
      ((vlasovMeasure f r).prod (volume.restrict (Set.Ioc (0 : ℝ) h))) := by
  have := msh_vlasovMeasure_finite hbase.toC2 hr
  obtain ⟨Cβ, _, hCβ⟩ := msh_shell_bounded hα hbase hχ hrr
  exact msh_fubini_integrable hbase.hT hframe hh (msh_shell_continuousOn hα hbase hχ hrr)
    (fun t ht z z' => hCβ t ht z z') hr z

end RieszChaos.ProofsB
