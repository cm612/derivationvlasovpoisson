module

public import RieszChaos.ProofsB.E3.RowPkernel
public import RieszChaos.ProofsB.E3.DiffRow
public import RieszChaos.ProofsB.E3.RowMain
public import RieszChaos.ProofsB.E3.CompKernelFacts
public import RieszChaos.ProofsB.ECM1Pbound

@[expose] public section
open MeasureTheory Set Filter Topology RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
  RieszChaos.ProofsB.M6 RieszChaos.ProofsB.SoftGrad
open scoped Interval InnerProduct InnerProductSpace ENNReal NNReal
namespace RieszChaos.ProofsB

lemma lki_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)

lemma lki_abs5 (a b c d e : ℝ) : |a - b - c - d - e| ≤ |a| + |b| + |c| + |d| + |e| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, le_abs_self b, le_abs_self c, le_abs_self d, le_abs_self e],
    by linarith [le_abs_self a, neg_abs_le b, neg_abs_le c, neg_abs_le d, neg_abs_le e]⟩

/-- Abstract weighted Gronwall step: a sup-absorption argument. -/
lemma lki_gronwall {Qf : ℝ → Phase → Phase → ℝ} {t A₀ CR CQ : ℝ}
    (ht0 : 0 ≤ t) (hA0 : 0 ≤ A₀) (hCR : 0 ≤ CR)
    (hbd : ∀ u ∈ Set.Icc (0:ℝ) t, ∀ z z' : Phase, |Qf u z z'| ≤ CQ)
    (hstep : ∀ M : ℝ, 0 ≤ M →
      (∀ r ∈ Set.Icc (0:ℝ) t, ∀ w w' : Phase,
        |Qf r w w'| ≤ M * Real.exp (4 * (CR + 1) * (t - r))) →
      ∀ u ∈ Set.Icc (0:ℝ) t, ∀ z z' : Phase,
        |Qf u z z'| ≤ A₀ + (2 * CR * M / (4 * (CR + 1))) * Real.exp (4 * (CR + 1) * (t - u))) :
    ∀ u ∈ Set.Icc (0:ℝ) t, ∀ z z' : Phase,
      |Qf u z z'| ≤ 2 * A₀ * Real.exp (4 * (CR + 1) * (t - u)) := by
  have hl0 : (0:ℝ) < 4 * (CR + 1) := by linarith
  have hc : 2 * CR / (4 * (CR + 1)) ≤ 1 / 2 := by
    rw [div_le_iff₀ hl0]; linarith
  let S : Set ℝ := {x | ∃ r ∈ Set.Icc (0:ℝ) t, ∃ w w' : Phase,
      x = Real.exp (-(4 * (CR + 1) * (t - r))) * |Qf r w w'|}
  have hSbdd : BddAbove S := by
    refine ⟨CQ, ?_⟩
    rintro x ⟨r, hr, w, w', rfl⟩
    have hexp : Real.exp (-(4 * (CR + 1) * (t - r))) ≤ 1 :=
      lki_exp_neg_le (mul_nonneg hl0.le (sub_nonneg.mpr hr.2))
    calc Real.exp (-(4 * (CR + 1) * (t - r))) * |Qf r w w'|
        ≤ 1 * |Qf r w w'| := mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
      _ ≤ CQ := by rw [one_mul]; exact hbd r hr w w'
  have hSne : S.Nonempty :=
    ⟨Real.exp (-(4 * (CR + 1) * (t - t))) * |Qf t 0 0|, t, ⟨ht0, le_rfl⟩, 0, 0, rfl⟩
  have hKvnn : 0 ≤ sSup S := Real.sSup_nonneg (by
    rintro x ⟨r, _, w, w', rfl⟩
    exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  have hdom : ∀ r ∈ Set.Icc (0:ℝ) t, ∀ w w' : Phase,
      |Qf r w w'| ≤ sSup S * Real.exp (4 * (CR + 1) * (t - r)) := by
    intro r hr w w'
    have h1 : Real.exp (-(4 * (CR + 1) * (t - r))) * |Qf r w w'| ≤ sSup S :=
      le_csSup hSbdd ⟨r, hr, w, w', rfl⟩
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (4 * (CR + 1) * (t - r))).le
    have hprod : Real.exp (-(4 * (CR + 1) * (t - r))) * Real.exp (4 * (CR + 1) * (t - r)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : Real.exp (-(4 * (CR + 1) * (t - r))) * |Qf r w w'| *
        Real.exp (4 * (CR + 1) * (t - r)) = |Qf r w w'| := by
      linear_combination |Qf r w w'| * hprod
    linarith [h2, h3]
  have hKle : sSup S ≤ A₀ + sSup S / 2 := by
    apply csSup_le hSne
    rintro x ⟨r, hr, w, w', rfl⟩
    have hs := hstep (sSup S) hKvnn hdom r hr w w'
    have hexp : 0 ≤ Real.exp (-(4 * (CR + 1) * (t - r))) := (Real.exp_pos _).le
    have hprod : Real.exp (-(4 * (CR + 1) * (t - r))) * Real.exp (4 * (CR + 1) * (t - r)) = 1 := by
      rw [← Real.exp_add]; simp
    have hA1 : Real.exp (-(4 * (CR + 1) * (t - r))) ≤ 1 :=
      lki_exp_neg_le (mul_nonneg hl0.le (sub_nonneg.mpr hr.2))
    calc Real.exp (-(4 * (CR + 1) * (t - r))) * |Qf r w w'|
        ≤ Real.exp (-(4 * (CR + 1) * (t - r))) *
            (A₀ + (2 * CR * sSup S / (4 * (CR + 1))) * Real.exp (4 * (CR + 1) * (t - r))) :=
          mul_le_mul_of_nonneg_left hs hexp
      _ = Real.exp (-(4 * (CR + 1) * (t - r))) * A₀
            + (2 * CR / (4 * (CR + 1))) * sSup S := by
          linear_combination (2 * CR / (4 * (CR + 1))) * sSup S * hprod
      _ ≤ A₀ + sSup S / 2 := by
          have h1 : Real.exp (-(4 * (CR + 1) * (t - r))) * A₀ ≤ A₀ :=
            mul_le_of_le_one_left hA0 hA1
          have h2 : (2 * CR / (4 * (CR + 1))) * sSup S ≤ (1 / 2) * sSup S :=
            mul_le_mul_of_nonneg_right hc hKvnn
          linarith
  have hKvle : sSup S ≤ 2 * A₀ := by linarith
  intro u hu z z'
  calc |Qf u z z'| ≤ sSup S * Real.exp (4 * (CR + 1) * (t - u)) := hdom u hu z z'
    _ ≤ 2 * A₀ * Real.exp (4 * (CR + 1) * (t - u)) :=
        mul_le_mul_of_nonneg_right hKvle (Real.exp_pos _).le

lemma lki_K_cont {T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {u : ℝ} (hu : u ∈ softTimeInterval T0)
    (z' : Phase) :
    Continuous (fun w : Phase => regularisedPulledBackKernel 2 χ R f Φ u w z') := by
  have hcontP := regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ) hf hΦ hT0 hχ hR
  have hmapfn : Continuous (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase))) :=
    (continuous_const (y := u)).prodMk (continuous_id.prodMk continuous_const)
  have hmap : Set.MapsTo (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase)))
      (Set.univ : Set Phase) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    fun w _ => ⟨hu, mem_univ _⟩
  have hc := hcontP.comp hmapfn.continuousOn hmap
  exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)

lemma lki_P_cont_w {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) (r τ : ℝ) (z' : Phase) :
    Continuous (fun w : Phase => m6CanonP hb hΦ N r τ w z') := by
  have h := (m6CanonP_continuous_joint hb hΦ hN).comp
    (show Continuous (fun w : Phase => (((r, τ), (w, z')) : (ℝ × ℝ) × (Phase × Phase))) from
      continuous_const.prodMk (continuous_id.prodMk continuous_const))
  exact h

lemma lki_P_cont_z {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) (r τ : ℝ) (z : Phase) :
    Continuous (fun w : Phase => m6CanonP hb hΦ N r τ z w) := by
  have h := (m6CanonP_continuous_joint hb hΦ hN).comp
    (show Continuous (fun w : Phase => (((r, τ), (z, w)) : (ℝ × ℝ) × (Phase × Phase))) from
      continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact h

lemma lki_right_eq (μ : Measure Phase) (K Q : ℝ → Phase → Phase → ℝ) (u : ℝ) (z z' : Phase) :
    rightCompKernel μ K Q u z z' = ∫ w : Phase, K u w z' * Q u z w ∂μ := by
  unfold rightCompKernel
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

lemma lki_adj_abs {μ : Measure Phase} [IsProbabilityMeasure μ]
    (K Q : ℝ → Phase → Phase → ℝ) (u : ℝ) (z z' : Phase) {CG CH CG' : ℝ}
    (hCG0 : 0 ≤ CG) (hCH0 : 0 ≤ CH)
    (hGc : Continuous (fun w : Phase => K u w z))
    (hHc : Continuous (fun w : Phase => Q u w z'))
    (hGb : ∀ w : Phase, |K u w z| ≤ CG')
    (hcol : ∫ w : Phase, |K u w z| ∂μ ≤ CG)
    (hHb : ∀ w : Phase, |Q u w z'| ≤ CH) :
    |adjCompKernel μ K Q u z z'| ≤ CG * CH := by
  unfold adjCompKernel
  exact m4_comp_abs_le hGc hHc hCG0 hCH0 hGb hcol hHb

lemma lki_right_abs {μ : Measure Phase} [IsProbabilityMeasure μ]
    (K Q : ℝ → Phase → Phase → ℝ) (u : ℝ) (z z' : Phase) {CG CH CG' : ℝ}
    (hCG0 : 0 ≤ CG) (hCH0 : 0 ≤ CH)
    (hGc : Continuous (fun w : Phase => K u w z'))
    (hHc : Continuous (fun w : Phase => Q u z w))
    (hGb : ∀ w : Phase, |K u w z'| ≤ CG')
    (hcol : ∫ w : Phase, |K u w z'| ∂μ ≤ CG)
    (hHb : ∀ w : Phase, |Q u z w| ≤ CH) :
    |rightCompKernel μ K Q u z z'| ≤ CG * CH := by
  rw [lki_right_eq]
  exact m4_comp_abs_le hGc hHc hCG0 hCH0 hGb hcol hHb

end RieszChaos.ProofsB
