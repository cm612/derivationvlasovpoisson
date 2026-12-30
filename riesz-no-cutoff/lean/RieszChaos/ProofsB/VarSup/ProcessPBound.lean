module

public import RieszChaos.ProofsB.ECM1Pbound
public import RieszChaos.ProofsB.ExactCoulombIdentityDiagonal
public import RieszChaos.ProofsB.VarSup.ProcessRegSchur
public import RieszChaos.Proofs.BeInitial

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs
open scoped Interval InnerProduct

/-- A uniform bound on the time-integrated symmetric generator yields a
uniform bound on the backward kernel at the same cutoff scale. -/
theorem varSup_process_p_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase,
        |∫ r in s..t, (regularisedPulledBackKernel α χ R f Φ (kpProj 0 T r) z z' +
          regularisedPulledBackKernel α χ R f Φ (kpProj 0 T r) z' z)| ≤ B / R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ D : RegularisedBackwardData α T f χ R, D.base.Φ = Φ →
        ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase,
          |D.Pkernel s t z z'| ≤ C / R := by
  obtain ⟨B, hB, hbound⟩ := hb
  obtain ⟨M, hM, hSchur⟩ := varSup_reg_schur hf hα hχ hΦ
  refine ⟨B * Real.exp (4 * M * T), by positivity, ?_⟩
  intro R hR hR₁ D hD s hs t ht z z'
  let := isProbabilityMeasure_vlasovMeasure_zero hf
  have hsub : Icc (0 : ℝ) T ⊆ profileTimeInterval T := fun _ hu =>
    ⟨hu.1, hu.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have ht' := hsub ht
  have h0 := hsub (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hf.hT.le⟩)
  let := be_openPos_of_pos ((hf.schwartz.contDiff 0 h0).continuous.measurable) (hf.positive 0 h0)
  let K (r : ℝ) := regularisedPulledBackKernel α χ R f Φ (kpProj 0 T r)
  let P (r : ℝ) := D.Pkernel (kpProj 0 T r) t
  have hclamp (r : ℝ) := hsub (kpProj_mem hf.hT.le r)
  have hclamp_cont : Continuous (fun p : ℝ × (Phase × Phase) => (kpProj 0 T p.1, p.2)) :=
    ((kpProj_continuous 0 T).comp continuous_fst).prodMk continuous_snd
  have hFam := rk_smoothFamily hα hf hΦ hχ hR
  have hKc : Continuous (fun p : ℝ × (Phase × Phase) => K p.1 p.2.1 p.2.2) := by
    have h := hFam.cont.comp_continuous hclamp_cont (fun p => ⟨hclamp p.1, mem_univ _⟩)
    exact h
  obtain ⟨CK, hCK, hKbound⟩ := hFam.bdd
  have hKb (r : ℝ) (x y : Phase) : |K r x y| ≤ CK := hKbound _ (hclamp r) x y
  have hcol (r : ℝ) (_ : r ∈ Icc 0 T) (y : Phase) :
      (∫ x, |K r x y| ∂vlasovMeasure f 0) ≤ M := by
    have hmap : Continuous (fun x : Phase => (r, x, y)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hx : Continuous (fun x : Phase => K r x y) := by
      have h := hKc.comp hmap
      exact h
    exact M6.m4_abs_integral_le_of_lintegral hx hM
      ((hSchur R hR _ (hclamp r)).1.col y)
  have hPc : Continuous (fun p : ℝ × (Phase × Phase) => P p.1 p.2.1 p.2.2) := by
    apply D.joint_continuous.comp_continuous
      (f := fun p : ℝ × (Phase × Phase) => ((kpProj 0 T p.1, t), p.2))
    · exact (((kpProj_continuous 0 T).comp continuous_fst).prodMk continuous_const).prodMk
        continuous_snd
    · exact fun p => ⟨⟨hclamp p.1, ht'⟩, mem_univ _⟩
  obtain ⟨CP, hCP, hPbound⟩ := D.bounded
  have hPb (r : ℝ) (x y : Phase) : |P r x y| ≤ CP := hPbound _ (hclamp r) t ht' x y
  have hdiag : P_R D.UR t t = 0 := by
    unfold P_R
    rw [D.regularisedPropagator.identity t ht']
    ext x
    simp
  have hself (x y : Phase) : P t x y = 0 := by
    have hrep := D.represents_Pkernel t ht' t ht'
    rw [hdiag] at hrep
    unfold P
    rw [kpProj_of_mem ht]
    exact continuous_bounded_kernel_eq_zero_of_represents_zero hCP
      (D.phase_contDiff t ht' t ht').continuous (hPbound t ht' t ht') hrep x y
  have hcore (u : ℝ) (hu : u ∈ Icc 0 T) (x y : Phase) :
      P t x y - P u x y = ∫ r in u..t, bi_Gk (vlasovMeasure f 0) K P r x y := by
    change D.Pkernel (kpProj 0 T t) t x y - D.Pkernel (kpProj 0 T u) t x y = _
    rw [kpProj_of_mem ht, kpProj_of_mem hu, (bq_initial hα hf hχ hR D).1 t ht' u (hsub hu) t ht']
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' := uIcc_subset_Icc hu ht hr
    simp only [bi_G, bi_Gk, K, P, hD, kpProj_of_mem hr']
  have hp := M6.m4_gronwall_sup_bound (μ := vlasovMeasure f 0) (Kx := K) (Pk := P)
    hR hM hB hCK hCP ht hKc hPc hKb hcol hPb hself hcore
    (fun u hu x y => hbound R hR hR₁ u hu t ht x y) s hs z z'
  simpa only [P, kpProj_of_mem hs] using hp

end RieszChaos.ProofsB
