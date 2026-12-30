module

public import RieszChaos.ProofsB.VarSup.ProcessPropDeriv
public import RieszChaos.ProofsB.VarSup.ProcessHSIntegral
public import RieszChaos.ProofsB.SchattenDuhamel

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped Topology

/-- A uniform Hilbert–Schmidt bound on the generator gives a Lipschitz
bound for propagator increments in the first time variable. -/
theorem varSup_process_u_lip {μ : Measure Phase} {b : ℝ} (hb : 0 ≤ b)
    {K : ℝ → Phase → Phase → ℝ} {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hp : IsLinearisedPropagator (Icc 0 b) K T U) (hc : ContinuousOn T (Icc 0 b))
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hm : ∀ r ∈ Icc 0 b, ∃ h : IsHilbertSchmidt (T r), hsNorm _ h ≤ B)
    (hu : ∀ t ∈ Icc 0 b, ∀ s ∈ Icc 0 b, ‖U t s‖ ≤ M)
    {s t u : ℝ} (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b) (hu' : u ∈ Icc 0 b) :
    ∃ h : IsHilbertSchmidt (U t s - U u s), hsNorm _ h ≤ dist t u * (B * M) := by
  let E := Lp ℝ 2 μ
  have hneg {X : E →L[ℝ] E} {c : ℝ} (hX : ∃ h : IsHilbertSchmidt X, hsNorm _ h ≤ c) :
      ∃ h : IsHilbertSchmidt (-X), hsNorm _ h ≤ c := by
    obtain ⟨hX, hx⟩ := hX
    have hn : IsHilbertSchmidt (-X) := ps_isHilbertSchmidt_neg X hX
    refine ⟨hn, ?_⟩
    calc
      hsNorm (-X) hn = hsNorm ((-1 : ℝ) • X) (isHilbertSchmidt_smul X hX (-1)) :=
        sd_hsNorm_congr_op (neg_one_smul ℝ X).symm _ _
      _ = hsNorm X hX := by rw [sd_hsNorm_smul X hX]; simp
      _ ≤ c := hx
  let F (r : ℝ) := -(T r * U r s)
  have hder (r : ℝ) (hr : r ∈ Icc (0 : ℝ) b) :
      HasDerivWithinAt (fun x => U x s) (F r) (Icc 0 b) r :=
    (varSup_prop_deriv hb hp hc hs hr).1
  have hU : ContinuousOn (fun r => U r s) (Icc 0 b) :=
    fun r hr => (hder r hr).continuousWithinAt
  have hF : ContinuousOn F (Icc 0 b) := (hc.mul hU).neg
  have hFbound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) b) :
      ∃ h : IsHilbertSchmidt (F r), hsNorm _ h ≤ B * M := by
    obtain ⟨hTr, hTrB⟩ := hm r hr
    have hcomp : IsHilbertSchmidt (T r * U r s) :=
      ps_isHilbertSchmidt_comp_right (T r) (U r s) hTr
    refine hneg ⟨hcomp, (sd_hsNorm_comp_right_le hTr hcomp).trans ?_⟩
    rw [mul_comm B M]
    exact mul_le_mul (hu r hr s hs) hTrB (hsNorm_nonneg _ hTr) hM
  have hordered (a d : ℝ) (ha : a ∈ Icc (0 : ℝ) b) (hd : d ∈ Icc (0 : ℝ) b)
      (had : a ≤ d) :
      ∃ h : IsHilbertSchmidt (U d s - U a s), hsNorm _ h ≤ (d - a) * (B * M) := by
    have hsub : Icc a d ⊆ Icc 0 b := fun _ hr => ⟨ha.1.trans hr.1, hr.2.trans hd.2⟩
    have hFc : ContinuousOn F (Icc a d) := hF.mono hsub
    have hFTC : (∫ r in a..d, F r) = U d s - U a s := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le had (hU.mono hsub)
        (fun r hr => ?_) (hFc.intervalIntegrable_of_Icc had)
      have hr' : r ∈ Ioo (0 : ℝ) b := ⟨ha.1.trans_lt hr.1, hr.2.trans_le hd.2⟩
      exact (hder r ⟨hr'.1.le, hr'.2.le⟩).hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)
    have hshift (r : ℝ) (hr : r ∈ Icc 0 (d - a)) : r + a ∈ Icc a d :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hc' : ContinuousOn (fun r => F (r + a)) (Icc (0 : ℝ) (d - a)) :=
      hFc.comp (continuous_id.add continuous_const).continuousOn hshift
    have hg := varSup_hs_integral (sub_nonneg.mpr had) (mul_nonneg hB hM)
      (fun r => F (r + a)) hc' (fun r hr => hFbound (r + a) (hsub (hshift r hr)))
    rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel, hFTC] at hg
    exact hg
  rw [Real.dist_eq]
  rcases le_total u t with hut | htu
  · rw [abs_of_nonneg (sub_nonneg.mpr hut)]
    exact hordered u t hu' ht hut
  · rw [abs_of_nonpos (sub_nonpos.mpr htu), neg_sub]
    simpa only [neg_sub] using hneg (hordered t u ht hu' htu)

end RieszChaos.ProofsB
