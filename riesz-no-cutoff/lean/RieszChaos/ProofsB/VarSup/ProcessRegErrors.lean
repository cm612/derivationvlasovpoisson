module

public import RieszChaos.ProofsB.VarSup.ProcessApprox
public import RieszChaos.ProofsB.VarSup.ProcessPairError
public import RieszChaos.ProofsB.VarSup.ProcessH1
public import RieszChaos.ProofsB.VarSup.ProcessPBound
public import RieszChaos.ProofsB.VarSup.ProcessPLip
public import RieszChaos.ProofsB.VarSup.ProcessQSmall
public import RieszChaos.ProofsB.VarSup.ProcessCompCont
public import RieszChaos.ProofsB.VarSup.ProcessQuadInc
public import RieszChaos.ProofsB.VarSup.ProcessPairEnvelope

/-! # Vanishing regularization errors in the backward identity (TeX 580–626) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

theorem varSup_reg_errors (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (h2 : α < 2) (hχ : SmoothCutoff χ) (hΦ : IsVlasovFrame α T f Φ)
    {R : ℕ → ℝ} (hR : ∀ r, 0 < R r) (hr : Tendsto R atTop (𝓝 0))
    (D : ∀ r, RegularisedBackwardData α T f χ (R r)) (hd : ∀ r, (D r).base.Φ = Φ) :
    VarSupRegErrors D := by
  have hp := varSup_process_p_bound hf hα hχ hΦ (varSup_process_h1 hf hα h2 hχ hΦ)
  have hscl := varSup_process_pair_error hf hα h2 hχ hΦ hp hR hr D hd
  obtain ⟨C,hC,hc⟩ := varSup_process_p_lip hf hα h2 hχ hΦ
  let β := (α + 4) / 2
  have hβ : IsRieszExponent β := ⟨by dsimp [β]; linarith [hα.1],by dsimp [β]; linarith⟩
  have hab : α < β := by dsimp [β]; linarith
  have he : 0 < β - α - 1 := by dsimp [β]; linarith
  obtain ⟨M,hM,hq⟩ := varSup_process_q_small hf hα hβ hab hχ hΦ
  let A (r : ℕ) := M * (2 * R r)^(β-α)
  let L (r : ℕ) := 2 * A r * (C / R r)
  have hlim : Tendsto (fun r => 2 * L r * T) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (β - α - 1) (Or.inr he.le)).tendsto.comp hr
    have ht : Tendsto (fun r => R r ^ (β-α-1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow he.ne'] using h
    have heq : (fun r => 2 * L r * T) =
        fun r => (4 * M * 2 ^ (β-α) * C * T) * R r ^ (β-α-1) := by
      funext r
      dsimp only [L,A]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hR r).le,
        Real.rpow_sub (hR r) (β-α) 1, Real.rpow_one]
      ring
    rw [heq]
    simpa using ht.const_mul (4 * M * 2 ^ (β-α) * C * T)
  have hsub : Icc (0 : ℝ) T ⊆ profileTimeInterval T :=
    fun _ h => ⟨h.1, by linarith [h.2]⟩
  intro η hη
  filter_upwards [hscl η hη,hlim.eventually (eventually_le_nhds hη),
    hr.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1))] with r hpair hsmall hr'
  refine Eventually.of_forall fun n s hs => ⟨hpair s hs,?_⟩
  letI := hf.isProbabilityMeasure_vlasovMeasure hΦ (hsub hs)
  have hv := hR r
  have ha : 0 ≤ A r := by unfold A; positivity
  have hl : 0 ≤ L r := by unfold L; positivity
  have hqs := hq (R r) hv s (hsub hs)
  let K := backwardQuadraticKernel (D r) s
  let μ := vlasovMeasure f s
  have hi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
      let H := fun x y => K t x y - K u x y
      MemLp (Function.uncurry H) 2 (μ.prod μ) ∧ IsSeparatelyCentred μ H ∧
        (∫ p, (H p.1 p.2)^2 ∂μ.prod μ) ≤ (L r * dist t u)^2 := by
    have hop := hc _ hv hr' (D r) (hd r) s (hsub hs) t (hsub ht) u (hsub hu)
    unfold L
    rw [mul_assoc (2 * A r)]
    exact varSup_process_quad_inc hf (D r) (hsub hs) (hsub ht) (hsub hu) ha hqs hop
  obtain ⟨b,hb,hb',he'⟩ := varSup_process_pair_envelope (μ := μ) (K := K) hf.hT hs hl
    (varSup_process_p_diag hf (D r) (hsub hs))
    (fun _ ht => varSup_process_comp_meas hf (D r) (hsub hs) hqs.1 (hsub ht))
    (fun x y => (varSup_process_comp_cont hf (D r) (hsub hs) hqs.1 x y).mono hsub)
    hi n
  exact ⟨b,hb,hb'.trans (ENNReal.ofReal_le_ofReal hsmall),
    fun z t ht => he' z t ⟨hs.1.trans ht.1,ht.2⟩⟩

end RieszChaos.ProofsB
