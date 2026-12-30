module

public import RieszChaos.ProofsB.Mid.MidUniformExponent
public import RieszChaos.ProofsB.IndCMom
public import RieszChaos.ProofsB.IndFBase

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Filter Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- Actual triangular shell correction P, with uniform high moments
over the entire shell family. The fixed d₀ selection handles even
discontinuous d(z) approaching 1/2, with no fixed exponent loss. -/
theorem mid_uniform_P_moment {K : Set ℝ} {sc : ℝ → MidScales}
    (h : ShellMidScaleData K sc) {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hα1 : 1<α) (hα2 : α ≤ 2)
    (hdα : ∀ z∈K,(sc z).d ≤ 2-α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (l : ℕ) (hl : 1 ≤ l) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Set.Icc (0:ℝ) T,
      eLpNorm (fun X : Config N=>mshPClamp T ((sc z).h N)
        (shellSymmetrisedKernel α χ ((sc z).r N) f) Φ s X)
        (ENNReal.ofReal (2*(l:ℝ))) (productLaw f s N) ≤
        ENNReal.ofReal (C*(N:ℝ)^(-h.delta/4)) := by
  obtain ⟨d₀,hd0,hdhalf,hdα0,Hd⟩ := mid_uniform_exponent_loss h hα2 hdα (show 0<h.delta/8 by linarith [h.delta_pos])
  obtain ⟨h₀,hh₀,hh₀1,Cm,hCm,Hm⟩ := indc_mom_thm indf_M1L2 hα1 hα2 hd0 hdα0 hdhalf hχ hbase hframe l hl
  obtain ⟨Ch,hCh,Hh⟩ := h.h_little
  obtain ⟨Ci,hCi,Hi⟩ := h.inverse_moment_little
  have hhlim : Tendsto (fun N : ℕ=>Ch*(N:ℝ)^(-h.delta)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop h.delta_pos).comp tendsto_natCast_atTop_atTop))
  have He : ∀ᶠ N : ℕ in atTop,Ch*(N:ℝ)^(-h.delta) ≤ h₀ :=
    (hhlim.eventually (gt_mem_nhds hh₀)).mono (fun _ h=>h.le)
  refine ⟨Cm*(Real.sqrt Ch+Ci),by positivity,?_⟩
  filter_upwards [Hd,Hh,Hi,He,h.r_le_h,h.positive_lengths,eventually_ge_atTop (1:ℕ)] with N hd hh hi he hrh hp hN z hz s hs
  obtain ⟨hr,hhs,hc,hB,hL,hE,hν⟩ := hp z hz
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hhsmall : (sc z).h N ≤ h₀ := (hh z hz).trans (by simpa using he)
  have hr1 : (sc z).r N ≤ 1 := (hrh z hz).trans (hhsmall.trans hh₀1)
  have hds := hd z hz
  have hrd : (sc z).r N^(sc z).d ≤ 1 := Real.rpow_le_one hr.le hr1 (h.d_nonneg z hz)
  have hroot : Real.sqrt ((sc z).h N) ≤ Real.sqrt Ch*(N:ℝ)^(-h.delta/2) := by
    have H := Real.sqrt_le_sqrt (hh z hz)
    simp only [mul_one] at H
    have heq : Real.sqrt ((N:ℝ)^(-h.delta))=(N:ℝ)^(-h.delta/2) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn0.le]
      congr 1; ring
    rw [Real.sqrt_mul hCh,heq] at H
    exact H
  have hterm1 : Real.sqrt ((sc z).h N)*(sc z).r N^d₀ ≤
      Real.sqrt Ch*(N:ℝ)^(-h.delta/4) := by
    have H := mul_le_mul hroot (hds.trans ((mul_le_mul_of_nonneg_left hrd (by positivity)).trans_eq (mul_one _)))
        (by positivity) (by positivity)
    refine H.trans ?_
    have heq : Real.sqrt Ch*(N:ℝ)^(-h.delta/2)*(N:ℝ)^(h.delta/8)=
        Real.sqrt Ch*(N:ℝ)^(-3*h.delta/8) := by
      rw [mul_assoc,←Real.rpow_add hn0]; congr 2; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith [h.delta_pos])) (Real.sqrt_nonneg _)
  have hterm2 : (N:ℝ)⁻¹*(sc z).r N^(-1+d₀) ≤ Ci*(N:ℝ)^(-h.delta/4) := by
    have H : (N:ℝ)⁻¹*(sc z).r N^(-1+d₀) ≤
        (N:ℝ)^(h.delta/8)*((N:ℝ)⁻¹*(sc z).r N^(-1+(sc z).d)) := by
      rw [Real.rpow_add hr,Real.rpow_add hr]
      calc _ ≤ (N:ℝ)⁻¹*((sc z).r N^(-1:ℝ)*((N:ℝ)^(h.delta/8)*(sc z).r N^(sc z).d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hds (by positivity)) (by positivity)
        _ = _ := by ring
    refine H.trans ?_
    have H' := mul_le_mul_of_nonneg_left (hi z hz) (show 0≤(N:ℝ)^(h.delta/8) by positivity)
    simp only [mul_one] at H'
    have heq : (N:ℝ)^(h.delta/8)*(Ci*(N:ℝ)^(-h.delta))=Ci*(N:ℝ)^(-7*h.delta/8) := by
      rw [mul_left_comm,←Real.rpow_add hn0]; congr 2; ring
    rw [heq] at H'
    exact H'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith [h.delta_pos])) hCi)
  rw [show (fun X : Config N=>mshPClamp T ((sc z).h N) (shellSymmetrisedKernel α χ ((sc z).r N) f) Φ s X)=
    (fun X : Config N=>pairKernelAverage (micTriKernel T ((sc z).h N)
      (shellSymmetrisedKernel α χ ((sc z).r N) f) Φ s) X) by
      funext X; unfold mshPClamp; rw [indc_micClamp_of_mem hs]]
  refine (Hm N hN _ _ _ hr (hrh z hz) hhsmall hs).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hCm).trans_eq (by ring)

end RieszChaos.ProofsB
