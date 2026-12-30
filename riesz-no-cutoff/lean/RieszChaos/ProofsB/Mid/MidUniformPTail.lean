module

public import RieszChaos.ProofsB.Mid.MidUniformMoment
public import RieszChaos.ProofsB.IndCShell

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Filter Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- N9: arbitrary strict polynomial tail for the actual P_r at the
half-threshold N^(-δ/8)/2, uniform in the compact shell family
and time. This is derived from the genuine high moments, not assumed. -/
theorem mid_uniform_P_tail {K : Set ℝ} {sc : ℝ → MidScales}
    (h : ShellMidScaleData K sc) {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hα1 : 1<α) (hα2 : α  ≤  2)
    (hdα : ∀ z∈K,(sc z).d  ≤  2-α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Set.Icc (0:ℝ) T,
      (productLaw f s N).real {X : Config N | (N:ℝ)^(-h.delta/8)/2<
        |mshPClamp T ((sc z).h N) (shellSymmetrisedKernel α χ ((sc z).r N) f) Φ s X|}
         ≤  C*(N:ℝ)^(-a) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (4*a/h.delta)
  let l := n+1
  have hl : 1 ≤ l := by unfold l; omega
  have hδ := h.delta_pos
  have hl' : a ≤ h.delta*(l:ℝ)/4 := by
    have hn' : 4*a ≤ (n:ℝ)*h.delta := (div_le_iff₀ hδ).mp hn
    have hnl : (n:ℝ) ≤ (l:ℝ) := by exact_mod_cast Nat.le_succ n
    nlinarith only [hn',mul_le_mul_of_nonneg_right hnl hδ.le]
  obtain ⟨C,hC,HC⟩ := mid_uniform_P_moment h hα1 hα2 hdα hbase hframe hχ l hl
  refine ⟨(2*C)^(2*l),by positivity,?_⟩
  filter_upwards [HC,eventually_ge_atTop (1:ℕ)] with N hm hN z hz s hs
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hlam : 0<(N:ℝ)^(-h.delta/8)/2 := by positivity
  have H := indc_markov (productLaw f s N) (fun X : Config N=>mshPClamp T ((sc z).h N)
    (shellSymmetrisedKernel α χ ((sc z).r N) f) Φ s X) hl
    (mul_nonneg hC (by positivity)) hlam (hm z hz s hs)
  refine H.trans ?_
  have heq : C*(N:ℝ)^(-h.delta/4)/((N:ℝ)^(-h.delta/8)/2)=2*C*(N:ℝ)^(-h.delta/8) := by
    calc _ = 2*C*((N:ℝ)^(-h.delta/4)/(N:ℝ)^(-h.delta/8)) := by ring
      _ = _ := by rw [←Real.rpow_sub hn0]; congr 1; ring
  rw [heq,mul_pow,←Real.rpow_natCast ((N:ℝ)^(-h.delta/8)),←Real.rpow_mul hn0.le]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 ?_) (by positivity)
  push_cast
  linarith

end RieszChaos.ProofsB
