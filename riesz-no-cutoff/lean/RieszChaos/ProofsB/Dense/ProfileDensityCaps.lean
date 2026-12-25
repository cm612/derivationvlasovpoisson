module

public import RieszChaos.ProofsB.Dense.JointProfileDensity

/-! # Uniform true-density caps on compact phase boxes -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric

/-- The actual initial normalised density is bounded above and away
from zero on a fixed phase compact, uniformly on the dense profile ball. -/
theorem dense_initial_density_caps {A : ℝ} (hA : 0≤A)
    {S : Set Phase} (hS : IsCompact S) (hS₀ : S.Nonempty) :
    ∃ c C : ℝ,0<c ∧ 0<C ∧
      ∀ u∈profileOA A,∀ z∈S,c≤normalizedExpDensity u z ∧ normalizedExpDensity u z≤C := by
  let f := normalizedExpDensity (0:CbSmoothProfile)
  have hf : Continuous f := by
    unfold f normalizedExpDensity
    exact continuous_const.mul (Real.continuous_exp.comp
      (japaneseBracket_continuous.neg.add (continuous_const.congr (by intro z; rfl))))
  obtain ⟨zl,hl,Hl⟩ := hS.exists_isMinOn hS₀ hf.continuousOn
  obtain ⟨zu,hu,Hu⟩ := hS.exists_isMaxOn hS₀ hf.continuousOn
  refine ⟨Real.exp (-2*A)*f zl,Real.exp (2*A)*f zu,by positivity [normalizedExpDensity_pos 0 zl],
    by positivity [normalizedExpDensity_pos 0 zu],?_⟩
  intro u hU z hz
  have hn : cbSmoothSeminorm 0 u ≤ cbNorm16 u :=
    Finset.single_le_sum (fun j _=>cbSmoothSeminorm_nonneg j u) (show (0:ℕ)∈Finset.range (16+1) from Finset.mem_range.mpr (by omega))
  have H := dense_initial_log_modulus u 0 z
  rw [sub_zero] at H
  have hg := abs_le.mp (H.trans (mul_le_mul_of_nonneg_left
    (hn.trans (show cbNorm16 u<A from hU).le) (by norm_num)))
  have hleft : Real.exp (-2*A)*f z ≤ normalizedExpDensity u z := by
    change Real.exp (-2*A)*normalizedExpDensity 0 z ≤ normalizedExpDensity u z
    rw [← Real.exp_log (normalizedExpDensity_pos 0 z),←Real.exp_add,
      ←Real.exp_log (normalizedExpDensity_pos u z)]
    exact Real.exp_le_exp.mpr (by linarith [hg.1])
  have hright : normalizedExpDensity u z ≤ Real.exp (2*A)*f z := by
    change normalizedExpDensity u z ≤ Real.exp (2*A)*normalizedExpDensity 0 z
    rw [← Real.exp_log (normalizedExpDensity_pos 0 z),←Real.exp_add,
      ←Real.exp_log (normalizedExpDensity_pos u z)]
    exact Real.exp_le_exp.mpr (by linarith [hg.2])
  exact ⟨(mul_le_mul_of_nonneg_left (Hl hz) (Real.exp_pos _).le).trans hleft,
    hright.trans (mul_le_mul_of_nonneg_left (Hu hz) (Real.exp_pos _).le)⟩

end RieszChaos.ProofsB
