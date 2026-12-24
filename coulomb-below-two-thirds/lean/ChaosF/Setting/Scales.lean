module

public import ChaosF.Setting.Basic

/-! # Part F: the scales of Section 2 (`Coulomb-739.tex` L434-473)

`D = N^(-1/3)`, `s² = q/ε`, `M = q/ε²`, and the table of integers `j` with scale `N^(jη)`, `η = 10^(-6)`.  The names carry the prefix `sc`;
the paper's `R` is `scTau`.  `p = likelihoodScale` is defined in `Setting/Basic.lean`.
-/

@[expose] public section

namespace ChaosF

/-- `N^(jη)`. -/
noncomputable def powScale (j : ℤ) (N : ℕ) : ℝ := (N : ℝ) ^ ((j : ℝ) * eta)

/-- `L = log(2N)`. -/
noncomputable def logScale (N : ℕ) : ℝ := RepulsiveChaos.logScale N

/-- `D = N^(-1/3)`. -/
noncomputable def scD (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- `s = (q/ε)^(1/2)`. -/
noncomputable def scS (β : ℝ) (N : ℕ) : ℝ := Real.sqrt (charge N / coreRadius β N)

/-- `M = q/ε²`. -/
noncomputable def scM (β : ℝ) (N : ℕ) : ℝ := charge N / coreRadius β N ^ 2

noncomputable def scTau : ℕ → ℝ := powScale (-100194)
noncomputable def scH : ℕ → ℝ := powScale (-260880)
noncomputable def scd : ℕ → ℝ := powScale (-370559)
noncomputable def scBigH : ℕ → ℝ := powScale (-173979)
noncomputable def scW : ℕ → ℝ := powScale (-80276)
noncomputable def scWr : ℕ → ℝ := powScale (-86549)
noncomputable def scd0 : ℕ → ℝ := powScale (-217305)
noncomputable def scb : ℕ → ℝ := powScale (-391223)
noncomputable def sch0 : ℕ → ℝ := powScale (-217614)
noncomputable def scds : ℕ → ℝ := powScale (-130440)
noncomputable def scbs : ℕ → ℝ := powScale (-304358)
noncomputable def scUstar : ℕ → ℝ := powScale (-43635)
noncomputable def scRho : ℕ → ℝ := powScale (-565751)
noncomputable def scRf : ℕ → ℝ := powScale (-501919)
noncomputable def scYf : ℕ → ℝ := powScale (-315000)
noncomputable def scP : ℕ → ℝ := powScale 20069
noncomputable def sch1 : ℕ → ℝ := powScale (-219583)
noncomputable def scd1 : ℕ → ℝ := powScale (-390269)
noncomputable def scSigma : ℕ → ℝ := powScale (-658567)
noncomputable def scu0 : ℕ → ℝ := powScale (-90253)
noncomputable def scDprime : ℕ → ℝ := powScale (-350052)

theorem likelihoodScale_eq (N : ℕ) : likelihoodScale N = powScale 100315 N := by
  simp [likelihoodScale, powScale]

/-- `p τ = N^(121 η)` (L468). -/
theorem p_mul_tau {N : ℕ} (hN : 1 ≤ N) : likelihoodScale N * scTau N = powScale 121 N := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  rw [likelihoodScale_eq, scTau, powScale, powScale, powScale, ← Real.rpow_add h]
  congr 1
  push_cast
  ring

end ChaosF
