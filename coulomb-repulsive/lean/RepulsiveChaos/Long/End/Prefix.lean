module

public import RepulsiveChaos.Long.End.Occupation
public import RepulsiveChaos.Long.End.Level
public import RepulsiveChaos.Long.End.Log

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.LongEnd
open MeasureTheory Set Filter
open scoped ENNReal

theorem levelBudget_le_fast_add_long {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s rho c : ℝ) (tests : FrameTests d)
    (hfl : ∀ i j e, i < j → retainedExcursion a H s rho i j e →
      fastPassage p a H c i j e ∨ longPassage p a H s i e) :
    levelBudget p a P H s rho tests (fun _ _ _ => True) ≤
      levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e) +
      levelBudget p a P H s rho tests (fun i _ e => longPassage p a H s i e) := by
  exact levelBudget_le_add p a P H s rho tests _ _ hfl

/-- The uniform long-level estimate, supplied separately by the long passage proof. -/
def LongLevelInput (D Delta sigma B : ℝ) : Prop :=
  ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests (fun i _ e => longPassage p a H s i e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*
        (Real.sqrt (ell p H)*(stressJReal p a s)^(3/2:ℝ)+ell p H*(stressJReal p a s)^2))

theorem horizon_le_half {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (hT : p.T ≤ (p.N:ℝ)^(5/12:ℝ)) : p.T ≤ (p.N:ℝ)^(1/2:ℝ) := by
  have h2 : 2 ≤ p.N := ha.valid.1
  have hN1 : (1:ℝ) ≤ p.N := by exact_mod_cast (show 1 ≤ p.N by omega)
  exact hT.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))

theorem excursion_budget_of_negative (D delta sigma B : ℝ)
    (hD : 0 < D) (hdelta : 0 < delta) (hsigma : 0 < sigma) (hsigma' : sigma < 1/2)
    (hB : 0 ≤ B) (hlong : LongLevelInput D delta sigma B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a → p.T ≤ (p.N:ℝ)^(1/2:ℝ) →
    ∀ full : FullStress p a, full.Valid p a →
    (∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      negativeTentBudget p a full H s rho) →
    ∀ s ∈ Icc 0 p.T,
      (excursionBudget p a s).toReal ≤ C * (logScale p.N) ^ A *
        ((p.N:ℝ) ^ (p.sigma / 2) * Real.sqrt p.lam * (stressJReal p a s) ^ (3/2:ℝ) +
           p.lam * (stressJReal p a s) ^ 2) := by
  obtain ⟨c, Cf, Af, hc, -, hCf, hAf, Nf, hf⟩ :=
    fast_passage_bound_half D delta sigma B hD hdelta hsigma hsigma'.le hB
  obtain ⟨Cl, Al, hCl, hAl, Ng, hg⟩ := hlong
  obtain ⟨Nd, hd⟩ := long_or_fast c hc
  refine ⟨Cf + Cl, max Af Al, by positivity, hAf.trans (le_max_left _ _),
    max (max Nf Ng) Nd, ?_⟩
  intro n p a hp hN ha hT full hfull hneg s hs
  have hNf : Nf ≤ p.N := by omega
  have hNg : Ng ≤ p.N := by omega
  have hNd : Nd ≤ p.N := by omega
  have hN1 : (1 : ℝ) ≤ p.N := by exact_mod_cast (by have := ha.valid.1; omega : 1 ≤ p.N)
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hh : (2:ℝ) ≤ p.N := by exact_mod_cast ha.valid.1
  have hL : 1 ≤ logScale p.N :=
    (Real.le_log_iff_exp_le (by linarith : 0 < 2 * (p.N : ℝ))).2 (by linarith [Real.exp_one_lt_d9])
  have hL0 : 0 < logScale p.N := zero_lt_one.trans_le hL
  let B₀ := (p.N:ℝ) ^ (p.sigma / 2) * Real.sqrt p.lam * (stressJReal p a s) ^ (3/2:ℝ) +
      p.lam * (stressJReal p a s) ^ 2
  have hJ : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hwhole : excursionBudget p a s ≤ ENNReal.ofReal ((Cf + Cl) * logScale p.N ^ max Af Al * B₀) := by
    apply excursionBudget_le_of_levelBudget
    intro d hdim P H hH rho hrho tests ht
    have hsum := levelBudget_le_fast_add_long p a P H s rho c tests
      (hd p a ha hNd H s rho hH hs hrho)
    have hf' := hf p a hp hNf ha hT P H s rho hdim hH hs hrho tests ht
    have hg' := hg p a hp hNg ha full hfull P H s rho hdim hH hs hrho
      (hneg H s rho hH hs hrho) tests ht
    have hell := ell_le_lam p H hH hlam.le
    have hpow : 1 ≤ (p.N:ℝ) ^ (p.sigma / 2) := Real.one_le_rpow hN1 (by rw [hp.2.2.1]; positivity)
    have hlong_le : Real.sqrt (ell p H) * (stressJReal p a s) ^ (3/2:ℝ) +
        ell p H * (stressJReal p a s) ^ 2 ≤ B₀ := by
      dsimp [B₀]
      have hsq := Real.sqrt_le_sqrt hell
      have hx : Real.sqrt p.lam ≤ (p.N:ℝ) ^ (p.sigma / 2) * Real.sqrt p.lam := by
        simpa using mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg p.lam)
      exact add_le_add (mul_le_mul_of_nonneg_right (hsq.trans hx) (by positivity))
        (mul_le_mul_of_nonneg_right hell (sq_nonneg _))
    have hfL : logScale p.N ^ Af ≤ logScale p.N ^ max Af Al :=
      Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)
    have hgL : logScale p.N ^ Al ≤ logScale p.N ^ max Af Al :=
      Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _)
    refine hsum.trans ((add_le_add hf' hg').trans ?_)
    change ENNReal.ofReal (Cf * logScale p.N ^ Af * B₀) + _ ≤ _
    have hE : 0 ≤ ell p H := by unfold ell; positivity
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Cf * logScale p.N ^ max Af Al * B₀ + Cl * logScale p.N ^ max Af Al * B₀ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfL hCf.le) hB₀)
          (mul_le_mul (mul_le_mul_of_nonneg_left hgL hCl.le) hlong_le
            (by positivity) (by positivity))
      _ = _ := by ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hwhole).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem prefix_input_of_negative (D delta sigma B : ℝ)
    (hD : 0 < D) (hdelta : 0 < delta) (hdelta' : delta ≤ 1/100)
    (hsigma : 0 < sigma) (hsigma' : sigma < delta/2) (hB : 0 ≤ B)
    (hlong : LongLevelInput D delta sigma B) :
    ∃ Cinput : ℝ, 0 < Cinput ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(1/2:ℝ) → ∀ full : FullStress p a, full.Valid p a →
    (∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      negativeTentBudget p a full H s rho) →
    prefixInput p a (delta/4) Cinput := by
  obtain ⟨C,A,hCp,_,N₁,h₁⟩ := excursion_budget_of_negative D delta sigma B
    hD hdelta hsigma (by linarith) hB hlong
  obtain ⟨N₂,h₂⟩ := log_power_absorb A (delta/4 - sigma/2) (by linarith)
  refine ⟨C,hCp,max N₁ N₂,?_⟩
  intro n p a hp hN ha hT full hfull hneg s hs _
  have H₁ : N₁ ≤ p.N := (le_max_left _ _).trans hN
  have H₂ : N₂ ≤ p.N := (le_max_right _ _).trans hN
  have hN1 : (1 : ℝ) ≤ p.N := by exact_mod_cast (by have := ha.valid.1; omega : 1 ≤ p.N)
  have hN0 : (0 : ℝ) < p.N := zero_lt_one.trans_le hN1
  have hJ : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hL := h₂ p.N H₂
  have hz₁ : logScale p.N ^ A * (p.N:ℝ) ^ (p.sigma/2) ≤ (p.N:ℝ) ^ (delta/4) := by
    calc
      _ ≤ (p.N:ℝ) ^ (delta/4 - sigma/2) * (p.N:ℝ) ^ (p.sigma/2) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0, hp.2.2.1]; congr 1; ring
  have hz₂ : logScale p.N ^ A ≤ (p.N:ℝ) ^ (delta/4) :=
    hL.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  refine (h₁ p a hp H₁ ha hT full hfull hneg s hs).trans ?_
  let U := Real.sqrt p.lam * (stressJReal p a s) ^ (3/2:ℝ)
  let V := p.lam * (stressJReal p a s) ^ 2
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  calc
    _ = C * ((logScale p.N ^ A * (p.N:ℝ) ^ (p.sigma/2)) * U + logScale p.N ^ A * V) := by
      dsimp [U,V]; ring
    _ ≤ C * (((p.N:ℝ) ^ (delta/4)) * U + (p.N:ℝ) ^ (delta/4) * V) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hz₁ hU) (mul_le_mul_of_nonneg_right hz₂ hV)) hCp.le
    _ = _ := by dsimp [U,V]; ring

theorem excursion_budget_from_parts (D delta sigma B Cocc : ℝ)
    (hD : 0 < D) (hdelta : 0 < delta) (hsigma : 0 < sigma) (hsigma' : sigma < 1/2)
    (hB : 0 ≤ B) (hC : 0 ≤ Cocc) (hlong : LongLevelInput D delta sigma B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a → p.T ≤ (p.N:ℝ)^(5/12:ℝ) →
    ∀ full : FullStress p a, full.Valid p a →
    (∀ t ∈ Icc 0 p.T, ∀ i : Fin n,
      localCountM full.paths 1 t (full.embed i) - localCountM a 1 t i ≤ Cocc * logScale p.N ^ 4) →
    ∀ s ∈ Icc 0 p.T,
      (excursionBudget p a s).toReal ≤ C * (logScale p.N) ^ A *
        ((p.N:ℝ) ^ (p.sigma / 2) * Real.sqrt p.lam * (stressJReal p a s) ^ (3/2:ℝ) +
           p.lam * (stressJReal p a s) ^ 2) := by
  obtain ⟨C, A, hCp, hA, N₁, h₁⟩ := excursion_budget_of_negative D delta sigma B
    hD hdelta hsigma hsigma' hB hlong
  obtain ⟨N₂, h₂⟩ := negative_from_pointwise_occupation Cocc hC
  refine ⟨C, A, hCp, hA, max N₁ N₂, fun p a hp hN ha hT full hfull hocc s hs => ?_⟩
  exact h₁ p a hp ((le_max_left _ _).trans hN) ha (horizon_le_half ha hT) full hfull
    (h₂ p a ((le_max_right _ _).trans hN) ha full hfull hocc) s hs

theorem prefix_input_of_long (D delta sigma B Cocc : ℝ)
    (hD : 0 < D) (hdelta : 0 < delta) (hdelta' : delta ≤ 1/100)
    (hsigma : 0 < sigma) (hsigma' : sigma < delta/2) (hB : 0 ≤ B) (hC : 0 ≤ Cocc)
    (hlong : LongLevelInput D delta sigma B) :
    ∃ Cinput : ℝ, 0 < Cinput ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(5/12:ℝ) → ∀ full : FullStress p a, full.Valid p a →
    (∀ t ∈ Icc 0 p.T, ∀ i : Fin n,
      localCountM full.paths 1 t (full.embed i) - localCountM a 1 t i ≤ Cocc * logScale p.N ^ 4) →
    prefixInput p a (delta/4) Cinput := by
  obtain ⟨C, hCp, N₁, h₁⟩ := prefix_input_of_negative D delta sigma B
    hD hdelta hdelta' hsigma hsigma' hB hlong
  obtain ⟨N₂, h₂⟩ := negative_from_pointwise_occupation Cocc hC
  refine ⟨C, hCp, max N₁ N₂, fun p a hp hN ha hT full hfull hocc => ?_⟩
  exact h₁ p a hp ((le_max_left _ _).trans hN) ha (horizon_le_half ha hT) full hfull
    (h₂ p a ((le_max_right _ _).trans hN) ha full hfull hocc)

end RepulsiveChaos.LongEnd
