module

public import RepulsiveChaos.Stress.Setting

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.LongEnd
open MeasureTheory Set
open scoped ENNReal
open Classical

theorem ell_le_lam (p : StressParams) (H : ℝ) (hH : speedScale p H)
    (hlam : 0 ≤ p.lam) : ell p H ≤ p.lam := by
  unfold ell
  apply div_le_self hlam
  nlinarith [hH.choose_spec.2.1, sq_nonneg (H - 1)]

theorem levelBudget_le_add {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s rho : ℝ) (tests : FrameTests d)
    (F G : Fin n → Fin n → (ℝ × ℝ) → Prop)
    (hfl : ∀ i j e, i < j → retainedExcursion a H s rho i j e →
      F i j e ∨ G i j e) :
    levelBudget p a P H s rho tests (fun _ _ _ => True) ≤
      levelBudget p a P H s rho tests (fun i j e => F i j e) +
      levelBudget p a P H s rho tests (fun i j e => G i j e) := by
  simp only [levelBudget, ← mul_add, ← Finset.sum_add_distrib, ← tsum_add]
  gcongr 1
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j hj
  apply tsum_le_tsum
  intro e
  by_cases hr : retainedExcursion a H s rho i j e
  · rcases hfl i j e (Finset.mem_Ioi.1 hj) hr with hf | hl
    · simp only [hr, true_and, ite_true, hf]; exact le_add_right le_rfl
    · simp only [hr, true_and, ite_true, hl]; exact le_add_left le_rfl
  · simp [hr]

theorem excursionBudget_le_of_levelBudget {n : ℕ} (p : StressParams) (a : StressPaths n)
    (s B0 : ℝ) (h : ∀ (d : ℕ), (d = 1 ∨ d = 2) → ∀ (P : CoordinateProj d)
      (H : ℝ), speedScale p H → ∀ rho ∈ Icc (1/2:ℝ) 1, ∀ tests : FrameTests d, tests.Valid →
      levelBudget p a P H s rho tests (fun _ _ _ => True) ≤ ENNReal.ofReal B0) :
    excursionBudget p a s ≤ ENNReal.ofReal B0 := by
  apply sSup_le
  rintro M ⟨d, hd, P, H, tests, hH, ht, rfl⟩
  calc
    _ ≤ ∫⁻ _ in Icc (1/2:ℝ) 1, ENNReal.ofReal B0 :=
      setLIntegral_mono' measurableSet_Icc (fun rho hr => h d hd P H hH rho hr tests ht)
    _ = ENNReal.ofReal B0 * ENNReal.ofReal (1 - 1/2) := by
      rw [setLIntegral_const, Real.volume_Icc]
    _ ≤ ENNReal.ofReal B0 * 1 :=
      by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ = _ := mul_one _

end RepulsiveChaos.LongEnd
