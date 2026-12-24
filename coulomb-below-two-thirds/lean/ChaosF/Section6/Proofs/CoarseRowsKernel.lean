module
public import ChaosF.Section6.Proofs.CoarseScales
public import ChaosF.Section6.Proofs.CoarseCmean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def coarseCrow (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) : ℝ :=
  min 1 (gz 16 N*((coarseB F N s z z')^4+(coarseC F N s z z'/scRf N)^4))

noncomputable def coarseRow (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) : ℝ :=
  (min 1 (gz 4 N*coarseB F N s z z')+coarseCrow F N s z z'+
    min 1 (gz 3 N*coarseC F N s z z'/scRf N))/3

theorem coarseCrow_eq {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) :
    F.crow s Z i j = coarseCrow F N s (Z i) (Z j) := by
  unfold Pred.crow coarseCrow
  rw [coarseB_eq,coarseC_eq,div_pow]

theorem coarseRow_eq {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) :
    F.bplus s Z i j+F.crow s Z i j+F.drow s Z i j = 3*coarseRow F N s (Z i) (Z j) := by
  unfold coarseRow Pred.bplus Pred.drow
  rw [coarseB_eq,coarseC_eq,coarseCrow_eq]
  ring

theorem coarseRow_nonneg (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) :
    0 ≤ coarseRow F N s z z' := by
  unfold coarseRow coarseCrow gz scRf powScale
  have hb := coarseB_nonneg F N s z z'
  have hc := coarseC_nonneg F N s z z'
  positivity

theorem coarseRow_le_one (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) :
    coarseRow F N s z z' ≤ 1 := by
  unfold coarseRow coarseCrow
  have h1 := min_le_left (1:ℝ) (gz 4 N*coarseB F N s z z')
  have h2 := min_le_left (1:ℝ) (gz 16 N*((coarseB F N s z z')^4+(coarseC F N s z z'/scRf N)^4))
  have h3 := min_le_left (1:ℝ) (gz 3 N*coarseC F N s z z'/scRf N)
  linarith

theorem coarseRow_symm (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) :
    coarseRow F N s z z' = coarseRow F N s z' z := by
  unfold coarseRow coarseCrow
  simp only [coarseB_symm F N s z z',coarseC_symm F N s z z']

theorem coarseRow_meas {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) :
    Measurable (Function.uncurry (coarseRow F N s)) ∧ Measurable (Function.uncurry (coarseCrow F N s)) := by
  obtain ⟨hb,hc⟩ := coarseBC_meas s P Bs T pad Cf cf h hpad
  have hcr : Measurable (Function.uncurry (coarseCrow F N s)) :=
    measurable_const.min (measurable_const.mul ((hb.pow_const 4).add ((hc.div_const _).pow_const 4)))
  refine ⟨?_,hcr⟩
  exact (((measurable_const.min (measurable_const.mul hb)).add hcr).add
    (measurable_const.min ((measurable_const.mul hc).div_const _))).div_const _

theorem coarse_large_scales (pad Cf : ℝ) (hp : 0 < pad) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → scTau N ≤ pad/2 ∧ Cf*scTau N^2 ≤ 1/8 ∧
      2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4 := by
  obtain ⟨N₁,h₁⟩ := cap_small_power (100194*eta) (pad/2) (by norm_num [eta]) (half_pos hp)
  obtain ⟨N₂,h₂⟩ := cap_small_power (200388*eta) (1/(8*max 1 Cf)) (by norm_num [eta]) (by positivity)
  obtain ⟨N₃,h₃⟩ := cap_small_power (371194*eta) (1/(8*max 1 Cf)) (by norm_num [eta]) (by positivity)
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro N hN hN2
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) hN2)
  have hC : 0 < max 1 Cf := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hτ : scTau N ≤ pad/2 := by
    have hh := h₁ N (by omega)
    unfold scTau powScale
    push_cast
    simpa only [neg_mul] using hh
  have hτ2 : scTau N^2 ≤ 1/(8*max 1 Cf) := by
    have hh := h₂ N (by omega)
    unfold scTau powScale
    rw [←Real.rpow_mul_natCast hn.le]
    convert hh using 1; congr 1; push_cast; ring
  have hρ : scTau N*scYv N/scUv N ≤ 1/(8*max 1 Cf) := by
    have hh := h₃ N (by omega)
    unfold scTau scYv scUv powScale
    rw [←Real.rpow_add hn,←Real.rpow_sub hn]
    convert hh using 1; congr 1; push_cast; ring
  refine ⟨hτ,?_,?_⟩
  · calc
      _ ≤ max 1 Cf*scTau N^2 := by gcongr; exact le_max_right _ _
      _ ≤ max 1 Cf*(1/(8*max 1 Cf)) := by gcongr
      _ = _ := by field_simp
  · have hU : 0 < scUv N := Real.rpow_pos_of_pos hn _
    have hρ' := (div_le_iff₀ hU).mp hρ
    calc
      _ = 2*Cf*(scTau N*(4*scYv N)) := by ring
      _ ≤ 2*max 1 Cf*(scTau N*(4*scYv N)) := by
        have ht : 0 < scTau N := Real.rpow_pos_of_pos hn _
        have hy : 0 < scYv N := Real.rpow_pos_of_pos hn _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (by positivity)
      _ = 8*max 1 Cf*(scTau N*scYv N) := by ring
      _ ≤ 8*max 1 Cf*(1/(8*max 1 Cf)*scUv N) := by gcongr
      _ = _ := by field_simp
end ChaosF.Proofs
