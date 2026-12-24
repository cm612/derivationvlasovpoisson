module
public import ThermalChaos.Chaos.Prelude.ArithmeticCore
public import ThermalChaos.Chaos.Prelude.CommonLevels
public import ThermalChaos.Infra.Flow.Probability

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem common_event_mass_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
        Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∀ G : Set (Config g N), G = commonLevel g s a ρ A T N (Mstar κ N) →
          1 ≤ Mstar κ N ∧ MeasurableSet G ∧ SymmetricEvent g G ∧
          (∀ Z ∈ G, ENNReal.ofReal T < lifetime g s Z) ∧
          initialLaw g β ρ N Gᶜ ≤ ENNReal.ofReal (C * (N:ℝ)^(-α)) ∧
          ENNReal.ofReal (1/2) ≤ initialLaw g β ρ N G ∧
          (∀ Z ∈ G, 1 ≤ leastLevel g s a ρ A T Z ∧ (leastLevel g s a ρ A T Z : ℝ) ≤ Mstar κ N ∧
            ENNReal.ofReal T < stopTime g s a ρ (leastLevel g s a ρ A T Z : ℝ) A Z) ∧
          ∫⁻ Z in G, (leastLevel g s a ρ A T Z : ℝ≥0∞) ∂initialLaw g β ρ N ≤
            ENNReal.ofReal C * initialLaw g β ρ N G := by
  obtain ⟨c,hc,hl⟩ := hloss
  obtain ⟨C,hC,N₀,hLoss⟩ := hl T hT
  refine ⟨1/(12*(C+1)),by positivity,fun κ hκ hκ'=>?_⟩
  obtain ⟨C',α,hC',hα,N₁,hArit⟩ := ce_arith c C κ hc hC hκ hκ'
  let Cb := 2*(1+C')
  have hCb : 0<Cb := by positivity
  refine ⟨Cb,α,hCb,hα,max N₀ N₁,fun ρ heq N hN hN2 G hG=>?_⟩
  let M := ⌊κ*Real.log N⌋₊
  let P := initialLaw g β ρ N
  have hN₀ : N₀≤N := (le_max_left _ _).trans hN
  have hN₁ : N₁≤N := (le_max_right _ _).trans hN
  obtain ⟨hM,hpow,hhalf,hsum⟩ := hArit N hN₁
  rw [hG]
  let G' := fun j : ℕ=>commonLevel g s a ρ A T N (j:ℝ)
  obtain ⟨hGm,hSym,hLife,hLeast⟩ := ce_structure g hg s Cρ a hCρ hrow.1 hrow.2.1 ρ heq.density A T hA N hN2 M hM
  letI : IsProbabilityMeasure P := (FlowProofs.laws_probability_proof g hg s β Cρ hβ hCρ ρ heq N hN2).1
  have hBad (j : ℕ) (hj : 1≤j) :
      P (G' j)ᶜ ≤ ENNReal.ofReal (C*Real.exp (-c*j)+C*Real.exp (C*j)/N) := by
    have he : (G' j)ᶜ = {Z | stopTime g s a ρ (j:ℝ) A Z ≤ ENNReal.ofReal T} := by
      ext Z
      simp [G',commonLevel,not_lt]
    rw [he]
    exact hLoss ρ heq N hN₀ hN2 j (by exact_mod_cast hj)
  have hBadM : P (G' M)ᶜ ≤ ENNReal.ofReal (C'*(N:ℝ)^(-α)) :=
    (hBad M hM).trans (ENNReal.ofReal_le_ofReal hpow)
  have hHalf : ENNReal.ofReal (1/2) ≤ P (G' M) := by
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hBadM.trans (ENNReal.ofReal_le_ofReal hhalf))
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2)] at hb
    have hcomp : (P (G' M)).toReal+(P (G' M)ᶜ).toReal=1 := by
      simpa [Measure.real] using (measureReal_add_measureReal_compl (μ:=P) hGm)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (G' M))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hSum : (∑ j ∈ Finset.Icc 1 M, P (G' j)ᶜ) ≤ ENNReal.ofReal C' := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 M, ENNReal.ofReal (C*Real.exp (-c*j)+C*Real.exp (C*j)/N) :=
        Finset.sum_le_sum fun j hj=>hBad j (Finset.mem_Icc.mp hj).1
      _ = ENNReal.ofReal (∑ j ∈ Finset.Icc 1 M, (C*Real.exp (-c*j)+C*Real.exp (C*j)/N)) :=
        (ENNReal.ofReal_sum_of_nonneg (fun j _=>by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsum
  have hMean : ∫⁻ Z in G' M, (leastLevel g s a ρ A T Z : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal Cb * P (G' M) := by
    calc
      _ ≤ P (G' M) + ∑ j ∈ Finset.Icc 1 M, P (G' j)ᶜ :=
        ce_layer_cake g hg s Cρ a hCρ hrow.1 hrow.2.1 ρ heq.density A T hA β N hN2 M hM
      _ ≤ 1 + ENNReal.ofReal C' := add_le_add prob_le_one hSum
      _ = ENNReal.ofReal (1+C') := by rw [ENNReal.ofReal_add (by norm_num) hC'.le,ENNReal.ofReal_one]
      _ = ENNReal.ofReal Cb * ENNReal.ofReal (1/2) := by
        rw [← ENNReal.ofReal_mul hCb.le]
        congr 1
        unfold Cb
        ring
      _ ≤ _ := by gcongr
  refine ⟨by unfold Mstar; exact_mod_cast hM,hGm,hSym,hLife,?_,hHalf,?_,hMean⟩
  · exact hBadM.trans (ENNReal.ofReal_le_ofReal (by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      unfold Cb
      linarith))
  · intro Z hZ
    have hh := hLeast Z hZ
    exact ⟨hh.1,by unfold Mstar; exact_mod_cast hh.2.1,hh.2.2⟩

end ThermalChaos.ChaosProofs
