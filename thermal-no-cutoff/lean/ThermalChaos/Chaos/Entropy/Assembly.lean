module
public import ThermalChaos.Chaos.Entropy.Common
public import ThermalChaos.Partition.Repulsion.Laws

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos MeasureTheory InformationTheory Set
open scoped ENNReal

/-- Entropy assembly, taking the three earlier frozen A12 statements as inputs
rather than importing its own statement file. -/
theorem common_set_entropy_of (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g .attract β Cρ a A) (T : ℝ) (hT : 0 < T)
    (hMass : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
        Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∀ G : Set (Config g N), G = commonLevel g .attract a ρ A T N (Mstar κ N) →
          1 ≤ Mstar κ N ∧ MeasurableSet G ∧ SymmetricEvent g G ∧
          (∀ Z ∈ G, ENNReal.ofReal T < lifetime g .attract Z) ∧
          initialLaw g β ρ N Gᶜ ≤ ENNReal.ofReal (C * (N:ℝ)^(-α)) ∧
          ENNReal.ofReal (1/2) ≤ initialLaw g β ρ N G ∧
          (∀ Z ∈ G, 1 ≤ leastLevel g .attract a ρ A T Z ∧ (leastLevel g .attract a ρ A T Z : ℝ) ≤ Mstar κ N ∧
            ENNReal.ofReal T < stopTime g .attract a ρ (leastLevel g .attract a ρ A T Z : ℝ) A Z) ∧
          ∫⁻ Z in G, (leastLevel g .attract a ρ A T Z : ℝ≥0∞) ∂initialLaw g β ρ N ≤
            ENNReal.ofReal C * initialLaw g β ρ N G)
    (hJump : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
        Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
          ∫⁻ Z in commonLevel g .attract a ρ A T N (Mstar κ N),
              ENNReal.ofReal (Jval g (configPos (liveFlow g .attract t Z))) ∂initialLaw g β ρ N ≤
            ENNReal.ofReal (C * (N:ℝ)^(-(11/12 : ℝ))))
    (hLik : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ,
      Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ m : ℕ, 1 ≤ m → ∀ Z : Config g N,
        ENNReal.ofReal T < stopTime g .attract a ρ (m : ℝ) A Z → ∀ t ∈ Icc 0 T,
          likelihoodFactor g .attract β ρ Z t ≤
            Real.exp (C * m + (Sign.attract).val * β * (Dval g a ρ (configPos (liveFlow g .attract t Z)) +
              Jval g (configPos (liveFlow g .attract t Z))))) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
      Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        CommonSet g .attract β T C α ρ N (commonLevel g .attract a ρ A T N (Mstar κ N))  := by
  obtain ⟨km,hkm,hm⟩ := hMass
  obtain ⟨kj,hkj,hj⟩ := hJump
  obtain ⟨Λ,hΛ,hl⟩ := hLik
  let κ := min km kj
  have hκ : 0 < κ := lt_min hkm hkj
  obtain ⟨Cm,α,hCm,hα,Nm,hM⟩ := hm κ hκ (min_le_left _ _)
  obtain ⟨δ,hδ,Nj,hJ⟩ := hj κ hκ (min_le_right _ _)
  obtain ⟨C3,hC3,Nr,hR⟩ := hrow.2.2.1 0
  let Cr := max 1 C3
  have hCr : 1 ≤ Cr := le_max_left _ _
  let C := Cm + 2*(Λ*Cm+2*β*δ+Real.log 2)+Real.log Cr+1
  have hC : 0 < C := by
    have := Real.log_nonneg hCr
    have := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
    dsimp [C]
    positivity
  have hCmC : Cm ≤ C := by
    dsimp [C]
    have h0 : 0≤2*(Λ*Cm+2*β*δ+Real.log 2) := by positivity
    have h1 := Real.log_nonneg hCr
    linarith
  refine ⟨κ,hκ,C,α,hC,hα,max Nm (max Nj Nr),fun ρ heq N hN hN2=>?_⟩
  let M := ⌊κ*Real.log N⌋₊
  let G := commonLevel g .attract a ρ A T N (M:ℝ)
  have hNm : Nm ≤ N := (le_max_left _ _).trans hN
  have hNj : Nj ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNr : Nr ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  obtain ⟨hM1,hG,hs,hLife,hMass,hHalf,hLeast,hMean⟩ := hM ρ heq N hNm hN2 G rfl
  have hMnat : 1≤M := by
    change (1:ℝ) ≤ (M:ℝ) at hM1
    exact_mod_cast hM1
  have hpos : 0 < initialLaw g β ρ N G := lt_of_lt_of_le (by norm_num) hHalf
  have hδ' (t : ℝ) (ht : t∈Icc 0 T) :
      ∫⁻ Z in G, ENNReal.ofReal (Jval g (configPos (liveFlow g .attract t Z))) ∂initialLaw g β ρ N ≤ ENNReal.ofReal δ := by
    apply (hJ ρ heq N hNj hN2 t ht).trans
    apply ENNReal.ofReal_le_ofReal
    have hp : (N:ℝ)^(-(11/12:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1≤N)) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hp hδ.le]
  have hr := hR ρ heq.density N hNr (Nat.zero_le _) (fun _=>wrap g 0) (2*β) (by rw [abs_of_nonneg (by positivity)]; linarith)
  rw [PartitionProofs.pm_zero] at hr
  have hR' : ∫⁻ X, (if Rval g a X ≤ 100 then ENNReal.ofReal (Real.exp (2 * β * Dval g a ρ X)) else 0)
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal Cr :=
    hr.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hKL := kl_on_common_set g hg β Cρ a A T hβ hCρ hrow.1 hrow.2.1 hA ρ heq N hN2 M hMnat hT.le
    Λ Cm δ Cr hΛ.le hCm.le hδ.le hCr (by simpa [Sign.val] using hl a hrow.1 hrow.2.1 ρ heq N hN2) hHalf hMean hδ' hR'
  refine ⟨hG,hs,hLife,hpos,hMass.trans (ENNReal.ofReal_le_ofReal (by gcongr)),fun t ht=>(hKL t ht).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  dsimp [C]
  linarith

end ThermalChaos.ChaosProofs
