module
public import ThermalChaos.Chaos.Long.Sum
public import ThermalChaos.Chaos.Entropy.Common
public import ThermalChaos.Chaos.Event.Likelihood

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos MeasureTheory Set InformationTheory
open scoped ENNReal

theorem long_time_entropy_of (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 < A)
    (hloss : LongLossEstimate g .attract β Cρ a A)
    (hJumpInput : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ A T : ℝ, 0 ≤ A → 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M → ∀ t ∈ Icc 0 T,
        ∫⁻ Z in commonLevel g .attract a ρ A T N M,
          ENNReal.ofReal (Jval g (configPos (liveFlow g .attract t Z))) ∂initialLaw g β ρ N ≤
        ENNReal.ofReal (C * Real.exp (β * (M + 2 * M * Real.exp (A * T))) / N)) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ ρ : Position g → ℝ,
      Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
        ∀ G : Set (Config g N),
          G = commonLevel g .attract a ρ A (Tlong A N) N (MstarSqrt κ N) →
          MeasurableSet G ∧ SymmetricEvent g G ∧
          (∀ Z ∈ G, ENNReal.ofReal (Tlong A N) < lifetime g .attract Z) ∧
          0 < initialLaw g β ρ N G ∧
          ∫⁻ Z in G, (leastLevel g .attract a ρ A (Tlong A N) Z : ℝ≥0∞) ∂initialLaw g β ρ N ≤
            ENNReal.ofReal C * initialLaw g β ρ N G ∧
          ∀ t ∈ Icc 0 (Tlong A N),
            klDiv (conditionalF g .attract β ρ G t) (Q g β ρ N) ≤
              ENNReal.ofReal (C * Real.sqrt (Real.log N)) := by
  obtain ⟨c,C,hc,hC,N₀,hLoss⟩ := hloss
  obtain ⟨Λ,hΛ,hLik⟩ := lt_likelihood_bound g hg .attract β Cρ hβ hCρ
  obtain ⟨δ,hδ,Nj,hJump⟩ := hJumpInput
  obtain ⟨Cr₀,hCr₀,Nr,hR⟩ := hrow.2.2.1 0
  let Cr := max 1 Cr₀
  have hCr : 1≤Cr := le_max_left _ _
  let κ₀ := min (1/(2*C)) (1/(6*β))
  have hκ₀ : 0<κ₀ := by positivity
  refine ⟨κ₀,hκ₀,fun κ hκ hκ'=>?_⟩
  have hCκ : C*κ≤1/2 := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<2*C)).mp (hκ'.trans (min_le_left _ _))
    nlinarith
  have hβκ : 3*β*κ≤1/2 := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<6*β)).mp (hκ'.trans (min_le_right _ _))
    nlinarith
  obtain ⟨B,hB,Nb,hb⟩ := lt_level_sum c C A κ hc hC hA hκ hCκ
  let Cm := 2*(1+B)
  have hCm : 0<Cm := by positivity
  let Ce := Cm+4*Λ*Cm+4*β*δ+2*Real.log 2+Real.log Cr+1
  have hCe : 0<Ce := by
    have := Real.log_nonneg hCr
    have := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
    unfold Ce
    positivity
  have hCmCe : Cm≤Ce := by
    have h0 : 0≤4*Λ*Cm+4*β*δ+2*Real.log 2+Real.log Cr+1 := by
      have := Real.log_nonneg hCr
      positivity
    unfold Ce
    linarith
  refine ⟨Ce,hCe,max (max N₀ Nb) (max Nj Nr),fun ρ heq N hN hN3 G hG=>?_⟩
  let M := ⌊κ*Real.sqrt (Real.log N)⌋₊
  let T := Tlong A N
  let L := Real.sqrt (Real.log N)
  let P := initialLaw g β ρ N
  let GG := fun j : ℕ=>commonLevel g .attract a ρ A T N (j:ℝ)
  have hN2 : 2≤N := by omega
  have hN0 : (0:ℝ)<N := by positivity
  have hn0 : N₀≤N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hnb : Nb≤N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hnj : Nj≤N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hnr : Nr≤N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hl1 : 1≤Real.log N := by
    have h3 : (1:ℝ)<Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    exact h3.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  have hL : 1≤L := by unfold L; rw [Real.le_sqrt (by norm_num) (zero_le_one.trans hl1)];norm_num;exact hl1
  have hT : 0≤T := (Tlong_pos A hA N hN3).le
  have hExp : Real.exp (A*T)=L := exp_Tlong A hA N hN3
  have hML : (M:ℝ)≤κ*L := Nat.floor_le (by positivity)
  have hM1r : (1:ℝ)≤M := by exact_mod_cast (hb N hnb hN3).1
  obtain ⟨hM,hhalf,hsum⟩ := hb N hnb hN3
  rw [hG]
  obtain ⟨hGm,hSym,hLife,hLeast⟩ := ce_structure g hg .attract Cρ a hCρ hrow.1 hrow.2.1 ρ heq.density A T hA.le N hN2 M hM
  letI : IsProbabilityMeasure P := (FlowProofs.laws_probability_proof g hg .attract β Cρ hβ hCρ ρ heq N hN2).1
  have hBad (j : ℕ) (hj : 1≤j) : P (GG j)ᶜ ≤
      ENNReal.ofReal (C*Real.exp (-c*j)+timeWeight C j A T/N) := by
    have he : (GG j)ᶜ = {Z | stopTime g .attract a ρ (j:ℝ) A Z≤ENNReal.ofReal T} := by
      ext Z
      simp [GG,commonLevel,not_lt]
    rw [he]
    exact hLoss T hT ρ heq N hn0 hN2 j (by exact_mod_cast hj)
  have hBadM : P (GG M)ᶜ≤ENNReal.ofReal (1/2) :=
    (hBad M hM).trans (ENNReal.ofReal_le_ofReal hhalf)
  have hHalf : ENNReal.ofReal (1/2)≤P (GG M) := by
    have hc' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBadM
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2)] at hc'
    have hcomp : (P (GG M)).toReal+(P (GG M)ᶜ).toReal=1 := by
      simpa [Measure.real] using (measureReal_add_measureReal_compl (μ:=P) hGm)
    rw [←ENNReal.ofReal_toReal (measure_ne_top P (GG M))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hSum : (∑ j ∈ Finset.Icc 1 M,P (GG j)ᶜ)≤ENNReal.ofReal B := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 M,ENNReal.ofReal (C*Real.exp (-c*j)+timeWeight C j A T/N) :=
        Finset.sum_le_sum fun j hj=>hBad j (Finset.mem_Icc.mp hj).1
      _ = ENNReal.ofReal (∑ j ∈ Finset.Icc 1 M,(C*Real.exp (-c*j)+timeWeight C j A T/N)) :=
        (ENNReal.ofReal_sum_of_nonneg (fun j _=>by unfold timeWeight; positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsum
  have hMean : ∫⁻ Z in GG M,(leastLevel g .attract a ρ A T Z:ℝ≥0∞) ∂P ≤ ENNReal.ofReal Cm*P (GG M) := by
    calc
      _ ≤ P (GG M)+∑ j ∈ Finset.Icc 1 M,P (GG j)ᶜ :=
        ce_layer_cake g hg .attract Cρ a hCρ hrow.1 hrow.2.1 ρ heq.density A T hA.le β N hN2 M hM
      _ ≤ 1+ENNReal.ofReal B := add_le_add prob_le_one hSum
      _ = ENNReal.ofReal (1+B) := by rw [ENNReal.ofReal_add (by norm_num) hB.le,ENNReal.ofReal_one]
      _ = ENNReal.ofReal Cm*ENNReal.ofReal (1/2) := by rw [←ENNReal.ofReal_mul hCm.le]; congr 1;unfold Cm;ring
      _ ≤ _ := by gcongr
  have hJexp : Real.exp (β*((M:ℝ)+2*M*Real.exp (A*T)))≤(N:ℝ)^(1/2:ℝ) := by
    rw [hExp,Real.rpow_def_of_pos hN0]
    apply Real.exp_le_exp.mpr
    have hL2 : L^2 = Real.log N := Real.sq_sqrt (zero_le_one.trans hl1)
    have h0 : (M:ℝ)+2*M*L ≤ 3*κ*L^2 := by
      have hM0 := hML
      have h1 := mul_le_mul_of_nonneg_right hML (show 0≤2*L by positivity)
      have h2 := mul_le_mul_of_nonneg_left hL (show 0≤κ*L by positivity)
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left h0 hβ.le
    have h2 := mul_le_mul_of_nonneg_right hβκ (show 0≤L^2 by positivity)
    nlinarith
  have hJ' (t : ℝ) (ht : t∈Icc 0 T) :
      ∫⁻ Z in GG M, ENNReal.ofReal (Jval g (configPos (liveFlow g .attract t Z))) ∂P ≤ ENNReal.ofReal δ := by
    apply (hJump A T hA.le hT ρ heq N hnj hN2 M hM1r t ht).trans
    apply ENNReal.ofReal_le_ofReal
    have hpow : (N:ℝ)^(1/2:ℝ)≤N := by
      conv_rhs => rw [←Real.rpow_one (N:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1≤N)) (by norm_num)
    apply (div_le_iff₀ hN0).mpr
    nlinarith [mul_le_mul_of_nonneg_left (hJexp.trans hpow) hδ.le]
  have hr := hR ρ heq.density N hnr (Nat.zero_le _) (fun _=>wrap g 0) (2*β) (by rw [abs_of_nonneg (by positivity)];linarith)
  rw [PartitionProofs.pm_zero] at hr
  have hR' : ∫⁻ X, (if Rval g a X≤100 then ENNReal.ofReal (Real.exp (2*β*Dval g a ρ X)) else 0) ∂(Measure.pi fun _ : Fin N=>mu g ρ) ≤ ENNReal.ofReal Cr :=
    hr.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hKL := kl_on_common_set g hg β Cρ a A T hβ hCρ hrow.1 hrow.2.1 hA.le ρ heq N hN2 M hM hT
    (Λ*(1+L)) Cm δ Cr (by positivity) hCm.le hδ.le hCr
    (by simpa [Sign.val,hExp] using hLik A T hA.le hT a hrow.1 hrow.2.1 ρ heq N hN2) hHalf hMean hJ' hR'
  refine ⟨hGm,hSym,hLife,lt_of_lt_of_le (by norm_num) hHalf,
    hMean.trans (by change ENNReal.ofReal Cm * P (GG M) ≤ ENNReal.ofReal Ce * P (GG M); gcongr),fun t ht=>(hKL t ht).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hLambda : Λ*(1+L)≤2*Λ*L := by nlinarith
  have hconst : 0≤4*β*δ+2*Real.log 2+Real.log Cr := by
    have := Real.log_nonneg hCr
    positivity
  have hh := mul_le_mul_of_nonneg_right hLambda (show 0≤2*Cm by positivity)
  have hh' := mul_le_mul_of_nonneg_left hL hconst
  unfold Ce
  nlinarith [mul_nonneg hCm.le (show 0≤L by positivity)]

end ThermalChaos.ChaosProofs
