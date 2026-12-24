module
public import ThermalChaos.Paths.Force.VarianceAssembly
public import ThermalChaos.Stop.Time.InitialAssembly
public import ThermalChaos.Stop.Maxwell
public import ThermalChaos.Stop.Moments
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem transfer_holder_two {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f h : α→ℝ) (hf : Measurable f) (hh : Measurable h) (hf0 : ∀ x,0≤f x)
    (hh0 : ∀ x,0≤h x) (B C : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hf2 : (∫⁻ x,ENNReal.ofReal ((f x)^2) ∂μ)≤ENNReal.ofReal B)
    (hh2 : (∫⁻ x,ENNReal.ofReal ((h x)^2) ∂μ)≤ENNReal.ofReal C) :
    ∫⁻ x,ENNReal.ofReal (f x)*ENNReal.ofReal (h x) ∂μ≤ENNReal.ofReal (Real.sqrt B*Real.sqrt C) := by
  have hconj : (2:ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff];norm_num
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf.ennreal_ofReal.aemeasurable hh.ennreal_ofReal.aemeasurable
  have he1 (x) : (ENNReal.ofReal (f x))^(2:ℝ)=ENNReal.ofReal (f x^2) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (hf0 x) (by norm_num),Real.rpow_two]
  have he2 (x) : (ENNReal.ofReal (h x))^(2:ℝ)=ENNReal.ofReal (h x^2) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (hh0 x) (by norm_num),Real.rpow_two]
  change (∫⁻ x,ENNReal.ofReal (f x)*ENNReal.ofReal (h x) ∂μ) ≤
    (∫⁻ x,(ENNReal.ofReal (f x))^(2:ℝ) ∂μ)^(1/2:ℝ)*(∫⁻ x,(ENNReal.ofReal (h x))^(2:ℝ) ∂μ)^(1/2:ℝ) at H
  simp_rw [he1,he2] at H
  refine H.trans ?_
  calc
    _≤(ENNReal.ofReal B)^(1/2:ℝ)*(ENNReal.ofReal C)^(1/2:ℝ) := by gcongr
    _=_ := by rw [ENNReal.ofReal_rpow_of_nonneg hB (by norm_num : (0:ℝ)≤1/2),
      ENNReal.ofReal_rpow_of_nonneg hC (by norm_num : (0:ℝ)≤1/2),←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow,←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

theorem transfer_S_meas (g : Geometry) (N : ℕ) : Measurable (Sfun g : (Fin N→Position g)→ℝ) := by
  unfold Sfun
  apply measurable_const.max (Measurable.iSup fun i=>Measurable.iSup fun j=>?_ )
  by_cases hij : i<j
  · simp only [if_pos hij]
    exact measurable_const.div (StopProofs.initial_pairDist_meas g N i j)
  · simp only [if_neg hij]
    exact measurable_const

theorem transfer_P_nonneg (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g→ℝ)
    {N : ℕ} (X : Fin N→Position g) : 0≤Pfun g s β a ρ X := by unfold Pfun;split <;> positivity

theorem transfer_S_ge_one (g : Geometry) {N : ℕ} (X : Fin N→Position g) : 1≤Sfun g X := le_max_left _ _

/-- Position-only transfer interface, the first conclusion of velocity_integration. -/
def PositionTransfer (g : Geometry) (s : Sign) (β Cρ a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
    Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A →
    ∀ t : ℝ, 0 ≤ t → ∀ Y : (Fin N → Position g) → ℝ≥0∞, Measurable Y →
      stoppedExpect g s β a ρ M A N t (fun Z => Y (configPos Z)) ≤
        ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) *
          ∫⁻ X, Set.indicator {X | ¬ TwoClosePairs g X}
            (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ)) * Y X) X
            ∂(Measure.pi fun _ : Fin N => mu g ρ)

def ForceTransferL2 (g : Geometry) (s : Sign) (β Cρ a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∫⁻ X, ENNReal.ofReal ((Pfun g s β a ρ X * Sfun g X)^2)
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal C

theorem fet_fluct_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ha : 0<a) (ha' : a<1/16)
    (hvel : PositionTransfer g s β Cρ a) (hL2 : ForceTransferL2 g s β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t (fun Z => ENNReal.ofReal
          |Yforce g ρ (q N) (configPos Z) - ∫ X, Yforce g ρ (q N) X ∂(Measure.pi fun _ : Fin N => mu g ρ)|) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^(-(1/2 : ℝ))) := by
  obtain ⟨C,hC,NC,hv⟩ := hvel
  obtain ⟨D,hD,ND,hd⟩ := hL2
  obtain ⟨B,hB,hb⟩ := force_variance_proof g hg Cρ hCρ
  refine ⟨C*Real.sqrt D*Real.sqrt B,by positivity,max NC ND,?_⟩
  intro ρ hρ N hN0 hN M A hM hA t ht
  let ν := Measure.pi (fun _ : Fin N=>mu g ρ)
  let Y := fun X : Fin N→Position g=>Yforce g ρ (q N) X
  let F := fun X : Fin N→Position g=>Pfun g s β a ρ X*Sfun g X
  let H := fun X=>|Y X-∫ X,Y X ∂ν|
  have hY := (yforce_bounded_measurable g hg Cρ hCρ ρ hρ.density N hN).1
  have h0 : ∀ X,0≤F X := fun X=>mul_nonneg (transfer_P_nonneg g s β a ρ X)
    (zero_le_one.trans (transfer_S_ge_one g X))
  have hF : Measurable F := (StopProofs.Pfun_meas_of g s β Cρ a ρ hρ.density N (StopProofs.hKernel_meas_even g hg a ha ha' N).1).mul (transfer_S_meas g N)
  have hH : Measurable H := continuous_abs.measurable.comp (hY.sub_const _)
  have hF2 : (∫⁻ X,ENNReal.ofReal ((F X)^2) ∂ν)≤ENNReal.ofReal D :=
    hd ρ hρ.density N ((le_max_right _ _).trans hN0) hN
  have hH2 : (∫⁻ X,ENNReal.ofReal ((H X)^2) ∂ν)≤ENNReal.ofReal (B/N) := by
    have hh := hb ρ hρ.density N hN
    rw [evariance_eq_lintegral_ofReal] at hh
    simpa only [H,sq_abs,Y,ν] using hh
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hCS := transfer_holder_two ν F H hF hH h0 (fun X=>abs_nonneg _) D (B/N) hD.le (by positivity) hF2 hH2
  have hpt (X : Fin N→Position g) :
      Set.indicator {X | ¬ TwoClosePairs g X}
      (fun X=>ENNReal.ofReal (Pfun g s β a ρ X*(Sfun g X)^(1/2:ℝ))*ENNReal.ofReal (H X)) X
      ≤ENNReal.ofReal (F X)*ENNReal.ofReal (H X) := by
    apply (indicator_le_self' (fun _ _=>zero_le) X).trans
    gcongr
    apply mul_le_mul_of_nonneg_left _ (transfer_P_nonneg g s β a ρ X)
    exact (Real.rpow_le_rpow_of_exponent_le (transfer_S_ge_one g X) (by norm_num : (1/2:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have hV := hv ρ hρ N ((le_max_left _ _).trans hN0) hN M A hM hA t ht _ hH.ennreal_ofReal
  refine hV.trans ?_
  calc
    _≤ENNReal.ofReal (C*Real.exp (β*(M+Kfun M A t)))*(∫⁻ X,ENNReal.ofReal (F X)*ENNReal.ofReal (H X) ∂ν) := by
      gcongr;exact hpt _
    _≤ENNReal.ofReal (C*Real.exp (β*(M+Kfun M A t)))*ENNReal.ofReal (Real.sqrt D*Real.sqrt (B/N)) := by gcongr
    _=_ := by
      rw [←ENNReal.ofReal_mul (by positivity),Real.sqrt_div hB.le,div_eq_mul_inv,Real.sqrt_eq_rpow (N:ℝ),←Real.rpow_neg hn0.le]
      congr 1
      ring

end ThermalChaos.PathsProofs
