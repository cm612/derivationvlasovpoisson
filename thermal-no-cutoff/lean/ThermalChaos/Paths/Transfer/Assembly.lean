module
public import ThermalChaos.Paths.Transfer.NearMean
public import ThermalChaos.Chaos.Defs

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem transfer_Mstar_large (κ : ℝ) (hκ : 0<κ) :
    ∃ N₀ : ℕ,∀ N : ℕ,N₀≤N→1≤Mstar κ N := by
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (Real.exp (1/κ))
  refine ⟨N₀,?_⟩
  intro N hN
  have hn : Real.exp (1/κ)≤(N:ℝ) := hN₀.trans (by exact_mod_cast hN)
  have hl := Real.log_le_log (Real.exp_pos _) hn
  rw [Real.log_exp] at hl
  unfold Mstar
  exact_mod_cast Nat.le_floor (n:=1) (by push_cast;exact (div_le_iff₀ hκ).mp hl |>.trans_eq (mul_comm _ _))

theorem transfer_Mstar_bound (β A T κ : ℝ) (hβ : 0<β) (hA : 0≤A) (hT : 0≤T)
    (hκ : 0<κ) (hκb : κ≤1/(12*(β*(1+2*Real.exp (A*T))))) (N : ℕ) (hN : 2≤N)
    (t : ℝ) (ht : t≤T) :
    Real.exp (β*(Mstar κ N+Kfun (Mstar κ N) A t))≤(N:ℝ)^(1/12:ℝ) := by
  have hn : 1≤(N:ℝ) := by exact_mod_cast (by omega : 1≤N)
  have hlog : 0≤Real.log (N:ℝ) := Real.log_nonneg hn
  have hm : Mstar κ N≤κ*Real.log N := Nat.floor_le (mul_nonneg hκ.le hlog)
  have hm0 : 0≤Mstar κ N := Nat.cast_nonneg _
  have he : Real.exp (A*t)≤Real.exp (A*T) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht hA)
  have hb : β*(1+2*Real.exp (A*T))>0 := by positivity
  have hkb : β*(1+2*Real.exp (A*T))*κ≤1/12 := by
    have h := (le_div_iff₀ (by positivity : 0<12*(β*(1+2*Real.exp (A*T))))).mp hκb
    linarith
  rw [Real.rpow_def_of_pos (by linarith : 0<(N:ℝ))]
  apply Real.exp_le_exp.mpr
  unfold Kfun
  calc
    _≤β*(1+2*Real.exp (A*T))*Mstar κ N := by
      nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0≤2*β*Mstar κ N)]
    _≤β*(1+2*Real.exp (A*T))*(κ*Real.log N) := mul_le_mul_of_nonneg_left hm hb.le
    _≤_ := by nlinarith [mul_le_mul_of_nonneg_right hkb hlog]

theorem transfer_restrict_le_stopped (g : Geometry) (s : Sign) (β a : ℝ)
    (ρ : Position g→ℝ) (A T M : ℝ) (N : ℕ) (t : ℝ) (ht : t≤T)
    (Gm : MeasurableSet (commonLevel g s a ρ A T N M)) (Y : Config g N→ℝ≥0∞) :
    (∫⁻ Z in commonLevel g s a ρ A T N M,Y (liveFlow g s t Z) ∂initialLaw g β ρ N)≤
      stoppedExpect g s β a ρ M A N t Y := by
  rw [←lintegral_indicator Gm]
  unfold stoppedExpect
  apply lintegral_mono
  intro Z
  by_cases hZ : Z∈commonLevel g s a ρ A T N M
  · have h : ENNReal.ofReal t<stopTime g s a ρ M A Z := (ENNReal.ofReal_le_ofReal ht).trans_lt hZ
    rw [indicator_of_mem hZ,indicator_of_mem h]
  · rw [indicator_of_notMem hZ];exact zero_le

theorem transfer_position_sum (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g→ℝ)
    (A T M : ℝ) (N : ℕ) (t : ℝ) (Gm : MeasurableSet (commonLevel g s a ρ A T N M))
    (hm : Measurable (fun Z : Config g N=>liveFlow g s t Z))
    (F H Y : Config g N→ℝ≥0∞) (hF : Measurable F) (hH : Measurable H)
    (hpt : ∀ Z,Y Z≤F Z+H Z) :
    (∫⁻ Z in commonLevel g s a ρ A T N M,Y (liveFlow g s t Z) ∂initialLaw g β ρ N)≤
      (∫⁻ Z in commonLevel g s a ρ A T N M,F (liveFlow g s t Z) ∂initialLaw g β ρ N)+
      (∫⁻ Z in commonLevel g s a ρ A T N M,H (liveFlow g s t Z) ∂initialLaw g β ρ N) := by
  exact (lintegral_mono fun Z=>hpt (liveFlow g s t Z)).trans_eq (lintegral_add_left (hF.comp hm) _)

theorem force_error_transfer_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (T : ℝ) (hT : 0 < T) (hvel : PositionTransfer g s β Cρ a) (hL2 : ForceTransferL2 g s β Cρ a) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∀ t ∈ Icc 0 T,
          ∫⁻ Z in commonLevel g s a ρ A T N (Mstar κ N),
            ENNReal.ofReal |Yforce g ρ 0 (configPos (liveFlow g s t Z)) -
              ∫ X, Yforce g ρ (q N) X ∂(Measure.pi fun _ : Fin N => mu g ρ)| ∂initialLaw g β ρ N ≤
          ENNReal.ofReal (C * (N:ℝ)^(-(5/12 : ℝ))) := by
  obtain ⟨C,hC,NC,hc⟩ := fet_fluct_of g hg s β Cρ a hβ hCρ hrow.1 hrow.2.1 hvel hL2
  obtain ⟨D,hD,ND,hd⟩ := fet_near_of g hg s β Cρ a hβ hCρ hrow hvel
  refine ⟨1/(12*(β*(1+2*Real.exp (A*T)))),by positivity,?_⟩
  intro κ hκ hκb
  obtain ⟨NM,hNM⟩ := transfer_Mstar_large κ hκ
  refine ⟨C+D,by positivity,max NM (max NC ND),?_⟩
  intro ρ hρ N hN0 hN t ht
  have hNC : NC≤N := (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
  have hND : ND≤N := (le_max_right _ _).trans ((le_max_right _ _).trans hN0)
  have hM : 1≤Mstar κ N := hNM N ((le_max_left _ _).trans hN0)
  let M := Mstar κ N
  let G := commonLevel g s a ρ A T N M
  have hstop := StopProofs.stopTime_facts_proof g hg s Cρ a hCρ hrow.1 hrow.2.1 ρ hρ.density N hN A hA
  have hGm : MeasurableSet G := measurableSet_lt measurable_const (hstop.2.2.2.1 M)
  let m := ∫ X,Yforce g ρ (q N) X ∂Measure.pi (fun _ : Fin N=>mu g ρ)
  let F := fun Z : Config g N=>ENNReal.ofReal |Yforce g ρ (q N) (configPos Z)-m|
  let H := fun Z : Config g N=>ENNReal.ofReal |Yforce g ρ 0 (configPos Z)-Yforce g ρ (q N) (configPos Z)|
  let Y := fun Z : Config g N=>ENNReal.ofReal |Yforce g ρ 0 (configPos Z)-m|
  have hX : Measurable (configPos : Config g N→Fin N→Position g) := measurable_pi_iff.mpr fun i=>(measurable_pi_apply i).fst
  have hY0 := (Yforce_meas_all g hg Cρ hCρ ρ hρ.density N 0).comp hX
  have hYq := (Yforce_meas_all g hg Cρ hCρ ρ hρ.density N (q N)).comp hX
  have hmF : Measurable F := (continuous_abs.measurable.comp (hYq.sub_const _)).ennreal_ofReal
  have hmH : Measurable H := (continuous_abs.measurable.comp (hY0.sub hYq)).ennreal_ofReal
  have hpt (Z : Config g N) : Y Z≤F Z+H Z := by
    rw [←ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] 
    exact ENNReal.ofReal_le_ofReal ((abs_sub_le _ _ _).trans_eq (add_comm _ _))
  have hflow : Measurable (fun Z : Config g N=>liveFlow g s t Z) := (FlowProofs.flow_measurable_proof g hg s N hN).2.1.comp (measurable_const.prodMk measurable_id)
  have hV := hc ρ hρ N hNC hN M A hM hA t ht.1
  have hW := hd ρ hρ N hND hN M A hM hA t ht.1
  have he := transfer_Mstar_bound β A T κ hβ hA hT.le hκ hκb N hN t ht.2
  have hn : 1≤(N:ℝ) := by exact_mod_cast (by omega : 1≤N)
  have hpow : q N≤(N:ℝ)^(-(1/2:ℝ)) := by unfold q;rw [←Real.rpow_neg_one];exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  calc
    _≤(∫⁻ Z in G,F (liveFlow g s t Z) ∂initialLaw g β ρ N)+(∫⁻ Z in G,H (liveFlow g s t Z) ∂initialLaw g β ρ N) :=
      transfer_position_sum g s β a ρ A T M N t hGm hflow F H Y hmF hmH hpt
    _≤stoppedExpect g s β a ρ M A N t F+stoppedExpect g s β a ρ M A N t H :=
      add_le_add (transfer_restrict_le_stopped g s β a ρ A T M N t ht.2 hGm F)
        (transfer_restrict_le_stopped g s β a ρ A T M N t ht.2 hGm H)
    _≤ENNReal.ofReal (C*Real.exp (β*(M+Kfun M A t))*(N:ℝ)^(-(1/2:ℝ)))+
      ENNReal.ofReal (D*Real.exp (β*(M+Kfun M A t))*q N) := add_le_add hV hW
    _≤ENNReal.ofReal (C*(N:ℝ)^(1/12:ℝ)*(N:ℝ)^(-(1/2:ℝ)))+
      ENNReal.ofReal (D*(N:ℝ)^(1/12:ℝ)*(N:ℝ)^(-(1/2:ℝ))) := by
      apply add_le_add <;> apply ENNReal.ofReal_le_ofReal <;> gcongr
      unfold q;positivity
    _=_ := by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [mul_assoc C,mul_assoc D,←Real.rpow_add (by linarith : 0<(N:ℝ))]
      norm_num
      ring

end ThermalChaos.PathsProofs
