module
public import ThermalChaos.Paths.Compare.Gronwall
public import ThermalChaos.Paths.Transfer.TimeIntegral

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem paths_loss_arith (c C κ : ℝ) (hc : 0<c) (hC : 0<C) (hκ : 0<κ)
    (hκb : κ≤1/(2*C)) (N : ℕ) (hN : 2≤N) :
    C*Real.exp (-c*Mstar κ N)+C*Real.exp (C*Mstar κ N)/N≤
      (C*Real.exp c+C)*(N:ℝ)^(-min (c*κ) (1/2)) := by
  have hn : 1≤(N:ℝ) := by exact_mod_cast (by omega : 1≤N)
  have hn0 : 0<(N:ℝ) := by linarith
  have hl : 0≤Real.log (N:ℝ) := Real.log_nonneg hn
  have hm : Mstar κ N≤κ*Real.log N := Nat.floor_le (mul_nonneg hκ.le hl)
  have hm' : κ*Real.log N<Mstar κ N+1 := Nat.lt_floor_add_one _
  have hA : Real.exp (-c*Mstar κ N)≤Real.exp c*(N:ℝ)^(-(c*κ)) := by
    rw [Real.rpow_def_of_pos hn0,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hm'.le hc.le]
  have hB : Real.exp (C*Mstar κ N)/N≤(N:ℝ)^(-(1/2:ℝ)) := by
    have hE : Real.exp (C*Mstar κ N)≤(N:ℝ)^(1/2:ℝ) := by
      rw [Real.rpow_def_of_pos hn0]
      apply Real.exp_le_exp.mpr
      have hκ' := (le_div_iff₀ (by positivity : 0<2*C)).mp hκb
      nlinarith [mul_le_mul_of_nonneg_left hm hC.le,mul_le_mul_of_nonneg_right (show C*κ≤1/2 by linarith) hl]
    refine (div_le_div_of_nonneg_right hE hn0.le).trans_eq ?_
    rw [div_eq_mul_inv,←Real.rpow_neg_one,←Real.rpow_add hn0]
    norm_num
  have ha := Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_left (c*κ) (1/2)))
  have hb := Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_right (c*κ) (1/2)))
  calc
    _≤C*(Real.exp c*(N:ℝ)^(-(c*κ)))+C*((N:ℝ)^(-(1/2:ℝ))) := by
      rw [mul_div_assoc];gcongr
    _≤C*(Real.exp c*(N:ℝ)^(-min (c*κ) (1/2)))+C*((N:ℝ)^(-min (c*κ) (1/2))) := by gcongr
    _=_ := by ring

theorem force_error_mean_real (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0<Cρ) :
    ∃ C : ℝ,0<C ∧ ∀ ρ,probabilityDensity g Cρ ρ→∀ N : ℕ,2≤N→
    (∫ X,Yforce g ρ (q N) X ∂(Measure.pi fun _ : Fin N=>mu g ρ))≤C*(N:ℝ)^(-(1/3:ℝ)) := by
  obtain ⟨C,hC,hc⟩ := force_error_mean_proof g hg Cρ hCρ
  refine ⟨C,hC,?_⟩
  intro ρ hρ N hN
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  let πN := Measure.pi (fun _ : Fin N=>mu g ρ)
  letI : IsProbabilityMeasure πN := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N=>mu g ρ)))
  obtain ⟨hf,B,hB⟩ := yforce_bounded_measurable g hg Cρ hCρ ρ hρ N hN
  have hI := (bounded_memLp_two πN _ hf B hB).integrable (by norm_num)
  have hnn (X : Fin N→Position g) : 0≤Yforce g ρ (q N) X := by unfold Yforce q;positivity
  have hh := hc ρ hρ N hN
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hnn)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

theorem paths_probability_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T)
    (hvel : PositionTransfer g s β Cρ a) (hL2 : ForceTransferL2 g s β Cρ a) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        initialLaw g β ρ N {Z | pathBad g s ρ T C Z} ≤ ENNReal.ofReal (C * (N:ℝ)^(-α)) := by
  obtain ⟨c,hc,hLoss⟩ := hloss
  obtain ⟨C,hC,NC,hC'⟩ := hLoss T hT
  obtain ⟨K,hK,hGw⟩ := gronwall_comparison_proof g hg s β Cρ T hβ hCρ hT
  obtain ⟨D,hD,hmean⟩ := force_error_mean_real g hg Cρ hCρ
  obtain ⟨κ₀,hκ₀,hclose⟩ := force_integral_close_of g hg s β Cρ a hβ hCρ hrow A hA T hT 1 (by norm_num) hvel hL2
  let κ := min κ₀ (1/(2*C))
  have hκ : 0<κ := lt_min hκ₀ (by positivity)
  obtain ⟨B,α,hB,hα,NB,hb⟩ := hclose κ hκ (min_le_left _ _)
  obtain ⟨NM,hNM⟩ := transfer_Mstar_large κ hκ
  let α' := min (min (c*κ) (1/2)) α
  have hα' : 0<α' := lt_min (lt_min (by positivity) (by norm_num)) hα
  let E := K*T*(D+1)+(C*Real.exp c+C)+B
  have hE : 0<E := by unfold E;positivity
  refine ⟨E,α',hE,hα',max NM (max NC NB),?_⟩
  intro ρ hρ N hN0 hN
  have hNC : NC≤N := (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
  have hNB : NB≤N := (le_max_right _ _).trans ((le_max_right _ _).trans hN0)
  have hM := hNM N ((le_max_left _ _).trans hN0)
  let M := Mstar κ N
  let G := commonLevel g s a ρ A T N M
  let m := ∫ X,Yforce g ρ (q N) X ∂(Measure.pi fun _ : Fin N=>mu g ρ)
  let b := (N:ℝ)^(-(1/3:ℝ))
  let Bad := {Z : Config g N|¬(Z∈G→|(∫ t in Icc 0 T,Yforce g ρ 0 (configPos (liveFlow g s t Z)))-T*m|≤1*T*b)}
  let μ := initialLaw g β ρ N
  have hn : 1≤(N:ℝ) := by exact_mod_cast (by omega : 1≤N)
  have hb0 : 0<b := by unfold b;positivity
  have hBad : μ Bad≤ENNReal.ofReal (B*(N:ℝ)^(-α)) := hb ρ hρ N hNB hN
  have hGc : μ Gᶜ≤ENNReal.ofReal ((C*Real.exp c+C)*(N:ℝ)^(-min (c*κ) (1/2))) := by
    have he : Gᶜ={Z : Config g N|stopTime g s a ρ M A Z≤ENNReal.ofReal T} := by ext Z;simp [G,commonLevel,not_lt]
    rw [he]
    exact (hC' ρ hρ N hNC hN M hM).trans (ENNReal.ofReal_le_ofReal (paths_loss_arith c C κ hc hC hκ (min_le_right _ _) N hN))
  have hstop := StopProofs.stopTime_facts_proof g hg s Cρ a hCρ hrow.1 hrow.2.1 ρ hρ.density N hN A hA
  have hsub : {Z : Config g N|pathBad g s ρ T E Z}⊆Gᶜ∪Bad := by
    intro Z hZ
    by_contra h
    have hG : Z∈G := by simpa only [mem_union,not_or,mem_compl_iff,not_not] using (show Z∉Gᶜ from fun h'=>h (Or.inl h'))
    have hBgood : Z∉Bad := fun h'=>h (Or.inr h')
    have htol : |(∫ t in Icc 0 T,Yforce g ρ 0 (configPos (liveFlow g s t Z)))-T*m|≤1*T*b := by
      have hh : Z∈G→_ := Classical.not_not.mp hBgood
      exact hh hG
    have hsurv : survives g s T Z := (FlowProofs.fb_survives_iff g s Z T hT.le).mpr ((show ENNReal.ofReal T<stopTime g s a ρ M A Z from hG).trans_le (hstop.1 M Z))
    have hF := forcing_eq_Y0_proof g hg s Cρ hCρ ρ hρ.density N hN T hT Z hsurv
    have hGw' := hGw ρ hρ N hN Z hsurv
    have hm : m≤D*b := hmean ρ hρ.density N hN
    have hpath : pathError g s ρ T Z≤E*b := by
      calc
        _≤K*(q N*∑ i,forcingError g s ρ T Z i) := hGw'
        _=K*(∫ t in Icc 0 T,Yforce g ρ 0 (configPos (liveFlow g s t Z))) := by rw [hF]
        _≤K*(T*m+T*b) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          linarith [le_abs_self ((∫ t in Icc 0 T,Yforce g ρ 0 (configPos (liveFlow g s t Z)))-T*m)]
        _≤_ := by
          unfold E
          nlinarith [mul_le_mul_of_nonneg_left hm (mul_nonneg hK.le hT.le),mul_nonneg hB.le hb0.le,
            mul_nonneg hC.le hb0.le,mul_nonneg (mul_nonneg hC.le (Real.exp_pos c).le) hb0.le]
    rcases hZ with h|h
    · exact h hsurv
    · have he : (-(1:ℝ))/3=-(1/3:ℝ) := by ring
      change E*(N:ℝ)^((-1:ℝ)/3)<pathError g s ρ T Z at h
      rw [he] at h
      exact not_lt_of_ge hpath h
  change μ _≤_
  calc
    _≤μ (Gᶜ∪Bad) := measure_mono hsub
    _≤μ Gᶜ+μ Bad := measure_union_le _ _
    _≤ENNReal.ofReal ((C*Real.exp c+C)*(N:ℝ)^(-min (c*κ) (1/2)))+ENNReal.ofReal (B*(N:ℝ)^(-α)) := add_le_add hGc hBad
    _≤ENNReal.ofReal ((C*Real.exp c+C)*(N:ℝ)^(-α'))+ENNReal.ofReal (B*(N:ℝ)^(-α')) := by
      apply add_le_add <;> apply ENNReal.ofReal_le_ofReal <;> gcongr
      · exact min_le_left _ _
      · exact min_le_right _ _
    _≤_ := by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold E
      nlinarith [mul_nonneg (show 0≤K*T*(D+1) by positivity) (Real.rpow_nonneg (by positivity : 0≤(N:ℝ)) (-α'))]

end ThermalChaos.PathsProofs
