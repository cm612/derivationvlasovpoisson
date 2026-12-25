module
public import ChaosF.Section6.Proofs.CurrentImpulseScales
public import ChaosF.Section6.Proofs.PairCapScales
public import ChaosF.Section6.Proofs.NotCandidate
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace ChaosF.Proofs
open ChaosF.S6

set_option maxHeartbeats 750000 in
/-- All small-scale comparisons for the protected current matching.
The derivative-shift cap is chosen before the environment as required
by the exact frozen statement. -/
theorem current_signed_setup_scales (Cf pad v C D H : ℝ) (m : ℕ)
    (hCf : 0≤ Cf) (hpad : 0< pad) (hv : 0< v) (hC : 0≤ C) (hD : 0≤ D) (hH : 0≤ H) :
    ∃ N₀ : ℕ,∀ N≥ N₀,2≤ N→∀ β,BetaRange β→
      let h := scH N
      let r := curSigR N
      let Δ := 2*C*logScale N^m*(h^2*charge N/r^2)
      let R := scRf N
      let b := scBf N
      let ε := coreRadius β N
      scTau N≤ pad/2 ∧ Cf*scTau N^2≤1/8 ∧ scTau N≤ v ∧ scTau N≤1/32 ∧
      Real.exp (max 1 Cf*scTau N)≤2 ∧
      0<ε ∧ ε≤ scRho N ∧ scRho N≤ R ∧ 0< R ∧ 0< b ∧ b≤1 ∧
      8*R≤ b ∧ 2*Cf*scTau N≤ b/2 ∧
      charge N≤ h ∧ h≤ pad/2 ∧ charge N≤ r ∧ r≤1 ∧ ε≤ r/16 ∧
      (2*((1+Cf)*logScale N^2)+1)*(N:ℝ)^(-10:ℝ)≤ r ∧
      D*R≤1/2 ∧ 9*H*R≤1/16 ∧ Δ≤ R/8 ∧ 2*Cf*scTau N+4*R+Δ/h≤ b/4 := by
  obtain ⟨Nc,hNc⟩ := cap_scales Cf
  obtain ⟨Ne,hNe⟩ := nc_small_scales Cf
  obtain ⟨Nτ,hNτ⟩ := cap_small_power 0.100194 (min (pad/2) (min v (1/32))) (by norm_num) (by positivity)
  obtain ⟨Nτ₂,hNτ₂⟩ := cap_small_power 0.200388 (1/(8*max 1 Cf)) (by norm_num) (by positivity)
  obtain ⟨Nh,hNh⟩ := cap_small_power 0.260880 (pad/2) (by norm_num) (by positivity)
  obtain ⟨Nε,hNε⟩ := cap_small_power 0.318940 (1/16) (by norm_num) (by norm_num)
  obtain ⟨Nm,hNm⟩ := RepulsiveChaos.polylog_le_rpow 0.001 (2*max 1 C) (by norm_num) m (by positivity)
  obtain ⟨Nmesh,hMesh⟩ := RepulsiveChaos.polylog_le_rpow 1 (2*(1+Cf)+1) (by norm_num) 2 (by positivity)
  obtain ⟨ND,hND⟩ := cap_small_power 0.501919 (min (1/(2*max 1 D)) (1/(144*max 1 H))) (by norm_num) (by positivity)
  obtain ⟨NΔ,hNΔ⟩ := cap_small_power 0.256721 (1/8) (by norm_num) (by norm_num)
  obtain ⟨Nvel,hNvel⟩ := cap_small_power 0.010194 (1/(24*max 1 Cf)) (by norm_num) (by positivity)
  obtain ⟨NvelR,hNvelR⟩ := cap_small_power 0.411919 (1/48) (by norm_num) (by norm_num)
  obtain ⟨NvelΔ,hNvelΔ⟩ := cap_small_power 0.407760 (1/12) (by norm_num) (by norm_num)
  refine ⟨Nc+Ne+Nτ+Nτ₂+Nh+Nε+Nm+Nmesh+ND+NΔ+Nvel+NvelR+NvelΔ,?_⟩
  intro N hN h2 β hβ h r Δ R b ε
  have hn₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤ N by omega)
  have hn₀ : 0<(N:ℝ) := zero_lt_one.trans_le hn₁
  obtain ⟨he,hρ,hR,hτ,hb,heρ,hρR,hvel,hRsmall⟩ := hNc N (by omega) β hβ
  obtain ⟨hexp,h8⟩ := hNe N (by omega)
  have hτeq : scTau N=(N:ℝ)^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta]
  have hhEq : h=(N:ℝ)^(-0.260880:ℝ) := by norm_num [h,scH,powScale,eta]
  have hReq : R=(N:ℝ)^(-0.501919:ℝ) := by norm_num [R,scRf,powScale,eta]
  have hbeq : b=(N:ℝ)^(-0.090000:ℝ) := by norm_num [b,scBf,powScale,eta]
  obtain ⟨hrEq,hΔEq,_,_,_,_,_⟩ := cur_sig_raw N h2 β hβ
  have hr : 0< r := by change 0< curSigR N; rw [hrEq]; positivity
  have hh : 0< h := by rw [hhEq]; positivity
  have hb₁ : b≤1 := by rw [hbeq]; exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
  have hτs : scTau N≤ min (pad/2) (min v (1/32)) := by rw [hτeq]; exact hNτ N (by omega)
  have hτ₂ : Cf*scTau N^2≤1/8 := by
    have H := hNτ₂ N (by omega)
    have hτsq : scTau N^2=(N:ℝ)^(-0.200388:ℝ) := by
      rw [hτeq,←Real.rpow_natCast,←Real.rpow_mul hn₀.le]; norm_num
    rw [hτsq]
    have hC₀ : 0< max 1 Cf := zero_lt_one.trans_le (le_max_left _ _)
    calc
      _ ≤ max 1 Cf*(N:ℝ)^(-0.200388:ℝ) := by gcongr; exact le_max_right _ _
      _ ≤ max 1 Cf*(1/(8*max 1 Cf)) := mul_le_mul_of_nonneg_left H hC₀.le
      _ = _ := by field_simp
  have hqh : charge N≤ h := by rw [hhEq,charge,←Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have hqr : charge N≤ r := by change charge N≤ curSigR N; rw [hrEq,charge,←Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have hr₁ : r≤1 := by change curSigR N≤1; rw [hrEq]; exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
  have hεr : ε≤ r/16 := by
    unfold ε coreRadius
    change (N:ℝ)^(-β)≤ curSigR N/16
    rw [hrEq]
    calc
      _ ≤ (N:ℝ)^(-0.7:ℝ) := Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith [hβ.1])
      _ = (N:ℝ)^(-0.318940:ℝ)*(N:ℝ)^(-0.381060:ℝ) := by rw [←Real.rpow_add hn₀]; norm_num
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hNε N (by omega)) (by positivity)).trans_eq (by ring)
  have hmesh : (2*((1+Cf)*logScale N^2)+1)*(N:ℝ)^(-10:ℝ)≤ r := by
    have H := RepulsiveChaos.StepRest.step_logScale_one_le h2
    have H2 : 1≤ logScale N^2 := one_le_pow₀ H
    have H3 : 2*((1+Cf)*logScale N^2)+1≤(2*(1+Cf)+1)*logScale N^2 := by nlinarith
    calc
      _ ≤ ((2*(1+Cf)+1)*logScale N^2)*(N:ℝ)^(-10:ℝ) := mul_le_mul_of_nonneg_right H3 (by positivity)
      _ ≤ (N:ℝ)^1*(N:ℝ)^(-10:ℝ) := mul_le_mul_of_nonneg_right (hMesh N (by omega)) (by positivity)
      _ ≤ _ := by change _≤ curSigR N; rw [←Real.rpow_add hn₀,hrEq]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have hD' : D*R≤1/2 := by
    have H := (hND N (by omega)).trans (min_le_left _ _)
    rw [hReq]
    calc
      _ ≤ max 1 D*(N:ℝ)^(-0.501919:ℝ) := by gcongr; exact le_max_right _ _
      _ ≤ max 1 D*(1/(2*max 1 D)) := mul_le_mul_of_nonneg_left H (zero_le_one.trans (le_max_left _ _))
      _ = _ := by field_simp [show max 1 D≠0 by positivity]
  have hH' : 9*H*R≤1/16 := by
    have H' := (hND N (by omega)).trans (min_le_right _ _)
    rw [hReq]
    calc
      _ ≤ 9*max 1 H*(N:ℝ)^(-0.501919:ℝ) := by gcongr; exact le_max_right _ _
      _ ≤ 9*max 1 H*(1/(144*max 1 H)) := mul_le_mul_of_nonneg_left H' (by positivity)
      _ = _ := by field_simp [show max 1 H≠0 by positivity]; norm_num
  have hΔ' : Δ≤(N:ℝ)^(-0.758640:ℝ) := by
    unfold Δ h r
    rw [hΔEq]
    calc
      _ ≤ (2*max 1 C)*logScale N^m*(N:ℝ)^(-0.759640:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right 1 C) (by norm_num : 0≤(2:ℝ))) (pow_nonneg (by
          exact zero_le_one.trans (RepulsiveChaos.StepRest.step_logScale_one_le h2)) _)) (by positivity)
      _ ≤ (N:ℝ)^(0.001:ℝ)*(N:ℝ)^(-0.759640:ℝ) := mul_le_mul_of_nonneg_right (hNm N (by omega)) (by positivity)
      _ = _ := by rw [←Real.rpow_add hn₀]; norm_num
  have hΔR : Δ≤ R/8 := hΔ'.trans (by
    rw [hReq,show (-0.758640:ℝ)=-0.256721+(-0.501919) by norm_num,Real.rpow_add hn₀]
    exact (mul_le_mul_of_nonneg_right (hNΔ N (by omega)) (by positivity)).trans_eq (by ring))
  have hvel1 : 2*Cf*scTau N≤ b/12 := by
    rw [hτeq,hbeq,show (-0.100194:ℝ)=-0.010194+(-0.09) by norm_num,Real.rpow_add hn₀]
    calc
      _ ≤ 2*max 1 Cf*((N:ℝ)^(-0.010194:ℝ)*(N:ℝ)^(-0.09:ℝ)) := by gcongr; exact le_max_right _ _
      _ ≤ 2*max 1 Cf*((1/(24*max 1 Cf))*(N:ℝ)^(-0.09:ℝ)) := by gcongr; exact hNvel N (by omega)
      _ = _ := by field_simp [show max 1 Cf≠0 by positivity]; ring
  have hvel2 : 4*R≤ b/12 := by
    rw [hReq,hbeq,show (-0.501919:ℝ)=-0.411919+(-0.09) by norm_num,Real.rpow_add hn₀]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hNvelR N (by omega)) (by positivity)) (by norm_num)).trans_eq (by ring)
  have hvel3 : Δ/h≤ b/12 := by
    refine (div_le_div_of_nonneg_right hΔ' hh.le).trans ?_
    rw [hhEq,hbeq,←Real.rpow_sub hn₀,show (-0.758640:ℝ)-(-0.260880)=-0.407760+(-0.09) by norm_num,Real.rpow_add hn₀]
    exact (mul_le_mul_of_nonneg_right (hNvelΔ N (by omega)) (by positivity)).trans_eq (by ring)
  exact ⟨hτs.trans (min_le_left _ _),hτ₂,hτs.trans ((min_le_right _ _).trans (min_le_left _ _)),
    hτs.trans ((min_le_right _ _).trans (min_le_right _ _)),hexp,he,heρ,hρR,hR,hb,hb₁,h8,by linarith,
    hqh,by rw [hhEq]; exact hNh N (by omega),hqr,hr₁,hεr,hmesh,hD',hH',hΔR,by linarith⟩

end ChaosF.Proofs
