module
public import ChaosF.Section5.Proofs.MidCanonTested

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical

theorem mid_actual_force_bound {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {K Kt : Pos→Pos}
    {χ : ℝ→ℝ} (hχ : RadialCutoff χ) (hKt : IsSmoothed Bs K (scRho N) Kt) :
    let M := max (Bs 0) 0*(scRho N)^(-2:ℝ)
    Continuous (midK χ Kt N) ∧ (∀ x,midK χ Kt N (-x)= -midK χ Kt N x) ∧
      0≤M ∧ ∀ x,‖midK χ Kt N x‖≤M := by
  intro M
  have hρ : 0<scRho N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  obtain ⟨g,hg⟩ := hKt.radial
  refine ⟨(hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hKt.smooth.continuous,?_,by unfold M; positivity,?_⟩
  · intro x
    simp [midK,radialForce,hg,norm_neg,smul_neg]
  · intro x
    have hb := hKt.bounds 0 x
    rw [norm_iteratedFDeriv_zero] at hb
    norm_num at hb
    have hB : ‖Kt x‖≤M := by
      calc _ ≤ Bs 0*(scRho N+‖x‖)^(-2:ℝ) := by rw [Real.rpow_neg (by positivity),show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]; exact hb
           _ ≤ max (Bs 0) 0*(scRho N+‖x‖)^(-2:ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
           _ ≤ _ := mul_le_mul_of_nonneg_left
             (Real.rpow_le_rpow_of_nonpos hρ (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)) (le_max_right _ _)
    rw [midK,radialForce,norm_smul,Real.norm_of_nonneg (hχ.range _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans hB

theorem mid_B_mesh_scale (N : ℕ) (hN : 2≤N) (B Cf : ℝ) (hB : 0≤B) (hCf : 0≤Cf) :
    (N:ℝ)^2*(charge N/scTau N*(16*Cf*(B*(scRho N)^(-2:ℝ)))/(N:ℝ)^10)≤16*Cf*B*(N:ℝ)^(-5:ℝ) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have h : (N:ℝ)^2*(charge N/scTau N*(scRho N)^(-2:ℝ)/(N:ℝ)^10)≤(N:ℝ)^(-5:ℝ) := by
    unfold charge scTau scRho powScale
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn,←Real.rpow_add hn,←Real.rpow_sub hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  calc
    _ = (16*Cf*B)*((N:ℝ)^2*(charge N/scTau N*(scRho N)^(-2:ℝ)/(N:ℝ)^10)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem mid_frame_absorb (C dc dm : ℝ) (hC : 0≤C) (hdc : 0<dc) (hdm : 0<dm) :
    ∃ d : ℝ,0<d ∧ d≤dc ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N→
      3*((N:ℝ)^(-dc)*(likelihoodScale N*scH N))+
        (N:ℝ)^(-dm)*(likelihoodScale N*scH N)+C*(N:ℝ)^(-5:ℝ)*scH N≤
        (N:ℝ)^(-d)*(likelihoodScale N*scH N) := by
  let d := min dc (min dm (1/2))/2
  have hd : 0<d := div_pos (lt_min hdc (lt_min hdm (by norm_num))) (by norm_num)
  have hd₁ : 2*d≤dc := by unfold d; linarith [min_le_left dc (min dm (1/2))]
  have hd₂ : 2*d≤dm := by unfold d; linarith [min_le_right dc (min dm (1/2)),min_le_left dm (1/2:ℝ)]
  have hd₃ : 2*d≤1/2 := by unfold d; linarith [min_le_right dc (min dm (1/2)),min_le_right dm (1/2:ℝ)]
  obtain ⟨Na,hNa⟩ := Filter.eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (4+C) d 1 0 hd one_pos)
  refine ⟨d,hd,by linarith,Na,?_⟩
  intro N hNN hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : 1≤likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hh : 0≤scH N := (Real.rpow_pos_of_pos hn _).le
  let p := likelihoodScale N*scH N
  have hp0 : 0≤p := mul_nonneg (zero_le_one.trans hp) hh
  have h₁ : (N:ℝ)^(-dc)≤(N:ℝ)^(-(2*d)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h₂ : (N:ℝ)^(-dm)≤(N:ℝ)^(-(2*d)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h₃ : (N:ℝ)^(-5:ℝ)*scH N≤(N:ℝ)^(-(2*d))*p := by
    calc
      _ ≤ (N:ℝ)^(-(2*d))*scH N := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hh
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hh hp) (by positivity)
  have hA : (4+C)*(N:ℝ)^(-d)≤1 := by simpa only [pow_zero,mul_one,neg_mul] using hNa N hNN
  calc
    _ ≤ 3*((N:ℝ)^(-(2*d))*p)+(N:ℝ)^(-(2*d))*p+C*((N:ℝ)^(-(2*d))*p) := by
      have h := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hp0) (by norm_num : 0≤(3:ℝ))) (mul_le_mul_of_nonneg_right h₂ hp0))
        (mul_le_mul_of_nonneg_left h₃ hC)
      simpa only [mul_assoc] using h
    _ = ((4+C)*(N:ℝ)^(-d))*((N:ℝ)^(-d)*p) := by
      rw [show (N:ℝ)^(-(2*d))=(N:ℝ)^(-d)*(N:ℝ)^(-d) from by rw [←Real.rpow_add hn]; congr 1; ring]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hA

end ChaosF.Proofs
