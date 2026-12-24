module
public import ChaosF.Section6.Proofs.CoarseSpeed
public import ChaosF.Section6.Proofs.CoarseDispBiasPoint

@[expose] public section
namespace ChaosF.Proofs
open ChaosF.S6 MeasureTheory

noncomputable def coarseDispTarget (N : ℕ) := scRf N*gz (-3) N
noncomputable def coarseDispB (Bs : ℕ → ℝ) (N : ℕ) :=
  charge N*scTau N*max 0 (Bs 0)*(scTau N/scYv N^2+4*(scTau N+64/(scUv N*scYf N)))
noncomputable def coarseDispV (Bs : ℕ → ℝ) (K Cf cf : ℝ) (N : ℕ) :=
  289*(max 0 (Bs 0))^2*(3*K*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2)+1)*charge N^2*scTau N^3*logScale N^2

/-- Basic power arithmetic: a fixed coefficient times a strictly
smaller power is eventually below any prescribed multiple of the target. -/
theorem coarse_small_ratio (C δ t e : ℝ) (hC : 0 ≤ C) (he : e < t) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → C*(N:ℝ)^e ≤ δ*(N:ℝ)^t := by
  obtain ⟨N₀,hN₀⟩ := cap_small_power (t-e) (δ/max 1 C) (by linarith) (by positivity)
  refine ⟨N₀,?_⟩
  intro N hN hN2
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hh : C*(N:ℝ)^(-(t-e)) ≤ δ := by
    calc
      _ ≤ max 1 C*(N:ℝ)^(-(t-e)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ max 1 C*(δ/max 1 C) := mul_le_mul_of_nonneg_left (hN₀ N hN) (by positivity)
      _ = _ := by field_simp
  have heq : (N:ℝ)^e = (N:ℝ)^(-(t-e))*(N:ℝ)^t := by rw [←Real.rpow_add hn0]; congr 1; ring
  rw [heq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem coarse_disp_scale (Bs : ℕ → ℝ) (D Cf cf a : ℝ) (hD : 0 ≤ D) (hCf : 0 ≤ Cf) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      coarseDispB Bs N * ((a+10)*likelihoodScale N) ≤ coarseDispTarget N/100 ∧
      ((N:ℝ)*coarseDispV Bs (1+D) Cf cf N)*((a+10)*likelihoodScale N) ≤ coarseDispTarget N^2/10000 ∧
      scTau N^2*coarseBiasSize N Bs D Cf cf ≤ coarseDispTarget N/100 ∧
      charge N*scTau N^2*Cf ≤ coarseDispTarget N/100 ∧
      2*max 0 (Bs 0)*scTau N^2/(scRf N^2*(N:ℝ)^3) ≤ coarseDispTarget N/100 ∧
      1 ≤ likelihoodScale N ∧ logScale N ≤ likelihoodScale N := by
  let B := max 0 (Bs 0)
  let K := 1+D
  let M := |Cf| * (∫ v : Pos, Real.exp (-(cf*‖v‖)))
  let Cb := (a+10)*261*B
  let Cv := (a+10)*289*B^2*(3*K*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2)+1)
  let Cmean := 3*D*B*(4*Real.pi*M+1)+(B+1)*M*4*Real.pi+
    B*(64*K*coarseMassK Cf cf+64*K*Cf*RepulsiveChaos.spatialBallConstant^2*8^3)
  have hB : 0 ≤ B := le_max_left _ _
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hMass := coarseMassK_nonneg Cf cf hCf
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨N₁,h₁⟩ := coarse_small_ratio Cb (1/100) (-(501919*eta+3*eta/50)) (-538073*eta)
    (by unfold Cb; positivity) (by norm_num [eta]) (by norm_num)
  obtain ⟨N₂,h₂⟩ := coarse_small_ratio Cv (1/10000) (-(2*(501919*eta+3*eta/50))) (-1098267*eta)
    (by unfold Cv; positivity) (by norm_num [eta]) (by norm_num)
  obtain ⟨N₃,h₃⟩ := coarse_small_ratio Cmean (1/100) (-(501919*eta+3*eta/50)) (-511388*eta)
    (by unfold Cmean; positivity) (by norm_num [eta]) (by norm_num)
  obtain ⟨N₄,h₄⟩ := coarse_small_ratio Cf (1/100) (-(501919*eta+3*eta/50)) (-1200388*eta)
    hCf (by norm_num [eta]) (by norm_num)
  obtain ⟨N₅,h₅⟩ := coarse_small_ratio (2*B) (1/100) (-(501919*eta+3*eta/50)) (-2196550*eta)
    (by positivity) (by norm_num [eta]) (by norm_num)
  obtain ⟨N₆,h₆⟩ := coarse_speed_scale 1 one_pos
  refine ⟨max N₁ (max N₂ (max N₃ (max N₄ (max N₅ N₆)))),?_⟩
  intro N hN hn
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have htarget : coarseDispTarget N = (N:ℝ)^(-(501919*eta+3*eta/50)) := by
    unfold coarseDispTarget scRf gz powScale
    rw [←Real.rpow_add hn0]; congr 1; norm_num [eta]
  have htarget2 : coarseDispTarget N^2 = (N:ℝ)^(-(2*(501919*eta+3*eta/50))) := by
    rw [htarget,←Real.rpow_mul_natCast hn0.le]; congr 1; push_cast; ring
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  obtain ⟨hlog2,_⟩ := h₆ N (by omega) hn
  have hlogp : logScale N ≤ likelihoodScale N := by
    have hh : coarseSpeedCap N ≤ likelihoodScale N^2 := by
      unfold coarseSpeedCap powScale likelihoodScale
      rw [←Real.rpow_mul_natCast hn0.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    nlinarith [hlog2.trans hh]
  have h1 : charge N*scTau N*(scTau N/scYv N^2)*likelihoodScale N = (N:ℝ)^(-538073*eta) := by
    unfold charge scTau scYv likelihoodScale powScale
    rw [←Real.rpow_neg_one,←Real.rpow_mul_natCast hn0.le,←Real.rpow_sub hn0,←Real.rpow_add hn0,←Real.rpow_add hn0,←Real.rpow_add hn0]
    congr 1; norm_num [eta]
  have h2 : charge N*scTau N*scTau N*likelihoodScale N = (N:ℝ)^(-1100073*eta) := by
    unfold charge scTau likelihoodScale powScale
    rw [←Real.rpow_neg_one,←Real.rpow_add hn0,←Real.rpow_add hn0,←Real.rpow_add hn0]
    congr 1; norm_num [eta]
  have h3 : charge N*scTau N*(scUv N*scYf N)⁻¹*likelihoodScale N = (N:ℝ)^(-674879*eta) := by
    unfold charge scTau scUv scYf likelihoodScale powScale
    rw [←Real.rpow_add hn0,←Real.rpow_neg hn0.le,←Real.rpow_neg_one,←Real.rpow_add hn0,←Real.rpow_add hn0,←Real.rpow_add hn0]
    congr 1; norm_num [eta]
  refine ⟨?_,?_,?_,?_,?_,hp,hlogp⟩
  · rw [htarget]
    refine le_trans ?_ ((h₁ N (by omega) hn).trans_eq (by ring))
    unfold coarseDispB
    have hh : charge N*scTau N*max 0 (Bs 0)*(scTau N/scYv N^2+4*(scTau N+64/(scUv N*scYf N)))*((a+10)*likelihoodScale N) =
      (a+10)*B*((charge N*scTau N*(scTau N/scYv N^2)*likelihoodScale N)+4*(charge N*scTau N*scTau N*likelihoodScale N)+256*(charge N*scTau N*(scUv N*scYf N)⁻¹*likelihoodScale N)) := by unfold B; ring
    rw [hh,h1,h2,h3]
    have hh2 := Real.rpow_le_rpow_of_exponent_le hn1 (show -1100073*eta ≤ -538073*eta by norm_num [eta])
    have hh3 := Real.rpow_le_rpow_of_exponent_le hn1 (show -674879*eta ≤ -538073*eta by norm_num [eta])
    have hsum : (N:ℝ)^(-538073*eta)+4*(N:ℝ)^(-1100073*eta)+256*(N:ℝ)^(-674879*eta) ≤ 261*(N:ℝ)^(-538073*eta) := by linarith
    exact (mul_le_mul_of_nonneg_left hsum (show 0 ≤ (a+10)*B by positivity)).trans_eq (by unfold Cb; ring)
  · rw [htarget2]
    refine le_trans ?_ ((h₂ N (by omega) hn).trans_eq (by ring))
    unfold coarseDispV
    have hh : (N:ℝ)*(289*B^2*(3*K*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2)+1)*charge N^2*scTau N^3*logScale N^2)*((a+10)*likelihoodScale N) =
      Cv*((N:ℝ)*charge N^2*scTau N^3*likelihoodScale N)*logScale N^2 := by unfold Cv; ring
    change (N:ℝ)*(289*B^2*(3*K*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2)+1)*charge N^2*scTau N^3*logScale N^2)*((a+10)*likelihoodScale N) ≤ _
    rw [hh]
    have he : (N:ℝ)*charge N^2*scTau N^3*likelihoodScale N*coarseSpeedCap N = (N:ℝ)^(-1098267*eta) := by
      obtain ⟨_,_,_,_,_,_,hq,_,_,_,_,_,_⟩ := coarse_scale_bounds N hn
      rw [show (N:ℝ)*charge N^2 = ((N:ℝ)*charge N)*charge N by ring,hq,one_mul]
      unfold charge scTau likelihoodScale coarseSpeedCap powScale
      rw [←Real.rpow_neg_one,←Real.rpow_mul_natCast hn0.le,
        ←Real.rpow_add hn0,←Real.rpow_add hn0,←Real.rpow_add hn0]
      congr 1; norm_num [eta]

    have hCv : 0 ≤ Cv := by unfold Cv; positivity
    have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
    have hcoeff : 0 ≤ Cv*((N:ℝ)*charge N^2*scTau N^3*likelihoodScale N) :=
      mul_nonneg hCv (mul_nonneg (mul_nonneg (mul_nonneg hn0.le (sq_nonneg _)) (pow_nonneg hτ _)) (zero_le_one.trans hp))
    exact (mul_le_mul_of_nonneg_left hlog2 hcoeff).trans_eq (by rw [mul_assoc,he])
  · rw [htarget]
    refine le_trans ?_ ((h₃ N (by omega) hn).trans_eq (by ring))
    let Q := (N:ℝ)^(-311000*eta)
    have hR : scRf N ≤ Q := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    have hY : scYf N ≤ Q := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    have hV : scYv N*scUv N^3 = Q := by
      unfold scYv scUv powScale Q
      rw [←Real.rpow_mul_natCast hn0.le,←Real.rpow_add hn0]; congr 1; norm_num [eta]
    have c0 : 0 ≤ 3*D*B*(4*Real.pi*M+1)+(B+1)*M*4*Real.pi := by positivity
    have c1 : 0 ≤ 64*K*coarseMassK Cf cf := by positivity
    have c2 : 0 ≤ 64*K*Cf*RepulsiveChaos.spatialBallConstant^2*8^3 := by positivity
    have hbound : coarseBiasSize N Bs D Cf cf ≤ Cmean*Q := by
      unfold coarseBiasSize
      change (3*D*B*(4*Real.pi*M+1)+(B+1)*M*4*Real.pi)*scRf N+B*(64*K*coarseMassK Cf cf*scYf N+
        64*K*Cf*RepulsiveChaos.spatialBallConstant^2*(8*scUv N)^3*scYv N) ≤ _
      calc
        _ = (3*D*B*(4*Real.pi*M+1)+(B+1)*M*4*Real.pi)*scRf N+B*((64*K*coarseMassK Cf cf)*scYf N+
          (64*K*Cf*RepulsiveChaos.spatialBallConstant^2*8^3)*(scYv N*scUv N^3)) := by ring
        _ ≤ (3*D*B*(4*Real.pi*M+1)+(B+1)*M*4*Real.pi)*Q+B*((64*K*coarseMassK Cf cf)*Q+
          (64*K*Cf*RepulsiveChaos.spatialBallConstant^2*8^3)*Q) :=
          add_le_add (mul_le_mul_of_nonneg_left hR c0) (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hY c1) (mul_le_mul_of_nonneg_left hV.le c2)) hB)
        _ = _ := by unfold Cmean; ring
    exact (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)).trans_eq (by
      have hh : scTau N^2*Q = (N:ℝ)^(-511388*eta) := by
        unfold scTau powScale Q
        rw [←Real.rpow_mul_natCast hn0.le,←Real.rpow_add hn0]; congr 1; norm_num [eta]
      rw [show scTau N^2*(Cmean*Q)=Cmean*(scTau N^2*Q) by ring,hh])

  · rw [htarget]
    have he : charge N*scTau N^2 = (N:ℝ)^(-1200388*eta) := by
      unfold charge scTau powScale
      rw [←Real.rpow_neg_one,←Real.rpow_mul_natCast hn0.le,←Real.rpow_add hn0]; congr 1; norm_num [eta]
    rw [he,mul_comm]
    exact (h₄ N (by omega) hn).trans_eq (by ring)
  · rw [htarget]
    have he : scTau N^2/(scRf N^2*(N:ℝ)^3) = (N:ℝ)^(-2196550*eta) := by
      unfold scTau scRf powScale
      rw [←Real.rpow_mul_natCast hn0.le,←Real.rpow_mul_natCast hn0.le,←Real.rpow_natCast,←Real.rpow_add hn0,←Real.rpow_sub hn0]; congr 1; norm_num [eta]
    rw [show 2*max 0 (Bs 0)*scTau N^2/(scRf N^2*(N:ℝ)^3)=2*B*(scTau N^2/(scRf N^2*(N:ℝ)^3)) by unfold B; ring,he]
    exact (h₅ N (by omega) hn).trans_eq (by ring)
end ChaosF.Proofs
