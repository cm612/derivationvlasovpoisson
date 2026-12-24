module
public import ChaosF.Section5.Proofs.MidDyadicCount
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace ChaosF.Proofs
open Set Filter

lemma avg_base_terms (N : ℕ) (hN : 2≤N) :
    let p := likelihoodScale N
    let τ := scTau N
    let ρ := scRho N
    let x := (N:ℝ)^(70*eta)
    Real.sqrt p*Real.sqrt τ≤x ∧ p*τ^2≤x ∧
      (p^(3/2:ℝ)/Real.sqrt N)*Real.sqrt τ≤x ∧ (p^2/N)/ρ≤x := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  dsimp only
  rw [likelihoodScale_eq,scTau,scRho]
  simp only [powScale]
  push_cast
  refine ⟨?_,?_,?_,?_⟩
  · rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hn.le,← Real.rpow_mul hn.le,← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · rw [← Real.rpow_natCast,← Real.rpow_mul hn.le,← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hn.le,← Real.rpow_mul hn.le,← Real.rpow_sub hn,← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · have he : ((N:ℝ)^(100315*eta))^2/(N:ℝ)/((N:ℝ)^(-565751*eta)) =
        (N:ℝ)^(100315*eta*2-1-(-565751*eta)) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hn.le]
      nth_rewrite 2 [← Real.rpow_one (N:ℝ)]
      rw [← Real.rpow_sub hn,← Real.rpow_sub hn]
      norm_num
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])

/-- The GLZ four-term bound, including the confidence and universal
constant, is eventually below the stronger pτ N^{-2η} threshold. -/
theorem avg_glz_scale (A C : ℝ) (hA : 0<A) (hC : 0<C) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
      let p := likelihoodScale N
      let τ := scTau N
      let ρ := scRho N
      let q := A*p
      C*(Real.sqrt q*Real.sqrt τ+q*τ^2+(q^(3/2:ℝ)/Real.sqrt N)*Real.sqrt τ+(q^2/N)/ρ)*Real.exp 1≤
        p*τ*(N:ℝ)^(-2*eta) := by
  let D := C*(Real.sqrt A+A+A^(3/2:ℝ)+A^2)*Real.exp 1
  have hD : 0≤D := by positivity
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small D (49*eta) 1 0
    (by norm_num [eta]) one_pos)
  refine ⟨N₀,?_⟩
  intro N hN h2
  let p := likelihoodScale N
  let τ := scTau N
  let ρ := scRho N
  let x := (N:ℝ)^(70*eta)
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<p := Real.rpow_pos_of_pos hn _
  obtain ⟨h1,h2',h3,h4⟩ := avg_base_terms N h2
  have hDle : D≤(N:ℝ)^(49*eta) := by
    have hh := hN₀ N hN
    simp only [pow_zero,mul_one,Real.rpow_neg hn.le] at hh
    rwa [← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hn _),one_mul] at hh
  have hProd : (N:ℝ)^(49*eta)*x = p*τ*(N:ℝ)^(-2*eta) := by
    unfold x p τ
    rw [p_mul_tau (by omega),powScale,← Real.rpow_add hn,← Real.rpow_add hn]
    congr 1
    norm_num [eta]
  dsimp only
  rw [Real.sqrt_mul hA.le,Real.mul_rpow hA.le hp.le,mul_pow]
  change C*(Real.sqrt A*Real.sqrt p*Real.sqrt τ+A*p*τ^2+
    (A^(3/2:ℝ)*p^(3/2:ℝ)/Real.sqrt N)*Real.sqrt τ+(A^2*p^2/N)/ρ)*Real.exp 1≤_
  calc
    _ = C*(Real.sqrt A*(Real.sqrt p*Real.sqrt τ)+A*(p*τ^2)+
      A^(3/2:ℝ)*((p^(3/2:ℝ)/Real.sqrt N)*Real.sqrt τ)+A^2*((p^2/N)/ρ))*Real.exp 1 := by ring
    _ ≤ C*(Real.sqrt A*x+A*x+A^(3/2:ℝ)*x+A^2*x)*Real.exp 1 := by gcongr
    _ = D*x := by unfold D; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hDle (by positivity)).trans_eq hProd

/-- A logarithmic number of shell events can be unioned at confidence
(a+2)p; the loss of one additional η in the threshold pays their sum. -/
theorem avg_log_absorb :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
      14*logScale N≤(N:ℝ)^eta ∧ 28*logScale N≤likelihoodScale N := by
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small 14 eta 1 1
    (by norm_num [eta]) one_pos)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small 28 (100315*eta) 1 1
    (by norm_num [eta]) one_pos)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN h2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have h1 := hN₁ N (by omega)
  have h2' := hN₂ N (by omega)
  simp only [pow_one,Real.rpow_neg hn.le] at h1 h2'
  refine ⟨?_,?_⟩
  · rwa [← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hn _),one_mul] at h1
  · rw [likelihoodScale_eq,powScale]
    rwa [← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hn _),one_mul] at h2'

end ChaosF.Proofs
