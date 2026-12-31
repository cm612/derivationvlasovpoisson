module

public import RieszChaos.ProofsB.Cut.OuterAnnulusMixTripleFixed
public import RieszChaos.ProofsB.Cut.OuterAnnulusMixGradCap
public import RieszChaos.ProofsB.Cut.OuterAnnulusMixSquare
public import RieszChaos.ProofsB.Cut.OuterAnnulusMixRadial
public import RieszChaos.ProofsB.Cut.OuterMixScoreMoment
public import RieszChaos.ProofsB.Cut.OuterMixSoftCenter
public import RieszChaos.ProofsB.Cut.OuterMixTransfer
public import RieszChaos.ProofsB.Cut.NineTrial
public import RieszChaos.ProofsB.Cut.MixJetCanonical

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter RieszChaos.Proofs
open scoped ENNReal

set_option maxHeartbeats 790000 in
theorem cut_outer_mix_triple_all (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα : D.α ≤ maxSubcriticalAlpha) : cut_outer_mix_triple D := by
  let ε : ℝ := 1/10000
  let d₀ : ℝ := 729/10000
  let d := cut_outer_mix_d
  have hε : 0 < ε := by norm_num [ε]
  have hd₀ : 0 ≤ d₀ := by norm_num [d₀]
  have hd₀α : d₀ ≤ 2-D.α := by norm_num [d₀,maxSubcriticalAlpha] at hα ⊢; linarith
  have hd : 0 < d := by norm_num [d,cut_outer_mix_d]
  have hd2 : d < 1/2 := by norm_num [d,cut_outer_mix_d]
  have hαd : D.α ≤ 2-d := by norm_num [d,cut_outer_mix_d,maxSubcriticalAlpha] at hα ⊢; linarith
  have hα₂ : D.α ≤ 2 := by linarith
  have hJ := cut_mix_canonical_field_jet D hm (m := 1) le_rfl
  obtain ⟨A,hA,HA⟩ := cut_outer_mix_grad_integral D hm hα₂ ha hJ hε
  obtain ⟨H₁,hH₁,hH₁',C₁,hC₁,HP⟩ := cut_outer_mix_soft_square_rows D hm hα₂ hε
  obtain ⟨H₂,hH₂,_,C₂,hC₂,HG⟩ := cut_outer_mix_grad_square_rows D hm hα₂ ha hJ hε
  obtain ⟨B,hB,HB⟩ := cut_outer_mix_rad D hm hd hd2 hαd
  obtain ⟨R,hR,HR⟩ := cut_outer_mix_transfer D hm ha
  obtain ⟨K,_,HL⟩ := cut_nine_trial D one_pos
  let C := 2*R*C₁+3*C₂*B
  refine ⟨min H₁ H₂,lt_min hH₁ hH₂,C,by dsimp [C]; positivity,?_⟩
  filter_upwards [HL,eventually_ge_atTop (2:ℕ)] with N HN hN
  intro a r h b s hA₀ har hra hrh hh _ hb hb₁ hs
  have hN₁ : 1 ≤ N := by omega
  have hs' := profileTimeInterval_subset hs
  have hhr₁ := hh.trans (min_le_left H₁ H₂)
  have hhr₂ := hh.trans (min_le_right H₁ H₂)
  have hh₁ := hhr₁.trans hH₁'
  have hr := hA₀.trans_le har
  have hh₀ := hr.trans_le hrh
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN₁ s hs'
  let p := micTriKernel D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ s
  let G := cut_outer_soft_g D N a r h s
  obtain ⟨Q,hQ,hQcap⟩ := cut_outer_mix_soft_cap D hm hα₂ hN₁ hA₀ har hra (hrh.trans hh₁)
  have hc : IsSeparatelyCentred μ p :=
    (cut_outer_soft_time_center D hm ha (cut_outer_soft_center D hm ha)
      hN₁ hA₀ har hh₀ hs' hQ hQcap).2.1
  let W := fun u : ℝ => 1-u/h
  have hW (u : ℝ) (hu : u ∈ Ioc 0 h) : |W u| ≤ 1 := by
    have hu₀ := div_nonneg hu.1.le hh₀.le
    have hu₁ := (div_le_one hh₀).2 hu.2
    rw [abs_le]
    dsimp [W]
    constructor <;> linarith
  have hpb (i j : Phase) : |p i j| ≤ Q*h := by
    unfold p micTriKernel
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Q) (fun u hu => ?_)).trans_eq ?_
    · rw [uIoc_of_le hh₀.le] at hu
      rw [norm_mul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hW u hu)).trans
        (hQcap _ (micClamp_mem D.hT _) _ _)
    · rw [sub_zero,abs_of_pos hh₀]
  let A₁ := A*r^(-ε)
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  let B₁ := A₁*(r+h)*(r^(-1-D.α)+r^(2-D.α))*h
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hGb (i j : Phase) : ‖G i j‖ ≤ B₁ :=
    (HA N hN₁ a r h s hA₀ har hra hrh hh₁ hs i j).trans
      (cut_outer_mix_grad_cap hA₁ hr hh₀ D.flow.Φ s i j)
  let P₀ := Q*h+B₁
  have hP₀ : 0 ≤ P₀ := by dsimp [P₀]; positivity
  have hpB (i j : Phase) : |p i j| ≤ P₀ :=
    (hpb i j).trans (le_add_of_nonneg_right hB₁)
  have hGB (i j : Phase) : ‖G i j‖ ≤ P₀ :=
    (hGb i j).trans (le_add_of_nonneg_left (mul_nonneg hQ hh₀.le))
  let P := C₁*h^(1/2:ℝ)*r^d
  let J := C₂*h^(3/2:ℝ)*r^(-1+d)
  let O := B*b^(-1/2+d)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hJ₀ : 0 ≤ J := by dsimp [J]; positivity
  have hO : 0 ≤ O := by dsimp [O]; positivity
  have hr₁ : r^(-ε)*r^d₀ = r^d := by
    rw [← Real.rpow_add hr]
    congr 1
    norm_num [ε,d₀,d,cut_outer_mix_d]
  have hr₂ : r^(-ε)*r^(-1+d₀) = r^(-1+d) := by
    rw [← Real.rpow_add hr]
    congr 1
    norm_num [ε,d₀,d,cut_outer_mix_d]
  have hpow (t : ℝ) (ht : 0 < t) (q : ℝ) : (t^q)^2 = t^(2*q) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
    push_cast
    congr 1
    ring
  have hProw (i : Phase) : (∫ j, p i j^2 ∂μ) ≤ P^2 := by
    have H := HP N hN₁ d₀ hd₀ hd₀α a r h s hA₀ har hra hrh hhr₁ hs W hW i
    change (∫⁻ j, ENNReal.ofReal (p i j^2) ∂μ) ≤ _ at H
    have ht : (h^(1/2:ℝ))^2 = h := by
      rw [hpow h hh₀,show 2*(1/2:ℝ) = 1 by norm_num,Real.rpow_one]
    have hcalc : (C₁*r^(-ε))^2*h*r^(2*d₀) = P^2 := by
      unfold P
      rw [← hr₁]
      simp only [mul_pow,ht,hpow r hr d₀]
      ring
    rw [hcalc] at H
    by_cases hi : Integrable (fun j => p i j^2) μ
    · apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg P)).1
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
      exact H
    · rw [integral_undef hi]
      exact sq_nonneg _
  have hGrow (i : Phase) : (∫⁻ j, ENNReal.ofReal (‖G i j‖^2) ∂μ) ≤ ENNReal.ofReal (J^2) := by
    have H := HG N hN₁ d₀ hd₀ hd₀α a r h s hA₀ har hra hrh hhr₂ hs i
    have ht : (h^(3/2:ℝ))^2 = h^3 := by
      calc
        _ = h^(2*(3/2:ℝ)) := hpow h hh₀ _
        _ = h^((3:ℕ):ℝ) := by norm_num
        _ = h^3 := Real.rpow_natCast _ _
    have hcalc : (C₂*r^(-ε))^2*h^3*r^(2*(-1+d₀)) = J^2 := by
      unfold J
      rw [← hr₂]
      simp only [mul_pow,ht,hpow r hr (-1+d₀)]
      ring
    rwa [hcalc] at H
  obtain ⟨hi,H⟩ := cut_outer_mix_triple_fixed D hm ha hN (h := h) hA₀ har hb (HN s hs')
    hP₀ hP hR hJ₀ hO hpB hGB hc hProw (HR N hN₁ s hs b) hGrow (HB N hN₁ s hs b hb hb₁)
  refine ⟨hi,H.trans ?_⟩
  have hhpow : h^(1/2:ℝ) ≤ h^(-(1/2:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hh₀ hh₁ (by norm_num)
  unfold C P J O
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hhpow (show 0 ≤ 2*R*C₁ by positivity))
    (Real.rpow_nonneg hr.le d)
  have hprod : 0 ≤ (N:ℝ)^(-(1/2:ℝ))*h^(3/2:ℝ)*r^(-1+d)*b^(-1/2+d) := by positivity
  nlinarith only [hle,mul_nonneg (show 0 ≤ 2*R*C₁ by positivity) hprod,
    mul_nonneg (show 0 ≤ 3*C₂*B by positivity)
      (show 0 ≤ h^(-(1/2:ℝ))*r^d by positivity)]

end RieszChaos.ProofsB
