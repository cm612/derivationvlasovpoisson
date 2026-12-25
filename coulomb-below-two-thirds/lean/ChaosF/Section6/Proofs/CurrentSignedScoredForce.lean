module
public import ChaosF.Section6.Proofs.CurrentSignedForceMean
public import ChaosF.Section6.Proofs.CurrentSignedForceAbs
public import ChaosF.Section6.Proofs.FrozenMeanOneSide
public import ChaosF.Section6.Proofs.PairCapKernel

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory ChaosF.S6
open scoped RealInnerProductSpace ENNReal
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- Signed mean with the actual conditional offset density and a
score coefficient replaced by its coarse value. Only supported
offsets require coefficient estimates. This applies independently
to the shifted and unshifted current force. -/
theorem current_signed_scored_force (M : ℝ) (hM : 2≤M) :
    ∃ K : ℝ,0<K ∧ ∀ {F : Pred} {N : ℕ} {Bs : ℕ→ℝ},
      Cutoff F.E.ζ → 0<F.E.ε N → F.E.ε N≤scRho N →
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt → 0<scRf N →
      ∀ (X : Pos→Pos) (b p : Pos→ℝ) (H : ℝ),0≤H →
      ContDiff ℝ 2 X →
      (∀ x∈ball (0:Pos) 3,‖iteratedFDeriv ℝ 2 X x‖≤H*scRf N^2) →
      (∀ x,‖fderiv ℝ X x+scRf N • ContinuousLinearMap.id ℝ Pos‖≤scRf N/16) →
      9*H*scRf N≤1/16 →
      ContDiffOn ℝ ∞ₛ b (ball (0:Pos) 3) → Measurable b → Integrable b →
      (∀ x,0≤b x) → (∀ x,1<‖x‖→b x=0) →
      (∀ x∈ball (0:Pos) 3,∀ j≤8,‖iteratedFDeriv ℝ j b x‖≤M) →
      Measurable p → (∀ x,0≤p x) →
      ∀ ε d C C₀ : ℝ,0≤ε→ε≤1/2→0≤d→0≤C₀→C₀≤C→
      (∀ x,|p x-b x|≤ε*b x) →
      ∀ (S : Pos→Pos) (S₀ y δ : Pos),Measurable S →
        ‖S₀‖≤C₀ →
        (∀ x,‖x‖≤1→‖S x‖≤C) →
        (∀ x,‖x‖≤1→‖S x-S₀‖≤d) →
      let μ := volume.withDensity (fun x=>ENNReal.ofReal (p x))
      let B := (4*Real.pi*(2+max 0 (Bs 0)))*scRho N*K*scRf N^(-(3:ℝ))
      |∫ x, inner ℝ (fineK F.E F.Kt N (X x+δ-y)) (S x) ∂μ|≤
        B*((scRho N/scRf N)^8+9*H*scRf N)*C₀+4*(ε*C+d)*B := by
  obtain ⟨Ks,hKs,hsign⟩ := current_signed_frozen_force_mean M hM
  obtain ⟨Ka,hKa,habs⟩ := current_signed_force_abs
  let K := 1+Ks+Ka*M
  refine ⟨K,by positivity,?_⟩
  intro F N Bs hcut he heρ hsm hr X b p H hH hX h₂ hXn hη hb hbm hbi hb₀ hbs hbJ
    hpm hp₀ ε d C C₀ hε hε₁ hd hC₀ hC₁ hpb S S₀ y δ hSm hS₀ hSb hSd μ B
  let D : Pos→Pos := fun x=>fineK F.E F.Kt N (X x+δ-y)
  let E₀ := (scRho N/scRf N)^8+9*H*scRf N
  have hE₀ : 0≤E₀ := by unfold E₀; positivity
  have hM0 : 0≤M := by linarith
  have hρ0 : 0≤scRho N := he.le.trans heρ
  have hK0 : 0≤K := by unfold K; positivity
  have hA0 : 0≤4*Real.pi*(2+max 0 (Bs 0))*scRho N := by positivity
  have hB : 0≤B := by unfold B; positivity
  have hC : 0≤C := hC₀.trans hC₁
  have hDm : Measurable D := ((pi_core_continuous hcut he).sub hsm.smooth.continuous).measurable.comp
    ((hX.continuous.measurable.add_const δ).sub_const y)
  let cap := (2+max 0 (Bs 0))*(F.E.ε N^2)⁻¹
  have hcap (x : Pos) : ‖D x‖≤cap := by
    refine (cap_fine_bound hcut hsm he heρ (X x+δ-y)).trans ?_
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ he.le (le_max_left _ _) _
  have hI : Integrable (fun x=>b x*‖D x‖) := by
    apply (hbi.mul_const cap).mono' (hbm.mul hDm.norm).aestronglyMeasurable
    refine ae_of_all _ fun x=>?_
    change ‖b x*‖D x‖‖≤b x*cap
    rw [Real.norm_of_nonneg (mul_nonneg (hb₀ x) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hcap x) (hb₀ x)
  have hMb (x : Pos) (hx : x∈ball (0:Pos) 3) : b x≤M := by
    have h := hbJ x hx 0 (by norm_num)
    simpa [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hb₀ x)] using h
  have hab : (∫ x,b x*‖D x‖)≤B := by
    refine (habs hcut he heρ hsm hr X b M (by linarith)
      (fun x _=>hX.differentiable (by norm_num) x) (fun x _=>hXn x) hb₀ hMb hbs y δ).trans ?_
    unfold B
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show Ka*M≤K by unfold K; linarith) hA0) (by positivity)
  have hsg : ‖∫ x,b x • D x‖≤B*E₀ := by
    refine (hsign hcut he heρ hsm hr X b H hH hX.contDiffOn h₂ (hXn 0) hη hb hbs hbJ y δ).trans ?_
    unfold B
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show Ks≤K by unfold K; nlinarith [mul_nonneg hKa.le hM0]) hA0)
      (by positivity)) hE₀
  let S' := fun x=>if ‖x‖≤1 then S x else S₀
  have hS'm : Measurable S' := Measurable.ite
    (measurableSet_le continuous_norm.measurable measurable_const) hSm measurable_const
  have hS'b (x : Pos) : ‖S' x‖≤C := by unfold S'; split_ifs with hx; exact hSb x hx; exact hS₀.trans hC₁
  have hS'd (x : Pos) : ‖S' x-S₀‖≤d := by unfold S'; split_ifs with hx; exact hSd x hx; simpa using hd
  have hEq : (∫ x,inner ℝ (D x) (S x) ∂μ)=(∫ x,inner ℝ (D x) (S' x) ∂μ) := by
    unfold μ
    simp only [integral_withDensity_eq_integral_toReal_smul hpm.ennreal_ofReal
      (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)),ENNReal.toReal_ofReal (hp₀ _)]
    apply integral_congr_ae
    refine ae_of_all _ fun x=>?_
    by_cases hx : ‖x‖≤1
    · simp [S',hx]
    · have hbz := hbs x (lt_of_not_ge hx)
      have hpz : p x=0 := by have hh := hpb x; rw [hbz,mul_zero,sub_zero,abs_nonpos_iff] at hh; exact hh
      simp [hpz]
  change |∫ x,inner ℝ (D x) (S x) ∂μ|≤_
  rw [hEq]
  exact frozen_mean_one_side p b hpm hbm hp₀ hb₀ ε d C C₀ B (B*E₀) hε hε₁ hd hC hC₀
    (mul_nonneg hB hE₀) hpb D S' S₀ hDm hS'm (fun x _=>hS'b x) (fun x _=>hS'd x) hS₀ hI hab hsg

end ChaosF.Proofs
