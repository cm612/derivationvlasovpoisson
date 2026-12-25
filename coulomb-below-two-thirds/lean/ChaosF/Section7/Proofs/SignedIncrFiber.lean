module

public import ChaosF.Section7.Proofs.SignedIncrOffsetMoment
public import ChaosF.Section7.Proofs.SignedIncrConditionalKernel
public import ChaosF.Section7.Proofs.SignedIncrProbeBridge
public import ChaosF.Section7.Proofs.SignedIncrScoreMeasurable
public import ChaosF.Section7.Proofs.SignedIncrSplit

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs

/-- One fibre of the actual charged increment. The smooth raw
functions need only agree with the true arguments when the gate is
nonzero, not on the entire offset ball. -/
theorem signed_incr_actual_absolute_fiber (Bs : ℕ → ℝ) :
    ∃ C C₀ C₁ : ℝ, 0<C ∧ 0<C₀ ∧ 0<C₁ ∧
      ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ) (Zh : Config N)
      (P : Prof) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      (hP : F.P.Ok) {Λ : ℝ} (hL : L.Ok F Λ)
      (hρ : F.E.ε N ≤ scRho N) (i j : Fin N) (t : ℝ) (ht : t ∈ Icc L.I.b L.T')
      (Z : Pos → Config N) (hZ : Measurable Z)
      (p : Pos → ℝ) (hp : Measurable p) (B V M : ℝ)
      (hB : 0≤B) (hV : 0≤V) (hM : 0≤M)
      (hpb : ∀ x, 0≤p x ∧ p x≤B) (hps : ∀ x, 1<‖x‖ → p x=0)
      (hUnit : ((volume : Measure Pos).withDensity (fun x => ENNReal.ofReal (p x))) {x | 1 < ‖x‖} = 0)
      (Y Q : Pos → Pos) (hYm : Measurable Y) (hQm : Measurable Q),
      let R := scRf N
      let u := fun x => F.mult L.I.a (Z x) i j*F.mark L.I.a (Z x) L.Em i j
      let W := fun x => F.coef L.I.a (Z x) i j t
      let Y' := fun x => ypos F L false (Z x) i j t
      let Q' := fun x => Qhat F L χ Zh (Z x) i j t
      let D := fineK F.E F.Kt N
      let G := fun x => (charge N*u x)*inner ℝ (D (Y' x+Q' x)-D (Y' x)) (W x)
      let μ := (volume : Measure Pos).withDensity (fun x => ENNReal.ofReal (p x))
      (∀ x, ‖x‖ ≤ 1 → u x≠0 → Y x=Y' x ∧ Q x=Q' x) →
      (∀ x, ‖x‖ ≤ 1 → u x≠0 → D (Y' x+Q' x)-D (Y' x)≠0 → ‖W x‖≤M) →
      (∀ x ∈ ball (0:Pos) 3, ‖Q x‖ ≤ V) →
      (∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ Y x) →
      (∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ Q x) →
      (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ (frozenNormalize R Y) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ Q x‖ ≤ R/8) → ‖Q 0‖ ≤ R/8 →
      Integrable G μ ∧ (∫ x, |G x| ∂μ) ≤
        charge N*(M*(V*(C*B*R^(-(3:ℝ))*(C₀+C₁*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2))))) := by
  obtain ⟨C,C₀,C₁,hC,hC₀,hC₁,hf⟩ := signed_incr_fine_weighted_offset Bs
  refine ⟨C,C₀,C₁,hC,hC₀,hC₁,?_⟩
  intro F N L χ Zh P T pad Cf cf h hP Λ hL hρ i j t ht Z hZ p hp B V M hB hV hM hpb hps hUnit
    Y Q hYm hQm
  dsimp only
  intro he hW' hQV hY hQ hY₁ hQ₁ hQ₀
  let R := scRf N
  let s := L.I.a
  let u := fun x => F.mult s (Z x) i j*F.mark s (Z x) L.Em i j
  let W := fun x => F.coef s (Z x) i j t
  let D := fineK F.E F.Kt N
  let Δ := fun x => D (Y x+Q x)-D (Y x)
  let μ := (volume : Measure Pos).withDensity (fun x => ENNReal.ofReal (p x))
  let G' := fun x => charge N*(u x*inner ℝ (Δ x) (W x))
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hR : 0<R := Real.rpow_pos_of_pos hN _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hN _
  have hq : 0≤charge N := by unfold charge; positivity
  have hta : t∈Icc s F.θ := ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
  have hWm : Measurable W := (signed_incr_coef_measurable_at s P Bs T pad Cf cf h hP i j t hta).comp hZ
  have hwin (a : ℝ) (ha : a∈Icc F.α F.θ) : a∈paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,ha.1],by linarith [h.env.data.pad_pos,h.ok.stop,ha.2]⟩
  have hum : Measurable u := ((xv_mult_meas s i j P Bs T pad Cf cf h hP).comp hZ).mul
    ((marker_measurable F h.env hP (hwin s h.mem) hwin L.Em hL.em_mem i j).comp hZ)
  have hu (x : Pos) : 0≤u x ∧ u x≤1 := signed_incr_weight_unit L (Z x) hL hP i j
  have hscore (x : Pos) : 1<‖x‖ ∨ u x=0 ∨ Δ x=0 ∨ ‖W x‖≤M := by
    by_cases hx : 1<‖x‖
    · exact Or.inl hx
    by_cases hxg : u x=0
    · exact Or.inr (Or.inl hxg)
    by_cases hΔ : Δ x=0
    · exact Or.inr (Or.inr (Or.inl hΔ))
    obtain ⟨hy,hq⟩ := he x (le_of_not_gt hx) hxg
    exact Or.inr (Or.inr (Or.inr (hW' x (le_of_not_gt hx) hxg (by
      simpa only [Δ,D,hy,hq] using hΔ))))
  obtain ⟨hi,hbnd⟩ := hf h.env.cut hε hρ h.ok.smoothed Y Q W p u R B V M
    hR hB hV hM hYm hQm hWm hp hum hpb hps hu hQV hY hQ hY₁ hQ₁ hQ₀ hscore
  have hμ : ∀ᵐ x ∂μ, ‖x‖≤1 := by
    simpa only [mem_setOf_eq,not_lt] using (measure_eq_zero_iff_ae_notMem.mp hUnit)
  have hcongr : G' =ᵐ[μ] fun x => (charge N*u x)*inner ℝ
      (D (ypos F L false (Z x) i j t+Qhat F L χ Zh (Z x) i j t)-D (ypos F L false (Z x) i j t)) (W x) := by
    filter_upwards [hμ] with x hx
    dsimp only [G']
    by_cases hzero : u x=0
    · simp only [hzero,mul_zero,zero_mul]
    · obtain ⟨hy,hq⟩ := he x hx hzero
      simp only [Δ,D,hy,hq,mul_assoc]
  refine ⟨(hi.const_mul (charge N)).congr hcongr,?_⟩
  calc
    _ = ∫ x, |G' x| ∂μ := integral_congr_ae (hcongr.mono (fun x hx => congrArg abs hx.symm))
    _ ≤ _ := by
      change (∫ x, |charge N*(u x*inner ℝ (Δ x) (W x))| ∂μ) ≤ _
      simp only [abs_mul,abs_of_nonneg hq,integral_const_mul] at hbnd ⊢
      exact mul_le_mul_of_nonneg_left hbnd hq

end ChaosF.S7
