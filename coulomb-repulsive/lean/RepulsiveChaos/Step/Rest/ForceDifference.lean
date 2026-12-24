module
public import RepulsiveChaos.Step.Rest.ForceSecant
public import RepulsiveChaos.Step.Rest.CoreDwell

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- RP7 pointwise reduction to the reciprocal-square majorant and the
integrable sub-core power majorant; exclude only the null zero-radius set. -/
theorem secant_majorant (ε σ C Δ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hC : 0 ≤ C)
    (hΔ : 0 ≤ Δ) (F : Pos → Pos) (x y : Pos) (hy : 0 < ‖y‖)
    (hrel : ‖x-y‖ ≤ Δ*max ε ‖y‖)
    (hsec : ‖F x-F y‖ ≤ C*(‖x-y‖/(max ε ‖y‖)^3+
        (if ‖y‖ ≤ 2*ε then ε^(-2:ℝ)*(‖x-y‖/ε)*(ε/max ‖x-y‖ ‖y‖)^σ else 0))) :
    ‖F x-F y‖ ≤ C*(Δ/(max ε ‖y‖)^2+
      2*Δ/(ε^2)*(if ‖y‖ ≤ 2*ε then ((2*ε)/‖y‖)^σ else 0)) := by
  have hρ : 0 < max ε ‖y‖ := hε.trans_le (le_max_left _ _)
  have hterm : ‖x-y‖/(max ε ‖y‖)^3 ≤ Δ/(max ε ‖y‖)^2 := by
    calc
      _ ≤ Δ*max ε ‖y‖/(max ε ‖y‖)^3 :=
        div_le_div_of_nonneg_right hrel (by positivity)
      _ = _ := by field_simp [hρ.ne']
  refine hsec.trans (mul_le_mul_of_nonneg_left (add_le_add hterm ?_) hC)
  split_ifs with h
  · have hρ2 : max ε ‖y‖ ≤ 2*ε := max_le (by linarith) h
    have hDx : ‖x-y‖/ε ≤ 2*Δ := by
      apply (div_le_iff₀ hε).mpr
      exact hrel.trans ((mul_le_mul_of_nonneg_left hρ2 hΔ).trans_eq (by ring))
    have hM : 0 < max ‖x-y‖ ‖y‖ := hy.trans_le (le_max_right _ _)
    have hpow : (ε/max ‖x-y‖ ‖y‖)^σ ≤ ((2*ε)/‖y‖)^σ := by
      apply Real.rpow_le_rpow (by positivity) _ hσ.le
      exact (div_le_div_of_nonneg_left hε.le hy (le_max_right _ _)).trans
        (div_le_div_of_nonneg_right (by linarith) hy.le)
    rw [Real.rpow_neg hε.le,Real.rpow_ofNat]
    calc
      _ ≤ (ε^2)⁻¹*(2*Δ)*((2*ε)/‖y‖)^σ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hDx (by positivity)) hpow (by positivity) (by positivity)
      _ = _ := by ring
  · simp

/-- Integration of the force secant on actual trajectories, conditional
only on the relative bootstrap. The exact RP7 wrapper will use RP6. -/
theorem edge_force_difference_of_relative (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
    ∀ F ∈ ({coreForce (coreRadius δ N) σ, radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4),
        nearForce χ δ σ N} : Set (Pos → Pos)),
    ∀ e ∈ internalEdges s S, relativeError s back e ≤ 1/2 →
      IntegrableOn (fun t => charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
        F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) (Icc s.a s.b) volume ∧
      (∫ t in Icc s.a s.b, charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
        F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) ≤
        C*logScale N*edgeImpulse s back e*relativeError s back e := by
  obtain ⟨C₁,hC₁,hsec⟩ := force_secant_three_uniform χ hχ
  obtain ⟨C₂,hC₂,N₂,h2⟩ := reference_pair_dwell δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom
  obtain ⟨C₃,hC₃,N₃,h3⟩ := reference_core_power_dwell δ σ T pad Cdata cdata Cgeom Kgeom hδ hδ' hσ (by linarith)
  refine ⟨C₁*(C₂+4*C₃),by positivity,max (max N₂ N₃) 2,?_⟩
  intro N hN s hs hδs hσs S hS back hP F hF e he hrel
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hL := step_logScale_one_le hN2
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let ε := coreRadius δ N
  let Δ := relativeError s back e
  let q := charge N
  let u := edgeSpeed s back e
  let r := edgeRadius s back e
  let b := edgeImpulse s back e
  let X (t : ℝ) := (physical s t e.1).1-(physical s t e.2).1
  let Y (t : ℝ) := (refStep s back t e.1).1-(refStep s back t e.2).1
  let ρ (t : ℝ) := edgeRho s back e t
  let f := {t : ℝ | ‖Y t‖ ≤ 2*ε}.indicator (fun t => ((2*ε)/‖Y t‖)^σ)
  have hε : 0 < ε := by unfold ε coreRadius; positivity
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hR : 0 < stepSide s.tuning N/4 := by
    unfold stepSide spacingD
    have h := hs.2.2.2.2.2.1.1
    positivity
  have hR' : 0 < radiusR δ N := by unfold radiusR; positivity
  have hExt := step_extrema_facts T pad Cdata cdata s hs back e (internalEdges_mem s S he).2.2.1.ne
  have hr : 0 < r := by
    apply hε.trans_le
    change coreRadius δ N ≤ edgeRadius s back e
    rw [← hδs]
    exact hExt.2.1
  have hu : 0 < u := hExt.2.2.1
  have hb : 0 ≤ b := edgeImpulse_nn s back e
  have hρ (t : ℝ) : ρ t=max ε ‖Y t‖ := by unfold ρ ε Y edgeRho pairDist; rw [hδs]
  have hρpos (t : ℝ) : 0 < ρ t := by rw [hρ]; exact hε.trans_le (le_max_left _ _)
  have hΔ0 : 0 ≤ Δ := by
    obtain ⟨z,hz,hmax⟩ := hExt.2.2.2.1.1
    change ‖X z-Y z‖/ρ z=Δ at hmax
    rw [← hmax]
    exact div_nonneg (norm_nonneg _) (hρpos z).le
  have hrel' (t : ℝ) (ht : t ∈ Icc s.a s.b) : ‖X t-Y t‖ ≤ Δ*ρ t :=
    (div_le_iff₀ (hρpos t)).mp (hExt.2.2.2.1.2 ⟨t,ht,rfl⟩)
  have hcontF : Continuous F := by
    have hcore := (coreForce_bound_proof hε hσ (by linarith)).1
    have hrad (R : ℝ) : Continuous (radialForce χ (coreForce ε σ) R) :=
      (hχ.smooth.continuous.comp (continuous_norm.div_const R)).smul hcore
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hF
    rcases hF with rfl|rfl|rfl
    · exact hcore
    · exact hrad _
    · exact hrad _
  have hcX : ContinuousOn X (Icc s.a s.b) :=
    (continuous_fst.comp (physical_continuous s hs.2.2.2.2.2.2.2.2.1 e.1)).sub
      (continuous_fst.comp (physical_continuous s hs.2.2.2.2.2.2.2.2.1 e.2)) |>.continuousOn
  have hsCopy := hs
  obtain ⟨_,_,_,_,_,_,hd,htr,_,ha,hbtime,_⟩ := hsCopy
  have hcY : ContinuousOn Y (Icc s.a s.b) :=
    (continuous_fst.comp_continuousOn (refStep_continuousOn s hd.pad_pos htr.1 ha hbtime back e.1)).sub
      (continuous_fst.comp_continuousOn (refStep_continuousOn s hd.pad_pos htr.1 ha hbtime back e.2))
  let I := Icc s.a s.b
  let g := fun t => q*‖F (X t)-F (Y t)‖
  let k := fun t => q/(ρ t)^2
  have hgI : IntegrableOn g I :=
    (continuousOn_const.mul ((hcontF.comp_continuousOn hcX).sub (hcontF.comp_continuousOn hcY)).norm).integrableOn_compact isCompact_Icc
  obtain ⟨hkI,hkB⟩ := h2 N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs S hS back e he
  obtain ⟨hfI,hfB,hzero⟩ := h3 N ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) s hs hδs S back hP e he
  change IntegrableOn f I at hfI
  change (∫ t in I,f t) ≤ C₃*ε/u at hfB
  change volume {t ∈ I | ‖Y t‖=0}=0 at hzero
  have hpoint : ∀ᵐ t ∂volume.restrict I,
      g t ≤ C₁*(Δ*k t+(2*q*Δ/ε^2)*f t) := by
    have hz : ∀ᵐ t ∂volume.restrict I, t ∉ {t ∈ I | ‖Y t‖=0} := by
      rw [ae_iff]
      simp only [not_not]
      exact le_antisymm ((Measure.restrict_le_self (s:=I) (μ:=volume) _) |>.trans_eq hzero) bot_le
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=s.a) (b:=s.b)),hz] with t ht hz
    have hy : 0 < ‖Y t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h => hz ⟨ht,h⟩)
    have hsmall : ‖X t-Y t‖ ≤ max ε ‖Y t‖/2 := by
      rw [← hρ]
      exact (hrel' t ht).trans (by nlinarith [mul_le_mul_of_nonneg_right hrel (hρpos t).le])
    have hsec' := hsec ε σ (stepSide s.tuning N/4) (radiusR δ N) hε hσ (by linarith) hR hR' F hF (X t) (Y t) hsmall
    have hM := secant_majorant ε σ C₁ Δ hε hσ hC₁.le hΔ0 F (X t) (Y t) hy
      (by rw [← hρ]; exact hrel' t ht) hsec'
    unfold g k f
    rw [hρ]
    refine (mul_le_mul_of_nonneg_left hM hq).trans_eq ?_
    simp only [Set.indicator_apply,Set.mem_setOf_eq]
    split_ifs <;> ring
  have hcoreB : (2*q*Δ/ε^2)*(∫ t in I,f t) ≤ 4*C₃*Δ*b := by
    by_cases hv : ∃ t ∈ I, ‖Y t‖ ≤ 2*ε
    · obtain ⟨τ,hτ,hτd⟩ := hv
      have hrle : r ≤ 2*ε := (hExt.1.2 ⟨τ,hτ,rfl⟩).trans (by change ρ τ ≤ 2*ε; rw [hρ]; exact max_le (by linarith) hτd)
      have hh : q/(ε*u) ≤ 2*b := by
        unfold b edgeImpulse
        change q/(ε*u) ≤ 2*(q/(r*u))
        rw [show 2*(q/(r*u))=(2*q)/(r*u) by ring]
        apply (div_le_div_iff₀ (mul_pos hε hu) (mul_pos hr hu)).mpr
        nlinarith [mul_le_mul_of_nonneg_right hrle (mul_nonneg hq hu.le)]
      calc
        _ ≤ (2*q*Δ/ε^2)*(C₃*ε/u) := mul_le_mul_of_nonneg_left hfB (by positivity)
        _ = (2*C₃*Δ)*(q/(ε*u)) := by field_simp [hε.ne',hu.ne']
        _ ≤ (2*C₃*Δ)*(2*b) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by ring
    · have hz : (∫ t in I,f t)=0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        unfold f
        exact Set.indicator_of_notMem (fun hh => hv ⟨t,ht,hh⟩) _
      rw [hz,mul_zero]
      positivity
  change IntegrableOn k I at hkI
  change (∫ t in I,k t) ≤ C₂*logScale N*b at hkB
  change IntegrableOn g I ∧ (∫ t in I,g t) ≤ _
  refine ⟨hgI,?_⟩
  have hi : IntegrableOn (fun t => C₁*(Δ*k t+(2*q*Δ/ε^2)*f t)) I :=
    ((hkI.const_mul Δ).add (hfI.const_mul (2*q*Δ/ε^2))).const_mul C₁
  calc
    _ ≤ ∫ t in I,C₁*(Δ*k t+(2*q*Δ/ε^2)*f t) := integral_mono_ae hgI hi hpoint
    _ = C₁*(Δ*(∫ t in I,k t)+(2*q*Δ/ε^2)*(∫ t in I,f t)) := by
      rw [integral_const_mul,integral_add (hkI.const_mul _) (hfI.const_mul _),integral_const_mul,integral_const_mul]
    _ ≤ C₁*(Δ*(C₂*logScale N*b)+4*C₃*Δ*b) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hkB hΔ0) hcoreB) hC₁.le
    _ ≤ _ := by
      change _ ≤ C₁*(C₂+4*C₃)*logScale N*b*Δ
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) (mul_nonneg hC₁.le (mul_nonneg hC₃.le (mul_nonneg hΔ0 hb)))]

end RepulsiveChaos.StepRest
