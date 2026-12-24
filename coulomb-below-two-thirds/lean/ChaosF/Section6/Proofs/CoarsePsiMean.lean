module
public import ChaosF.Section6.Proofs.CoarseCmean
public import ChaosF.Section6.Proofs.GuardWeights
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarsePsi_le_Xi (F : Pred) (N : ℕ) (hprof : F.P.Ok) (hN : 2 ≤ N) (x v : Pos) :
    F.Psi N x v ≤ Pred.Xi N x v := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hY : 0 < scYf N := Real.rpow_pos_of_pos hn _
  have hYv : 0 < scYv N := Real.rpow_pos_of_pos hn _
  have hU : 0 < scUv N := Real.rpow_pos_of_pos hn _
  unfold Pred.Xi
  by_cases hx : ‖x‖ ≤ 4*scYf N
  · rw [if_pos hx]
    have hh := (guard_psi_bounds F N hprof x v).2
    split_ifs <;> linarith
  · rw [if_neg hx,zero_add]
    by_cases hxy : ‖x‖ ≤ 4*scYv N ∧ ‖v‖ ≤ 4*scUv N
    · rw [if_pos hxy]; exact (guard_psi_bounds F N hprof x v).2
    · rw [if_neg hxy]
      unfold Pred.Psi
      rw [hprof.φ.outer _ ((le_div_iff₀ hY).mpr (by linarith [lt_of_not_ge hx]))]
      by_cases hh : ‖x‖ ≤ 4*scYv N
      · have hv : ¬ ‖v‖ ≤ 4*scUv N := fun hv => hxy ⟨hh,hv⟩
        rw [hprof.φ.outer _ ((le_div_iff₀ hU).mpr (by linarith [lt_of_not_ge hv]))]
        simp
      · rw [hprof.φ.outer _ ((le_div_iff₀ hYv).mpr (by linarith [lt_of_not_ge hh]))]
        simp

theorem coarse_static_Xi {F : Pred} {N : ℕ} (s t : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (ht : t ∈ F.hor N) (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    ∫⁻ z', ENNReal.ofReal (Pred.Xi N ((F.E.φ t s z).1-(F.E.φ t s z').1)
        ((F.E.φ F.α s z).2-(F.E.φ F.α s z').2)/(scRf N+‖(F.E.φ t s z).1-(F.E.φ t s z').1‖)^2) ∂μ ≤
      ENNReal.ofReal (64*K*coarseMassK Cf cf*scYf N+
        64*K*Cf*RepulsiveChaos.spatialBallConstant^2*(8*scUv N)^3*scYv N) := by
  obtain ⟨hR,_,hτ,_,hY,hYv,_⟩ := coarse_scale_bounds N h.two
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hUv : 0 < scUv N := Real.rpow_pos_of_pos hn _
  let R := scRf N
  let M := K*coarseMassK Cf cf
  have hM : 0 ≤ M := mul_nonneg hK (coarseMassK_nonneg Cf cf h.env.data.C_pos.le)
  have hs : s ∈ paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hwin (u : ℝ) (hu : u ∈ F.hor N) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,hu.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.ok.order,hu.2]⟩
  let d := fun z' : Phase => ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖
  let S := {z' : Phase | ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖ ≤ 4*scUv N}
  let G := fun z' : Phase => ENNReal.ofReal (((R+d z')^2)⁻¹)
  have hdm : Measurable d := (measurable_const.sub ((coarse_reference_transport h.env.data h.env.flow hs (hwin _ ht)).1.measurable.fst)).norm
  have hG : Measurable G := ENNReal.measurable_ofReal.comp ((measurable_const.add hdm).pow_const 2).inv
  have he : (fun z' => ENNReal.ofReal (Pred.Xi N ((F.E.φ t s z).1-(F.E.φ t s z').1)
        ((F.E.φ F.α s z).2-(F.E.φ F.α s z').2)/(R+d z')^2)) =
      fun z' => ({z' | d z' ≤ 4*scYf N}).indicator G z' +
        (S ∩ {z' | d z' ≤ 4*scYv N}).indicator G z' := by
    funext z'
    unfold Pred.Xi S G d
    rw [add_div,ENNReal.ofReal_add (by split_ifs <;> positivity) (by split_ifs <;> positivity)]
    congr 1
    · split_ifs with h1
      · rw [indicator_of_mem h1]; simp [one_div]
      · rw [indicator_of_notMem h1,zero_div,ENNReal.ofReal_zero]
    · by_cases h2 : ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ 4*scYv N ∧ ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖ ≤ 4*scUv N
      · rw [if_pos h2,indicator_of_mem (show z' ∈ {z' | ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖ ≤ 4*scUv N} ∩ {z' | ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ 4*scYv N} from ⟨h2.2,h2.1⟩)]
        simp [one_div]
      · have hnot : z' ∉ {z' | ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖ ≤ 4*scUv N} ∩ {z' | ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ 4*scYv N} := fun hz => h2 ⟨hz.2,hz.1⟩
        rw [if_neg h2,indicator_of_notMem hnot,zero_div,ENNReal.ofReal_zero]
  change (∫⁻ z', ENNReal.ofReal (Pred.Xi N ((F.E.φ t s z).1-(F.E.φ t s z').1)
        ((F.E.φ F.α s z).2-(F.E.φ F.α s z').2)/(R+d z')^2) ∂μ) ≤ _
  rw [he,lintegral_add_left (hG.indicator (measurableSet_le hdm measurable_const))]
  have hb1 := coarse_shell_two μ d hdm (fun _ => norm_nonneg _) univ MeasurableSet.univ R (4*scYf N) M hR hY hM
    (fun r hl hu => by rw [univ_inter]; exact coarse_one_mass h.env.data h.env.flow hs (hwin _ ht) μ K hK hμ _ r (hR.trans_le hl))
  rw [univ_inter] at hb1
  have hb2 := coarse_static_slow h.env.data h.env.flow hs hτ hwin hsmall z R (4*scYv N) (4*scUv N) hR hYv (by positivity) hscale t ht μ K hK hμ
  refine (add_le_add hb1 hb2).trans_eq ?_
  have hYpos : 0 ≤ scYf N := (Real.rpow_pos_of_pos hn _).le
  have hYvpos : 0 ≤ scYv N := (Real.rpow_pos_of_pos hn _).le
  have hCf := h.env.data.C_pos.le
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold M
  ring
end ChaosF.Proofs
