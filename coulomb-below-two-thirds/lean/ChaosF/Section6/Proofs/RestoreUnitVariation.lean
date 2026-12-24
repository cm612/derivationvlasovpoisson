module
public import ChaosF.Section6.Proofs.RestoreUnitCorrection
public import ChaosF.Section6.Proofs.RestoreCutoffCorrection
public import ChaosF.Section6.Proofs.RestoreSlidingVolume

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory Metric
open scoped ENNReal

/-- Uniform translation weight for the difference of any two
monotone transition profiles at the unit scale. -/
theorem restore_unit_variation :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f₀ : ℝ → ℝ), Continuous f → Continuous f₀ →
      Antitone f → Antitone f₀ → (∀ r, f r ∈ Icc (0:ℝ) 1) →
      (∀ r, f₀ r ∈ Icc (0:ℝ) 1) →
      (∀ r, r < 3/4 ∨ 1 < r → f r = f₀ r) →
      ∀ d ≥ 0, ∃ G : Pos → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
        (∀ x y, ‖x-y‖ ≤ d →
          ‖(f ‖x‖-f₀ ‖x‖) • restoreAnnularField x -
            (f ‖y‖-f₀ ‖y‖) • restoreAnnularField y‖ ≤ G x+G y) ∧
        (∫⁻ x, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal (C*d) := by
  classical
  obtain ⟨K,L,hK,hL,hH,hHL⟩ := restore_annular_field_constants
  let C := 1+(32*Real.pi/3)*(L+4*K)+64*Real.pi*K
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro f f₀ hf hf₀ hm hm₀ hR hR₀ hs d hd
  let V := ball (0:Pos) 2
  have hV : MeasurableSet V := measurableSet_ball
  have hv : volume V = ENNReal.ofReal (32*Real.pi/3) := by
    unfold V
    rw [EuclideanSpace.volume_ball_fin_three]
    norm_num
    rw [show (8:ENNReal) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    congr 1 <;> ring
  have hind (a : ℝ) (x : Pos) :
      ENNReal.ofReal (V.indicator (fun _ => a) x) =
        V.indicator (fun _ => ENNReal.ofReal a) x := by
    by_cases hx : x ∈ V <;> simp [hx]
  have hlocal (x : Pos) (hx : f ‖x‖ ≠ f₀ ‖x‖) : ‖x‖ ∈ Icc (1/2:ℝ) (5/4) := by
    have hlo : 3/4 ≤ ‖x‖ := le_of_not_gt fun a => hx (hs _ (Or.inl a))
    have hhi : ‖x‖ ≤ 1 := le_of_not_gt fun a => hx (hs _ (Or.inr a))
    exact ⟨by linarith,by linarith⟩
  by_cases hd' : d < 1/4
  · let A := V.indicator (fun _ => L*d)
    let g (x : Pos) := V.indicator (fun y => f (‖y‖-d)-f (‖y‖+d)) x
    let g₀ (x : Pos) := V.indicator (fun y => f₀ (‖y‖-d)-f₀ (‖y‖+d)) x
    let G (x : Pos) := A x+K*(g x+g₀ x)
    have hA : Measurable A := measurable_const.indicator hV
    have hg : Measurable g := by unfold g; exact Measurable.indicator (by fun_prop) hV
    have hg₀ : Measurable g₀ := by unfold g₀; exact Measurable.indicator (by fun_prop) hV
    have hApos (x : Pos) : 0 ≤ A x := by unfold A; rw [indicator_apply]; split_ifs <;> positivity
    have hgpos (x : Pos) : 0 ≤ g x := by
      unfold g
      rw [indicator_apply]
      split_ifs
      · exact sub_nonneg.mpr (hm (by linarith))
      · exact le_rfl
    have hg₀pos (x : Pos) : 0 ≤ g₀ x := by
      unfold g₀
      rw [indicator_apply]
      split_ifs
      · exact sub_nonneg.mpr (hm₀ (by linarith))
      · exact le_rfl
    refine ⟨G,hA.add (measurable_const.mul (hg.add hg₀)),
      fun x => add_nonneg (hApos x) (mul_nonneg hK (add_nonneg (hgpos x) (hg₀pos x))),?_,?_⟩
    · intro x y hxy
      have hh := restore_cutoff_correction_pointwise f f₀ hm hm₀ hR hR₀ hs restoreAnnularField K L d
        hK hL hd hd' hH (fun x y hx _ hxy => hHL d x y hd' hx hxy) x y hxy
      refine hh.trans_eq ?_
      have he (z : Pos) : V.indicator (fun w => L*d+K*((f (‖w‖-d)-f (‖w‖+d))+
          (f₀ (‖w‖-d)-f₀ (‖w‖+d)))) z = G z := by
        by_cases hz : z ∈ V <;> simp [G,A,g,g₀,hz]
      exact congrArg₂ (·+·) (he x) (he y)
    · have hAi : (∫⁻ x, ENNReal.ofReal (A x)) = ENNReal.ofReal ((32*Real.pi/3)*L*d) := by
        unfold A
        simp_rw [hind]
        rw [lintegral_indicator hV,lintegral_const,Measure.restrict_apply_univ,hv,
          ←ENNReal.ofReal_mul (show 0 ≤ L*d by positivity)]
        congr 1
        ring
      have hgi := restore_sliding_volume f hf hm (fun r => (hR r).1) (fun r => (hR r).2) d 2 hd (by norm_num)
      have hg₀i := restore_sliding_volume f₀ hf₀ hm₀ (fun r => (hR₀ r).1) (fun r => (hR₀ r).2) d 2 hd (by norm_num)
      simp_rw [G,ENNReal.ofReal_add (hApos _) (mul_nonneg hK (add_nonneg (hgpos _) (hg₀pos _))),
        ENNReal.ofReal_mul hK,ENNReal.ofReal_add (hgpos _) (hg₀pos _)]
      rw [lintegral_add_left hA.ennreal_ofReal,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left hg.ennreal_ofReal,hAi]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hgi hg₀i) (by positivity))).trans ?_
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul hK,
        ←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold C
      nlinarith [mul_nonneg (show 0 ≤ (32*Real.pi/3)*(4*K) by positivity) hd]
  · let G := V.indicator (fun _ => K)
    have hG : Measurable G := measurable_const.indicator hV
    have hG₀ (x : Pos) : 0 ≤ G x := by unfold G; rw [indicator_apply]; split_ifs <;> positivity
    refine ⟨G,hG,hG₀,?_,?_⟩
    · have hh (x : Pos) : ‖(f ‖x‖-f₀ ‖x‖) • restoreAnnularField x‖ ≤ G x := by
        by_cases hx : f ‖x‖ = f₀ ‖x‖
        · simpa [hx] using hG₀ x
        · have hl := hlocal x hx
          have hu : x ∈ V := by unfold V; rw [Metric.mem_ball,dist_zero_right]; linarith [hl.2]
          have ha : |f ‖x‖-f₀ ‖x‖| ≤ 1 :=
            abs_le.mpr ⟨by linarith [(hR ‖x‖).1,(hR₀ ‖x‖).2],
                        by linarith [(hR ‖x‖).2,(hR₀ ‖x‖).1]⟩
          rw [norm_smul,Real.norm_eq_abs,show G x = K from indicator_of_mem hu _]
          exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hH x hl)
      exact fun x y _ => (norm_sub_le _ _).trans (add_le_add (hh x) (hh y))
    · unfold G
      simp_rw [hind]
      rw [lintegral_indicator hV,lintegral_const,Measure.restrict_apply_univ,hv,
        ←ENNReal.ofReal_mul hK]
      apply ENNReal.ofReal_le_ofReal
      unfold C
      have hbig : 1 ≤ 4*d := by linarith [le_of_not_gt hd']
      nlinarith [mul_le_mul_of_nonneg_left hbig (show 0 ≤ K*(32*Real.pi/3) by positivity),
        mul_nonneg (show 0 ≤ (32*Real.pi/3)*L by positivity) hd,mul_nonneg (show 0 ≤ 64*Real.pi*K by positivity) hd]

end ChaosF.S6
