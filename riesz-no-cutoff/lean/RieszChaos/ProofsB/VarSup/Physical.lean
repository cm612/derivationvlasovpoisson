module

public import RieszChaos.ProofsB.VarSup.Square
public import RieszChaos.ProofsB.VarSup.Envelope
public import RieszChaos.ProofsB.VarSup.VelocitySeparation
public import RieszChaos.ProofsB.VarSup.PhysicalBound

/-! # Two-edge estimates in the initial Vlasov frame -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Function Set
open scoped ENNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Clamp time outside the profile interval for global measurability. -/
noncomputable def varSupX (T : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (x : Phase) :=
  (Φ (max 0 (min s (T+1))) 0 x).1

noncomputable def varSupFrameKernel (α T : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (x y : Phase) : ℝ≥0∞ :=
  varSupSing α (varSupX T Φ s x) (varSupX T Φ s y)

theorem varSupFrameKernel_eq {s : ℝ} (hs : s ∈ profileTimeInterval T) (x y : Phase) :
    varSupFrameKernel α T Φ s x y = varSupSing α (Φ s 0 x).1 (Φ s 0 y).1 := by
  simp only [varSupFrameKernel, varSupX, min_eq_left hs.2, max_eq_right hs.1]

theorem varSupFrameKernel_meas (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ) :
    Measurable (fun p : ℝ × Phase × Phase => varSupFrameKernel α T Φ p.1 p.2.1 p.2.2) := by
  let F : ℝ × Phase → ℝ × Phase := fun p => (max 0 (min p.1 (T+1)), p.2)
  have hc : Continuous F := by unfold F; fun_prop
  have hi (p) : F p ∈ (profileTimeInterval T) ×ˢ (univ : Set Phase) :=
    ⟨⟨le_max_left _ _, max_le (by linarith [hf.hT]) (min_le_right _ _)⟩, mem_univ _⟩
  have hm : Continuous (uncurry (varSupX T Φ)) :=
    (hΦ.characteristics.contDiffOn.continuousOn.comp_continuous hc hi).fst
  have hx : Continuous (fun p : ℝ × Phase × Phase => varSupX T Φ p.1 p.2.1) :=
    hm.comp (continuous_fst.prodMk continuous_snd.fst)
  have hy : Continuous (fun p : ℝ × Phase × Phase => varSupX T Φ p.1 p.2.2) :=
    hm.comp (continuous_fst.prodMk continuous_snd.snd)
  unfold varSupFrameKernel varSupSing
  exact measurable_const.add (((hx.sub hy).norm.measurable).pow_const (-α)).ennreal_ofReal

private theorem frame_lintegral (hΦ : IsVlasovFrame α T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (G : Phase → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ z, G (Φ s 0 z) ∂vlasovMeasure f 0) = ∫⁻ z, G z ∂vlasovMeasure f s := by
  have hp := hΦ.pushes_measure s hs
  rw [← lintegral_map hG hp.measurable, hp.map_eq]

set_option maxHeartbeats 480000 in
theorem varSup_frame_rows (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    (hα : 2 < α ∧ α < 3) :
    ∃ δ ∈ Ioc 0 T, ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ r ∈ Icc 0 δ,
      VarSupRows (vlasovMeasure f 0) (varSupFrameKernel α T Φ) α r R := by
  obtain ⟨δ,hδ,hT,h1,hsep⟩ := varSup_velocity_separation hf hΦ
  obtain ⟨D,g,hD,hg,hg1,hgm,hen⟩ := varSup_envelope hf
  obtain ⟨R,hR,hpos,hb⟩ := varSup_physical_bound α hα hD g hg hg1 hgm
  refine ⟨δ,⟨hδ,hT⟩,R,hR,?_⟩
  intro r hr
  have hδ' {s} (hs : s ∈ Icc 0 r) : s ∈ Icc 0 δ := ⟨hs.1, hs.2.trans hr.2⟩
  have hi {s} (hs : s ∈ Icc 0 r) : s ∈ profileTimeInterval T :=
    ⟨hs.1, by linarith [hs.2,hr.2]⟩
  have symm (s : ℝ) (x y : Phase) :
      varSupFrameKernel α T Φ s x y = varSupFrameKernel α T Φ s y x := by
    unfold varSupFrameKernel varSupSing
    rw [norm_sub_rev]
  have hm (x : Pos) : Measurable (varSupSing α x) := by
    unfold varSupSing
    exact measurable_const.add ((continuous_const.sub continuous_id).norm.measurable.pow_const (-α)).ennreal_ofReal
  refine ⟨varSupFrameKernel_meas hf hΦ,symm,?_,?_⟩
  · intro s hs x
    simp_rw [varSupFrameKernel_eq (hi hs)]
    exact (frame_lintegral hΦ (hi hs) (fun z => varSupSing α (Φ s 0 x).1 z.1)
      ((hm (Φ s 0 x).1).comp measurable_fst)).le.trans ((hb f s (hen s (hi hs))).1 _)
  · intro s hs t ht x w
    by_cases he : s = t
    · rw [varSupWeight, he, sub_self, abs_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_neg (by linarith [hα.1]), ENNReal.mul_top hpos.ne']
      exact le_top
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := hi (left_mem_Icc.mpr hr.1)
    have hY : Measurable (fun z => (Φ t s z).1) := by
      have hts : Φ t s = (Φ t 0) ∘ (Φ 0 s) :=
        funext fun z => (hΦ.characteristics.composition t (hi ht) 0 h0 s (hi hs) z).symm
      rw [hts]
      exact ((hΦ.pushes_measure t (hi ht)).measurable.comp
        (hΦ.pushes_measure_backward s (hi hs)).measurable).fst
    have hd : |s-t| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hr.2])
    have hu := (hb f s (hen s (hi hs))).2 |s-t| (abs_pos.mpr (sub_ne_zero.mpr he)) hd
      _ hY (fun y => (hsep s (hδ' hs) t (hδ' ht) y).2) (Φ s 0 x).1 (Φ t 0 w).1
    refine le_trans ?_ hu
    have hiG : Measurable (fun z : Phase =>
        varSupSing α (Φ s 0 x).1 z.1 * varSupSing α (Φ t 0 w).1 (Φ t s z).1) :=
      ((hm (Φ s 0 x).1).comp measurable_fst).mul ((hm (Φ t 0 w).1).comp hY)
    rw [← frame_lintegral hΦ (hi hs) _ hiG]
    exact lintegral_mono fun z => by
      rw [symm t z w, varSupFrameKernel_eq (hi hs), varSupFrameKernel_eq (hi ht),
        hΦ.characteristics.composition t (hi ht) s (hi hs) 0 h0 z]

end RieszChaos.ProofsB
