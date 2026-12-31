module
public import RieszChaos.ProofsB.Cut.PathField
public import RieszChaos.ProofsB.S2.S2ODE
@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology
lemma cut_path_rel_deriv
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovCharacteristicFamily α T f Φ) {s h : ℝ} (hh : 0 ≤ h)
    (hs : s ∈ profileTimeInterval T) (hsh : s + h ∈ profileTimeInterval T)
    (zi zk : Phase) :
    (∀ u ∈ Set.Icc (0 : ℝ) h,
      HasDerivWithinAt (fun u : ℝ => s2RelPos Φ s zi zk u)
        (s2RelVel Φ s zi zk u) (Set.Icc 0 h) u) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) h,
      HasDerivWithinAt (fun u : ℝ => s2RelVel Φ s zi zk u)
        (rieszField α f (s + u) (position (Φ (s + u) s zi)) -
          rieszField α f (s + u) (position (Φ (s + u) s zk)))
        (Set.Icc 0 h) u) := by
  have hmem : ∀ u ∈ Set.Icc (0 : ℝ) h, s + u ∈ profileTimeInterval T := by
    intro u hu
    constructor
    · linarith [hs.1, hu.1]
    · linarith [hsh.2, hu.2]
  have hφ : ∀ (z : Phase) (u : ℝ), u ∈ Set.Icc (0 : ℝ) h →
      HasDerivWithinAt (fun r : ℝ => Φ (s + r) s z)
        (vlasovField α f (s + u) (Φ (s + u) s z)) (Set.Icc 0 h) u := by
    intro z u hu
    have hsu := hmem u hu
    have hbase := hframe.deriv (s + u) hsu s hs z
    have hid : HasDerivWithinAt (fun r : ℝ => r) (1 : ℝ) (Set.Icc 0 h) u :=
      hasDerivWithinAt_id u (Set.Icc 0 h)
    have hlin : HasDerivWithinAt (fun r : ℝ => s + r) (1 : ℝ) (Set.Icc 0 h) u :=
      hid.const_add s
    have hmap : Set.MapsTo (fun r : ℝ => s + r) (Set.Icc 0 h) (profileTimeInterval T) :=
      fun r hr => hmem r hr
    have hcomp := hbase.scomp u hlin hmap
    simpa [Function.comp_def] using hcomp
  have hpos : ∀ (z : Phase) (u : ℝ), u ∈ Set.Icc (0 : ℝ) h →
      HasDerivWithinAt (fun r : ℝ => position (Φ (s + r) s z))
        (velocity (Φ (s + u) s z)) (Set.Icc 0 h) u := by
    intro z u hu
    have h := (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivWithinAt u (hφ z u hu)
    simpa [Function.comp_def, position, velocity, vlasovField] using h
  have hvel : ∀ (z : Phase) (u : ℝ), u ∈ Set.Icc (0 : ℝ) h →
      HasDerivWithinAt (fun r : ℝ => velocity (Φ (s + r) s z))
        (rieszField α f (s + u) (position (Φ (s + u) s z))) (Set.Icc 0 h) u := by
    intro z u hu
    have h := (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivWithinAt u (hφ z u hu)
    simpa [Function.comp_def, vlasovField, position, velocity] using h
  constructor
  · intro u hu
    have h1 := (hpos zi u hu).sub (hpos zk u hu)
    convert h1 using 1
    · funext r; simp [s2RelPos, Pi.sub_apply]
    · simp [s2RelVel]
  · intro u hu
    have h1 := (hvel zi u hu).sub (hvel zk u hu)
    convert h1 using 1
    funext r; simp [s2RelVel, Pi.sub_apply]

lemma cut_path_field_lip {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : SgcPath α T f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ profileTimeInterval T, ∀ x y : Pos,
      ‖rieszField α f t x - rieszField α f t y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  refine ⟨L, hL0, fun t ht x y => ?_⟩
  have h := hL t ht (x, (0 : Pos)) (y, (0 : Pos))
  have hdist : phaseDist ((x, (0 : Pos)) : Phase) (y, (0 : Pos)) = ‖x - y‖ := by
    unfold phaseDist phaseNorm phaseNormSq
    simp
  simpa [UniformBoundedLipschitzField, position, hdist] using h
theorem cut_path_independent_lip {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (hf : SgcPath α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 (signH row N),
      ∀ z z' : Phase, velocity z = velocity z' →
      ‖scalePhase (signBPrime row N) (signH row N)
        (independentPath flow.Φ s u z - independentPath flow.Φ s u z')‖ ≤
        2 * (‖position z - position z'‖ / signBPrime row N) := by
  obtain ⟨K,hK,hL⟩ := cut_path_lipschitz hf
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hh : (0 : ℝ) < row.h := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signH row N) atTop (𝓝 0) := by
    simpa only [signH, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hh).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' : Tendsto (fun N : ℕ => Real.exp (K * signH row N)) atTop (𝓝 1) := by
    simpa using (hlim.const_mul K).rexp
  filter_upwards [hlim'.eventually (Iic_mem_nhds (by norm_num : (1:ℝ) < 2)),
    eventually_ge_atTop (1:ℕ)] with N he hn
  intro s hs u hu z z' hv
  let a := independentPath flow.Φ s u z - independentPath flow.Φ s u z'
  have hb : 0 < signBPrime row N := lengthScale_pos _ hn
  have hH : 0 < signH row N := lengthScale_pos _ hn
  have hH1 := signH_le_one'' row hrow hn
  have ha : ‖a‖ ≤ 2 * ‖position z - position z'‖ := by
    have h := S5TwoPreimage.norm_independentPath_sub_le_exp flow.characteristic hs hf.hT.le
      hH.le hH1 hK₀ hL z z' u hu
    have he' := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hK₀)).trans
      (show Real.exp (K * signH row N) ≤ 2 from he)
    rw [show ‖z - z'‖ = ‖position z - position z'‖ by
      change max ‖position z - position z'‖ ‖velocity z - velocity z'‖ = _
      rw [hv,sub_self,norm_zero,max_eq_left (norm_nonneg _)]] at h
    exact h.trans (mul_le_mul_of_nonneg_right he' (norm_nonneg _))
  have hp : ‖position a‖ ≤ ‖a‖ := le_max_left _ _
  have hv' : ‖velocity a‖ ≤ ‖a‖ := le_max_right _ _
  rw [norm_scalePhase_eq hb hH, ← mul_div_assoc]
  apply max_le
  · exact div_le_div_of_nonneg_right (hp.trans ha) hb.le
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hH1).trans (hv'.trans ha)) hb.le

end RieszChaos.ProofsB
