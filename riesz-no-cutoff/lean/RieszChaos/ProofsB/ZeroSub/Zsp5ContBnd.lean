module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp9Ibp
public import RieszChaos.Proofs.Centring

/-! # Continuity and measurability of the quadratic composition `zspQuad` (L5, part 2)

Self-contained helper file for `zsp_5_quad`: integrability of the two kernel compositions,
continuity in the terminal time `t` (dominated convergence), and joint measurability. -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

set_option maxHeartbeats 800000 in
/-- The cutoff takes values in `[0, 1]` on `[0, ∞)`. -/
theorem zsp5c_chi_bounds (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ χ r ∧ χ r ≤ 1 := by
  have h0 : χ 0 = 1 := hχ.one_of_mem_Icc le_rfl zero_le_one
  have hup : χ r ≤ χ 0 := hχ.antitoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr
  refine ⟨?_, by linarith⟩
  by_cases h2 : 2 ≤ r
  · simp [hχ.zero_of_mem_Ici h2]
  · have hle : r ≤ 2 := (not_le.1 h2).le
    have h := hχ.antitoneOn (Set.mem_Ici.2 hr) (Set.mem_Ici.2 (by norm_num)) hle
    rw [hχ.zero_of_mem_Ici (le_refl (2:ℝ))] at h
    exact h

set_option maxHeartbeats 800000 in
/-- The Riesz kernel is odd, so its norm is symmetric. -/
theorem zsp5c_K_neg (α : ℝ) (u : Pos) : ‖rieszKernel α (-u)‖ = ‖rieszKernel α u‖ := by
  by_cases h : u = 0
  · subst h; simp
  · have : rieszKernel α (-u) = -rieszKernel α u := by
      unfold rieszKernel; simp [h, norm_neg, smul_neg]
    rw [this, norm_neg]

set_option maxHeartbeats 800000 in
theorem zsp5c_K_sub_comm (α : ℝ) (u v : Pos) :
    ‖rieszKernel α (u - v)‖ = ‖rieszKernel α (v - u)‖ := by
  rw [← neg_sub v u, zsp5c_K_neg]

set_option maxHeartbeats 800000 in
/-- The regularised kernel minus the Riesz kernel is `-χ(|u|/R) K(u)`, bounded by `|K(u)|`. -/
theorem zsp5c_regK_sub_norm {α : ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) (u : Pos) :
    ‖regularisedKernel α χ R u - rieszKernel α u‖ ≤ ‖rieszKernel α u‖ := by
  have key : regularisedKernel α χ R u - rieszKernel α u =
      (-χ (‖u‖ / R)) • rieszKernel α u := by
    unfold regularisedKernel
    rw [if_pos hR, sub_smul, one_smul, neg_smul]
    abel
  rw [key, norm_smul, Real.norm_eq_abs, abs_neg]
  obtain ⟨h0, h1⟩ := zsp5c_chi_bounds hχ (r := ‖u‖ / R) (div_nonneg (norm_nonneg u) hR.le)
  have habs : |χ (‖u‖ / R)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  exact mul_le_of_le_one_left (norm_nonneg _) habs

set_option maxHeartbeats 800000 in
/-- Mass one of the spatial density under an integrable density. -/
theorem zsp5c_spatial_mass {G : ℝ → Phase → ℝ} {t : ℝ} (hI : Integrable (G t) (volume : Measure Phase)) :
    Integrable (fun y : Pos => spatialDensity G t y) (volume : Measure Pos) ∧
      ∫ y : Pos, spatialDensity G t y = ∫ z : Phase, G t z := by
  have hint : Integrable (G t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hI
  refine ⟨hint.integral_prod_left, ?_⟩
  unfold spatialDensity
  rw [Measure.volume_eq_prod, integral_prod _ hint]

set_option maxHeartbeats 800000 in
/-- The regularised Riesz field is bounded by `R^{-α}` for a probability density. -/
theorem zsp5c_regE_bound {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {G : ℝ → Phase → ℝ} {t : ℝ}
    (hnn : ∀ z, 0 ≤ G t z) (hI : Integrable (G t) (volume : Measure Phase))
    (hm : ∫ z : Phase, G t z = 1) (x : Pos) :
    ‖regularisedRieszField α χ R G t x‖ ≤ R ^ (-α) := by
  obtain ⟨hρI, hρm⟩ := zsp5c_spatial_mass hI
  have hρnn : ∀ y : Pos, 0 ≤ spatialDensity G t y := fun y =>
    integral_nonneg fun v => hnn _
  unfold regularisedRieszField
  have hb : ∫ y : Pos, R ^ (-α) * spatialDensity G t y = R ^ (-α) := by
    rw [integral_const_mul, hρm, hm, mul_one]
  calc ‖∫ y : Pos, spatialDensity G t y • regularisedKernel α χ R (x - y)‖
      ≤ ∫ y : Pos, R ^ (-α) * spatialDensity G t y := by
        refine norm_integral_le_of_norm_le (hρI.const_mul _) (ae_of_all _ fun y => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hρnn y), mul_comm]
        exact mul_le_mul_of_nonneg_right (pr_regKernel_bound hα hχ hR _) (hρnn y)
    _ = R ^ (-α) := hb

set_option maxHeartbeats 800000 in
/-- Uniform bound on the backward kernel `zspPhys` with the weight `F^{-1/8}` at both points. -/
theorem zsp5c_phys_bound {D : LinearisedData α T f} {P : ZsbArray D F χ}
    (hb : ZspBasic D F) (hP : ZsbRegular P) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ profileTimeInterval T,
      ∀ t ∈ profileTimeInterval T, ∀ x y : Phase,
      |zspPhys D P R hR N hN s t x y| ≤
        C * F N s x ^ (-(2 * (1/16:ℝ))) * F N s y ^ (-(2 * (1/16:ℝ))) := by
  obtain ⟨C, hC, hbd⟩ := hP.2.1 R hR (1/16) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun N hN s hs t ht x y => ?_⟩
  have h := ((hbd N hN s hs t ht).2.2 (D.Φ 0 s x) (D.Φ 0 s y)).2.2
  rw [hb.density N hN s hs x, hb.density N hN s hs y]
  show |(P R hR N hN).P s t (D.Φ 0 s x) (D.Φ 0 s y)| ≤ _
  have key : ∀ a b c d : ℝ, 0 ≤ b → 0 ≤ c → 0 ≤ d → a ≤ a + b + c + d := fun a b c d hb hc hd => by
    linarith
  exact le_trans (key _ _ _ _ (by positivity) (by positivity) (by positivity)) h

set_option maxHeartbeats 800000 in
/-- The power identity `x^{-1/8} x^{-1/16} = x^{-3/16}` for `x ≥ 0`. -/
theorem zsp5c_rpow_mul {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(2 * (1/16:ℝ))) * x ^ (-(1/16:ℝ)) = x ^ (-(3/16:ℝ)) := by
  rw [← Real.rpow_add' hx (by norm_num)]
  norm_num

set_option maxHeartbeats 800000 in
/-- The velocity score times the force difference: uniform bound on `Q`. -/
theorem zsp5c_Q_bound {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (H : ZsbFamily α T f F (rieszField α f)) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : Phase,
      ‖regularisedLinearisedKernel α χ R (F N) s a b - linearisedKernel α (F N) s a b‖ ≤
        C * (F N s a ^ (-(1/16:ℝ)) * (‖rieszKernel α (a.1 - b.1)‖ + 1)) := by
  obtain ⟨Cs, hCs, hsc⟩ := H.score (1/16) (by norm_num) (by norm_num)
  obtain ⟨Ce, hCe, hfe⟩ := H.field
  have hsN := (hsc N hN s hs).1
  have hI := (H.prob N s hs).2.1
  have hm := (H.prob N s hs).2.2
  have hnn := (H.prob N s hs).1
  have hRa : 0 ≤ R ^ (-α) := Real.rpow_nonneg hR.le _
  refine ⟨Cs * (R ^ (-α) + Ce + 1), by positivity, fun a b => ?_⟩
  have hdec : regularisedLinearisedKernel α χ R (F N) s a b - linearisedKernel α (F N) s a b =
      ⟪velocityScore (F N) s a, regularisedForceKernel α χ R (F N) s a b -
        linearisedForceKernel α (F N) s a b⟫_ℝ := by
    unfold regularisedLinearisedKernel linearisedKernel
    rw [inner_sub_right]
  rw [hdec]
  have hD : ‖regularisedForceKernel α χ R (F N) s a b - linearisedForceKernel α (F N) s a b‖ ≤
      ‖rieszKernel α (a.1 - b.1)‖ + (R ^ (-α) + Ce) := by
    have e : regularisedForceKernel α χ R (F N) s a b - linearisedForceKernel α (F N) s a b =
        (regularisedKernel α χ R (a.1 - b.1) - rieszKernel α (a.1 - b.1)) -
          (regularisedRieszField α χ R (F N) s a.1 - rieszField α (F N) s a.1) := by
      unfold regularisedForceKernel linearisedForceKernel position
      abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add (zsp5c_regK_sub_norm hχ hR _) ?_)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact zsp5c_regE_bound hα hχ hR hnn hI hm a.1
    · exact (hfe N hN s hs a.1).1
  have hpc : 0 ≤ Cs * F N s a ^ (-(1/16:ℝ)) :=
    mul_nonneg hCs (Real.rpow_nonneg (hnn a) _)
  calc ‖⟪velocityScore (F N) s a, regularisedForceKernel α χ R (F N) s a b -
        linearisedForceKernel α (F N) s a b⟫_ℝ‖
      ≤ ‖velocityScore (F N) s a‖ * ‖regularisedForceKernel α χ R (F N) s a b -
        linearisedForceKernel α (F N) s a b‖ := norm_inner_le_norm _ _
    _ ≤ (Cs * F N s a ^ (-(1/16:ℝ))) * (‖rieszKernel α (a.1 - b.1)‖ + (R ^ (-α) + Ce)) :=
        mul_le_mul (hsN a) hD (norm_nonneg _) hpc
    _ ≤ (Cs * F N s a ^ (-(1/16:ℝ))) * ((R ^ (-α) + Ce + 1) * (‖rieszKernel α (a.1 - b.1)‖ + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hpc
        nlinarith [norm_nonneg (rieszKernel α (a.1 - b.1)), hRa, hCe]
    _ = Cs * (R ^ (-α) + Ce + 1) * (F N s a ^ (-(1/16:ℝ)) * (‖rieszKernel α (a.1 - b.1)‖ + 1)) := by
        ring

end RieszChaos.ProofsB

end
