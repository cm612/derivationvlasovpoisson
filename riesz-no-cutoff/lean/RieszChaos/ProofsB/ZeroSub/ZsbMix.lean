module

public import RieszChaos.ProofsB.ZeroSub.ZsbField
public import RieszChaos.ProofsB.Zero.ZovZeroB

/-! # Spatial regularity of the transported envelope and the field defect -/
@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {g0 : Phase → ℝ}

theorem zsb_G_decay {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      (1 + ‖z‖) ^ k * zlgG hα h g0 t z ≤ C := by
  obtain ⟨Ck, hCk⟩ := hE.decay 0 k
  have hgk : ∀ w : Phase, g0 w * (1 + ‖w‖) ^ k ≤ Ck := fun w => by
    have := hCk w
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hE.pos w).le, mul_comm] at this
    exact this
  have hCknn : 0 ≤ Ck := le_trans (by have := hE.pos 0; positivity) (hgk 0)
  obtain ⟨Cd, hCd0, hCd⟩ := zlg_disp hα h (zlgPhi_spec hα h).2
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  refine ⟨(1 + Cd) ^ k * Ck, by positivity, fun t ht z => ?_⟩
  have hcomp : zlgPhi hα h t 0 (zlgPhi hα h 0 t z) = z := by
    have := (zlgPhi_spec hα h).1.composition t ht 0 h0 t ht z
    rw [(zlgPhi_spec hα h).1.identity t ht z] at this
    exact this
  have hz1 : 1 + ‖z‖ ≤ (1 + Cd) * (1 + ‖zlgPhi hα h 0 t z‖) := by
    have := hCd t ht (zlgPhi hα h 0 t z)
    rw [hcomp] at this
    nlinarith [norm_nonneg (zlgPhi hα h 0 t z)]
  have hpow : (1 + ‖z‖) ^ k ≤ (1 + Cd) ^ k * (1 + ‖zlgPhi hα h 0 t z‖) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hz1 k
  show (1 + ‖z‖) ^ k * g0 (zlgPhi hα h 0 t z) ≤ (1 + Cd) ^ k * Ck
  calc (1 + ‖z‖) ^ k * g0 (zlgPhi hα h 0 t z)
      ≤ ((1 + Cd) ^ k * (1 + ‖zlgPhi hα h 0 t z‖) ^ k) * g0 (zlgPhi hα h 0 t z) :=
        mul_le_mul_of_nonneg_right hpow (hE.pos _).le
    _ = (1 + Cd) ^ k * (g0 (zlgPhi hα h 0 t z) * (1 + ‖zlgPhi hα h 0 t z‖) ^ k) := by ring
    _ ≤ (1 + Cd) ^ k * Ck := mul_le_mul_of_nonneg_left (hgk _) (by positivity)

theorem zsb_G_schwartz (hα : IsRieszExponent α) (h : FlatProfile α T f)
    (hE : ZlgEnvelope f g0) : UniformSchwartz T (zlgG hα h g0) := by
  refine ⟨fun _ ht => zlgG_contDiff hα h hE ht, fun n k => ?_⟩
  obtain ⟨B,hB0,hB⟩ := zlgG_iter hα h hE n
  obtain ⟨C,hC0,hC⟩ := zsb_G_decay hα h hE k
  refine ⟨2^k * B * C, by positivity, fun t ht z => ?_⟩
  have hz : japaneseBracket z ≤ 2 * (1 + ‖z‖) := by
    have h1 : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have h2 : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    unfold japaneseBracket phaseNormSq
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg z, sq_le_sq' (by linarith [norm_nonneg z.1, norm_nonneg z]) h1,
      sq_le_sq' (by linarith [norm_nonneg z.2, norm_nonneg z]) h2]
  have hp := pow_le_pow_left₀ (zero_le_one.trans (one_le_japaneseBracket z)) hz k
  rw [mul_pow] at hp
  apply (mul_le_mul hp (hB t ht z) (norm_nonneg _) (by positivity)).trans
  rw [show 2^k * (1 + ‖z‖)^k * (B * zlgG hα h g0 t z) =
      2^k * B * ((1 + ‖z‖)^k * zlgG hα h g0 t z) by ring]
  exact mul_le_mul_of_nonneg_left (hC t ht z) (by positivity)

theorem zsb_field_mix (hα : IsRieszExponent α) (h : FlatProfile α T f)
    (hE : ZlgEnvelope f g0) (η : ℝ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    rieszField α (zlgF hα h g0 η) t - rieszField α f t =
      η • (rieszField α (zlgG hα h g0) t - rieszField α f t) := by
  obtain ⟨Cf,hCf0,hCf⟩ := zlg_f_decay h
  obtain ⟨Cg,hCg0,hCg⟩ := zlg_G_decay hα h hE
  have hf := (h.schwartz.contDiff t ht).continuous
  have hg := (zlgG_contDiff hα h hE ht).continuous
  have hpf := h.nonnegative t ht
  have hpg := fun z => (zlgG_pos hα h hE t z).le
  have hi := zlg_int_bound hf hpf (hCf t ht) hCf0
  have hj := zlg_int_bound hg hpg (hCg t ht) hCg0
  funext x
  have ifield : Integrable (fun y => spatialDensity f t y • rieszKernel α (x - y)) := by
    apply zlg_kint hα (zlg_rho_meas hf) (c := Cf * ∫ v, zlgW v) _ x
    intro y
    rw [Real.norm_of_nonneg (integral_nonneg fun v => hpf (y,v))]
    exact (hi y).2
  have jfield : Integrable (fun y => spatialDensity (zlgG hα h g0) t y • rieszKernel α (x - y)) := by
    apply zlg_kint hα (zlg_rho_meas hg) (c := Cg * ∫ v, zlgW v) _ x
    intro y
    rw [Real.norm_of_nonneg (integral_nonneg fun v => hpg (y,v))]
    exact (hj y).2
  have mix : rieszField α (zlgF hα h g0 η) t x =
      (1-η) • rieszField α f t x + η • rieszField α (zlgG hα h g0) t x := by
    unfold rieszField
    erw [← integral_smul, ← integral_smul, ← integral_add (ifield.smul (1-η)) (jfield.smul η)]
    congr 1
    funext y
    unfold spatialDensity zlgF
    rw [integral_add ((hi y).1.const_mul _) ((hj y).1.const_mul _),
      integral_const_mul, integral_const_mul, add_smul, mul_smul, mul_smul]
    rfl
  rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, mix, sub_smul, one_smul, smul_sub]
  abel

theorem zsb_field_C1 (hα : IsRieszExponent α) (h : FlatProfile α T f)
    (hE : ZlgEnvelope f g0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
      let δ := rieszField α (zlgF hα h g0 (zovEta N)) t - rieszField α f t
      ContDiff ℝ 1 δ ∧ ∀ x : Pos, ‖fderiv ℝ δ x‖ ≤ C * (N : ℝ)^(-2 : ℝ) := by
  have hg := zsb_G_schwartz hα h hE
  obtain ⟨Cf, hf0, hf⟩ := zsb_exists_rieszFieldIter_bound hα h.schwartz 1
  obtain ⟨Cg, hg0, hG⟩ := zsb_exists_rieszFieldIter_bound hα hg 1
  refine ⟨Cg + Cf, add_nonneg hg0 hf0, fun N _ t ht => ?_⟩
  have df : ContDiff ℝ 1 (rieszField α f t) := by
    simpa using zsb_contDiff_rieszField hα h.schwartz ht 1
  have dg : ContDiff ℝ 1 (rieszField α (zlgG hα h g0) t) := by
    simpa using zsb_contDiff_rieszField hα hg ht 1
  dsimp only
  rw [zsb_field_mix hα h hE _ ht]
  refine ⟨(dg.sub df).const_smul (zovEta N), fun x => ?_⟩
  have hdf := hf t ht x
  have hdg := hG t ht x
  rw [norm_iteratedFDeriv_one] at hdf hdg
  erw [fderiv_const_smul (((dg.sub df).differentiable (by norm_num)) x) (zovEta N),
    fderiv_sub (dg.differentiable (by norm_num) x) (df.differentiable (by norm_num) x),
    norm_smul, Real.norm_of_nonneg (zovEta_nonneg _), mul_comm (Cg + Cf)]
  exact mul_le_mul (zovEta_le_pow _) ((norm_sub_le _ _).trans (add_le_add hdg hdf))
    (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

#print axioms zsb_G_decay
#print axioms zsb_G_schwartz
#print axioms zsb_field_mix
#print axioms zsb_field_C1

end RieszChaos.ProofsB
