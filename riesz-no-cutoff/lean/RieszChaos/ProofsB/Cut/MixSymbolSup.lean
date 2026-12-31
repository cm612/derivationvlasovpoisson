module

public import RieszChaos.ProofsB.Cut.MixSymbolShell
public import RieszChaos.ProofsB.ShlM1Sup

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

/-- The pointwise bound of the shell kernel which uses the Lipschitz constant of the symbol. -/
theorem cut_mix_q_pointwise (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {η : ℝ}
    (hs : cut_mix_symbol_jets D η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N ≥ 2, ∀ r : ℝ, 0 < r → ∀ t ∈ profileTimeInterval D.T, ∀ z z' : Phase,
      ‖cut_mix_q D r N t z z'‖ ≤
        (K*(N:ℝ)^η) * ((‖position z - position z'‖ + ‖velocity z - velocity z'‖) *
            (if ‖position z - position z'‖ ≤ 2 * r then 2 ^ D.α * r ^ (-D.α) else 0)) +
          (K*(N:ℝ)^η) * r ^ (3 - D.α) := by
  obtain ⟨Cf, hCf, hf⟩ := cut_mix_shell_field_jets D hm
  obtain ⟨Cg, hCg, hg⟩ := cut_mix_G_jets D hm hs
  obtain ⟨Cc, hCc, hc⟩ := cut_mix_c_bound D hm hs
  have hs' := hs
  unfold cut_mix_symbol_jets at hs'
  obtain ⟨S, hS, hsym⟩ := hs'
  have hα : 0 < D.α := zero_lt_one.trans D.hα.one_lt
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hK0 : 0 ≤ S + 2 * S * Cf + 2 * Cg + 2 * Cc := by positivity
  refine ⟨S + 2 * S * Cf + 2 * Cg + 2 * Cc, hK0, ?_⟩
  intro N hN r hr t ht z z'
  have hN1 : 1 ≤ N := by omega
  have hNη : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg N) η
  have hψ := hsym N hN t ht
  have hV0 : 0 ≤ r ^ (3 - D.α) := Real.rpow_nonneg hr.le _
  have hSη : 0 ≤ S * (N : ℝ) ^ η := mul_nonneg hS hNη
  have hLip : ∀ w w' : Phase, ‖D.a N t w - D.a N t w'‖ ≤ S * (N : ℝ) ^ η * ‖w - w'‖ :=
    fun w w' => (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hψ.1.differentiable (by simp)).differentiableAt)
      (fun x _ => by simpa only [norm_iteratedFDeriv_one] using hψ.2 1 (by norm_num) x)
      (mem_univ w') (mem_univ w)
  have hzz : ∀ w w' : Phase, ‖w - w'‖ ≤ ‖w.1 - w'.1‖ + ‖w.2 - w'.2‖ := by
    intro w w'
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Prod.fst_sub]; linarith [norm_nonneg (w.2 - w'.2)]
    · rw [Prod.snd_sub]; linarith [norm_nonneg (w.1 - w'.1)]
  have hb : ∀ w : Phase, ‖D.a N t w‖ ≤ S * (N : ℝ) ^ η := fun w => by
    simpa using hψ.2 0 (Nat.zero_le _) w
  have hE : ∀ x : Pos, ‖shellRieszField D.α D.χ r (D.F N) t x‖ ≤ Cf * r ^ (3 - D.α) := fun x => by
    simpa using (hf N hN1 r hr t ht).2 0 (Nat.zero_le _) x
  have hG0 : ∀ x : Pos, ‖cut_mix_G D r N t x‖ ≤ Cg * (N : ℝ) ^ η * r ^ (3 - D.α) := fun x => by
    simpa using (hg N hN r hr t ht).2 0 (by norm_num) x
  have hc0 : |cut_mix_c D r N t| ≤ Cc * (N : ℝ) ^ η * r ^ (3 - D.α) := hc N hN r hr t ht
  have hodd : shellRieszKernel D.α D.χ r (position z' - position z) =
      -shellRieszKernel D.α D.χ r (position z - position z') := by
    rw [show position z' - position z = -(position z - position z') from (neg_sub _ _).symm,
      shl_shellRieszKernel_neg]
  have hq : cut_mix_q D r N t z z' =
      ⟪D.a N t z - D.a N t z', shellRieszKernel D.α D.χ r (position z - position z')⟫_ℝ
        - ⟪D.a N t z, shellRieszField D.α D.χ r (D.F N) t (position z)⟫_ℝ
        - ⟪D.a N t z', shellRieszField D.α D.χ r (D.F N) t (position z')⟫_ℝ
        - (cut_mix_G D r N t (position z) + cut_mix_G D r N t (position z'))
        + 2 * cut_mix_c D r N t := by
    unfold cut_mix_q cut_mix_lin
    rw [hodd]
    simp only [inner_sub_left, inner_sub_right, inner_neg_right]
    ring
  have hK : ‖shellRieszKernel D.α D.χ r (position z - position z')‖ ≤
      if ‖position z - position z'‖ ≤ 2 * r then 2 ^ D.α * r ^ (-D.α) else 0 :=
    shl_shell_kernel_le hα D.hχ hr _
  have hifK0 : 0 ≤ (if ‖position z - position z'‖ ≤ 2 * r then 2 ^ D.α * r ^ (-D.α) else 0) := by
    split_ifs <;> positivity
  have hP0 : 0 ≤ ‖position z - position z'‖ + ‖velocity z - velocity z'‖ := by positivity
  have h1 : ‖⟪D.a N t z - D.a N t z', shellRieszKernel D.α D.χ r (position z - position z')⟫_ℝ‖ ≤
      S * (N : ℝ) ^ η * (‖position z - position z'‖ + ‖velocity z - velocity z'‖) *
        (if ‖position z - position z'‖ ≤ 2 * r then 2 ^ D.α * r ^ (-D.α) else 0) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul
      ((hLip z z').trans (mul_le_mul_of_nonneg_left (hzz z z') hSη)) hK (norm_nonneg _)
      (mul_nonneg hSη hP0))
  have h2' : ‖⟪D.a N t z, shellRieszField D.α D.χ r (D.F N) t (position z)⟫_ℝ‖ ≤
      S * (N : ℝ) ^ η * (Cf * r ^ (3 - D.α)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (hb z) (hE _) (norm_nonneg _) hSη)
  have h3 : ‖⟪D.a N t z', shellRieszField D.α D.χ r (D.F N) t (position z')⟫_ℝ‖ ≤
      S * (N : ℝ) ^ η * (Cf * r ^ (3 - D.α)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (hb z') (hE _) (norm_nonneg _) hSη)
  have h6 : ‖2 * cut_mix_c D r N t‖ ≤ 2 * (Cc * (N : ℝ) ^ η * r ^ (3 - D.α)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    linarith
  have n1 := norm_sub_le
    (⟪D.a N t z - D.a N t z', shellRieszKernel D.α D.χ r (position z - position z')⟫_ℝ
        - ⟪D.a N t z, shellRieszField D.α D.χ r (D.F N) t (position z)⟫_ℝ
        - ⟪D.a N t z', shellRieszField D.α D.χ r (D.F N) t (position z')⟫_ℝ)
      (cut_mix_G D r N t (position z) + cut_mix_G D r N t (position z'))
  have n2 := norm_sub_le
    (⟪D.a N t z - D.a N t z', shellRieszKernel D.α D.χ r (position z - position z')⟫_ℝ
        - ⟪D.a N t z, shellRieszField D.α D.χ r (D.F N) t (position z)⟫_ℝ)
      (⟪D.a N t z', shellRieszField D.α D.χ r (D.F N) t (position z')⟫_ℝ)
  have n3 := norm_sub_le
    (⟪D.a N t z - D.a N t z', shellRieszKernel D.α D.χ r (position z - position z')⟫_ℝ)
      (⟪D.a N t z, shellRieszField D.α D.χ r (D.F N) t (position z)⟫_ℝ)
  have n4 := norm_add_le (cut_mix_G D r N t (position z)) (cut_mix_G D r N t (position z'))
  have n5 := norm_add_le
    (⟪D.a N t z - D.a N t z', shellRieszKernel D.α D.χ r (position z - position z')⟫_ℝ
        - ⟪D.a N t z, shellRieszField D.α D.χ r (D.F N) t (position z)⟫_ℝ
        - ⟪D.a N t z', shellRieszField D.α D.χ r (D.F N) t (position z')⟫_ℝ
        - (cut_mix_G D r N t (position z) + cut_mix_G D r N t (position z')))
      (2 * cut_mix_c D r N t)
  have n6 := norm_sub_le (cut_mix_G D r N t (position z)) (cut_mix_G D r N t (position z'))
  have hG1 := hG0 (position z)
  have hG2 := hG0 (position z')
  rw [hq]
  have hSK : S * (N : ℝ) ^ η * ((‖position z - position z'‖ + ‖velocity z - velocity z'‖) *
      (if ‖position z - position z'‖ ≤ 2 * r then 2 ^ D.α * r ^ (-D.α) else 0)) ≤
      (S + 2 * S * Cf + 2 * Cg + 2 * Cc) * (N : ℝ) ^ η *
        ((‖position z - position z'‖ + ‖velocity z - velocity z'‖) *
          (if ‖position z - position z'‖ ≤ 2 * r then 2 ^ D.α * r ^ (-D.α) else 0)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hP0 hifK0)
    · exact mul_le_mul_of_nonneg_right (by nlinarith) hNη
  have hVpart : 0 ≤ (S + 2 * S * Cf + 2 * Cg + 2 * Cc - (2 * S * Cf + 2 * Cg + 2 * Cc)) *
      (N : ℝ) ^ η * r ^ (3 - D.α) := by
    have : S + 2 * S * Cf + 2 * Cg + 2 * Cc - (2 * S * Cf + 2 * Cg + 2 * Cc) = S := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg hS hNη) hV0
  have hmix : 2 * S * Cf * ((N : ℝ) ^ η * r ^ (3 - D.α)) ≥ 0 := by
    have : 0 ≤ S * Cf := mul_nonneg hS hCf
    positivity
  linarith

end RieszChaos.ProofsB
