module

public import ChaosF.Section9.Proofs.OmiRegularShift

/-! # Finite spatial covers by translated reference tubes -/

@[expose] public section

namespace ChaosF.Proofs

open S3 Set Classical

theorem omi_regular_net (K : ℝ) (hK : 0 < K) :
    ∃ m : ℕ, ∀ w : ℝ, 0 < w → ∃ S : Finset Pos, S.card ≤ m ∧
      (∀ d ∈ S, ‖d‖ ≤ 10*w) ∧ ∀ x : Pos, ‖x‖ ≤ 10*w → ∃ d ∈ S, ‖x-d‖ ≤ K/4*w := by
  obtain ⟨C, hC, hFin, hcover⟩ :=
    (isCompact_closedBall (0 : Pos) 10).finite_cover_balls (e := K / 4) (by positivity)
  let F := hFin.toFinset
  refine ⟨F.card, fun w hw => ⟨F.image (w • ·), Finset.card_image_le, ?_, ?_⟩⟩
  · intro d hd
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
    have hv' : ‖v‖ ≤ 10 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hC (hFin.mem_toFinset.mp hv)
    rw [norm_smul, Real.norm_of_nonneg hw.le]
    linarith only [mul_le_mul_of_nonneg_left hv' hw.le]
  · intro x hx
    let y : Pos := w⁻¹ • x
    have hy : y ∈ Metric.closedBall (0 : Pos) 10 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [y]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le), ← div_eq_inv_mul]
      exact (div_le_iff₀ hw).mpr hx
    obtain ⟨d, hd, hball⟩ := Set.mem_iUnion₂.mp (hcover hy)
    have hed : ‖y-d‖ < K/4 := by simpa only [Metric.mem_ball, dist_eq_norm] using hball
    refine ⟨w • d, Finset.mem_image.mpr ⟨d, hFin.mem_toFinset.mpr hd, rfl⟩, ?_⟩
    have heq : w • y = x := smul_inv_smul₀ hw.ne' _
    rw [← heq, ← smul_sub, norm_smul, Real.norm_of_nonneg hw.le]
    exact (mul_le_mul_of_nonneg_left hed.le hw.le).trans_eq (mul_comm _ _)

theorem omi_regular_translate (T pad Cf cf K : ℝ) (hK : 0 < K) :
    ∃ m N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ N ≥ N₀, ∀ D : S3.Block N, D.Physical T pad f → D.tf < pad →
      ∀ w U : ℝ, 0 < w → 20*w ≤ U → ∀ z : Phase, ∀ J : Finset (Fin N),
      ∀ I : Set ℝ, I ⊆ Icc 0 D.tf → ∃ S : Finset Pos, S.card ≤ m ∧
        (∀ d ∈ S, ‖d‖ ≤ 10*w) ∧
        tubeCount D.φ D.t₀ (D.γ 0) J I (10*w) U z ⊆
          S.biUnion (fun d => tubeCount D.φ D.t₀ (D.γ 0) J I (K/2*w) (2*U) (z.1+d,z.2)) := by
  obtain ⟨m, hnet⟩ := omi_regular_net K hK
  obtain ⟨N₀, hshift⟩ := omi_regular_shift T pad Cf cf K hK
  refine ⟨m, N₀, ?_⟩
  intro f hf N hN D hD hpad w U hw hU z J I hI
  obtain ⟨S, hSm, hSd, hcover⟩ := hnet w hw
  refine ⟨S, hSm, hSd, ?_⟩
  intro j hj
  obtain ⟨hjJ, u, hu, hp, hv⟩ := Finset.mem_filter.mp hj
  let b := ref D.φ D.t₀ u z
  let c := ref D.φ D.t₀ u (D.γ 0 j)
  have hx : ‖c.1 - b.1‖ ≤ 10*w := by rw [norm_sub_rev]; exact hp
  obtain ⟨d, hd, hdx⟩ := hcover (c.1 - b.1) hx
  let a := ref D.φ D.t₀ u (z.1+d,z.2)
  obtain ⟨hpos, hvel⟩ := hshift f hf N hN D hD hpad u (hI hu) z d
  have hdp := hSd d hd
  have hp' : ‖a.1 - c.1‖ ≤ K/2*w := by
    have heq : a.1 - c.1 = ((a.1 - b.1) - d) + (d - (c.1 - b.1)) := by abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev d]
    have hscale := mul_le_mul_of_nonneg_left hdp (show 0 ≤ K/40 by positivity)
    change ‖(a.1 - b.1) - d‖ ≤ K/40*‖d‖ at hpos
    linarith only [hpos, hdx, hscale]
  have hv' : ‖a.2 - c.2‖ ≤ 16 * (2*U) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ b.2 _).trans ?_
    have hU₀ : 0 ≤ U := (mul_nonneg (by norm_num) hw.le).trans hU
    change ‖a.2 - b.2‖ ≤ 2*‖d‖ at hvel
    change ‖b.2 - c.2‖ ≤ 16 * U at hv
    linarith only [hvel, hv, hdp, hU, hU₀]
  exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hjJ, u, hu, hp', hv'⟩⟩

end ChaosF.Proofs
