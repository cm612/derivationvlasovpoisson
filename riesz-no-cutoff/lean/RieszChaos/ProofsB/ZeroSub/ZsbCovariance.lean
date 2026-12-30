module

public import RieszChaos.ProofsB.ZeroSub.ZsbGap
public import RieszChaos.ProofsB.ZeroSub.ZsbGenerator

/-! # Scalar modulus and spectral resolutions from a Hilbert–Schmidt modulus -/
@[expose] public section

open MeasureTheory Set RieszChaos.Proofs RieszChaos.I1
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

theorem zsb_spectral (hf : FlatProfile α T f) (D : LinearisedData α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (h : IsHilbertSchmidt (A_t D.Ufam t)) :
    Nonempty (HasSpectralResolution (A_t D.Ufam t)) := by
  have he : A_t_R D.Ufam t = A_t D.Ufam t := by
    simp only [A_t_R, P_R, neg_sub, A_t, U_t]
  rw [← he] at h ⊢
  exact bd_spectral_of_prop D.propagator (FlatM4.pr_zero_mem_interval hf) ht h

theorem zsb_hs_uniform (hf : FlatProfile α T f) (D : LinearisedData α T f)
    (hmod : CovarianceDefectHSModulus D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0:ℝ) T, ∃ h : IsHilbertSchmidt (A_t D.Ufam t),
      hsNorm _ h ≤ K := by
  obtain ⟨M,hM,hm⟩ := hmod
  have h0 := FlatM4.pr_zero_mem_interval hf
  have ht0 : 0 < T := hf.hT
  have he : A_t D.Ufam 0 = 0 := by
    simp [A_t, U_t, D.propagator.identity 0 h0]
    exact sub_eq_zero.mpr rfl
  refine ⟨M * T^(1/2:ℝ), by positivity, fun t ht => ?_⟩
  have h := hm 0 t ⟨le_rfl,ht0.le⟩ ht
  rw [he, sub_zero, sub_zero, abs_of_nonneg ht.1] at h
  obtain ⟨hh,hb⟩ := h
  exact ⟨hh,hb.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ht.1 ht.2 (by norm_num)) hM)⟩

theorem zsb_covariance (hf : FlatProfile α T f) (D : LinearisedData α T f)
    (hmod : CovarianceDefectHSModulus D) : ZscCovarianceModulus D := by
  classical
  refine ⟨hmod, ?_⟩
  obtain ⟨c, hcpos, hgap⟩ := zsb_spectral_gap_uniform hf.hT D
  obtain ⟨K, hK0, hHS⟩ := zsb_hs_uniform hf D hmod
  obtain ⟨C₀, hC00, hmod⟩ := hmod
  refine ⟨K * C₀ / c, by positivity, fun s t hs ht => ?_⟩
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have htp : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨hSs,hSb⟩ := hHS s hs
  obtain ⟨hTt,hTb⟩ := hHS t ht
  let resS := (zsb_spectral hf D hsp hSs).some
  let resT := (zsb_spectral hf D htp hTt).some
  have hgapS : ∀ i, c ≤ 1 + resS.lam i := fun i =>
    spectral_gap_resolution resS (hgap s hs) i
  have hgapT : ∀ i, c ≤ 1 + resT.lam i := fun i =>
    spectral_gap_resolution resT (hgap t ht) i
  obtain ⟨hTS, hTSb⟩ := hmod s t hs ht
  -- apply the abstract perturbation bound with `A = A_s`, `B = A_t`
  have hpert := abs_m_sub_le_hsNorm resS resT hSs hTt hTS hcpos hgapS hgapT
  have habs : |RieszChaos.m (A_t D.Ufam t) - RieszChaos.m (A_t D.Ufam s)| =
      |RieszChaos.m (A_t D.Ufam s) - RieszChaos.m (A_t D.Ufam t)| :=
    abs_sub_comm _ _
  rw [habs]
  refine hpert.trans ?_
  have hsum : hsNorm (A_t D.Ufam s) hSs + hsNorm (A_t D.Ufam t) hTt ≤ K + K :=
    add_le_add hSb hTb
  have hsum0 : 0 ≤ hsNorm (A_t D.Ufam s) hSs + hsNorm (A_t D.Ufam t) hTt :=
    add_nonneg (hsNorm_nonneg _ _) (hsNorm_nonneg _ _)
  have hTS0 : 0 ≤ hsNorm (A_t D.Ufam t - A_t D.Ufam s) hTS := hsNorm_nonneg _ _
  calc (1 / (2 * c)) *
        (hsNorm (A_t D.Ufam s) hSs + hsNorm (A_t D.Ufam t) hTt) *
        hsNorm (A_t D.Ufam t - A_t D.Ufam s) hTS
      ≤ (1 / (2 * c)) * (K + K) * (C₀ * |t - s| ^ (1 / 2 : ℝ)) := by
        have h1 : (1 / (2 * c)) * (hsNorm (A_t D.Ufam s) hSs + hsNorm (A_t D.Ufam t) hTt) ≤
            (1 / (2 * c)) * (K + K) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        exact mul_le_mul h1 hTSb hTS0 (mul_nonneg (by positivity) (by linarith))
    _ = (K * C₀ / c) * |t - s| ^ (1 / 2 : ℝ) := by
        field_simp
        ring


#print axioms zsb_spectral
#print axioms zsb_hs_uniform
#print axioms zsb_covariance

end RieszChaos.ProofsB
