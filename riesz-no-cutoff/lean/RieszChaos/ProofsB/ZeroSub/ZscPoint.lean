module

public import RieszChaos.ProofsB.ZeroSub.ZscParticleGrid
public import RieszChaos.ProofsB.ZeroSub.ZscDiag

/-! # Fixed-time likelihood comparison from centered pair approximation -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}

/-- At one time, compare off-diagonal statistics after first taking N large,
then taking the regularization radius small, and finally removing the
spectral threshold. No particle flow or likelihood appears here. -/
def ZscPairGridApproximation {D : LinearisedData α T f} {χ : ℝ → ℝ}
    (P : ZsbArray D F χ)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) : Prop :=
  ∀ (t : processTimeInterval T) (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∀ᶠ k : ℕ in atTop, ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ hR : 0 < R,
    ∀ᶠ n : ℕ in atTop, ∀ hn : 1 ≤ n, initialProductLaw (F n 0) n
      {z | ε < |pairKernelAverage (fun x y => -(P R hR n hn).P 0 t x y) z -
        pairKernelAverage (zsc_spectral_kernel D rs t k) z|} ≤ δ

theorem zsc_point_of_pair_grid (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f))
    (S : ∀ n : ℕ, ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (D : LinearisedData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {P : ZsbArray D F χ} (hP : ZsbRegular P)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t))
    (ha : ZsbApprox D F S) (hk : ZsbKernelLimit D F) (hpair : ZscPairGridApproximation P rs) :
    ZscStoppedPointPolynomial hf H S hS D rs := by
  intro m φ M hM t ε hε δ hδ
  let X := zsc_sample hf H S hS D φ
  let μ (n : ℕ) := initialProductLaw (F n 0) n
  have he : 0 < ε / 5 := by positivity
  have hd := ENNReal.half_pos hδ.ne'
  have hd' := ENNReal.half_pos hd.ne'
  obtain ⟨Q, hQ, _, htrace⟩ := hk.2 χ hχ P hP
  filter_upwards [hpair t _ he _ hd'] with k hpair'
  obtain ⟨R, haR, hpR, htr, hR⟩ := ((ha χ hχ P hP M hM _ he _ hd).and
    (hpair'.and ((htrace _ he).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))))).exists
  obtain ⟨hh, hdet⟩ := htr hR t t.2
  have hc₀ : |RieszChaos.m (A_t_R (Q R hR).UR t) - RieszChaos.m (A_t D.Ufam t)| ≤ ε / 5 :=
    (le_add_of_nonneg_left (hsNorm_nonneg _ _)).trans hdet
  have htt := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  have hzero := zov_zero_mem H.hT
  filter_upwards [haR hR, hpR hR, hQ R hR _ he,
    zsc_diag_limit_mixture hf H D rs t k he hd', eventually_ge_atTop (1 : ℕ)]
      with n hAn hBn hCn hDn hn
  let K := fun x y => -(P R hR n hn).P 0 t x y
  let c := RieszChaos.m (A_t_R (P R hR n hn).UR t)
  let c₀ := RieszChaos.m (A_t D.Ufam t)
  let L := zsc_spectral_kernel D rs t k
  let a (z : Config n) := zsc_polynomial D rs t k (fun x => varSupProcSum x z)
  have hc₁ : |c - RieszChaos.m (A_t_R (Q R hR).UR t)| ≤ ε / 5 := (hCn hn 0 hzero t htt).2.2
  let A : Set (Config n) := {z | ∃ u ∈ processTimeInterval T,
    (∀ v ∈ Ico (0 : ℝ) u, pathLogRatio (S n) (F n) (F n 0) v z < M) ∧
    ε / 5 < |pathLogRatio (S n) (F n) (F n 0) u z -
      pairKernelAverage (fun x y => -(P R hR n hn).P 0 u x y) z -
      RieszChaos.m (A_t_R (P R hR n hn).UR u)|}
  let B : Set (Config n) := {z | ε / 5 < |pairKernelAverage K z - pairKernelAverage L z|}
  let C : Set (Config n) := {z | ε / 5 < |a z - (pairKernelAverage L z + c₀)|}
  have hABC : μ n (A ∪ (B ∪ C)) ≤ δ :=
    (measure_union_le _ _).trans ((add_le_add (hAn hn)
      ((measure_union_le _ _).trans ((add_le_add (hBn hn) hDn).trans_eq
        (ENNReal.add_halves _)))).trans_eq (ENNReal.add_halves _))
  refine (measure_mono_ae ?_).trans hABC
  have hfree : ∀ᵐ z ∂μ n, IsCollisionFree z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero (H.meas n 0 hzero))
    exact fun z hz => Classical.byContradiction fun h =>
      hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr h)
  filter_upwards [hfree] with z hz
  rintro ⟨hpre, hbad⟩
  have hx : (X n z t).2 = pathLogRatio (S n) (F n) (F n 0) t z :=
    zsc_log_path_eval H (hS n) hz t
  by_contra h
  have hA : |(X n z t).2 - pairKernelAverage K z - c| ≤ ε / 5 := by
    apply le_of_not_gt
    intro hA
    apply h (Or.inl ?_)
    refine ⟨t,t.2,?_,?_⟩
    · intro v hv
      let u : processTimeInterval T := ⟨v, hv.1, hv.2.le.trans t.2.2⟩
      have hp : zsc_log_path H (hS n) z u < M := hpre u hv.2
      rwa [zsc_log_path_eval H (hS n) hz u] at hp
    · simpa only [hx, K, c] using hA
  have hB : |pairKernelAverage K z - pairKernelAverage L z| ≤ ε / 5 :=
    le_of_not_gt fun hB => h (Or.inr (Or.inl hB))
  have hC : |a z - (pairKernelAverage L z + c₀)| ≤ ε / 5 :=
    le_of_not_gt fun hC => h (Or.inr (Or.inr hC))
  change ε < |a z - (X n z t).2| at hbad
  have h₁ := abs_le.mp hA
  have h₂ := abs_le.mp hB
  have h₃ := abs_le.mp hC
  have h₄ := abs_le.mp hc₀
  have h₅ := abs_le.mp hc₁
  exact hbad.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

#print axioms zsc_point_of_pair_grid

end RieszChaos.ProofsB
