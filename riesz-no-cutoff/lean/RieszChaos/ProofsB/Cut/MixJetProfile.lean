module

public import RieszChaos.ProofsB.Cut.MixEnvelope

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter
open scoped ContDiff

theorem cut_mix_rate_exact {N : ℕ} (hN : 2 ≤ N) :
    cut_mix_rate N = (N:ℝ)^(-2:ℝ) := by
  unfold cut_mix_rate
  refine min_eq_right ?_
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) hN'
    (by norm_num : (-2:ℝ)≤0)
  have he : (2:ℝ)^(-2:ℝ) = 1/4 := by
    rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  exact h.trans (he.trans_le (by norm_num))

/-- The same finite derivative jet has a density-weighted bound uniform in N
and a global relative bound with arbitrarily small power growth. -/
theorem cut_mix_density_jet_of_profile (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (m : ℕ)
    (G : ℝ → Phase → ℝ)
    (hGpos : ∀ t z, 0 < G t z)
    (hGsmooth : ∀ t ∈ profileTimeInterval D.T, ContDiff ℝ (⊤ : ℕ∞) (G t))
    (hF : ∀ N t, t ∈ profileTimeInterval D.T →
      D.F N t = fun z => (1-cut_mix_rate N)*D.g t z + cut_mix_rate N*G t z)
    (hD : ∀ n : ℕ, 0 < n → ∀ lam : ℝ, 0 < lam → lam < 1/2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Ioc (0:ℝ) (1/2), ∀ t ∈ profileTimeInterval D.T, ∀ z,
        let f := fun y => (1-η)*D.g t y + η*G t y
        ‖iteratedFDeriv ℝ n f z‖ ≤ C * f z ^ (1-lam) ∧
        ‖iteratedFDeriv ℝ n f z‖ ≤ C * η^(-(2*lam))*f z)
    {lam : ℝ} (hlam : 0 < lam) (hlam' : lam < 1/2) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N ≥ 2, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ (m : ℕ∞ω) (D.F N t) ∧ (∀ z, 0 < D.F N t z) ∧
      ∀ i, 1 ≤ i → i ≤ m → ∀ z,
        ‖iteratedFDeriv ℝ i (D.F N t) z‖ ≤ A * D.F N t z ^ (1-lam) ∧
        ‖iteratedFDeriv ℝ i (D.F N t) z‖ ≤ (A*(N:ℝ)^(4*lam)) * D.F N t z := by
  have hjet (j : ℕ) := hD (j+1) (by omega) lam hlam hlam'
  choose C hC hJ using hjet
  let A := 1 + ∑ j ∈ Finset.range m, C j
  have hA : 1 ≤ A := by
    unfold A
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hC j))
  refine ⟨A,hA,?_⟩
  intro N hN t ht
  let η := cut_mix_rate N
  let f := fun t z => (1-η)*D.g t z+η*G t z
  have hη : η ∈ Ioc (0:ℝ) (1/2) := cut_mix_rate_mem (by omega)
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hPower : η^(-(2*lam)) = (N:ℝ)^(4*lam) := by
    unfold η
    rw [cut_mix_rate_exact hN, ← Real.rpow_mul hn]
    congr 1
    ring
  have hpos (z : Phase) : 0 < f t z := by
    unfold f
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (hη.2.trans (by norm_num))) (hm.nonnegative t ht z))
      (mul_pos hη.1 (hGpos t z))
  have hcd : ContDiff ℝ (m : ℕ∞ω) (f t) := by
    unfold f
    have hg : ContDiff ℝ (m : ℕ∞ω) (D.g t) :=
      (hm.schwartz.contDiff t ht).of_le (by exact_mod_cast le_top)
    have hG' : ContDiff ℝ (m : ℕ∞ω) (G t) :=
      (hGsmooth t ht).of_le (by exact_mod_cast le_top)
    exact (contDiff_const.mul hg).add (contDiff_const.mul hG')
  rw [hF N t ht]
  refine ⟨hcd,hpos,?_⟩
  intro i hi him z
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hj : j ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hCA : C j ≤ A :=
    (Finset.single_le_sum (f := C) (fun k _ => hC k) hj).trans (by dsimp [A]; linarith)
  obtain ⟨h₁,h₂⟩ := hJ j η hη t ht z
  change ‖iteratedFDeriv ℝ (j+1) (f t) z‖ ≤ A * f t z ^ (1-lam) ∧ _
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg (hpos z).le _)),?_⟩
  rw [hPower] at h₂
  exact h₂.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA (by positivity)) (hpos z).le)

end RieszChaos.ProofsB
