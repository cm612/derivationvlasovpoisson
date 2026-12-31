module

public import RieszChaos.ProofsB.Cut.MixFlat
public import RieszChaos.ProofsB.Cut.MixRadial
public import RieszChaos.ProofsB.Cut.MixPower

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set
open scoped InnerProductSpace ENNReal

/-- The flat-mixture theorem bounds the first two phase derivatives relative
to the transported sampling density. -/
theorem cut_mix_density_ratios (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ 2 (D.F N t) ∧
      (∀ z, 0 < D.F N t z) ∧
      (∀ z, ‖fderiv ℝ (D.F N t) z‖ ≤ (A*(N:ℝ)^(ε/2))*D.F N t z) ∧
      (∀ z, ‖iteratedFDeriv ℝ 2 (D.F N t) z‖ ≤ (A*(N:ℝ)^(ε/2))*D.F N t z) := by
  let hf := cut_mix_flat D hm
  obtain ⟨G₀,hG,hF⟩ := cut_mix_canonical D hm
  let lam := min (ε/8) (1/4)
  have hlam : 0 < lam := lt_min (by positivity) (by norm_num)
  have hlam_half : lam < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C₁,hC₁,hBound₁⟩ := zlg_deriv D.hα hf hG (n := 1) one_pos hlam hlam_half
  obtain ⟨C₂,hC₂,hBound₂⟩ := zlg_deriv D.hα hf hG (n := 2) two_pos hlam hlam_half
  let A := C₁+C₂
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  intro t ht
  let η := cut_mix_rate N
  let f := zlgF D.hα hf G₀ η
  let H := (N:ℝ)^(ε/2)
  have hη : η ∈ Ioc (0:ℝ) (1/2) := cut_mix_rate_mem (by omega)
  have hn₂ : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn₁ : (1:ℝ) ≤ N := by linarith
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hηmin : η = (N:ℝ)^(-2:ℝ) := by
    unfold η cut_mix_rate
    refine min_eq_right ?_
    have hh := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) hn₂ (by norm_num : (-2:ℝ)≤0)
    have he : (2:ℝ)^(-2:ℝ) = 1/4 := by
      rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num,
        Real.rpow_neg (by norm_num),Real.rpow_natCast]
      norm_num
    exact hh.trans (he.trans_le (by norm_num))
  have hPower : η^(-(2*lam)) ≤ H := by
    rw [hηmin,← Real.rpow_mul hn.le]
    apply Real.rpow_le_rpow_of_exponent_le hn₁
    have he : lam ≤ ε/8 := min_le_left _ _
    linarith
  have hpos (z : Phase) : 0 < f t z := by
    unfold f zlgF
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (hη.2.trans (by norm_num))) (hf.nonnegative t ht z))
      (mul_pos hη.1 (zlgG_pos D.hα hf hG t z))
  have hcd : ContDiff ℝ 2 (f t) := by
    unfold f zlgF
    have hg : ContDiff ℝ 2 (D.g t) := (hf.schwartz.contDiff t ht).of_le (by norm_num)
    have hG : ContDiff ℝ 2 (zlgG D.hα hf G₀ t) :=
      (zlgG_contDiff D.hα hf hG ht).of_le (by norm_num)
    exact (contDiff_const.mul hg).add (contDiff_const.mul hG)
  have hd₁ (z : Phase) : ‖fderiv ℝ (f t) z‖ ≤ (A*H)*f t z := by
    rw [← norm_iteratedFDeriv_one]
    exact ((hBound₁ η hη t ht z).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (by dsimp [A]; linarith) hPower
        (Real.rpow_nonneg hη.1.le _) hA) (hpos z).le)
  have hd₂ (z : Phase) : ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ (A*H)*f t z :=
    ((hBound₂ η hη t ht z).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (by dsimp [A]; linarith) hPower
        (Real.rpow_nonneg hη.1.le _) hA) (hpos z).le)
  rw [hF N t ht]
  exact ⟨hcd,hpos,hd₁,hd₂⟩

/-- The mixture's global phase score and its Lipschitz constant have
arbitrarily small power growth, uniformly in the profile interval. -/
theorem cut_mix_score_growth (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      (∀ z, ‖D.a N t z‖ ≤ C*(N:ℝ)^ε) ∧
      (∀ z w, ‖D.a N t z - D.a N t w‖ ≤ C*(N:ℝ)^ε * ‖z-w‖) := by
  obtain ⟨A,hA,H⟩ := cut_mix_density_ratios D hm hε
  exact cut_mix_score_of_power_deriv D ha hε hA H

theorem cut_mix_score_phase_growth (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      (∀ z, ‖D.a N t z‖ ≤ C*(N:ℝ)^ε) ∧
      (∀ z w, ‖D.a N t z - D.a N t w‖ ≤ C*(N:ℝ)^ε * phaseDist z w) := by
  obtain ⟨C,hC,H⟩ := cut_mix_score_growth D hm ha hε
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with N H
  intro t ht
  exact ⟨(H t ht).1, cut_mix_phase_of_norm (by positivity) (H t ht).2⟩

theorem cut_mix_raw_radial (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ) (n : ℕ) (i j : Fin N) (Z : Config N) (u : ℝ),
        ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ ENNReal.ofReal (C*(N:ℝ)^η) *
          cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z) := by
  obtain ⟨C,hC,H⟩ := cut_mix_score_growth D hm ha hη
  exact cut_mix_raw_radial_of_bound D hC (H.mono fun _ H t ht => (H t ht).1)

theorem cut_mix_marked_local (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    ∀ n : ℕ, 0 < n → ∀ (i j : Fin N) (Z : Config N), i ≠ j →
    Z ∈ cut_tri_good_marks D s N δ → ∀ u ∈ Icc 0 (signH D.row N),
    ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ ENNReal.ofReal (C * (N : ℝ)^η) *
      cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z) := by
  obtain ⟨C,hC,H⟩ := cut_mix_score_growth D hm ha hη
  exact cut_mix_marked_local_of_bound D hη hC (H.mono fun _ H t ht => (H t ht).1)

theorem cut_mix_raw_amplitude (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ) (n : ℕ) (i j : Fin N) (Z : Config N) (u : ℝ),
        |cut_raw D n N s i j u Z| ≤ C * (N:ℝ)^(η+(D.row.a:ℝ)*D.α) := by
  obtain ⟨C,hC,H⟩ := cut_mix_score_growth D hm ha hη
  exact cut_mix_raw_amplitude_of_bound D hC (H.mono fun _ H t ht => (H t ht).1)

end RieszChaos.ProofsB
