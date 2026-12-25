module

public import ChaosF.Section7.Proofs.PthOmitRadii
public import ChaosF.Section6.Proofs.PairCapScales

@[expose] public section

namespace ChaosF.Proofs

open S6 Set Classical

theorem pth_third_scales : ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
    2048 * charge N * powScale 19000 N ≤ scTau N ^ 3 ∧
    2048 * powScale 19000 N ≤ powScale 20000 N := by
  let K : ℝ := 2048
  have hK : 0 < K := by norm_num [K]
  obtain ⟨N₀, hsmall⟩ := cap_small_power (1 / 1000) K⁻¹ (by norm_num) (inv_pos.mpr hK)
  refine ⟨N₀, ?_⟩
  intro N hN₀ hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hK' : K ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := by
    have h := hsmall N hN₀
    rw [Real.rpow_neg hp.le] at h
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (Real.rpow_pos_of_pos hp _)) h
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hp' : 0 ≤ powScale 19000 N := Real.rpow_nonneg hp.le _
  constructor
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' hq) hp').trans ?_
    unfold scTau powScale charge
    rw [← Real.rpow_neg_one, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  · refine (mul_le_mul_of_nonneg_right hK' hp').trans ?_
    unfold powScale
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

def pth_third_shell (N : ℕ) (p : ℝ × ℝ) : Prop :=
  scRf N ≤ p.1 ∧ p.1 ≤ scTau N ∧ p.1 / scTau N ≤ p.2 ∧
    N * scTau N * p.1 ^ 2 * min 1 (p.2 ^ 4) ≤ powScale 20000 N

theorem pth_third_catalogue {N : ℕ} (hN : 2 ≤ N)
    (ha : 2048 * charge N * powScale 19000 N ≤ scTau N ^ 3)
    (hb : 2048 * powScale 19000 N ≤ powScale 20000 N) :
    ∃ R : Finset (ℝ × ℝ), (R.card : ℝ) ≤ 8 * logScale N ∧
      (∀ p ∈ R, pth_third_shell N p) ∧
      ∀ r v : ℝ, scRf N ≤ r → r / scTau N ≤ v →
        r^2 * v ≤ 32 * charge N * powScale 19000 N / scTau N →
        ∃ p ∈ R, 2*r ≤ p.1 ∧ 4*v ≤ p.2 := by
  obtain ⟨D,hD,_,hd⟩ := pth_omit_radii hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  let τ := scTau N
  let Q := 2048 * charge N * powScale 19000 N
  let f (d : ℝ) : ℝ × ℝ := (2*d, Q / (τ * (2*d)^2))
  have ht : 0 < τ := Real.rpow_pos_of_pos hp _
  have ht' : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  refine ⟨(D.image f).filter (pth_third_shell N), le_trans ?_ hD,
    fun p h => (Finset.mem_filter.mp h).2, ?_⟩
  · exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_image_le
  intro r v hr hv hs
  have hr' : 0 < r := (show 0 < scRf N from Real.rpow_pos_of_pos hp _).trans_le hr
  have hv' : 0 ≤ v := (div_nonneg hr'.le ht.le).trans hv
  have hB : (4*r)^2 * (4*v) * τ ≤ Q := by
    have hx := (le_div_iff₀ ht).mp hs
    unfold Q
    linarith
  have hC : 4*r ≤ τ := by
    by_contra! hlt
    have hh : τ^3 < (4*r)^3 := pow_lt_pow_left₀ hlt ht.le (by decide)
    have hv₀ := (div_le_iff₀ ht).mp hv
    have hh' := mul_le_mul_of_nonneg_left hv₀ (sq_nonneg r)
    change Q ≤ τ^3 at ha
    linarith
  obtain ⟨d,hd',hrd,hdr⟩ := hd r hr'.le (by linarith)
  rw [max_eq_right hr] at hdr
  have hd₀ : 0 < d := hr'.trans_le hrd
  let u := Q / (τ * (2*d)^2)
  have hu : 4*v ≤ u := by
    apply (le_div_iff₀ (by positivity : 0 < τ * (2*d)^2)).mpr
    calc
      _ = (2*d)^2 * (4*v) * τ := by ring
      _ ≤ (4*r)^2 * (4*v) * τ := by gcongr ?_ ^ 2 * _ * _; linarith
      _ ≤ _ := hB
  refine ⟨f d, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hd', ?_⟩, by dsimp [f]; linarith, hu⟩
  change scRf N ≤ 2*d ∧ 2*d ≤ τ ∧ 2*d/τ ≤ u ∧ (N:ℝ)*τ*(2*d)^2*min 1 (u^4) ≤ _
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · apply le_trans _ hu
    apply (div_le_iff₀ ht).mpr
    linarith [(div_le_iff₀ ht).mp hv]
  · have hu' : 0 ≤ u := le_trans (by positivity) hu
    have hmin : min 1 (u^4) ≤ u := by
      rcases le_total 1 u with h|h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (pow_le_of_le_one hu' h (by decide))
    refine (mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ (N:ℝ)*τ*(2*d)^2)).trans ?_
    calc
      _ = N * Q := by unfold u; field_simp
      _ = 2048 * powScale 19000 N := by unfold Q charge; field_simp
      _ ≤ _ := hb

end ChaosF.Proofs
