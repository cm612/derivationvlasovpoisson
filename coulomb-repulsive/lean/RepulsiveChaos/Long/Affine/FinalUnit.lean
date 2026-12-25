module
public import RepulsiveChaos.Long.Group.Mass
public import RepulsiveChaos.Long.Group.Tent
public import RepulsiveChaos.Long.Affine.Kappa

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.LongFinal
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- (LF1) `ℓ U n_G ≤ C √(ℓ k)`. -/
theorem group_unit_card_bound (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      ell p H * heightUnit K.scale * (groupLabels p a H s fam K).card ≤ C * Real.sqrt (ell p H * p.k) := by
  obtain ⟨C, hC, N₀, hG⟩ := group_mass_facts D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨2 * C, by linarith, max N₀ 2, ?_⟩
  intro n p a hfix hN full H s rho hLD fam hfam K hK
  unfold LongData at hLD
  obtain ⟨hsd, hfv, hH, hs, hrho, hNTB⟩ := hLD
  have hmass := (hG p a hfix (le_trans (le_max_left _ _) hN) hsd full hfv H s rho hH hs hrho hNTB
    fam hfam K hK).2
  have hsd2 : 2 ≤ p.N := hsd.valid.1
  have hL1 : 1 ≤ logScale p.N := one_le_logScale_of hsd2
  have hH0 : 0 < H := speed_pos hH
  have hη : 0 < tentEta p := tentEta_pos hsd
  have hη1 : tentEta p ≤ 1 := by
    unfold tentEta
    exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hv := hsd.valid
  unfold StressParams.Valid at hv
  obtain ⟨-, hk1, -, -, -, -, -, hlam, -⟩ := hv
  have hk : (0:ℝ) < p.k := by exact_mod_cast (show 0 < p.k by omega)
  have hℓ : 0 < ell p H := by
    unfold ell
    exact div_pos hlam (pow_pos hH0 2)
  obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hK
  obtain ⟨-, h2, -⟩ := centre_tent_facts p a hsd H s hH hs fam K q hq
  have hT := ((tent_height_facts p a hsd H s hH hs (fam.centre q).anchor).2 (fam.centre q).time).1
  set x := Real.sqrt (tentEta p / (p.k * ell p H)) with hxdef
  set g := Real.sqrt (ell p H * p.k) with hgdef
  set r := Real.sqrt (tentEta p) with hrdef
  set U := heightUnit K.scale with hUdef
  set m : ℝ := ((groupLabels p a H s fam K).card : ℝ) with hmdef
  have hU0 : 0 ≤ U := by rw [hUdef]; unfold heightUnit; positivity
  have hx0 : 0 < x := Real.sqrt_pos.2 (div_pos hη (mul_pos hk hℓ))
  have hxU : x ≤ 2 * U := le_trans hT h2.le
  have hxg : x * g = r := by
    rw [hxdef, hgdef, hrdef, ← Real.sqrt_mul (div_nonneg hη.le (mul_pos hk hℓ).le)]
    congr 1
    field_simp
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = tentEta p := Real.sq_sqrt hη.le
  have hr1 : r ≤ 1 := by nlinarith
  have hm0 : 0 ≤ m := by positivity
  have hL0 : 0 ≤ ell p H * U * m := by positivity
  have hstep1 : ell p H * U * m * x ≤ ell p H * U * m * (2 * U) :=
    mul_le_mul_of_nonneg_left hxU hL0
  have hstep2 : ell p H * U * m * (2 * U) = 2 * (ell p H * U ^ 2 * m) := by ring
  have h4 : 2 * (ell p H * U ^ 2 * m) ≤ 2 * C * r ^ 2 := by
    rw [hr2]; linarith
  have h5 : 2 * C * r ^ 2 ≤ 2 * C * r := by
    have : r ^ 2 ≤ r := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have hstep3 : ell p H * U * m * x ≤ 2 * C * (x * g) := by
    rw [hxg]; linarith
  have hfin : x * (ell p H * U * m) ≤ x * (2 * C * g) := by
    have e1 : x * (ell p H * U * m) = ell p H * U * m * x := by ring
    have e2 : x * (2 * C * g) = 2 * C * (x * g) := by ring
    rw [e1, e2]; exact hstep3
  exact le_of_mul_le_mul_left hfin hx0

end RepulsiveChaos.LongFinal
