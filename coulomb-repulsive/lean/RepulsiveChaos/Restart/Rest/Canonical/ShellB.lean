module
public import RepulsiveChaos.Restart.Shell.Taylor.Primitive
public import RepulsiveChaos.Restart.Shell.TinyBall

@[expose] public section
namespace RepulsiveChaos.RestartRest
open CoulombCutoff MeasureTheory Set Filter Classical
open scoped Topology ENNReal

/-- Unweighted shell primitive (with the same lag split as the weighted one). -/
noncomputable def shellB (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  charge N * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
    (avgTau δ N)⁻¹*centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')

/-- CP2. The unweighted integrand uses the same lag visit bounds as ST2;
no comparison with the vanishing late-time weight of the P primitive. -/
theorem shell_B_bound (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 4 ≤ ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' : Phase,
        avgTau δ N*|shellB δ N late sh f φ t z z'| ≤
          B*shellU δ N sh.r*shellVisit δ N late sh.r ball φ t z z' := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, one_pos, 0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨Cvis, τ₀, hCvis, hτ₀, hCV⟩ := characteristic_visit T pad Cdata cdata ball (by linarith)
  obtain ⟨N₀, hN₀⟩ := outer_avgTau_eventually δ hδ' (min τ₀ (pad/2)) (lt_min hτ₀ (by linarith))
  obtain ⟨vol, hvol⟩ : ∃ v : ℝ, v = volume.real (Metric.ball (0:Pos) 1) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ e : ℝ, e = ∫ y : Pos, Real.exp (-cdata * ‖y‖) := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ k : ℝ, k = (10 * Cdata + 1920 * Cdata ^ 2 * vol * E) * Csh := ⟨_, rfl⟩
  refine ⟨2 + Cvis + |K0|, by linarith [abs_nonneg K0], N₀, ?_⟩
  intro N f φ t late sh hN hS z z'
  have hf := hS.data
  have hflow := hS.flow
  have hVal := hS.valid
  have hr0 : 0 < sh.r := hVal.1
  have hrR : sh.r ≤ radiusR δ N := hVal.2.1
  have hC : 0 < Cdata := hf.C_pos
  have hT0 : 0 < T := hf.T_pos
  have ht0 : 0 ≤ t := hS.time.1
  have htT : t ≤ T := hS.time.2
  have h2 := hS.two_le
  have hNpos : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hτN : avgTau δ N ≤ min τ₀ (pad/2) := hN₀ N hN
  have hτ1 : avgTau δ N ≤ τ₀ := le_trans hτN (min_le_left _ _)
  have hτ2 : avgTau δ N ≤ pad/2 := le_trans hτN (min_le_right _ _)
  have hτpos : 0 < avgTau δ N := by unfold avgTau; positivity
  have hτ1' : avgTau δ N ≤ 1 := by
    unfold avgTau; exact Real.rpow_le_one_of_one_le_of_nonpos hNpos (by linarith)
  have hRτ : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau; exact Real.rpow_le_rpow_of_exponent_le hNpos (by linarith)
  have hR1 : radiusR δ N ≤ 1 := by
    unfold radiusR; exact Real.rpow_le_one_of_one_le_of_nonpos hNpos (by linarith)
  have hS0 : 0 ≤ lagStart δ N late := by unfold lagStart; split_ifs <;> linarith
  have hSL : lagStart δ N late ≤ lagEnd δ N late := by
    unfold lagStart lagEnd; split_ifs <;> linarith
  have hLA : lagEnd δ N late ≤ avgTau δ N := by unfold lagEnd; split_ifs <;> linarith
  have hLp : lagEnd δ N late ≤ pad / 2 := le_trans hLA hτ2
  have hL1 : lagEnd δ N late ≤ 1 := le_trans hLA hτ1'
  have hrL : sh.r ≤ lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have hr1 : sh.r ≤ 1 := le_trans hrR hR1
  have hLpos : 0 < lagEnd δ N late := lt_of_lt_of_le hr0 hrL
  have ht : t ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hτ : ∀ u ∈ Icc 0 (lagEnd δ N late), t + u ∈ paddedWindow T pad :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hwin : averagingWindow T pad (lagEnd δ N late) t :=
    ⟨⟨ht0, htT⟩, fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩, hLpos⟩
  have hCV' : ∫ u in Icc 0 (lagEnd δ N late), visitHb φ t ball sh.r z z' u ≤ Cvis * sh.r :=
    hCV f hf φ hflow t (lagEnd δ N late) sh.r hwin (le_trans hLA hτ1) hr0 hrL z z'
  -- the visit weight in the shape of the lag bound lemma
  have hc0 : shellMass δ N late sh.r / N = lagEnd δ N late * sh.r ^ 2 := by
    unfold shellMass
    have hN0 : (N:ℝ) ≠ 0 := ne_of_gt (by linarith)
    field_simp
  have hVEq : shellVisit δ N late sh.r ball φ t z z' =
      lagEnd δ N late * sh.r ^ 2 + sh.r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        visitGl φ t ball sh.r (sh.r / lagEnd δ N late) z z' u := by
    rw [← hc0]
    rfl
  obtain ⟨hI0, hI1, hLrI, hJI⟩ := visit_lag_bounds hflow.1 ht hτ z z' (by linarith) hr0 hrL hL1 hr1
    hS0 hSL hCV'
  rw [hVEq]
  set IV := lagEnd δ N late * sh.r ^ 2 + sh.r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
    visitGl φ t ball sh.r (sh.r / lagEnd δ N late) z z' u with hIV
  -- kernel and centred-score bounds
  have hKodd := hVal.2.2.2.2.1
  have hKs := hVal.2.2.2.2.2.1
  have hKsup := hVal.2.2.2.2.2.2.1
  have hM0 : 0 < max sh.r (coreRadius δ N) := lt_max_of_lt_left hr0
  obtain ⟨CK, hCK⟩ : ∃ c : ℝ, c = Csh * sh.r ^ 2 / (max sh.r (coreRadius δ N)) ^ 2 := ⟨_, rfl⟩
  have hCK0 : 0 ≤ CK := by
    rw [hCK]; exact div_nonneg (mul_nonneg hCsh.le (sq_nonneg _)) (sq_nonneg _)
  have hCKr : CK / sh.r ^ 2 = Csh / (max sh.r (coreRadius δ N)) ^ 2 := by
    rw [hCK]; field_simp
  have hKb : ∀ x : Pos, ‖sh.kernel x‖ ≤ CK / sh.r ^ 2 := fun x => by
    rw [hCKr]; exact hKsup x
  have hvol0 : 0 ≤ vol := by rw [hvol]; exact measureReal_nonneg
  have hE0 : 0 ≤ E := by
    rw [hE]; exact integral_nonneg fun y => (Real.exp_pos _).le
  have hDeq : shellD Cdata cdata 4 CK sh.r =
      640 * Cdata ^ 2 * vol * E * Csh * sh.r ^ 3 / (max sh.r (coreRadius δ N)) ^ 2 := by
    unfold shellD
    rw [← hvol, ← hE, hCKr]
    ring
  have hD0 : 0 ≤ shellD Cdata cdata 4 CK sh.r := by
    rw [hDeq]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (sq_nonneg Cdata)) hvol0) hE0) hCsh.le) (pow_nonneg hr0.le 3)) (sq_nonneg _)
  have hA0 : 0 ≤ 2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (by norm_num))
      (div_nonneg hCK0 (sq_nonneg _))
  have hch : 0 ≤ charge N := by unfold charge; exact inv_nonneg.2 (Nat.cast_nonneg N)
  have hU0 : 0 ≤ shellU δ N sh.r := by
    unfold shellU charge
    exact div_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) hr0.le) (sq_nonneg _)
  have hK3 : 0 ≤ 1920 * Cdata ^ 2 * vol * E * Csh :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hvol0) hE0) hCsh.le
  have hAr : charge N * (2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) * sh.r)
      = 10 * Cdata * Csh * shellU δ N sh.r := by
    rw [hCKr]; unfold shellU charge; ring
  have hDL : charge N * (3 * shellD Cdata cdata 4 CK sh.r * lagEnd δ N late)
      = 1920 * Cdata ^ 2 * vol * E * Csh * shellU δ N sh.r * (lagEnd δ N late * sh.r ^ 2) := by
    rw [hDeq]; unfold shellU charge; ring
  have hprim_int : IntegrableOn (fun u => visitHb φ t 4 sh.r z z' u)
      (Icc (lagStart δ N late) (lagEnd δ N late)) :=
    (visitHb_integrableOn hflow.1 ht hτ z z' 4 sh.r hr0.le).mono_set (Icc_subset_Icc hS0 le_rfl)
  have hHS' : IntegrableOn (fun u => visitHb φ t ball sh.r z z' u)
      (Icc (lagStart δ N late) (lagEnd δ N late)) :=
    (visitHb_integrableOn hflow.1 ht hτ z z' ball sh.r hr0.le).mono_set (Icc_subset_Icc hS0 le_rfl)
  have hcentred : ∀ u ∈ Icc (lagStart δ N late) (lagEnd δ N late),
      ‖centredScore f sh.kernel (t + u) (φ (t + u) t z) (φ (t + u) t z')‖
        ≤ 2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) * visitHb φ t 4 sh.r z z' u
          + 3 * shellD Cdata cdata 4 CK sh.r := by
    intro u hu
    have hu0 : 0≤u := hS0.trans hu.1
    have hs : t + u ∈ paddedWindow T pad := ⟨by linarith, by linarith [hu.2]⟩
    exact shell_centred_pt hf (by norm_num : (0:ℝ) ≤ 4) hr0 hCK0 hKodd hKb hKs hs
      (φ (t + u) t z) (φ (t + u) t z')
  have hPint := norm_integral_lag_le (g := fun u => centredScore f sh.kernel (t + u) (φ (t + u) t z) (φ (t + u) t z'))
    (h := fun u => visitHb φ t 4 sh.r z z' u) (A := 2 * Cdata * (1 + 4) * (CK / sh.r ^ 2))
    (D := 3 * shellD Cdata cdata 4 CK sh.r) hSL hprim_int hcentred
  have hle4 : 4 * sh.r ≤ ball * sh.r := mul_le_mul_of_nonneg_right hball hr0.le
  have hH4J : ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), visitHb φ t 4 sh.r z z' u ≤
      ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), visitHb φ t ball sh.r z z' u := by
    refine setIntegral_mono_on hprim_int hHS' measurableSet_Icc (fun u _ => ?_)
    unfold visitHb
    split_ifs with h1 h2 <;>
      first
      | exact le_refl _
      | exact absurd (h1.trans hle4) h2
      | exact le_min zero_le_one (by linarith [norm_nonneg ((φ (t + u) t z).2 - (φ (t + u) t z').2)])
  have hBeq : avgTau δ N*|shellB δ N late sh f φ t z z'| =
      charge N * |∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        centredScore f sh.kernel (t + u) (φ (t + u) t z) (φ (t + u) t z')| := by
    unfold shellB
    rw [integral_const_mul, abs_mul, abs_mul, abs_of_nonneg hch, abs_of_pos (inv_pos.mpr hτpos)]
    field_simp
  rw [hBeq]
  calc charge N * |∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        centredScore f sh.kernel (t + u) (φ (t + u) t z) (φ (t + u) t z')|
      ≤ charge N * (2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) *
          (∫ u in Icc (lagStart δ N late) (lagEnd δ N late), visitHb φ t 4 sh.r z z' u)
          + 3 * shellD Cdata cdata 4 CK sh.r * (lagEnd δ N late - lagStart δ N late)) :=
        mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact hPint) hch
    _ ≤ charge N * (2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) * (sh.r * IV)
          + 3 * shellD Cdata cdata 4 CK sh.r * lagEnd δ N late) := by
        apply mul_le_mul_of_nonneg_left _ hch
        have hA1 : 2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) *
            (∫ u in Icc (lagStart δ N late) (lagEnd δ N late), visitHb φ t 4 sh.r z z' u)
            ≤ 2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) * (sh.r * IV) :=
          mul_le_mul_of_nonneg_left (le_trans hH4J hJI) hA0
        have hD1 : 3 * shellD Cdata cdata 4 CK sh.r * (lagEnd δ N late - lagStart δ N late)
            ≤ 3 * shellD Cdata cdata 4 CK sh.r * lagEnd δ N late :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) hD0)
        linarith
    _ = (charge N * (2 * Cdata * (1 + 4) * (CK / sh.r ^ 2) * sh.r)) * IV
          + charge N * (3 * shellD Cdata cdata 4 CK sh.r * lagEnd δ N late) := by ring
    _ = 10 * Cdata * Csh * shellU δ N sh.r * IV
          + 1920 * Cdata ^ 2 * vol * E * Csh * shellU δ N sh.r * (lagEnd δ N late * sh.r ^ 2) := by
        rw [hAr, hDL]
    _ ≤ 10 * Cdata * Csh * shellU δ N sh.r * IV
          + 1920 * Cdata ^ 2 * vol * E * Csh * shellU δ N sh.r * IV := by
        have h1 : 1920 * Cdata ^ 2 * vol * E * Csh * shellU δ N sh.r * (lagEnd δ N late * sh.r ^ 2)
            ≤ 1920 * Cdata ^ 2 * vol * E * Csh * shellU δ N sh.r * IV :=
          mul_le_mul_of_nonneg_left hLrI (mul_nonneg hK3 hU0)
        linarith
    _ = K0 * shellU δ N sh.r * IV := by rw [hK0]; ring
    _ ≤ |K0| * shellU δ N sh.r * IV :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K0) hU0) hI0
    _ ≤ (2 + Cvis + |K0|) * shellU δ N sh.r * IV :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hU0) hI0

end RepulsiveChaos.RestartRest
