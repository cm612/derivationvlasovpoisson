module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.TrpRowsS
public import ChaosF.Section4.Proofs.TrpExtA

/-! # `triple_sum_test`: the row tests K3 (helper prefix `trp_`)

`trp_tests`: for the kernel `V = trpV` and for the Gram kernel `Γ = trpGram` one omitted set `D`
(of the labels) with small rows outside `D`, both produced by `RepulsiveChaos.omit_rows`. -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- A sum of `c · g` is bounded by `c · B` when `∑ g ≤ B`. -/
theorem trp_sum_scale {ι : Type*} (S : Finset ι) (f g : ι → ℝ) (c B : ℝ) (hc : 0 < c)
    (hf : ∀ j, f j = c * g j) (hg : ∑ j ∈ S, g j ≤ B) : ∑ j ∈ S, f j ≤ c * B := by
  rw [Finset.sum_congr rfl (fun j _ => hf j), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hg hc.le

set_option maxHeartbeats 800000 in
/-- The two omission tests for a symmetric kernel `V ≤ w` with mean at most `m`, `N m ≤ w`. -/
theorem trp_rows_abs (a : ℝ) (ha : 0 < a) : ∃ Co : ℝ, 0 < Co ∧ ∃ K₁ K₂ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
    (V : Phase → Phase → ℝ) (w m : ℝ), Measurable (Function.uncurry V) → (∀ z z', 0 ≤ V z z') →
    (∀ z z', V z z' ≤ w) → (∀ z z', V z z' = V z' z) → (∀ z, ∫ z', V z z' ∂μ ≤ m) →
    0 < w → 0 < m → (N : ℝ) * m ≤ w →
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (2 * Real.exp (-(2 * a) * (N : ℝ) ^ (100315 * eta))) ∧
      ∀ Z ∈ G, ∃ DV DG : Finset (Fin N),
        (DV.card : ℝ) ≤ Co * (N : ℝ) ^ (100315 * eta) * logScale N ^ K₁ ∧
        (DG.card : ℝ) ≤ Co * (N : ℝ) ^ (100315 * eta) * logScale N ^ K₂ ∧
        ∀ i : Fin N, (∑ j ∈ univ.filter (fun j => j ≠ i ∧ j ∉ DV), V (Z i) (Z j)) ≤ 2 * w * Co * logScale N ^ K₁ ∧
          (∑ j ∈ univ.filter (fun j => j ≠ i ∧ j ∉ DG), (N : ℝ) * ∫ u, V (Z i) u * V (Z j) u ∂μ)
            ≤ N * (w * m) * Co * logScale N ^ K₂ := by
  have hθ : (0:ℝ) < 100315 * eta := by norm_num [eta]
  have hA : (0:ℝ) < 2 * a := by linarith
  obtain ⟨C1, hC1, K₁, N₁, h1⟩ := RepulsiveChaos.omit_rows (α := Phase) (100315 * eta) (2 * a) 1 0 hθ hA one_pos
  obtain ⟨C2, hC2, K₂, N₂, h2⟩ := RepulsiveChaos.omit_rows (α := Phase) (100315 * eta) (2 * a) 1 0 hθ hA one_pos
  refine ⟨C1 + C2, by linarith, K₁, K₂, max N₁ N₂, fun N hN hN2 μ _ V w m hVm hV0 hVw hVs hVm' hw hm hratio => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hw0 : 0 ≤ w := hw.le
  have hm0 : 0 ≤ m := hm.le
  -- the first kernel `V / (2w)`
  have hUm : Measurable (Function.uncurry fun z z' => V z z' / (2 * w)) := by
    have : (Function.uncurry fun z z' => V z z' / (2 * w)) = fun p => Function.uncurry V p / (2 * w) := rfl
    rw [this]; exact hVm.div_const _
  have hU0 : ∀ z z', 0 ≤ V z z' / (2 * w) ∧ V z z' / (2 * w) ≤ 1 := fun z z' => by
    refine ⟨div_nonneg (hV0 z z') (by linarith), (div_le_one (by linarith)).2 (by linarith [hVw z z'])⟩
  have hUmean : ∀ z, (N : ℝ) * ∫ z', V z z' / (2 * w) ∂μ ≤ 1 * logScale N ^ 0 := fun z => by
    rw [integral_div, pow_zero, mul_one]
    rw [← mul_div_assoc, div_le_one (by linarith)]
    calc (N:ℝ) * ∫ z', V z z' ∂μ ≤ (N:ℝ) * m := mul_le_mul_of_nonneg_left (hVm' z) hNpos.le
      _ ≤ w := hratio
      _ ≤ 2 * w := by linarith
  obtain ⟨remV, _, GV, hGVm, hGVμ, hGV⟩ := h1 N hN1 hN2 μ (fun z z' => V z z' / (2 * w)) hUm hU0 hUmean
  -- the Gram kernel `Γ / (N (w m))`
  obtain ⟨hΓm, hΓ0, hΓw, hΓmean⟩ := trp_gram_props μ V hVm w m N hV0 hVw hVs hVm' hNpos.le hw0 hm0
  have hD : 0 < (N : ℝ) * (w * m) := by positivity
  have hG0 : ∀ z z', 0 ≤ (N : ℝ) * (∫ u, V z u * V z' u ∂μ) / ((N : ℝ) * (w * m)) := fun z z' =>
    div_nonneg (hΓ0 z z') hD.le
  have hG1 : ∀ z z', (N : ℝ) * (∫ u, V z u * V z' u ∂μ) / ((N : ℝ) * (w * m)) ≤ 1 := fun z z' =>
    (div_le_one hD).2 (hΓw z z')
  have hGm : Measurable (Function.uncurry fun z z' => (N : ℝ) * (∫ u, V z u * V z' u ∂μ) / ((N : ℝ) * (w * m))) := by
    have : (Function.uncurry fun z z' => (N : ℝ) * (∫ u, V z u * V z' u ∂μ) / ((N : ℝ) * (w * m)))
        = fun p => Function.uncurry (fun z z' => (N : ℝ) * ∫ u, V z u * V z' u ∂μ) p / ((N : ℝ) * (w * m)) := rfl
    rw [this]; exact hΓm.div_const _
  have hGmean : ∀ z, (N : ℝ) * ∫ z', (N : ℝ) * (∫ u, V z u * V z' u ∂μ) / ((N : ℝ) * (w * m)) ∂μ
      ≤ 1 * logScale N ^ 0 := fun z => by
    rw [integral_div, pow_zero, mul_one]
    have hI := hΓmean z
    have key : (N : ℝ) * ((N : ℝ) * (m * m) / ((N : ℝ) * (w * m))) = (N : ℝ) * m / w := by
      field_simp
    calc (N : ℝ) * ((∫ z', (N : ℝ) * (∫ u, V z u * V z' u ∂μ) ∂μ) / ((N : ℝ) * (w * m)))
        ≤ (N : ℝ) * (((N : ℝ) * (m * m)) / ((N : ℝ) * (w * m))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hI hD.le) hNpos.le
      _ = (N : ℝ) * m / w := key
      _ ≤ 1 := (div_le_one hw).2 hratio
  obtain ⟨remG, _, GG, hGGm, hGGμ, hGG⟩ := h2 N hN2' hN2 μ
    (fun z z' => (N : ℝ) * (∫ u, V z u * V z' u ∂μ) / ((N : ℝ) * (w * m))) hGm (fun z z' => ⟨hG0 z z', hG1 z z'⟩) hGmean
  have hL : 1 ≤ logScale N := eib_L_ge_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hθ0 : (0:ℝ) ≤ (N : ℝ) ^ (100315 * eta) := Real.rpow_nonneg hNpos.le _
  have hC12 : C1 ≤ C1 + C2 := by linarith
  have hC22 : C2 ≤ C1 + C2 := by linarith
  have hw2 : (0:ℝ) < 2 * w := by linarith
  refine ⟨GV ∩ GG, hGVm.inter hGGm, ?_, ?_⟩
  · rw [Set.compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hGVμ hGGμ).trans ?_)
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by ring)
  · intro Z hZ
    obtain ⟨hZV, hZG⟩ := hZ
    obtain ⟨cV, sV⟩ := hGV Z hZV
    obtain ⟨cG, sG⟩ := hGG Z hZG
    refine ⟨remV Z, remG Z, ?_, ?_, fun i => ⟨?_, ?_⟩⟩
    · exact cV.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC12 hθ0) (pow_nonneg hL0 _))
    · exact cG.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC22 hθ0) (pow_nonneg hL0 _))
    · have hs := trp_sum_scale (univ.filter (fun j => j ≠ i ∧ j ∉ remV Z))
        (fun j => V (Z i) (Z j)) (fun j => V (Z i) (Z j) / (2 * w)) (2 * w) _ hw2
        (fun j => by field_simp) (sV i)
      calc _ ≤ 2 * w * (C1 * logScale N ^ K₁) := hs
        _ ≤ 2 * w * ((C1 + C2) * logScale N ^ K₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC12 (pow_nonneg hL0 K₁)) hw2.le
        _ = 2 * w * (C1 + C2) * logScale N ^ K₁ := by ring
    · have hs := trp_sum_scale (univ.filter (fun j => j ≠ i ∧ j ∉ remG Z))
        (fun j => (N : ℝ) * ∫ u, V (Z i) u * V (Z j) u ∂μ)
        (fun j => (N : ℝ) * (∫ u, V (Z i) u * V (Z j) u ∂μ) / ((N : ℝ) * (w * m))) ((N : ℝ) * (w * m)) _ hD
        (fun j => by field_simp) (sG i)
      calc _ ≤ (N : ℝ) * (w * m) * (C2 * logScale N ^ K₂) := hs
        _ ≤ (N : ℝ) * (w * m) * ((C1 + C2) * logScale N ^ K₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC22 (pow_nonneg hL0 K₂)) hD.le
        _ = N * (w * m) * (C1 + C2) * logScale N ^ K₂ := by ring

/-- The likelihood scale is the power `N^{100315 η}`. -/
theorem trp_LS (N : ℕ) : likelihoodScale N = (N : ℝ) ^ (100315 * eta) := by
  rw [likelihoodScale_eq]; unfold powScale; norm_num

set_option maxHeartbeats 800000 in
/-- **K3 (row tests).** Outside a set `D` of card `≤ C L^m p` (`p = N^{100315 η}`), for every `i`:
`∑_{j∉D, j≠i} V(Z i, Z j) ≤ C L^m w` and `∑_{l∉D} Γ(Z i, Z l) ≤ C L^m N w |q| h² ε^{-δ}`, `δ = 1/10000`. -/
theorem trp_tests (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a CK : ℝ) (ha : 0 < a) (hC : 0 ≤ CK) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (I : Step N) (back : Bool) (K : Pos → Pos) (g : Phase → Phase → ℝ),
        TrpHyp I E T CK K g →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G,
          ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ i : Fin N,
            (∑ j ∈ (Finset.univ \ D).erase i,trpV I E χ K back g (Z i) (Z j) ≤ C * logScale N ^ m * trpW I E) ∧
            (∑ l ∈ Dᶜ, trpGram I E χ K back g (Z i) (Z l) ≤
              C * logScale N ^ m * N * trpW I E * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)))) := by
  obtain ⟨CV, hCV, mV, N₀V, hV⟩ := trp_sup χ hχ T pad Cf cf CK hC
  obtain ⟨CM, hCM, N₀M, hM⟩ := trp_meanK χ hχ T pad Cf cf CK hC
  obtain ⟨Co, hCo, K₁, K₂, N₀R, hR⟩ := trp_rows_abs a ha
  obtain ⟨N₁, hN₁⟩ := trp_ratio CM CV hCM hCV
  have hθ : (0:ℝ) < 100315 * eta := by norm_num [eta]
  have hpow : ∀ᶠ n : ℕ in Filter.atTop, (1 / a) ≤ (n : ℝ) ^ (100315 * eta) :=
    ((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / a)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.1 hpow
  refine ⟨2 * CV * Co + CV * CM * (Co + 1) + 2 * Co, by
      have h1 := mul_pos hCV hCo
      have h2 := mul_pos (mul_pos hCV hCM) (show (0:ℝ) < Co + 1 by linarith)
      linarith, mV + K₁ + K₂, max (max N₀V N₀M) (max (max N₀R N₁) (max N₃ 2)), ?_⟩
  intro E hE hT N hN hN2 I back K g hH
  have hN1 : N₀V ≤ N := by omega
  have hNM : N₀M ≤ N := by omega
  have hNR : N₀R ≤ N := by omega
  have hNR1 : N₁ ≤ N := by omega
  have hN3 : N₃ ≤ N := by omega
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have ht : I.InTime E.T := by rw [hT]; exact hH.time
  have hβ : BetaRange E.β := hE.beta
  have hε0 : 0 < E.ε N := Real.rpow_pos_of_pos hN0 _
  have hε1 : E.ε N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1r (by linarith [hβ.1])
  have hL : 1 ≤ logScale N := eib_L_ge_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hq : 0 < |charge N| := abs_pos.2 (by unfold charge; exact inv_ne_zero hN0.ne')
  have hh0 : 0 < I.h := by rw [hH.inner.1]; unfold scH powScale; exact Real.rpow_pos_of_pos hN0 _
  have hrs0 : 0 < trpRs E N := by
    unfold trpRs powScale; exact mul_pos hε0 (Real.rpow_pos_of_pos hN0 _)
  have hrsε : trpRs E N ≤ E.ε N := by
    unfold trpRs powScale
    exact mul_le_of_le_one_right hε0.le (Real.rpow_le_one_of_one_le_of_nonpos hN1r (by norm_num [eta]))
  have hW : 0 < trpW I E := by
    unfold trpW
    exact mul_pos (mul_pos (mul_pos hq hh0) (inv_pos.2 (pow_pos hε0 2))) (Real.rpow_pos_of_pos (div_pos hε0 hrs0) _)
  have hX : (1:ℝ) ≤ logScale N ^ mV := one_le_pow₀ hL
  obtain ⟨MB, hMB⟩ := trpM_bounded hE ht hχ back hH.kernel hC hε0 hε1 hrs0 hrsε hH.bound
  have hVb : ∀ z z', trpV I E χ K back g z z' ≤ CV * logScale N ^ mV * trpW I E :=
    fun z z' => hV E hE hT N hN1 hN2 I back K g hH z z'
  have hMm : ∀ t z, ∫ w, ‖trpM I E χ K back g t z w‖ ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      ≤ CM * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) :=
    fun t z => hM E hE hT N hNM hN2 I back K g hH t z
  have hCMv : 0 ≤ CM * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) :=
    mul_nonneg (mul_nonneg hCM.le hq.le) (Real.rpow_nonneg hε0.le _)
  have hCMp : 0 < CM * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) :=
    mul_pos (mul_pos hCM hq) (Real.rpow_pos_of_pos hε0 _)
  have hμ : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
    (dns_markLaw_facts hE.data.toDensData _ (miss_padded hE ht (miss_from_mem ht back))).1
  have hmean := trp_V_mean hE ht hχ hH _ MB hCMv hMB hMm
  have hm0 : 0 < I.h * ((CM * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * I.h) :=
    mul_pos hh0 (mul_pos hCMp hh0)
  have hwpos : 0 < CV * logScale N ^ mV * trpW I E :=
    mul_pos (mul_pos hCV (pow_pos (by linarith) _)) hW
  have hratio : (N : ℝ) * (I.h * ((CM * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * I.h))
      ≤ CV * logScale N ^ mV * trpW I E := by
    have h := hN₁ N hNR1 hN2 I E hβ hH.inner (logScale N ^ mV) hX
    have e : (N : ℝ) * (I.h * ((CM * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * I.h))
        = (N : ℝ) * (CM * |charge N| * (I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)))) := by ring
    rw [e]
    exact h
  have hnn : ∀ z z', 0 ≤ trpV I E χ K back g z z' := fun z z' =>
    mul_nonneg hh0.le (integral_nonneg fun t => norm_nonneg _)
  have hmeas : Measurable (Function.uncurry fun z z' => trpV I E χ K back g z z') :=
    trp_V_meas hE ht hχ hH.meas
  have hmean : ∀ z, ∫ z', trpV I E χ K back g z z' ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      ≤ I.h * ((CM * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * I.h) := fun z =>
    trp_V_mean hE ht hχ hH _ MB hCMv hMB hMm z
  obtain ⟨G, hGm, hGμ, hGZ⟩ := @hR N hNR hN2 (RepulsiveChaos.markLaw E.f (I.from' back)) hμ
    (trpV I E χ K back g) (CV * logScale N ^ mV * trpW I E)
    (I.h * ((CM * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * I.h))
    hmeas hnn hVb (fun z z' => (trp_V_symm hH z z').symm) hmean hwpos hm0 hratio
  refine ⟨G, ⟨hGm, ?_⟩, ?_⟩
  · show (Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw E.f (I.from' back)) Gᶜ
      ≤ ENNReal.ofReal (1 * Real.exp (-a * likelihoodScale N))
    refine hGμ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [trp_LS N, one_mul]
    have hp : 1 ≤ a * (N : ℝ) ^ (100315 * eta) := by
      have h2 := mul_le_mul_of_nonneg_left (hN₃ N hN3) ha.le
      rw [mul_one_div_cancel ha.ne'] at h2
      exact h2
    set p := (N : ℝ) ^ (100315 * eta) with hpdef
    have hy : 2 ≤ Real.exp (a * p) := by linarith [Real.add_one_le_exp (a * p)]
    have hx : Real.exp (-(2 * a) * p) = Real.exp (-a * p) * Real.exp (-a * p) := by
      rw [← Real.exp_add]; congr 1; ring
    have hxy : Real.exp (-a * p) * Real.exp (a * p) = 1 := by
      rw [← Real.exp_add, show -a * p + a * p = 0 by ring, Real.exp_zero]
    have hx0 : 0 < Real.exp (-a * p) := Real.exp_pos _
    have h2x : 2 * Real.exp (-a * p) ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left hy hx0.le, hxy]
    rw [hx]
    calc 2 * (Real.exp (-a * p) * Real.exp (-a * p)) = (2 * Real.exp (-a * p)) * Real.exp (-a * p) := by ring
      _ ≤ 1 * Real.exp (-a * p) := mul_le_mul_of_nonneg_right h2x hx0.le
      _ = Real.exp (-a * p) := one_mul _
  · intro Z hZ
    obtain ⟨DV, DG, cV, cG, hrow⟩ := hGZ Z hZ
    have hLM1 : logScale N ^ K₁ ≤ logScale N ^ (mV + K₁ + K₂) := pow_le_pow_right₀ hL (by omega)
    have hLM2 : logScale N ^ K₂ ≤ logScale N ^ (mV + K₁ + K₂) := pow_le_pow_right₀ hL (by omega)
    have hLmK : logScale N ^ mV * logScale N ^ K₁ ≤ logScale N ^ (mV + K₁ + K₂) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hL (by omega)
    have hLmK2 : logScale N ^ mV * logScale N ^ K₂ ≤ logScale N ^ (mV + K₁ + K₂) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hL (by omega)
    have hLm : logScale N ^ mV ≤ logScale N ^ (mV + K₁ + K₂) := pow_le_pow_right₀ hL (by omega)
    have hθ0 : 0 ≤ (N : ℝ) ^ (100315 * eta) := Real.rpow_nonneg hN0.le _
    have hLM0 : 0 ≤ logScale N ^ (mV + K₁ + K₂) := pow_nonneg hL0 _
    have h1 := mul_pos hCV hCo
    have h2 := mul_pos (mul_pos hCV hCM) (show (0:ℝ) < Co + 1 by linarith)
    have hC2 : 2 * Co ≤ 2 * CV * Co + CV * CM * (Co + 1) + 2 * Co := by linarith
    have hCc : 2 * CV * Co ≤ 2 * CV * Co + CV * CM * (Co + 1) + 2 * Co := by linarith
    have hPC : CV * CM * (Co + 1) ≤ 2 * CV * Co + CV * CM * (Co + 1) + 2 * Co := by linarith
    have h2CV : 0 ≤ 2 * CV * Co := by linarith
    have hgp := trp_gram_props (RepulsiveChaos.markLaw E.f (I.from' back)) (trpV I E χ K back g)
      hmeas _ _ (N : ℝ) hnn hVb (fun z z' => (trp_V_symm hH z z').symm) hmean hN0.le hwpos.le hm0.le
    refine ⟨DV ∪ DG, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [trp_LS N]
      have hcard : ((DV ∪ DG).card : ℝ) ≤ DV.card + DG.card := by
        exact_mod_cast Finset.card_union_le DV DG
      have e1 : Co * (N : ℝ) ^ (100315 * eta) * logScale N ^ K₁
          ≤ Co * (N : ℝ) ^ (100315 * eta) * logScale N ^ (mV + K₁ + K₂) :=
        mul_le_mul_of_nonneg_left hLM1 (mul_nonneg hCo.le hθ0)
      have e2 : Co * (N : ℝ) ^ (100315 * eta) * logScale N ^ K₂
          ≤ Co * (N : ℝ) ^ (100315 * eta) * logScale N ^ (mV + K₁ + K₂) :=
        mul_le_mul_of_nonneg_left hLM2 (mul_nonneg hCo.le hθ0)
      calc ((DV ∪ DG).card : ℝ) ≤ DV.card + DG.card := hcard
        _ ≤ Co * (N : ℝ) ^ (100315 * eta) * logScale N ^ K₁
              + Co * (N : ℝ) ^ (100315 * eta) * logScale N ^ K₂ := add_le_add cV cG
        _ ≤ Co * (N : ℝ) ^ (100315 * eta) * logScale N ^ (mV + K₁ + K₂)
              + Co * (N : ℝ) ^ (100315 * eta) * logScale N ^ (mV + K₁ + K₂) := add_le_add e1 e2
        _ = (2 * Co) * ((N : ℝ) ^ (100315 * eta) * logScale N ^ (mV + K₁ + K₂)) := by ring
        _ ≤ (2 * CV * Co + CV * CM * (Co + 1) + 2 * Co) * ((N : ℝ) ^ (100315 * eta) * logScale N ^ (mV + K₁ + K₂)) :=
          mul_le_mul_of_nonneg_right hC2 (mul_nonneg hθ0 hLM0)
        _ = (2 * CV * Co + CV * CM * (Co + 1) + 2 * Co) * logScale N ^ (mV + K₁ + K₂) * (N : ℝ) ^ (100315 * eta) := by ring
    · have hsubV : ((Finset.univ \ (DV ∪ DG)).erase i) ⊆ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ DV) := by
        intro j hj
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          not_or] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hj.1, hj.2.1⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsubV (fun j _ _ => hnn _ _)).trans ((hrow i).1.trans ?_)
      calc 2 * (CV * logScale N ^ mV * trpW I E) * Co * logScale N ^ K₁
          = (2 * CV * Co) * (logScale N ^ mV * logScale N ^ K₁) * trpW I E := by ring
        _ ≤ (2 * CV * Co) * logScale N ^ (mV + K₁ + K₂) * trpW I E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLmK h2CV) hW.le
        _ ≤ (2 * CV * Co + CV * CM * (Co + 1) + 2 * Co) * logScale N ^ (mV + K₁ + K₂) * trpW I E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCc hLM0) hW.le
    · have hsubG : (DV ∪ DG)ᶜ ⊆ insert i (Finset.univ.filter (fun j => j ≠ i ∧ j ∉ DG)) := by
        intro j hj
        simp only [Finset.mem_compl, Finset.mem_union, not_or] at hj
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr ⟨hji, hj.2⟩
      have hi : i ∉ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ DG) := by simp
      have hYP : 0 ≤ (N : ℝ) * trpW I E * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)))
          * (CV * CM) := by
        have := mul_pos (mul_pos hCV hCM) hW
        have hq2 : 0 ≤ (N : ℝ) * trpW I E * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))) :=
          mul_nonneg (mul_nonneg hN0.le hW.le) (mul_nonneg (mul_nonneg hq.le (sq_nonneg _))
            (Real.rpow_nonneg hε0.le _))
        exact mul_nonneg hq2 (mul_pos hCV hCM).le
      have hY0 : 0 ≤ (N : ℝ) * trpW I E * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))) := by
        exact mul_nonneg (mul_nonneg hN0.le hW.le) (mul_nonneg (mul_nonneg hq.le (sq_nonneg _))
          (Real.rpow_nonneg hε0.le _))
      calc ∑ l ∈ (DV ∪ DG)ᶜ, trpGram I E χ K back g (Z i) (Z l)
          ≤ ∑ l ∈ insert i (Finset.univ.filter (fun j => j ≠ i ∧ j ∉ DG)), trpGram I E χ K back g (Z i) (Z l) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubG (fun j _ _ => hgp.2.1 _ _)
        _ = trpGram I E χ K back g (Z i) (Z i)
              + ∑ l ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ DG), trpGram I E χ K back g (Z i) (Z l) :=
            Finset.sum_insert hi
        _ ≤ (N : ℝ) * (CV * logScale N ^ mV * trpW I E * (I.h * ((CM * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * I.h)))
              + (N : ℝ) * (CV * logScale N ^ mV * trpW I E * (I.h * ((CM * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * I.h)))
                * Co * logScale N ^ K₂ :=
            add_le_add (hgp.2.2.1 (Z i) (Z i)) (hrow i).2
        _ = ((N : ℝ) * trpW I E * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))) * (CV * CM))
              * (logScale N ^ mV + Co * (logScale N ^ mV * logScale N ^ K₂)) := by ring
        _ ≤ ((N : ℝ) * trpW I E * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))) * (CV * CM))
              * ((1 + Co) * logScale N ^ (mV + K₁ + K₂)) := by
            apply mul_le_mul_of_nonneg_left _ hYP
            have := mul_le_mul_of_nonneg_left hLmK2 hCo.le
            linarith
        _ = ((N : ℝ) * trpW I E * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))) * (CV * CM * (Co + 1)))
              * logScale N ^ (mV + K₁ + K₂) := by ring
        _ ≤ ((N : ℝ) * trpW I E * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))) *
              (2 * CV * Co + CV * CM * (Co + 1) + 2 * Co)) * logScale N ^ (mV + K₁ + K₂) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPC hY0) hLM0
        _ = (2 * CV * Co + CV * CM * (Co + 1) + 2 * Co) * logScale N ^ (mV + K₁ + K₂) * (N : ℝ) * trpW I E
              * (|charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))) := by ring

end ChaosF.Proofs
