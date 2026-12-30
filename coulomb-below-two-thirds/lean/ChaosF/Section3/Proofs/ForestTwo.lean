module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.ForestTwoSum
public import ChaosF.Section3.Proofs.ForestTwoDet
public import ChaosF.Section3.Proofs.ForestOne
public import ChaosF.Section3.Proofs.VisitCountsDisc
public import ChaosF.Section3.Proofs.ForestTwoMean

/-! # The second forest estimate (`fo_two`) and the two forest estimates (`forest_counts_proof`) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

lemma fo2_logScale_ge (X : ℝ) : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → X ≤ logScale N := by
  refine ⟨⌈Real.exp X⌉₊, fun N hN => ?_⟩
  rw [fo_logScale]
  have h1 : Real.exp X ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h2 : Real.exp X ≤ 2 * N := by linarith
  have := Real.log_le_log (Real.exp_pos X) h2
  rwa [Real.log_exp] at this

lemma fo2_nl_le (m N : ℕ) (hN : 2 ≤ N) :
    ((Nat.log 2 (N ^ (m + 2)) + 1 : ℕ) : ℝ) ≤ (2 * (m : ℝ) + 5) * logScale N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ logScale N := by
    rw [fo_logScale, show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith
  have h1 : (Nat.log 2 (N ^ (m + 2)) : ℝ) ≤ 2 * Real.log (((N ^ (m + 2) : ℕ)) : ℝ) :=
    fo1_log2_le _ (Nat.one_le_pow _ _ (by omega))
  have h2 : Real.log (((N ^ (m + 2) : ℕ)) : ℝ) = ((m : ℝ) + 2) * Real.log N := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  have h3 : Real.log (N : ℝ) ≤ logScale N := by
    rw [fo_logScale]; exact Real.log_le_log hN0 (by linarith)
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  push_cast
  nlinarith

lemma fo2_U_ge (N l : ℕ) : sc (-(v2 EStar) * eP) N / 2 ≤ fo2_U N l := by
  unfold fo2_U
  have h0 : 0 ≤ sc (-(v2 EStar) * eP) N / 2 := div_nonneg (fo2_sc_nonneg _ _) (by norm_num)
  exact le_mul_of_one_le_left h0 (one_le_pow₀ (by norm_num))

/-- The exponent of the bound of one `fo_two` event, after summing the types. -/
lemma fo2_exponent (m m₀ : ℕ) (k lik L a c γ lc : ℝ) (ha : 0 < a) (hk : 0 ≤ k) (hkl : lik ≤ k)
    (hL0 : 0 ≤ L) (hc : 0 < c) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4)
    (hγ2 : γ * (14 * (m : ℝ) + 38) ≤ c / (16 * ((m₀ : ℝ) + 1)))
    (hlc : lc ≤ (14 * (m : ℝ) + 37) * L)
    (hLa : a + 5 ≤ c * L / (16 * ((m₀ : ℝ) + 1))) :
    k + γ * k * lc + 2 * k + (γ * k * L + 2 * (γ * k) +
      k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * L / 2)) ≤ -(a + 1) * lik := by
  have hM : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
  have hγk : 0 ≤ γ * k := mul_nonneg hγ0 hk
  set X : ℝ := c / (16 * ((m₀ : ℝ) + 1)) with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have e1 : γ * k * lc ≤ γ * k * ((14 * (m : ℝ) + 37) * L) := mul_le_mul_of_nonneg_left hlc hγk
  have e2 : γ * (14 * (m : ℝ) + 38) * (k * L) ≤ X * (k * L) :=
    mul_le_mul_of_nonneg_right hγ2 (mul_nonneg hk hL0)
  have e3 : k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * L / 2) =
      k / 4 - 2 * X * (k * L) := by
    rw [hX]; field_simp; ring
  have e4 : 2 * (γ * k) ≤ k / 2 := by nlinarith
  have hXL : (a + 5) * k ≤ X * L * k := by
    have := mul_le_mul_of_nonneg_right hLa hk
    have h' : c * L / (16 * ((m₀ : ℝ) + 1)) = X * L := by rw [hX]; ring
    rw [h'] at this; linarith
  have hlik : (a + 1) * lik ≤ (a + 1) * k := mul_le_mul_of_nonneg_left hkl (by linarith)
  rw [e3]
  nlinarith [e1, e2, e4, hXL, hlik]

/-- Step F-input: a configuration is bad only if it lies in the union over the types. -/
lemma fo2_bad_in (μ₁ : Measure Phase) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m m₀ : ℕ)
    (K β k Λ γ : ℝ) (hN : 2 ≤ N) (hk : 0 ≤ k) (hΛ : 0 ≤ Λ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4)
    (γf : VisitTest → VisitTest)
    (hγf : ∀ τ : VisitTest, ForestTube N EStar K τ.U m τ → sc (-(v2 EStar) * eP) N / 2 ≤ τ.U →
        τ.U ≤ (N : ℝ) ^ m → γf τ ∈ fo_Gam N m EStar K τ.U ∧
          ∀ (φ' : ℝ → ℝ → Phase → Phase) (s₀ u : ℝ) (z : Phase),
            τ.Hit φ' s₀ K u z → (γf τ).Hit φ' s₀ (K + 1) u z)
    (wf : Pos → Pos)
    (hwf : ∀ v : Pos, ‖v‖ ≤ (N : ℝ) ^ m → wf v ∈ fo_Vg N m ∧
        ∀ g ∈ Icc cStar EStar, ‖v - wf v‖ ≤ sc (-(v1 g) * eP) N)
    (Z : Config N)
    (hZ : ∃ (lists : ℕ → Finset VisitTest) (S R : Finset (Fin N)) (Aux : Finset Pos) (n : ℕ)
        (T : Fin n → Finset (Fin N)),
        ForestLists N β k m K Λ lists ∧ IsBuilt φ t₀ Z m₀ m K lists S R Aux T ∧
          k / 2 ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ k ∧ (R.card : ℝ) + (Aux.card : ℝ) ≤ γ * k) :
    Z ∈ ⋃ ty ∈ fo2_Ty N m (Nat.log 2 (N ^ (m + 2)) + 1) m₀ K β k Λ γ,
      {Z | fo2_Ev μ₁ φ t₀ N m₀ K (Nat.log 2 (N ^ (m + 2)) + 1) ty.1 ty.2.1 ty.2.2.1 ty.2.2.2 Z} := by
  obtain ⟨lists, S, R, Aux, n, T, hL, hB, hS1, hS2, hRA⟩ := hZ
  set nl := Nat.log 2 (N ^ (m + 2)) + 1 with hnl_def
  have hnl : ∀ l, nl ≤ l → (N : ℝ) ^ m < fo2_U N l := fun l hl => fo2_nl N m nl hN le_rfl l hl
  obtain ⟨σ, W, hWsub, hWcard, hfam, hSc, hnS, hEv⟩ :=
    fo2_det μ₁ φ t₀ N m m₀ nl K β k Λ γf hγf wf hwf hnl lists hL Z S R Aux n T hB
  have hRk : (R.card : ℝ) ≤ γ * k := by
    have : (Aux.card : ℝ) ≥ 0 := Nat.cast_nonneg _
    linarith
  have hWk : (W.card : ℝ) ≤ γ * k := by
    have h1 : (W.card : ℝ) ≤ (Aux.card : ℝ) := by exact_mod_cast hWcard
    linarith
  have hnk : (n : ℝ) ≤ k := by
    have h1 : (n : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hnS
    linarith
  have hty : (σ, W, R.card, n) ∈ fo2_Ty N m nl m₀ K β k Λ γ := by
    unfold fo2_Ty
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 (fun l => hfam l), ?_⟩, ?_⟩
    · refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hWsub, hWk⟩, ?_⟩
      refine Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩
      · have : R.card ≤ ⌊γ * k⌋₊ := Nat.le_floor hRk
        show R.card < ⌊γ * k⌋₊ + 1
        omega
      · have : n ≤ ⌊k⌋₊ := Nat.le_floor hnk
        show n < ⌊k⌋₊ + 1
        omega
    · show k / 2 - γ * k ≤ (n : ℝ) * (m₀ : ℝ)
      have h1 : (S.card : ℝ) ≤ (R.card : ℝ) + (n : ℝ) * (m₀ : ℝ) := by
        have : S.card ≤ R.card + n * m₀ := hSc
        exact_mod_cast this
      linarith
  exact Set.mem_iUnion₂.2 ⟨(σ, W, R.card, n), hty, hEv⟩

lemma fo2_lik_one (N : ℕ) (hN : 1 ≤ N) : 1 ≤ likelihoodScale N := by
  unfold likelihoodScale
  exact Real.one_le_rpow (by exact_mod_cast hN) (by unfold eta; norm_num)

/-- The second forest estimate with the constant `γ` depending only on `m, m₀`. -/
theorem fo_two (T pad Cf cf : ℝ) (m m₀ : ℕ) : ∃ γ : ℝ, 0 < γ ∧ ∀ a K C₁ Λ₀ : ℝ, 0 < a → 0 < K →
    1 ≤ C₁ → 0 < Λ₀ → ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ ∈ Icc 0 T, ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (RepulsiveChaos.productLaw f t₀ N) G ∧
          ∀ Z ∈ G, ForestOK₂ φ t₀ β k Z m m₀ K (Λ₀ * logScale N ^ m) γ := by
  obtain ⟨κ₂, hκ₂, hmean⟩ := fo2_mean
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = κ₂ * eP := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; exact mul_pos hκ₂ fo1_eP
  have hM : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = c / (16 * ((m₀ : ℝ) + 1) * (14 * (m : ℝ) + 38)) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hXdef]; positivity
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = min (1 / 4) X := ⟨_, rfl⟩
  have hγpos : 0 < γ := by rw [hγdef]; exact lt_min (by norm_num) hX0
  have hγ0 : 0 ≤ γ := hγpos.le
  have hγ1 : γ ≤ 1 / 4 := by rw [hγdef]; exact min_le_left _ _
  have hγ2 : γ * (14 * (m : ℝ) + 38) ≤ c / (16 * ((m₀ : ℝ) + 1)) := by
    have h1 : γ ≤ X := by rw [hγdef]; exact min_le_right _ _
    have h2 : X * (14 * (m : ℝ) + 38) = c / (16 * ((m₀ : ℝ) + 1)) := by
      rw [hXdef]; field_simp
    calc γ * (14 * (m : ℝ) + 38) ≤ X * (14 * (m : ℝ) + 38) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := h2
  refine ⟨γ, hγpos, fun a K C₁ Λ₀ ha hK hC₁ hΛ => ?_⟩
  obtain ⟨N₁, hN₁⟩ := fl_polylog (m + 2) (2 * (14 * (m : ℝ) + 37) * (2 * (m : ℝ) + 5) * Λ₀)
    (mul_nonneg (by positivity) hΛ.le) (1 / 100) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := fo2_logScale_ge (((a + 5) * (16 * ((m₀ : ℝ) + 1)) + 2 * ((m₀ : ℝ) + 1)) / c)
  obtain ⟨N₃, hN₃⟩ := fo2_setup K hK m
  obtain ⟨N₀m, hmeanN⟩ := hmean T pad Cf cf K C₁ Λ₀ hK hC₁ hΛ m m₀
  refine ⟨N₀m + N₃ + N₁ + N₂, fun β hβ f hf φ hφ N hN hN2 t₀ ht k hk1 hk2 => ?_⟩
  have hNm : N₀m ≤ N := by omega
  have hNs : N₃ ≤ N := by omega
  have hN1 : N₁ ≤ N := by omega
  have hNL : N₂ ≤ N := by omega
  have hlik1 : 1 ≤ likelihoodScale N := fo2_lik_one N (by omega)
  have hk0 : 0 ≤ k := (zero_le_one.trans hlik1).trans hk1
  obtain ⟨hprob, hprodEq⟩ :=
    dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht)
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) := hprob
  have hprodN : RepulsiveChaos.productLaw f t₀ N =
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t₀) := hprodEq N
  obtain ⟨γf, wf, hγf, hwf⟩ := hN₃ N hNs
  have hL : ((a + 5) * (16 * ((m₀ : ℝ) + 1)) + 2 * ((m₀ : ℝ) + 1)) / c ≤ logScale N := hN₂ N hNL
  have hL0 : 0 ≤ logScale N := by
    rw [fo_logScale]
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hcL : (a + 5) * (16 * ((m₀ : ℝ) + 1)) + 2 * ((m₀ : ℝ) + 1) ≤ c * logScale N := by
    have h1 : c * (((a + 5) * (16 * ((m₀ : ℝ) + 1)) + 2 * ((m₀ : ℝ) + 1)) / c) =
        (a + 5) * (16 * ((m₀ : ℝ) + 1)) + 2 * ((m₀ : ℝ) + 1) := by field_simp
    have h2 := mul_le_mul_of_nonneg_left hL hc.le
    linarith
  have hLc : 2 * ((m₀ : ℝ) + 1) ≤ c * logScale N := by nlinarith
  have hLa : a + 5 ≤ c * logScale N / (16 * ((m₀ : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hΛL : 0 ≤ Λ₀ * logScale N ^ m := mul_nonneg hΛ.le (pow_nonneg hL0 _)
  have hlc : Real.log (fo2_c N m) ≤ (14 * (m : ℝ) + 37) * logScale N := fo2_log_c N m hN2
  have hnlR : ((Nat.log 2 (N ^ (m + 2)) + 1 : ℕ) : ℝ) ≤ (2 * (m : ℝ) + 5) * logScale N :=
    fo2_nl_le m N hN2
  set nl := Nat.log 2 (N ^ (m + 2)) + 1 with hnl
  have hF : ∀ l < nl, forestListSize β N k EStar (fo2_U N l) (Λ₀ * logScale N ^ m) ≤
      (Λ₀ * logScale N ^ m) * (2 * k * (N : ℝ) ^ (-(1 / 100 : ℝ))) := by
    intro l _hl
    have hlin : forestListSize β N k EStar (fo2_U N l) (Λ₀ * logScale N ^ m) =
        (Λ₀ * logScale N ^ m) * forestListSize β N k EStar (fo2_U N l) 1 := by
      unfold forestListSize; ring
    rw [hlin]
    exact mul_le_mul_of_nonneg_left (fo_size β hβ N (by omega) EStar
      ⟨by unfold cStar EStar; norm_num, le_refl _⟩ (fo2_U N l) k (fo2_U_ge N l) hk0) hΛL
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hFk : Real.log (fo2_c N m) * ((nl : ℝ) * ((Λ₀ * logScale N ^ m) *
      (2 * k * (N : ℝ) ^ (-(1 / 100 : ℝ))))) ≤ k := by
    have hP : (0 : ℝ) < (N : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hN0 _
    have hpoly := hN₁ N hN1 hN2
    rw [Real.rpow_neg hN0.le]
    have hnl0 : (0 : ℝ) ≤ nl := Nat.cast_nonneg _
    have hFnn : 0 ≤ (Λ₀ * logScale N ^ m) * (2 * k * ((N : ℝ) ^ (1 / 100 : ℝ))⁻¹) :=
      mul_nonneg hΛL (mul_nonneg (mul_nonneg (by norm_num) hk0) (inv_nonneg.2 hP.le))
    calc Real.log (fo2_c N m) * ((nl : ℝ) * ((Λ₀ * logScale N ^ m) *
            (2 * k * ((N : ℝ) ^ (1 / 100 : ℝ))⁻¹)))
        ≤ ((14 * (m : ℝ) + 37) * logScale N) * (((2 * (m : ℝ) + 5) * logScale N) *
            ((Λ₀ * logScale N ^ m) * (2 * k * ((N : ℝ) ^ (1 / 100 : ℝ))⁻¹))) :=
          mul_le_mul hlc (mul_le_mul_of_nonneg_right hnlR hFnn) (mul_nonneg hnl0 hFnn)
            (mul_nonneg (by positivity) hL0)
      _ = k * ((2 * (14 * (m : ℝ) + 37) * (2 * (m : ℝ) + 5) * Λ₀) * logScale N ^ (m + 2)) *
            ((N : ℝ) ^ (1 / 100 : ℝ))⁻¹ := by ring
      _ ≤ k * (N : ℝ) ^ (1 / 100 : ℝ) * ((N : ℝ) ^ (1 / 100 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hk0) (inv_nonneg.2 hP.le)
      _ = k := by rw [mul_assoc, mul_inv_cancel₀ hP.ne', mul_one]
  obtain ⟨U, hU⟩ : ∃ U : Set (Config N), U = ⋃ ty ∈ fo2_Ty N m nl m₀ K β k (Λ₀ * logScale N ^ m) γ,
      {Z | fo2_Ev (RepulsiveChaos.markLaw f t₀) φ t₀ N m₀ K nl ty.1 ty.2.1 ty.2.2.1 ty.2.2.2 Z} :=
    ⟨_, rfl⟩
  have hbad := fo2_bad_bound (RepulsiveChaos.markLaw f t₀) φ t₀ N m nl m₀ K β k
    (Λ₀ * logScale N ^ m) γ c ((Λ₀ * logScale N ^ m) * (2 * k * (N : ℝ) ^ (-(1 / 100 : ℝ))))
    hN2 hk0 hΛL hγ0 hγ1 hc hLc hF hFk (by
      intro σ hσ
      have hfam : ∀ l < nl, fo2_ext σ l ⊆ fo_Gam N m EStar K ((2 : ℝ) ^ l * (sc (-(v2 EStar) * eP) N / 2)) ∧
          ((fo2_ext σ l).card : ℝ) ≤ forestListSize β N k EStar ((2 : ℝ) ^ l * (sc (-(v2 EStar) * eP) N / 2))
            (Λ₀ * logScale N ^ m) ∧
          ((2 : ℝ) ^ l * (sc (-(v2 EStar) * eP) N / 2) ≤ (N : ℝ) ^ m ∨ fo2_ext σ l = ∅) := by
        intro l hl
        rw [fo2_ext_of_lt σ hl]
        exact fo2_fam_props N m K β k _ l hk0 hΛL (σ ⟨l, hl⟩) (hσ ⟨l, hl⟩)
      obtain ⟨b, hb1, hb2⟩ := hmeanN f hf φ hφ N hNm hN2 t₀ ht β hβ k hk1 hk2 (fo2_ext σ) nl le_rfl hfam
      refine ⟨b, hb1, ?_⟩
      have e : -c = -κ₂ * eP := by rw [hcdef]; ring
      rw [e]; exact hb2)
  rw [← hU] at hbad
  have hexp := fo2_exponent m m₀ k (likelihoodScale N) (logScale N) a c γ
    (Real.log (fo2_c N m)) ha hk0 hk1 hL0 hc hγ0 hγ1 hγ2 hlc hLa
  have hmeas : Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t₀) U ≤
      ENNReal.ofReal (Real.exp (-(a + 1) * likelihoodScale N)) := by
    refine hbad.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  refine ⟨(toMeasurable (Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t₀)) U)ᶜ, ?_, ?_⟩
  · unfold SampleGood
    rw [hprodN]
    refine ⟨(measurableSet_toMeasurable _ _).compl, ?_⟩
    rw [compl_compl, measure_toMeasurable, one_mul]
    exact hmeas
  · intro Z hZ
    have hZU : Z ∉ U := fun h => hZ (subset_toMeasurable _ _ h)
    unfold ForestOK₂
    intro lists hL' S R Aux n T hB hS1 hS2
    by_contra hcon
    push_neg at hcon
    apply hZU
    rw [hU]
    exact fo2_bad_in (RepulsiveChaos.markLaw f t₀) φ t₀ N m m₀ K β k (Λ₀ * logScale N ^ m) γ hN2
      hk0 hΛL hγ0 hγ1 γf hγf wf hwf Z ⟨lists, S, R, Aux, n, T, hL', hB, hS1, hS2, hcon⟩

/-- The two forest estimates, combined from `fo_one` and `fo_two`. -/
theorem forest_counts_proof (T pad Cf cf : ℝ) (m m₀ : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ a K C₁ Λ₀ : ℝ, 0 < a → 0 < K → 1 ≤ C₁ → 0 < Λ₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood a 1 (RepulsiveChaos.productLaw f t₀ N) G ∧ ∀ Z ∈ G,
          ForestOK₁ φ t₀ β k Z m m₀ K (Λ₀ * logScale N ^ m) C ∧
            ForestOK₂ φ t₀ β k Z m m₀ K (Λ₀ * logScale N ^ m) γ := by
  obtain ⟨γ, hγ, hfo2⟩ := fo_two T pad Cf cf m m₀
  refine ⟨γ, hγ, fun a K C₁ Λ₀ ha hK hC₁ hΛ => ?_⟩
  obtain ⟨C, hC, N₁, hfo1⟩ := fo_one T pad Cf cf m m₀ a K C₁ Λ₀ ha hK hC₁ hΛ
  obtain ⟨N₂, hfo2'⟩ := hfo2 a K C₁ Λ₀ ha hK hC₁ hΛ
  refine ⟨C, hC, N₁ + N₂, fun β hβ f hf φ hφ N hN hN2 t₀ ht k hk1 hk2 => ?_⟩
  obtain ⟨G₁, hG₁, hG₁Z⟩ := hfo1 β hβ f hf φ hφ N (by omega) hN2 t₀ ht k hk1 hk2
  obtain ⟨G₂, hG₂, hG₂Z⟩ := hfo2' β hβ f hf φ hφ N (by omega) hN2 t₀ ht k hk1 hk2
  refine ⟨G₁ ∩ G₂, ⟨?_, ?_⟩, fun Z hZ => ⟨hG₁Z Z hZ.1, hG₂Z Z hZ.2⟩⟩
  · unfold SampleGood at hG₁ hG₂
    exact hG₁.1.inter hG₂.1
  · unfold SampleGood at hG₁ hG₂
    obtain ⟨-, hb1⟩ := hG₁
    obtain ⟨-, hb2⟩ := hG₂
    have hlik1 : 1 ≤ likelihoodScale N := fo2_lik_one N (by omega)
    have hexp2 : 2 ≤ Real.exp (likelihoodScale N) := by
      have := Real.add_one_le_exp (likelihoodScale N)
      linarith
    have e : Real.exp (-a * likelihoodScale N) =
        Real.exp (-(a + 1) * likelihoodScale N) * Real.exp (likelihoodScale N) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [compl_inter]
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add hb1 hb2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), e]
    apply ENNReal.ofReal_le_ofReal
    have hpos := Real.exp_pos (-(a + 1) * likelihoodScale N)
    nlinarith

end ChaosF.Proofs
