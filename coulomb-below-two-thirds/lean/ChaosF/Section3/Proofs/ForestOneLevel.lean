module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.ForestOneLevelAux

/-! # The forest estimate at one level (`fo_level`) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal
open ChaosF S3 VisitTest

namespace ChaosF.Proofs

/-- The mean-bound hypothesis of `fo_mean`, with the radius `Kr` and the test parameter `m'`. -/
abbrev FlMeanBd (T pad Cf cf Kr : ℝ) (m' m₀ : ℕ) (κ Cm : ℝ) (N₀ : ℕ) : Prop :=
  ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
    ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ t₀ ∈ Icc 0 T, ∀ β : ℝ, BetaRange β → ∀ g ∈ Icc cStar EStar, ∀ U₂ k Λ : ℝ,
    0 < U₂ → 0 ≤ k → 0 ≤ Λ → ∀ σ : Finset VisitTest,
    (∀ τ ∈ σ, FoTest φ t₀ N m' g Kr U₂ τ) → (σ.card : ℝ) ≤ forestListSize β N k g U₂ Λ →
    ∀ V : Finset Pos, ∀ n < m₀,
      (N : ENNReal) ^ (n + 1) * (Measure.pi fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
        (fo_E φ t₀ N Kr g σ V n) ≤
      ENNReal.ofReal (Cm * V.card * Λ * (k / likelihoodScale N) * sc ((2 * cStar - g - κ) * eP) N)

/-- The constant `C` with `a + C₂ ≤ e C / 4`. -/
lemma fl_choose (a C₂ e : ℝ) (he : 0 < e) : ∃ C : ℝ, 1 ≤ C ∧ a + C₂ ≤ e * C / 4 := by
  refine ⟨max 1 (4 * (a + C₂) / e), le_max_left _ _, ?_⟩
  have h : 4 * (a + C₂) / e ≤ max 1 (4 * (a + C₂) / e) := le_max_right _ _
  rw [div_le_iff₀ he] at h
  nlinarith

/-- The good event of one grid type, from `fo_tail`. -/
lemma fl_type (T pad Cf cf : ℝ) (m m₀ : ℕ) (K κ Cm C₁ : ℝ) (N₀ : ℕ)
    (hmean : FlMeanBd T pad Cf cf (K + 1) (m + 2) m₀ κ Cm N₀)
    (f : ℝ → Phase → ℝ) (hf : BaseData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (N : ℕ) (hN : N₀ ≤ N) (hN2 : 2 ≤ N)
    (t₀ : ℝ) (ht : t₀ ∈ Icc 0 T) (β : ℝ) (hβ : BetaRange β) (g : ℝ) (hg : g ∈ Icc cStar EStar)
    (U₂ k Λ : ℝ) (hUpos : 0 < U₂) (hk0 : 0 ≤ k) (hΛ0 : 0 ≤ Λ) (hkC : k ≤ C₁ * likelihoodScale N)
    (σ : Finset VisitTest) (hσ : ∀ τ ∈ σ, FoTest φ t₀ N (m + 2) g (K + 1) U₂ τ)
    (hσc : (σ.card : ℝ) ≤ forestListSize β N k g U₂ Λ)
    (V : Finset Pos) (hV : (V.card : ℝ) ≤ 2 * k) (hCm : 0 ≤ Cm) (hC₁ : 0 ≤ C₁)
    (hS0 : 0 ≤ sc ((2 * cStar - g - κ) * eP) N)
    (b : ℕ) (hb : 1 ≤ b) (M : ℝ) (hM0 : 0 ≤ M)
    (hMdef : M = (m₀ : ℝ) * (Cm * (2 * k) * Λ * C₁ * sc ((2 * cStar - g - κ) * eP) N)) :
    ∃ G : Set (Config N), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t₀) Gᶜ ≤
        ENNReal.ofReal ((Real.exp 1 * M / b) ^ b) ∧
      ∀ Z ∈ G, ∀ 𝒯 : Finset (Finset (Fin N)), (∀ X ∈ 𝒯, ∀ Y ∈ 𝒯, X ≠ Y → Disjoint X Y) →
        (∀ X ∈ 𝒯, ∃ x : GoTup N m₀, goSupp x = X ∧ Function.Injective x.2 ∧
          (fun j => Z (x.2 j)) ∈ fo_E φ t₀ N (K + 1) g σ V x.1.val) → 𝒯.card < b := by
  haveI hμ : IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) :=
    (dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht)).1
  have hLSpos : 0 < likelihoodScale N := by
    unfold likelihoodScale; exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hkL : k / likelihoodScale N ≤ C₁ := (div_le_iff₀ hLSpos).2 hkC
  have hterm : ∀ n ∈ Finset.range m₀,
      (N : ℝ) ^ (n + 1) * (Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
        (fo_E φ t₀ N (K + 1) g σ V n)).toReal ≤ Cm * (2 * k) * Λ * C₁ * sc ((2 * cStar - g - κ) * eP) N := by
    intro n hn
    have hn' : n < m₀ := Finset.mem_range.1 hn
    have hbd := hmean f hf φ hφ N hN hN2 t₀ ht β hβ g hg U₂ k Λ hUpos hk0 hΛ0 σ hσ hσc V n hn'
    have hXnn : 0 ≤ Cm * (V.card : ℝ) * Λ * (k / likelihoodScale N) *
        sc ((2 * cStar - g - κ) * eP) N :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCm (Nat.cast_nonneg _)) hΛ0)
        (div_nonneg hk0 hLSpos.le)) hS0
    have hX := fl_real_bound (RepulsiveChaos.markLaw f t₀) N n _ _ hXnn hbd
    have hstep : Cm * (V.card : ℝ) * Λ * (k / likelihoodScale N) *
        sc ((2 * cStar - g - κ) * eP) N ≤ Cm * (2 * k) * Λ * C₁ * sc ((2 * cStar - g - κ) * eP) N := by
      gcongr
    exact hX.trans hstep
  have hMsum : ∑ n ∈ Finset.range m₀, (N : ℝ) ^ (n + 1) *
      (Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
        (fo_E φ t₀ N (K + 1) g σ V n)).toReal ≤ M := by
    rw [hMdef]
    calc _ ≤ ∑ _n ∈ Finset.range m₀, (Cm * (2 * k) * Λ * C₁ * sc ((2 * cStar - g - κ) * eP) N) :=
          Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact fo_tail (RepulsiveChaos.markLaw f t₀) (fun n => fo_E φ t₀ N (K + 1) g σ V n) M hM0 hMsum b hb

/-- The failure bound `(e M / b)^b ≤ exp(-(κ e C/4) k L)`. -/
lemma fl_fail (N : ℕ) (hN2 : 2 ≤ N) (κ eP C Cm C₁ Λ₀ k q S Dc M m₀ : ℝ) (b m₁ : ℕ)
    (hκ : 0 < κ) (hEP : 0 < eP) (hC1 : 1 ≤ C) (hk0 : 0 ≤ k) (hq1 : 1 ≤ q) (hS0 : 0 ≤ S)
    (hSq : S ≤ sc (-κ * eP) N * q) (hb1 : C * k * q ≤ (b : ℝ)) (hbpos : 0 < b)
    (hM : M = m₀ * (Cm * (2 * k) * (Λ₀ * logScale N ^ m₁) * C₁ * S))
    (hM0 : 0 ≤ M) (hDc : Dc = 2 * Real.exp 1 * m₀ * Cm * Λ₀ * C₁) (hDc0 : 0 ≤ Dc)
    (hpoly' : Dc * logScale N ^ m₁ ≤ sc (κ * eP / 2) N)
    (hLlog : logScale N / 2 ≤ Real.log N) (hL0 : 0 ≤ logScale N) :
    (Real.exp 1 * M / b) ^ b ≤ Real.exp (-((κ * eP * C / 4) * k * logScale N)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNpos : 0 < N := by omega
  have hq0 : 0 ≤ q := by linarith
  have hε : 0 < κ * eP := mul_pos hκ hEP
  have hρ0 : 0 ≤ sc (-κ * eP) N := by unfold sc; exact Real.rpow_nonneg hN0.le _
  have hNh0 : 0 ≤ sc (-(κ * eP / 2)) N := by unfold sc; exact Real.rpow_nonneg hN0.le _
  have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hM0' : 0 ≤ M := hM0
  have hNhexp : sc (-(κ * eP / 2)) N = Real.exp (Real.log N * (-(κ * eP / 2))) := by
    unfold sc; rw [Real.rpow_def_of_pos hN0]
  have hprod : sc (κ * eP / 2) N * sc (-κ * eP) N = sc (-(κ * eP / 2)) N := by
    rw [fl_sc_mul N hNpos]; congr 1; ring
  have hDρ : Dc * logScale N ^ m₁ * sc (-κ * eP) N ≤ sc (-(κ * eP / 2)) N := by
    rw [← hprod]; exact mul_le_mul_of_nonneg_right hpoly' hρ0
  have hPnn : 0 ≤ Dc * logScale N ^ m₁ := mul_nonneg hDc0 (pow_nonneg hL0 _)
  have hkey : Real.exp 1 * M / b ≤ sc (-(κ * eP / 2)) N := by
    rw [div_le_iff₀ hbR, hM]
    calc Real.exp 1 * (m₀ * (Cm * (2 * k) * (Λ₀ * logScale N ^ m₁) * C₁ * S))
        = (Dc * logScale N ^ m₁) * (k * S) := by rw [hDc]; ring
      _ ≤ (Dc * logScale N ^ m₁) * (k * (sc (-κ * eP) N * q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSq hk0) hPnn
      _ = (Dc * logScale N ^ m₁ * sc (-κ * eP) N) * (k * q) := by ring
      _ ≤ sc (-(κ * eP / 2)) N * (k * q) :=
          mul_le_mul_of_nonneg_right hDρ (mul_nonneg hk0 hq0)
      _ ≤ sc (-(κ * eP / 2)) N * (C * k * q) := by
          apply mul_le_mul_of_nonneg_left _ hNh0
          have h := le_mul_of_one_le_left (mul_nonneg hk0 hq0) (by linarith : (1 : ℝ) ≤ C)
          calc k * q ≤ C * (k * q) := h
            _ = C * k * q := by ring
      _ ≤ sc (-(κ * eP / 2)) N * b := mul_le_mul_of_nonneg_left hb1 hNh0
  have hnn : 0 ≤ Real.exp 1 * M / b :=
    div_nonneg (mul_nonneg (Real.exp_pos 1).le hM0') hbR.le
  calc (Real.exp 1 * M / b) ^ b ≤ (sc (-(κ * eP / 2)) N) ^ b := pow_le_pow_left₀ hnn hkey b
    _ = Real.exp ((b : ℝ) * (Real.log N * (-(κ * eP / 2)))) := by
        rw [hNhexp, ← Real.exp_nat_mul]
    _ ≤ Real.exp (-((κ * eP * C / 4) * k * logScale N)) := by
        apply Real.exp_le_exp.2
        have hbk : C * k ≤ b :=
          le_trans (le_mul_of_one_le_right (mul_nonneg (by linarith) hk0) hq1) hb1
        have hm : (C * k) * (logScale N / 2) ≤ (b : ℝ) * Real.log N :=
          by nlinarith [mul_le_mul hbk hLlog (by linarith) (Nat.cast_nonneg b)]
        have hu : 0 ≤ κ * eP / 2 := by linarith
        have h2 := mul_le_mul_of_nonneg_left hm hu
        have e : (b : ℝ) * (Real.log N * (-(κ * eP / 2))) =
            -((κ * eP / 2) * ((b : ℝ) * Real.log N)) := by ring
        have e2 : -((κ * eP * C / 4) * k * logScale N) =
            -((κ * eP / 2) * ((C * k) * (logScale N / 2))) := by ring
        rw [e, e2]
        linarith

/-- The deterministic covering argument: a family of qualifying sets gives an injective tuple family. -/
lemma fl_det (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m m₀ : ℕ) (K g U₂ β k Λ : ℝ) (b : ℕ)
    (hg : g ∈ Icc cStar EStar)
    (γf : VisitTest → VisitTest)
    (hγf : ∀ τ : VisitTest, ForestTube N g K U₂ m τ → (γf τ ∈ fo_Gam N m g K U₂ ∧
      ∀ (φ' : ℝ → ℝ → Phase → Phase) (s₀ u : ℝ) (z : Phase),
        τ.Hit φ' s₀ K u z → (γf τ).Hit φ' s₀ (K + 1) u z))
    (wf : Pos → Pos)
    (hwf : ∀ v : Pos, ‖v‖ ≤ (N : ℝ) ^ m → (wf v ∈ fo_Vg N m ∧
      ∀ g' ∈ Icc cStar EStar, ‖v - wf v‖ ≤ sc (-(v1 g') * eP) N))
    (Z : Config N) (Lst : Finset VisitTest) (hLst : ∀ τ ∈ Lst, ForestTube N g K U₂ m τ)
    (hLcard : (Lst.card : ℝ) ≤ forestListSize β N k g U₂ Λ)
    (Vs : Finset Pos) (hVn : ∀ v ∈ Vs, ‖v‖ ≤ (N : ℝ) ^ m) (hVcard : (Vs.card : ℝ) ≤ 2 * k)
    (𝒯 : Finset (Finset (Fin N))) (hdisj : ∀ X ∈ 𝒯, ∀ Y ∈ 𝒯, X ≠ Y → Disjoint X Y)
    (hT : ∀ X ∈ 𝒯, IsTreeSet φ t₀ Z m₀ X ∧ ∃ v ∈ Vs, Qualifies φ t₀ Z g K Lst X v)
    (hcov : ∀ (σ : Finset VisitTest) (V : Finset Pos), σ ⊆ fo_Gam N m g K U₂ →
      (σ.card : ℝ) ≤ forestListSize β N k g U₂ Λ → V ⊆ fo_Vg N m → (V.card : ℝ) ≤ 2 * k →
      ∀ 𝒯' : Finset (Finset (Fin N)), (∀ X ∈ 𝒯', ∀ Y ∈ 𝒯', X ≠ Y → Disjoint X Y) →
        (∀ X ∈ 𝒯', ∃ x : GoTup N m₀, goSupp x = X ∧ Function.Injective x.2 ∧
          (fun j => Z (x.2 j)) ∈ fo_E φ t₀ N (K + 1) g σ V x.1.val) → 𝒯'.card < b) :
    𝒯.card < b := by
  obtain ⟨σ, hσdef⟩ : ∃ σ : Finset VisitTest, σ = Lst.image γf := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V : Finset Pos, V = Vs.image wf := ⟨_, rfl⟩
  have hσG : σ ⊆ fo_Gam N m g K U₂ := by
    rw [hσdef]; intro τ' hτ'
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hτ'
    exact (hγf τ (hLst τ hτ)).1
  have hVG : V ⊆ fo_Vg N m := by
    rw [hVdef]; intro w' hw'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw'
    exact (hwf v (hVn v hv)).1
  have hσcard : (σ.card : ℝ) ≤ forestListSize β N k g U₂ Λ := by
    have h1 : σ.card ≤ Lst.card := by rw [hσdef]; exact Finset.card_image_le
    have h2 : (σ.card : ℝ) ≤ Lst.card := by exact_mod_cast h1
    linarith
  have hVcard' : (V.card : ℝ) ≤ 2 * k := by
    have h1 : V.card ≤ Vs.card := by rw [hVdef]; exact Finset.card_image_le
    have h2 : (V.card : ℝ) ≤ Vs.card := by exact_mod_cast h1
    linarith
  have hrep : ∀ X ∈ 𝒯, ∃ x : GoTup N m₀, goSupp x = X ∧ Function.Injective x.2 ∧
      (fun j => Z (x.2 j)) ∈ fo_E φ t₀ N (K + 1) g σ V x.1.val := by
    intro X hX
    obtain ⟨hTX, v, hvVs, hq⟩ := hT X hX
    have hdomσ : ∀ τ ∈ Lst, ∃ τ' ∈ σ, ∀ u z, τ.Hit φ t₀ K u z → τ'.Hit φ t₀ (K + 1) u z :=
      fun τ hτ => ⟨γf τ, by rw [hσdef]; exact Finset.mem_image_of_mem _ hτ,
        fun u z h => (hγf τ (hLst τ hτ)).2 φ t₀ u z h⟩
    have hwv : wf v ∈ V := by rw [hVdef]; exact Finset.mem_image_of_mem _ hvVs
    have hvw := (hwf v (hVn v hvVs)).2 g hg
    obtain ⟨n, hn, t, hinj, hrange, hmem⟩ := fo_mem Z X Lst σ V hTX hq hdomσ hwv hvw
    refine ⟨⟨⟨n, hn⟩, t⟩, ?_, hinj, hmem⟩
    ext j
    simp only [goSupp, Finset.mem_image, Finset.mem_univ, true_and]
    have h := Set.ext_iff.1 hrange j
    rw [Set.mem_range, Finset.mem_coe] at h
    exact h
  exact hcov σ V hσG hσcard hVG hVcard' 𝒯 hdisj hrep

/-- A finite intersection of good events, with the union bound over the index set. -/
lemma fl_union {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (I : Finset ι)
    (Gf : ι → Set Ω) (ε : ℝ) (hε : 0 ≤ ε)
    (hI : ∀ p ∈ I, MeasurableSet (Gf p) ∧ μ (Gf p)ᶜ ≤ ENNReal.ofReal ε) :
    ∃ G : Set Ω, MeasurableSet G ∧ μ Gᶜ ≤ ENNReal.ofReal (I.card * ε) ∧
      ∀ Z ∈ G, ∀ p ∈ I, Z ∈ Gf p := by
  classical
  refine ⟨{Z | ∀ p ∈ I, Z ∈ Gf p}, ?_, ?_, fun Z hZ => hZ⟩
  · have : {Z : Ω | ∀ p ∈ I, Z ∈ Gf p} = ⋂ p ∈ I, Gf p := by ext Z; simp
    rw [this]
    exact Finset.measurableSet_biInter I (fun p hp => (hI p hp).1)
  · have hsub : {Z : Ω | ∀ p ∈ I, Z ∈ Gf p}ᶜ ⊆ ⋃ p ∈ I, (Gf p)ᶜ := by
      intro Z hZ
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hZ
      obtain ⟨p, hp, hnot⟩ := hZ
      exact Set.mem_biUnion hp hnot
    calc μ {Z : Ω | ∀ p ∈ I, Z ∈ Gf p}ᶜ ≤ μ (⋃ p ∈ I, (Gf p)ᶜ) := measure_mono hsub
      _ ≤ ∑ p ∈ I, μ (Gf p)ᶜ := measure_biUnion_finset_le I _
      _ ≤ ∑ _p ∈ I, ENNReal.ofReal ε := Finset.sum_le_sum fun p hp => (hI p hp).2
      _ = ENNReal.ofReal (I.card * ε) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

theorem fo_level (T pad Cf cf : ℝ) (m m₁ m₀ : ℕ) (a K C₁ Λ₀ : ℝ) (ha : 0 < a) (hK : 0 < K)
    (hC₁ : 1 ≤ C₁) (hΛ : 0 < Λ₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ ∈ Icc 0 T, ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
      ∀ g ∈ Icc cStar EStar, ∀ U₂ : ℝ, sc (-(v2 g) * eP) N / 2 ≤ U₂ → U₂ ≤ (N : ℝ) ^ m →
      ∃ G : Set (Config N), MeasurableSet G ∧
        Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t₀) Gᶜ ≤
          ENNReal.ofReal (Real.exp (-(a * k * logScale N))) ∧
        ∀ Z ∈ G, ∀ Lst : Finset VisitTest, (∀ τ ∈ Lst, ForestTube N g K U₂ m τ) →
          (Lst.card : ℝ) ≤ forestListSize β N k g U₂ (Λ₀ * logScale N ^ m₁) →
          ∀ Vs : Finset Pos, (Vs.card : ℝ) ≤ 2 * k → (∀ v ∈ Vs, ‖v‖ ≤ (N : ℝ) ^ m) →
          ∀ 𝒯 : Finset (Finset (Fin N)), (∀ X ∈ 𝒯, ∀ Y ∈ 𝒯, X ≠ Y → Disjoint X Y) →
          (∀ X ∈ 𝒯, IsTreeSet φ t₀ Z m₀ X ∧ ∃ v ∈ Vs, Qualifies φ t₀ Z g K Lst X v) →
          (𝒯.card : ℝ) ≤ C * k * sc (max (2 * cStar - g) 0 * eP) N := by
  obtain ⟨κ, hκ, hmeanAll⟩ := fo_mean
  obtain ⟨C₂, hC₂, htypes⟩ := fo_types m K
  obtain ⟨N₀a, hisT⟩ := fo_isTest m K hK
  obtain ⟨N₀b, hdom⟩ := fo_dom m K hK
  obtain ⟨N₀c, hvel⟩ := fo_vel m
  obtain ⟨Cm, hCm, N₀d, hmean⟩ :=
    hmeanAll T pad Cf cf (K + 1) (K + 1) (by linarith) (by linarith) (m + 2) m₀
  obtain ⟨N₀e, hsmall⟩ := fo_small m₁ Λ₀ hΛ.le
  have hEP : 0 < eP := by unfold eP eta; norm_num
  have hε : 0 < κ * eP := mul_pos hκ hEP
  obtain ⟨Dc, hDcdef⟩ : ∃ Dc : ℝ, Dc = 2 * Real.exp 1 * m₀ * Cm * Λ₀ * C₁ := ⟨_, rfl⟩
  have hDc0 : 0 ≤ Dc := by
    rw [hDcdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.exp_pos 1).le) (Nat.cast_nonneg m₀)) hCm.le) hΛ.le) (by linarith)
  obtain ⟨N₁, hpoly⟩ := fl_polylog m₁ Dc hDc0 (κ * eP / 2) (half_pos hε)
  obtain ⟨C, hC1, hCc⟩ := fl_choose a C₂ (κ * eP) hε
  refine ⟨C, hC1, N₀a + N₀b + N₀c + N₀d + N₀e + N₁ + 2, fun β hβ f hf φ hφ N hN hN2 t₀ ht k hk1 hk2
    g hg U₂ hU₂ hUm => ?_⟩
  have hNa : N₀a ≤ N := by omega
  have hNb : N₀b ≤ N := by omega
  have hNc : N₀c ≤ N := by omega
  have hNd : N₀d ≤ N := by omega
  have hNe : N₀e ≤ N := by omega
  have hN1N : N₁ ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hNpos : 0 < N := by omega
  have hLS1 : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow hN1 (by unfold eta; norm_num)
  have hLSpos : 0 < likelihoodScale N := by linarith
  have hk1' : 1 ≤ k := le_trans hLS1 hk1
  have hk0 : 0 ≤ k := by linarith
  have hL0 : 0 ≤ logScale N := by
    rw [fo_logScale]; exact Real.log_nonneg (by linarith)
  have hLN : logScale N ≤ 2 * Real.log N := by
    rw [fo_logScale, Real.log_mul (by norm_num) hN0.ne']
    have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
    linarith
  have hLlog : logScale N / 2 ≤ Real.log N := by linarith
  have hkL0 : 0 ≤ k * logScale N := mul_nonneg hk0 hL0
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = sc (max (2 * cStar - g) 0 * eP) N := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = sc ((2 * cStar - g - κ) * eP) N := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by
    rw [hqdef]; unfold sc
    exact Real.one_le_rpow hN1 (mul_nonneg (le_max_right _ _) hEP.le)
  have hS0 : 0 ≤ S := by rw [hSdef]; unfold sc; exact Real.rpow_nonneg hN0.le _
  have hSq : S ≤ sc (-κ * eP) N * q := by
    rw [hSdef, hqdef]; exact fl_ratio N (by omega) (2 * cStar - g) κ eP hEP.le
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = Λ₀ * logScale N ^ m₁ := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛdef]; exact mul_nonneg hΛ.le (pow_nonneg hL0 _)
  have hUpos : 0 < U₂ := by
    have hscpos : 0 < sc (-(v2 g) * eP) N := by
      unfold sc; exact Real.rpow_pos_of_pos hN0 _
    linarith [half_pos hscpos]
  have hFΛ : forestListSize β N k g U₂ Λ ≤ k := by
    rw [hΛdef]; exact hsmall N hNe hN2 β hβ g hg U₂ k hU₂ hk0
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ, b = ⌈C * k * q⌉₊ := ⟨_, rfl⟩
  have hCkq : 1 ≤ C * k * q := by
    have h1 : 1 ≤ C * k := by nlinarith
    nlinarith
  have hb1 : C * k * q ≤ b := by rw [hbdef]; exact Nat.le_ceil _
  have hb2 : (b : ℝ) < C * k * q + 1 := by
    rw [hbdef]; exact Nat.ceil_lt_add_one (by linarith)
  have hb1' : 1 ≤ b := by
    have : (1 : ℝ) ≤ b := le_trans hCkq hb1
    exact_mod_cast this
  have hbpos : 0 < b := by omega
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (m₀ : ℝ) * (Cm * (2 * k) * (Λ₀ * logScale N ^ m₁) * C₁ * S) :=
    ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      hCm.le (by linarith)) (mul_nonneg hΛ.le (pow_nonneg hL0 _))) (by linarith)) hS0)
  have hpoly' : Dc * logScale N ^ m₁ ≤ sc (κ * eP / 2) N := hpoly N hN1N hN2
  have hfail := fl_fail N hN2 κ eP C Cm C₁ Λ₀ k q S Dc M m₀ b m₁ hκ hEP hC1 hk0 hq1 hS0 hSq
    hb1 hbpos hMdef hM0 hDcdef hDc0 hpoly' hLlog hL0
  obtain ⟨I, hI⟩ : ∃ I : Finset (Finset VisitTest × Finset Pos),
      I = ((fo_Gam N m g K U₂).powerset.filter (fun σ => (σ.card : ℝ) ≤ forestListSize β N k g U₂ Λ)) ×ˢ
        ((fo_Vg N m).powerset.filter (fun V => (V.card : ℝ) ≤ 2 * k)) := ⟨_, rfl⟩
  have hIsub : I ⊆ ((fo_Gam N m g K U₂).powerset.filter (fun σ => (σ.card : ℝ) ≤ k)) ×ˢ
      ((fo_Vg N m).powerset.filter (fun V => (V.card : ℝ) ≤ 2 * k)) := by
    rw [hI]; intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 hFΛ⟩, hp.2⟩
  have hIcard : (I.card : ℝ) ≤ Real.exp (C₂ * k * logScale N) := by
    have h1 : I.card ≤ _ := Finset.card_le_card hIsub
    exact le_trans (by exact_mod_cast h1) (htypes N hN2 g U₂ k hk0)
  have hTypeAll : ∀ p : Finset VisitTest × Finset Pos, ∃ G : Set (Config N), p ∈ I →
      (MeasurableSet G ∧
        Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t₀) Gᶜ ≤
          ENNReal.ofReal (Real.exp (-((κ * eP * C / 4) * k * logScale N))) ∧
        ∀ Z ∈ G, ∀ 𝒯 : Finset (Finset (Fin N)), (∀ X ∈ 𝒯, ∀ Y ∈ 𝒯, X ≠ Y → Disjoint X Y) →
          (∀ X ∈ 𝒯, ∃ x : GoTup N m₀, goSupp x = X ∧ Function.Injective x.2 ∧
            (fun j => Z (x.2 j)) ∈ fo_E φ t₀ N (K + 1) g p.1 p.2 x.1.val) → 𝒯.card < b) := by
    intro p
    by_cases hp : p ∈ I
    · rw [hI] at hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
      obtain ⟨G, h1, h2, h3⟩ := fl_type T pad Cf cf m m₀ K κ Cm C₁ N₀d hmean f hf φ hφ N hNd hN2
        t₀ ht β hβ g hg U₂ k Λ hUpos hk0 hΛ0 hk2 p.1
        (fun τ hτ => hisT N hNa g hg U₂ hU₂ hUm φ t₀ τ (hp.1.1 hτ)) hp.1.2 p.2 hp.2.2 hCm.le
        (by linarith) (by rw [← hSdef]; exact hS0) b hb1' M hM0
        (by rw [hMdef, hΛdef, hSdef])
      exact ⟨G, fun _ => ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal hfail), h3⟩⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose Gf hGf using hTypeAll
  obtain ⟨G, hGmeas, hGmeasure, hGmem⟩ := fl_union
    (Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t₀)) I Gf
    (Real.exp (-((κ * eP * C / 4) * k * logScale N))) (Real.exp_pos _).le
    (fun p hp => ⟨(hGf p hp).1, (hGf p hp).2.1⟩)
  have hfinal : (I.card : ℝ) * Real.exp (-((κ * eP * C / 4) * k * logScale N)) ≤
      Real.exp (-(a * k * logScale N)) := by
    calc (I.card : ℝ) * Real.exp (-((κ * eP * C / 4) * k * logScale N))
        ≤ Real.exp (C₂ * k * logScale N) * Real.exp (-((κ * eP * C / 4) * k * logScale N)) :=
          mul_le_mul_of_nonneg_right hIcard (Real.exp_pos _).le
      _ = Real.exp (C₂ * k * logScale N + -((κ * eP * C / 4) * k * logScale N)) := by
          rw [Real.exp_add]
      _ ≤ Real.exp (-(a * k * logScale N)) := by
          apply Real.exp_le_exp.2
          have h := mul_le_mul_of_nonneg_right hCc hkL0
          have e : C₂ * k * logScale N + -((κ * eP * C / 4) * k * logScale N) =
              -(a * k * logScale N) + ((a + C₂) * (k * logScale N) -
                (κ * eP * C / 4) * (k * logScale N)) := by ring
          rw [e]; linarith
  refine ⟨G, hGmeas, hGmeasure.trans (ENNReal.ofReal_le_ofReal hfinal), ?_⟩
  intro Z hZ Lst hLst hLcard Vs hVcard hVn 𝒯 hdisj hT
  rw [← hΛdef] at hLcard
  have hγ : ∀ τ : VisitTest, ∃ γ : VisitTest, ForestTube N g K U₂ m τ →
      (γ ∈ fo_Gam N m g K U₂ ∧ ∀ (φ' : ℝ → ℝ → Phase → Phase) (s₀ u : ℝ) (z : Phase),
        τ.Hit φ' s₀ K u z → γ.Hit φ' s₀ (K + 1) u z) := by
    intro τ
    by_cases hτ : ForestTube N g K U₂ m τ
    · obtain ⟨γ, hγ1, hγ2⟩ := hdom N hNb g hg U₂ hU₂ hUm τ hτ
      exact ⟨γ, fun _ => ⟨hγ1, fun φ' s₀ u z h => hγ2 φ' s₀ u z h⟩⟩
    · exact ⟨τ, fun h => absurd h hτ⟩
  choose γf hγf using hγ
  have hw : ∀ v : Pos, ∃ w : Pos, ‖v‖ ≤ (N : ℝ) ^ m →
      (w ∈ fo_Vg N m ∧ ∀ g' ∈ Icc cStar EStar, ‖v - w‖ ≤ sc (-(v1 g') * eP) N) := by
    intro v
    by_cases hv : ‖v‖ ≤ (N : ℝ) ^ m
    · obtain ⟨w, hw1, hw2⟩ := hvel N hNc v hv
      exact ⟨w, fun _ => ⟨hw1, hw2⟩⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose wf hwf using hw
  have hcov : ∀ (σ : Finset VisitTest) (V : Finset Pos), σ ⊆ fo_Gam N m g K U₂ →
      (σ.card : ℝ) ≤ forestListSize β N k g U₂ Λ → V ⊆ fo_Vg N m → (V.card : ℝ) ≤ 2 * k →
      ∀ 𝒯' : Finset (Finset (Fin N)), (∀ X ∈ 𝒯', ∀ Y ∈ 𝒯', X ≠ Y → Disjoint X Y) →
        (∀ X ∈ 𝒯', ∃ x : GoTup N m₀, goSupp x = X ∧ Function.Injective x.2 ∧
          (fun j => Z (x.2 j)) ∈ fo_E φ t₀ N (K + 1) g σ V x.1.val) → 𝒯'.card < b := by
    intro σ V h1 h2 h3 h4 𝒯' hd hr
    have hm : (σ, V) ∈ I := by
      rw [hI]
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h1, h2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h3, h4⟩⟩
    exact (hGf (σ, V) hm).2.2 Z (hGmem Z hZ (σ, V) hm) 𝒯' hd hr
  have hcard := fl_det φ t₀ N m m₀ K g U₂ β k Λ b hg γf hγf wf hwf Z Lst hLst hLcard
    Vs hVn hVcard 𝒯 hdisj hT hcov
  have h1 : 𝒯.card + 1 ≤ b := hcard
  have h2 : (𝒯.card : ℝ) + 1 ≤ b := by exact_mod_cast h1
  rw [← hqdef]
  linarith

end ChaosF.Proofs
