module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.Zero.ZlgScore
public import RieszChaos.ProofsB.Zero.ZlgDisp

/-!
# General-`D` law, symbol and profile facts from `CutTrial`

This module separates the three regimes of `CutTrial` and records the
mixture facts: `CutMixture` yields a `FlatProfile` for `g`, a `ZlgEnvelope`
for the mixture component `G`, equality of the clamped flow with the
canonical flat-profile flow `zlgPhi`, and hence the identification of the
law `F N` with the `zlgF` mixture and the uniform weighted decay of `F N`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology Real

namespace RieszChaos.ProofsB.CutBIII.PB

open RieszChaos
open RieszChaos.ProofsB

/-- Uniform weighted decay (all polynomial orders) and probability-law data
for a family of densities `F N s` on phase space, uniform in `N` and
`s ∈ [0,T]`. -/
structure CutLawDecay (T : ℝ) (F : ℕ → ℝ → Phase → ℝ) : Prop where
  measurable : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, Measurable (F N s)
  probability : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
    IsProbabilityMeasure (vlasovMeasure (F N) s)
  decay : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      japaneseBracket z ^ k * ‖F N s z‖ ≤ C

/-- Polynomial-in-`z`, polynomial-in-`N` bound on a family of symbols
`a N : t ↦ a N t`. -/
def CutSymbolGrowth (T : ℝ) (a : ℕ → ℝ → Phase → Pos) : Prop :=
  ∃ (exp : ℕ) (C K : ℝ), 0 ≤ C ∧
    (∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
      Differentiable ℝ (a N t)) ∧
    ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
        ‖a N t z‖ ≤ C * (N : ℝ) ^ K * japaneseBracket z ^ exp ∧
        ‖fderiv ℝ (a N t) z‖ ≤ C * (N : ℝ) ^ K * japaneseBracket z ^ exp

/-- A mixture `CutMixture` gives a `FlatProfile` for the generating profile. -/
theorem flatProfile_of_mixture {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ}
    (hT : 0 < T) (hm : CutMixture α T g Φ F) : FlatProfile α T g :=
  { hT := hT
    nonnegative := hm.nonnegative
    classical := hm.classical
    schwartz := hm.schwartz
    initial_mass_one := hm.mass
    flat := hm.flat }

/-- The transported envelope `G` of a mixture as a `ZlgEnvelope`. -/
lemma zlgEnvelope_of_mixture {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ}
    (hm : CutMixture α T g Φ F) :
    ∃ G : Phase → ℝ, ZlgEnvelope g G ∧
      ∀ (N : ℕ) t z, t ∈ profileTimeInterval T →
        let η := min (1/2 : ℝ) ((N : ℝ) ^ (-2 : ℝ))
        F N t z = (1 - η) * g t z + η * G (Φ 0 t z) := by
  obtain ⟨G, hpos, hsmooth, hint, hmass, hdecay, hlog, hdom, hmix⟩ := hm.mixture
  exact ⟨G, ⟨hpos, hsmooth, hint, hmass, hdecay, hlog, hdom⟩, hmix⟩

/-- The clamped characteristic flow of a `CutMixture` profile is the
canonical flat-profile flow `zlgPhi`. -/
theorem flow_eq_zlgPhi (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    D.flow.Φ = zlgPhi D.hα (flatProfile_of_mixture D.hT hm) := by
  let hFlat := flatProfile_of_mixture D.hT hm
  obtain ⟨K, hK⟩ := RieszChaos.FlatM4.pr_G_lipschitz D.hα hFlat
  have hLipVF : ∀ t : ℝ,
      LipschitzWith (max 1 K)
        (CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G D.α D.T D.g) t) :=
    fun t => CoulombCutoff.lipschitzWith_vlasovField hK t
  have hclamp : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G D.α D.T D.g))
      D.flow.Φ := by
    have hEq : flowClampedRieszField D.α D.T D.g =
        RieszChaos.FlatM4.pr_G D.α D.T D.g := rfl
    simpa [hEq] using D.clamped
  have hz := (zlgPhi_spec D.hα hFlat).2
  exact CoulombCutoff.timedepFlow_unique (K := max 1 K) hLipVF hclamp hz

/-- The chosen envelope of a mixture. -/
noncomputable def mixEnvelope {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ}
    (hm : CutMixture α T g Φ F) : Phase → ℝ :=
  Classical.choose (zlgEnvelope_of_mixture hm)

lemma mixEnvelope_spec {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ}
    (hm : CutMixture α T g Φ F) :
    ZlgEnvelope g (mixEnvelope hm) ∧
      ∀ (N : ℕ) t z, t ∈ profileTimeInterval T →
        let η := min (1/2 : ℝ) ((N : ℝ) ^ (-2 : ℝ))
        F N t z = (1 - η) * g t z + η * mixEnvelope hm (Φ 0 t z) :=
  Classical.choose_spec (zlgEnvelope_of_mixture hm)

/-- In the mixture regime the law `F N` is the `zlgF` mixture at
`η_N = min (1/2, N^{-2})`. -/
theorem zlgF_eq_F (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} {t : ℝ} (ht : t ∈ profileTimeInterval D.T) (z : Phase) :
    D.F N t z =
      zlgF D.hα (flatProfile_of_mixture D.hT hm) (mixEnvelope hm)
        (min (1/2 : ℝ) ((N : ℝ) ^ (-2 : ℝ))) t z := by
  let hFlat := flatProfile_of_mixture D.hT hm
  have hΦ : D.flow.Φ = zlgPhi D.hα hFlat := flow_eq_zlgPhi D hm
  have hmix := (mixEnvelope_spec hm).2
  have hArg : D.flow.Φ 0 t z = zlgPhi D.hα hFlat 0 t z := by
    rw [hΦ]
  have h := hmix N t z ht
  dsimp only at h
  unfold zlgF zlgG
  rw [h]
  rw [hArg]


/-- Arbitrary polynomial weighted decay of the transported envelope
`zlgG t z = g0 (zlgPhi 0 t z)`. -/
lemma zlgG_weight_decay {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (h : FlatProfile α T f)
    {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      (1 + ‖z‖) ^ k * zlgG hα h g0 t z ≤ C := by
  obtain ⟨Ck, hCk⟩ := hE.decay 0 k
  have hgk : ∀ w : Phase, g0 w * (1 + ‖w‖) ^ k ≤ Ck := fun w => by
    have h := hCk w
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hE.pos w).le] at h
    simpa [mul_comm] using h
  have hCk0 : 0 ≤ Ck := le_trans (by have := hE.pos 0; positivity) (hgk 0)
  obtain ⟨Cd, hCd0, hCd⟩ := zlg_disp hα h (zlgPhi_spec hα h).2
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  refine ⟨(1 + Cd) ^ k * Ck, by positivity, fun t ht z => ?_⟩
  have hcomp : zlgPhi hα h t 0 (zlgPhi hα h 0 t z) = z := by
    have := (zlgPhi_spec hα h).1.composition t ht 0 h0 t ht z
    rw [(zlgPhi_spec hα h).1.identity t ht z] at this
    exact this
  have hz1 : 1 + ‖z‖ ≤ (1 + Cd) * (1 + ‖zlgPhi hα h 0 t z‖) := by
    have := hCd t ht (zlgPhi hα h 0 t z)
    rw [hcomp] at this
    nlinarith [norm_nonneg (zlgPhi hα h 0 t z)]
  have hpow : (1 + ‖z‖) ^ k ≤
      (1 + Cd) ^ k * (1 + ‖zlgPhi hα h 0 t z‖) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hz1 k
  calc (1 + ‖z‖) ^ k * zlgG hα h g0 t z
      ≤ ((1 + Cd) ^ k * (1 + ‖zlgPhi hα h 0 t z‖) ^ k) *
          g0 (zlgPhi hα h 0 t z) := by
        refine mul_le_mul_of_nonneg_right hpow (hE.pos _).le
    _ = (1 + Cd) ^ k * (g0 (zlgPhi hα h 0 t z) *
          (1 + ‖zlgPhi hα h 0 t z‖) ^ k) := by ring
    _ ≤ (1 + Cd) ^ k * Ck :=
        mul_le_mul_of_nonneg_left (hgk _) (by positivity)

/-- `japaneseBracket` is bounded by a constant times `1 + ‖z‖`. -/
lemma jb_le_two_one_add_norm (z : Phase) :
    japaneseBracket z ≤ 2 * (1 + ‖z‖) := by
  have hsq : japaneseBracket z ^ 2 = 1 + phaseNormSq z := by
    unfold japaneseBracket
    exact Real.sq_sqrt (add_nonneg zero_le_one (phaseNormSq_nonneg z))
  have hjb0 : 0 ≤ japaneseBracket z := by
    have := RieszChaos.Proofs.pr_jb_one_le z
    linarith
  have hz : ‖z‖ = max ‖z.1‖ ‖z.2‖ := Prod.norm_def z
  have h1 : ‖z.1‖ ≤ ‖z‖ := by rw [hz]; exact le_max_left _ _
  have h2 : ‖z.2‖ ≤ ‖z‖ := by rw [hz]; exact le_max_right _ _
  have hps : phaseNormSq z = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := rfl
  have hle : japaneseBracket z ^ 2 ≤ (2 * (1 + ‖z‖)) ^ 2 := by
    rw [hsq, hps]
    nlinarith [norm_nonneg z, norm_nonneg z.1, norm_nonneg z.2]
  have hrhs0 : 0 ≤ 2 * (1 + ‖z‖) := by positivity
  nlinarith

/-- Uniform weighted decay of `D.F` for every trial `D`. -/
theorem cutLawDecay_trial (D : CutTrial) : CutLawDecay D.T D.F := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN s hs
    exact D.meas N hN s (profileTimeInterval_subset hs)
  · intro N hN s hs
    exact D.prob N hN s (profileTimeInterval_subset hs)
  · intro k
    rcases D.regime with ⟨hFg, hb, _⟩ | ⟨hm, _⟩
    · obtain ⟨C, hC0, hC⟩ := hb.schwartz.bound 0 k
      refine ⟨C, hC0, fun N hN s hs z => ?_⟩
      rw [hFg N]
      have h := hC s (profileTimeInterval_subset hs) z
      rwa [norm_iteratedFDeriv_zero] at h
    · let hFlat := flatProfile_of_mixture D.hT hm
      let G := mixEnvelope hm
      have hEnv := (mixEnvelope_spec hm).1
      obtain ⟨Cg, hCg0, hCg⟩ := hFlat.schwartz.bound 0 k
      obtain ⟨CG, hCG0, hCG⟩ := zlgG_weight_decay D.hα hFlat hEnv k
      refine ⟨2 ^ k * (Cg + CG), by positivity, fun N hN s hs z => ?_⟩
      let η : ℝ := min (1/2 : ℝ) ((N : ℝ) ^ (-2 : ℝ))
      have hη0 : 0 ≤ η := by
        refine le_of_lt (lt_min (by norm_num) ?_)
        exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
      have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hF := (mixEnvelope_spec hm).2 N s z (profileTimeInterval_subset hs)
      dsimp only at hF
      have hGz : G (D.flow.Φ 0 s z) = zlgG D.hα hFlat G s z := by
        unfold zlgG
        have hΦ := flow_eq_zlgPhi D hm
        rw [hΦ]
      have hgb : japaneseBracket z ^ k * ‖D.g s z‖ ≤ Cg := by
        have h := hCg s (profileTimeInterval_subset hs) z
        rwa [norm_iteratedFDeriv_zero] at h
      have hjb_le : japaneseBracket z ^ k ≤ (2 * (1 + ‖z‖)) ^ k :=
        pow_le_pow_left₀ (by linarith [RieszChaos.Proofs.pr_jb_one_le z])
          (jb_le_two_one_add_norm z) k
      have hGb : japaneseBracket z ^ k * ‖G (D.flow.Φ 0 s z)‖ ≤
          2 ^ k * CG := by
        rw [hGz]
        have hGnn : 0 ≤ zlgG D.hα hFlat G s z := (zlgG_pos D.hα hFlat hEnv s z).le
        rw [Real.norm_of_nonneg hGnn]
        calc japaneseBracket z ^ k * zlgG D.hα hFlat G s z
            ≤ (2 * (1 + ‖z‖)) ^ k * zlgG D.hα hFlat G s z :=
              mul_le_mul_of_nonneg_right hjb_le hGnn
          _ = 2 ^ k * ((1 + ‖z‖) ^ k * zlgG D.hα hFlat G s z) := by
              rw [mul_pow]; ring
          _ ≤ 2 ^ k * CG :=
              mul_le_mul_of_nonneg_left (hCG s (profileTimeInterval_subset hs) z)
                (by positivity)
      rw [hF]
      have h1 : ‖(1 - η) * D.g s z + η * G (D.flow.Φ 0 s z)‖ ≤
          ‖D.g s z‖ + ‖G (D.flow.Φ 0 s z)‖ := by
        calc ‖(1 - η) * D.g s z + η * G (D.flow.Φ 0 s z)‖
            ≤ ‖(1 - η) * D.g s z‖ + ‖η * G (D.flow.Φ 0 s z)‖ := norm_add_le _ _
          _ = |1 - η| * ‖D.g s z‖ + |η| * ‖G (D.flow.Φ 0 s z)‖ := by
              simp only [norm_mul, Real.norm_eq_abs]
          _ ≤ 1 * ‖D.g s z‖ + 1 * ‖G (D.flow.Φ 0 s z)‖ := by
              gcongr
              · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - η)]; linarith
              · rw [abs_of_nonneg hη0]; linarith
          _ = ‖D.g s z‖ + ‖G (D.flow.Φ 0 s z)‖ := by ring
      calc japaneseBracket z ^ k *
            ‖(1 - η) * D.g s z + η * G (D.flow.Φ 0 s z)‖
          ≤ japaneseBracket z ^ k * (‖D.g s z‖ + ‖G (D.flow.Φ 0 s z)‖) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith [RieszChaos.Proofs.pr_jb_one_le z]) k)
        _ = japaneseBracket z ^ k * ‖D.g s z‖ +
              japaneseBracket z ^ k * ‖G (D.flow.Φ 0 s z)‖ := by ring
        _ ≤ Cg + 2 ^ k * CG := add_le_add hgb hGb
        _ ≤ 2 ^ k * (Cg + CG) := by
            have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            have hCg' : Cg ≤ (2 : ℝ) ^ k * Cg := by
              calc Cg = 1 * Cg := (one_mul _).symm
                _ ≤ (2 : ℝ) ^ k * Cg := mul_le_mul_of_nonneg_right h2k hCg0
            calc Cg + (2 : ℝ) ^ k * CG ≤ (2 : ℝ) ^ k * Cg + (2 : ℝ) ^ k * CG := by
                  linarith [hCg']
              _ = (2 : ℝ) ^ k * (Cg + CG) := by ring

end RieszChaos.ProofsB.CutBIII.PB
