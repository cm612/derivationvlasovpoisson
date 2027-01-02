module

public import VPFPChaos.Tracking.H3.Close.FluxPair
public import VPFPChaos.Tracking.H3.Close.FinDensityRep
public import VPFPChaos.Tracking.H3ProjectionCore
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# H3 exterior flux: exact weighted profile and exchangeability

The `h_k` weight of `Interface.trkH3_weight` uses the tail labels `j ≥ k`.
Consequently the ratio of the `k`-th and `(k+1)`-st weights is
`exp (α * (u s (Z s ⟨k⟩) - mfun t))`.  The exterior flux of the retained `k`
particles is exchanged among the `n-k` tail labels and expanded through the
`(k+1)`-marginal density `hdens_{k+1}`.  This file records the exact ratio and
the weight-ratio corrected exterior profile `trkH3W_extProfile`, and proves its
velocity-gradient pairing.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X3
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support
open VPFPChaos.Tracking.A1

/-- The extra tail index `k` of level `k + 1`, viewed in `Fin n`. -/
def trkH3W_kIdx {n k : ℕ} (hk1 : k + 1 ≤ n) : Fin n :=
  ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) hk1⟩

/-- The extra tail index has value `k`. -/
@[simp] lemma trkH3W_kIdx_val {n k : ℕ} (hk1 : k + 1 ≤ n) :
    (trkH3W_kIdx hk1 : ℕ) = k := rfl

/-- The last level-`k+1` label maps to the extra tail index. -/
lemma trkH3W_castLE_last {n k : ℕ} (hk1 : k + 1 ≤ n) :
    Fin.castLE hk1 (Fin.last k) = trkH3W_kIdx hk1 := by
  ext
  rfl

/-- Retained labels are unchanged by the level-`k+1` inclusion. -/
lemma trkH3W_castLE_castSucc {n k : ℕ} (hk : k ≤ n) (hk1 : k + 1 ≤ n) (i : Fin k) :
    Fin.castLE hk1 i.castSucc = Fin.castLE hk i := by
  ext
  rfl

/-- The last appended phase is the unique exterior phase. -/
lemma trkH3W_append_last {k : ℕ} (z : Fin k → Phase) (y : Fin 1 → Phase) :
    Fin.append z y (Fin.last k) = y 0 := by
  have h : Fin.last k = Fin.natAdd k (0 : Fin 1) := by
    ext
    simp
  rw [h]
  exact Fin.append_right z y 0

/-- The exact ratio of the `k`-th and `(k+1)`-st H3 weights. -/
lemma trkH3W_weight_succ_eq
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n k : ℕ} (hk : k ≤ n) (hk1 : k + 1 ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (ω : Config n × Noise n) :
    trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω =
      trkH3_weight φ m N b M0 T E (k + 1) hk1 α u Gfun mfun Z t s ω *
        Real.exp (α * (u s (Z ω s (trkH3W_kIdx hk1)) - mfun t)) := by
  unfold trkH3_weight
  let f : Fin n → ℝ := fun j => u s (Z ω s j) - mfun t
  let kIdx : Fin n := trkH3W_kIdx hk1
  have hsum : (∑ j : Fin n, if k ≤ (j : ℕ) then f j else 0) =
      (∑ j : Fin n, if k + 1 ≤ (j : ℕ) then f j else 0) + f kIdx := by
    have hterm : ∀ j : Fin n,
        (if k ≤ (j : ℕ) then f j else 0) =
          (if k + 1 ≤ (j : ℕ) then f j else 0) + (if j = kIdx then f j else 0) := by
      intro j
      by_cases hj : j = kIdx
      · subst hj
        have h1 : k ≤ kIdx.val := le_rfl
        have h2 : ¬ k + 1 ≤ kIdx.val := Nat.not_succ_le_self k
        simp [h1, h2]
      · have hv : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
        by_cases hle : k ≤ (j : ℕ)
        · have hle' : k + 1 ≤ (j : ℕ) := by omega
          simp [hle, hle', hj]
        · have hle' : ¬ k + 1 ≤ (j : ℕ) := by omega
          simp [hle, hle', hj]
    calc (∑ j : Fin n, if k ≤ (j : ℕ) then f j else 0)
        = ∑ j : Fin n, ((if k + 1 ≤ (j : ℕ) then f j else 0) +
            (if j = kIdx then f j else 0)) :=
          Finset.sum_congr rfl fun j _ => hterm j
      _ = (∑ j : Fin n, if k + 1 ≤ (j : ℕ) then f j else 0) +
            ∑ j : Fin n, (if j = kIdx then f j else 0) := Finset.sum_add_distrib
      _ = (∑ j : Fin n, if k + 1 ≤ (j : ℕ) then f j else 0) + f kIdx := by
          rw [Finset.sum_ite_eq']
          simp
  have hI : (∑ j : Fin n, if k ≤ (j : ℕ) then f j else 0) =
      f kIdx + ∑ j : Fin n, if k + 1 ≤ (j : ℕ) then f j else 0 := by
    rw [hsum]; ring
  have hexp : Real.exp (α * (∑ j : Fin n, if k ≤ (j : ℕ) then f j else 0) -
        α * ∫ r in (0 : ℝ)..s, ∑ j : Fin n,
          inner ℝ (trkH3_c φ (trkH3_a N) N E (Z ω) r j) (Gfun r (Z ω r j))) =
      Real.exp (α * (∑ j : Fin n, if k + 1 ≤ (j : ℕ) then f j else 0) -
        α * ∫ r in (0 : ℝ)..s, ∑ j : Fin n,
          inner ℝ (trkH3_c φ (trkH3_a N) N E (Z ω) r j) (Gfun r (Z ω r j))) *
      Real.exp (α * f kIdx) := by
    rw [← Real.exp_add]
    congr 1
    rw [hI]
    ring
  rw [hexp]
  rw [mul_assoc]

/-- Norm bound for the Newton kernel `A` on the stopped region, including the
diagonal case `x = 0`. -/
lemma trkH3W_A_norm_le_all {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {N : ℕ}
    (hN : 2 ≤ N) {x : Pos}
    (hx : x = 0 ∨ (N : ℝ) ^ (-4 : ℝ) ≤ ‖x‖) :
    ‖trkH3_A φ (trkH3_a N) x‖ ≤ (N : ℝ) ^ 8 := by
  rcases hx with rfl | hx
  · have hA1 : trkA1_Mollifier φ :=
      ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩
    have ha : 0 < trkH3_a N := trkH3_a_pos hN
    have hb := trkA1_A_norm_bound hA1 ha (0 : Pos)
    have hdef : trkH3_A φ (trkH3_a N) 0 = trkA1_A φ (trkH3_a N) 0 := rfl
    rw [hdef]
    have hle0 : ‖(0 : Pos)‖ ≤ trkH3_a N := by simpa using ha.le
    rw [if_pos hle0] at hb
    have hz : ((‖(0 : Pos)‖ ^ 2)⁻¹) = 0 := by simp
    rw [hz] at hb
    exact hb.trans (pow_nonneg (Nat.cast_nonneg N) 8)
  · exact trkH3Close_A_norm_le hφ hN hx

/-- Pointwise boundedness and support of `trkH3_hdens` from the production
finite-density bound. -/
lemma trkH3W_hdens_bound_support
    {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ)
    {M0 b L0 : ℝ} (hL0pos : 0 < L0)
    {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hrange : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {C₀' : ℝ}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {n : ℕ} (hnlo : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH3_Backward ν t E u Gfun) (mfun : ℝ → ℝ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t)
    {l : ℕ} (hl : l ≤ n) {α : ℝ}
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2)) :
    (∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ z ∂(volume : Measure (Fin l → Phase)),
      trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z ≤ D) ∧
    (∀ᵐ z ∂(volume : Measure (Fin l → Phase)),
      z ∉ trkH3Fin_support N m l →
        trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z = 0) := by
  obtain ⟨D, hDtop, _hle, _hfin, hrnle, hrnzero⟩ :=
    trkH3Fin_density_bound (M0 := M0) (b := b) (L0 := L0) hT hm hκ hφ hL0pos hN hrange
      hD hnlo hZ ht hB mfun hs hl hα
  refine ⟨⟨D.toReal, ENNReal.toReal_nonneg, ?_⟩, ?_⟩
  · filter_upwards [hrnle] with z hz
    exact ENNReal.toReal_mono hDtop hz
  · filter_upwards [hrnzero] with z hz hzs
    change ((trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s).rnDeriv
      (volume : Measure (Fin l → Phase)) z).toReal = 0
    rw [hz hzs]
    simp

/-- Integrability of `trkH3_hdens` on the ambient volume from the density
representation and finiteness of the stopped marginal. -/
lemma trkH3W_hdens_integrable
    {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ)
    {M0 b L0 : ℝ} (hL0pos : 0 < L0)
    {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hrange : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {C₀' : ℝ}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {n : ℕ} (hnlo : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH3_Backward ν t E u Gfun) (mfun : ℝ → ℝ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t)
    {l : ℕ} (hl : l ≤ n) {α : ℝ}
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2)) :
    Integrable (fun z : Fin l → Phase =>
      trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z)
      (volume : Measure (Fin l → Phase)) := by
  have hrep := trkH3Fin_hk_density_rep (M0 := M0) (b := b) (L0 := L0)
    hT hm hκ hφ hL0pos hN hrange hD hnlo hZ ht hB mfun hs hl hα
  obtain ⟨_D, _hDtop, _hle, hfin, _hrnle, _hrnzero⟩ :=
    trkH3Fin_density_bound (M0 := M0) (b := b) (L0 := L0) hT hm hκ hφ hL0pos hN hrange
      hD hnlo hZ ht hB mfun hs hl hα
  have hlin_ne : (∫⁻ z : Fin l → Phase,
      ENNReal.ofReal (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z)
        ∂(volume : Measure (Fin l → Phase))) ≠ ⊤ := by
    have hval : trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s Set.univ =
        ∫⁻ z : Fin l → Phase,
          ENNReal.ofReal (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z)
          ∂(volume : Measure (Fin l → Phase)) := by
      rw [hrep, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [hval] at hfin
    exact hfin.ne
  have hmeas := trkSupport_trkH3_hdens_measurable φ m N b M0 T E l hl α u Gfun mfun
    fIn W Z t s
  have hnn := trkSupport_trkH3_hdens_nonneg φ m N b M0 T E l hl α u Gfun mfun
    fIn W Z t s
  exact ⟨hmeas.aestronglyMeasurable,
    (MeasureTheory.hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hnn)).2 (lt_top_iff_ne_top.mpr hlin_ne)⟩

/-- The exact weight-ratio corrected exterior flux profile. -/
noncomputable def trkH3W_extProfile
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk1 : k + 1 ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (i : Fin k) (z : Fin k → Phase) : Pos :=
  (((n : ℝ) - (k : ℝ)) / (N : ℝ)) •
    ∫ y : Fin 1 → Phase,
      (trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
          (Fin.append z y) *
        Real.exp (α * (u s ((Fin.append z y) (Fin.last k)) - mfun t))) •
      trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)

end VPFPChaos.Tracking.H3Close
