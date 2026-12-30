module

public import RieszChaos.ProofsB.SoftReverse.Sdv3RevB

/-! # The data of the reversed kernel term (prefix `sdv3_`, G3 part 1)

`Sdv3Setup` bundles the hypotheses of `sdv3_rev`. The flip `sdyFlip` identifies `vlasovMeasure g t₀`
with `vlasovMeasure (sdyRevG t₀ g) 0`; the kernel of the term is `H z w = -Õ.P 0 t₀ (sdyFlip z) (sdyFlip w)`
on `L²(vlasovMeasure g t₀)`, and its operator is the transport of `Ũ* Ũ - 1`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The bound constant `C' = 1 + |C₂| + 2|Cr|`. -/
noncomputable def sdv3_Cp (C₂ Cr : ℝ) : ℝ := 1 + |C₂| + 2 * |Cr|

/-- The hypotheses of `sdv3_rev`. -/
structure Sdv3Setup (C C₁ C₂ Cr d T t₀ : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) where
  hD : SdyData C d T χ g Φ
  h0 : 0 < t₀
  ht : t₀ ≤ T
  O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)
  Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0) (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ))
  ℓ : ℝ
  hℓ : 1 ≤ ℓ
  hrow : ∀ s ∈ softTimeInterval t₀, ∀ t ∈ softTimeInterval t₀, s ≤ t → ∀ z : Phase,
    ∫ z', (Ot.P s t z z') ^ 2 ∂(vlasovMeasure (sdyRevG t₀ g) 0) ≤ Cr * (t - s) * (1 + ℓ)

/-- The flip pushes `vlasovMeasure g t₀` to `vlasovMeasure (sdyRevG t₀ g) 0`. -/
lemma sdv3_hTR {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) :
    MeasurePreserving sdyFlip (vlasovMeasure g t₀) (vlasovMeasure (sdyRevG t₀ g) 0) := by
  refine ⟨sdyFlip_measurable, ?_⟩
  have hP := S.hD.frame.pushes_measure t₀ ⟨S.h0.le, S.ht⟩
  rw [← (sdva_kernel S.hD S.h0 S.ht).1, ← hP.map_eq,
    Measure.map_map sdyFlip_measurable hP.measurable]
  rfl

/-- The flip pushes `vlasovMeasure (sdyRevG t₀ g) 0` back to `vlasovMeasure g t₀`. -/
lemma sdv3_hRT {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) :
    MeasurePreserving sdyFlip (vlasovMeasure (sdyRevG t₀ g) 0) (vlasovMeasure g t₀) := by
  refine ⟨sdyFlip_measurable, ?_⟩
  have h := (sdv3_hTR S).map_eq
  rw [← h, Measure.map_map sdyFlip_measurable sdyFlip_measurable]
  have hid : sdyFlip ∘ sdyFlip = id := funext sdy_flip_flip
  rw [hid, Measure.map_id]

lemma sdv3_flip_emb : MeasurableEmbedding sdyFlip :=
  MeasurableEmbedding.of_measurable_inverse sdyFlip_measurable
    (by
      have hr : Set.range sdyFlip = Set.univ :=
        Set.range_eq_univ.mpr (fun v => ⟨sdyFlip v, sdy_flip_flip v⟩)
      rw [hr]
      exact MeasurableSet.univ)
    sdyFlip_measurable sdy_flip_flip

lemma sdv3_flip_cont : Continuous sdyFlip :=
  continuous_fst.prodMk continuous_snd.neg

/-- Change of variables from `μR` to `μT` along the flip. -/
lemma sdv3_int_flip {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) (F : Phase → ℝ) :
    ∫ y, F y ∂(vlasovMeasure (sdyRevG t₀ g) 0) = ∫ w, F (sdyFlip w) ∂(vlasovMeasure g t₀) := by
  rw [← (sdv3_hTR S).map_eq]
  exact sdv3_flip_emb.integral_map F

/-- The reversed kernel `H z w = -Õ.P 0 t₀ (sdyFlip z) (sdyFlip w)`. -/
noncomputable def sdv3_H {C₂ d t₀ : ℝ} {μR : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (Ot : SdyOps C₂ d t₀ μR W) (z w : Phase) : ℝ :=
  -Ot.P 0 t₀ (sdyFlip z) (sdyFlip w)

/-- The operator of the term: the transport of `A_t_R Õ.U t₀ = Ũ* Ũ - 1`. -/
noncomputable def sdv3_E {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) :
    Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0) ≃ₗᵢ[ℝ] Lp ℝ 2 (vlasovMeasure g t₀) :=
  sdv3_Eflip (sdv3_hTR S) (sdv3_hRT S)

lemma sdv3_H_meas {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) :
    Measurable (Function.uncurry (sdv3_H S.Ot)) := by
  have m0 : (0 : ℝ) ∈ softTimeInterval t₀ := ⟨le_rfl, S.h0.le⟩
  have mt : t₀ ∈ softTimeInterval t₀ := ⟨S.h0.le, le_rfl⟩
  have hc : Continuous (fun p : Phase × Phase => S.Ot.P 0 t₀ p.1 p.2) :=
    (S.Ot.P_C1 0 m0 t₀ mt).continuous
  have hf : Continuous (fun p : Phase × Phase => (sdyFlip p.1, sdyFlip p.2)) :=
    (sdv3_flip_cont.comp continuous_fst).prodMk (sdv3_flip_cont.comp continuous_snd)
  exact ((hc.comp hf).neg).measurable

lemma sdv3_H_symm {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) :
    ∀ z w, sdv3_H S.Ot z w = sdv3_H S.Ot w z := by
  intro z w
  have m0 : (0 : ℝ) ∈ softTimeInterval t₀ := ⟨le_rfl, S.h0.le⟩
  have mt : t₀ ∈ softTimeInterval t₀ := ⟨S.h0.le, le_rfl⟩
  simp only [sdv3_H]
  rw [S.Ot.P_symm 0 m0 t₀ mt]

lemma sdv3_H_centred {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) (z : Phase) :
    ∫ w, sdv3_H S.Ot z w ∂(vlasovMeasure g t₀) = 0 := by
  have m0 : (0 : ℝ) ∈ softTimeInterval t₀ := ⟨le_rfl, S.h0.le⟩
  have mt : t₀ ∈ softTimeInterval t₀ := ⟨S.h0.le, le_rfl⟩
  have hc := (S.Ot.P_centred 0 m0 t₀ mt).1 (sdyFlip z)
  have h : ∫ y, S.Ot.P 0 t₀ (sdyFlip z) y ∂(vlasovMeasure (sdyRevG t₀ g) 0)
      = ∫ w, S.Ot.P 0 t₀ (sdyFlip z) (sdyFlip w) ∂(vlasovMeasure g t₀) :=
    sdv3_int_flip S (fun y => S.Ot.P 0 t₀ (sdyFlip z) y)
  simp only [sdv3_H]
  rw [integral_neg, ← h, hc, neg_zero]

lemma sdv3_H_bdd {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) (z w : Phase) :
    |sdv3_H S.Ot z w| ≤ sdv3_Cp C₂ Cr / d := by
  have m0 : (0 : ℝ) ∈ softTimeInterval t₀ := ⟨le_rfl, S.h0.le⟩
  have mt : t₀ ∈ softTimeInterval t₀ := ⟨S.h0.le, le_rfl⟩
  have hP := S.Ot.P_sup 0 m0 t₀ mt (sdyFlip z) (sdyFlip w)
  have hC : C₂ ≤ sdv3_Cp C₂ Cr := by
    unfold sdv3_Cp
    linarith [le_abs_self C₂, abs_nonneg Cr]
  calc |sdv3_H S.Ot z w| = |S.Ot.P 0 t₀ (sdyFlip z) (sdyFlip w)| := by
        simp only [sdv3_H, abs_neg]
    _ ≤ C₂ / d := hP
    _ ≤ sdv3_Cp C₂ Cr / d := div_le_div_of_nonneg_right hC S.hD.d_pos.le

/-- The arithmetic bound for the row second moment. -/
lemma sdv3_crow_bound (c₂ Cr t ℓ : ℝ) (hc : 0 ≤ c₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hℓ : 1 ≤ ℓ) :
    Cr * (t - 0) * (1 + ℓ) ≤ (1 + c₂ + 2 * |Cr|) * ℓ := by
  have h1 : Cr * (t - 0) ≤ |Cr| := by
    rw [sub_zero]
    calc Cr * t ≤ |Cr| * t := mul_le_mul_of_nonneg_right (le_abs_self Cr) ht0
      _ ≤ |Cr| * 1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg Cr)
      _ = |Cr| := mul_one _
  have h2 : Cr * (t - 0) * (1 + ℓ) ≤ |Cr| * (1 + ℓ) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have h3 : |Cr| * (1 + ℓ) ≤ 2 * |Cr| * ℓ := by
    nlinarith [abs_nonneg Cr]
  have h4 : 0 ≤ (1 + c₂) * ℓ := mul_nonneg (by linarith) (by linarith)
  have e : (1 + c₂ + 2 * |Cr|) * ℓ = (1 + c₂) * ℓ + 2 * |Cr| * ℓ := by ring
  linarith

lemma sdv3_H_rowL2 {C C₁ C₂ Cr d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : Sdv3Setup C C₁ C₂ Cr d T t₀ χ g Φ) (z : Phase) :
    ∫ w, (sdv3_H S.Ot z w) ^ 2 ∂(vlasovMeasure g t₀) ≤ sdv3_Cp C₂ Cr * S.ℓ := by
  have m0 : (0 : ℝ) ∈ softTimeInterval t₀ := ⟨le_rfl, S.h0.le⟩
  have mt : t₀ ∈ softTimeInterval t₀ := ⟨S.h0.le, le_rfl⟩
  have e : ∫ w, (sdv3_H S.Ot z w) ^ 2 ∂(vlasovMeasure g t₀)
      = ∫ y, (S.Ot.P 0 t₀ (sdyFlip z) y) ^ 2 ∂(vlasovMeasure (sdyRevG t₀ g) 0) := by
    rw [sdv3_int_flip S (fun y => (S.Ot.P 0 t₀ (sdyFlip z) y) ^ 2)]
    simp only [sdv3_H, neg_sq]
  have hT : t₀ ≤ 1 := by
    have h4 : 4 * C * T ≤ 1 := S.hD.T_small
    have hC1 := S.hD.C_one
    have h5 : T ≤ 4 * C * T := by nlinarith [S.hD.T_pos]
    linarith [S.ht]
  have hrow := S.hrow 0 m0 t₀ mt S.h0.le (sdyFlip z)
  have hb := sdv3_crow_bound (|C₂|) Cr t₀ S.ℓ (abs_nonneg C₂) S.h0.le hT S.hℓ
  rw [e]
  calc ∫ y, (S.Ot.P 0 t₀ (sdyFlip z) y) ^ 2 ∂(vlasovMeasure (sdyRevG t₀ g) 0)
      ≤ Cr * (t₀ - 0) * (1 + S.ℓ) := hrow
    _ ≤ (1 + |C₂| + 2 * |Cr|) * S.ℓ := hb
    _ = sdv3_Cp C₂ Cr * S.ℓ := rfl

end RieszChaos.ProofsB
